// Rubik's Cube solver for rubiks-cube-solver-01-run-20261206 (r5).
//
// One Node 22 program answers ten scrambled 3x3x3 cubes in a single run. It
// reads each cube's 54-letter facelet string from <input>/<id>/cube.txt and
// writes a solution (space-separated moves, half-turn metric) to
// <output>/<id>/solution.txt.
//
// Method: Kociemba's two-phase search run as a branch and bound over six
// views of each cube (three phase-one axes, each also inverted). Phase-one
// endings are enumerated depth by depth with a resumable stack that carries
// the edge permutation incrementally, priced cheapest-bound-first, and
// finished by an exact phase-two search backed by a meet-in-the-middle
// table and a per-call transposition table. One node pool
// serves all ten cubes; chunks go to the cube whose next move saved is worth
// most, judged by the score curve, the gap to its proven lower bound, and
// how close its deep sweeps have come. Cubes still on shallow sweeps get a
// priority boost so their cheap exact sweeps finish before deep sweeps in
// other cubes consume the pool. Budgets count nodes, never the clock,
// so two runs on the same input write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ tuning
const TOTAL_NODES = 32000000;
const FALLBACK_RESERVE = 300000;
const SEED_CAP = 500000;

// ------------------------------------------------------------------ cubie core
// Corners: URF UFL ULB UBR DFR DLF DBL DRB. Edges: UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function identityCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

// a followed by b.
function compose(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const fr = b.cp[to]; cp[to] = a.cp[fr]; co[to] = (a.co[fr] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const fr = b.ep[to]; ep[to] = a.ep[fr]; eo[to] = (a.eo[fr] + b.eo[to]) & 1; }
  return { cp, co, ep, eo };
}

function invertCubie(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

const MOVE = [];
const MOVE_EP = [];
for (let face = 0; face < 6; face++) {
  let cur = identityCubie();
  for (let power = 0; power < 3; power++) {
    cur = compose(cur, BASIC[face]);
    MOVE.push(cur);
    MOVE_EP.push(Int8Array.from(cur.ep));
  }
}
const P2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IS_P2 = new Uint8Array(18);
for (const m of P2) IS_P2[m] = 1;

const FACE_OF = new Int8Array(18);
for (let m = 0; m < 18; m++) FACE_OF[m] = (m / 3) | 0;
const QUARTERS = [1, 2, 3];
function invMove(m) {
  const q = (4 - QUARTERS[m % 3]) % 4;
  return FACE_OF[m] * 3 + (q === 1 ? 0 : q === 2 ? 1 : 2);
}
// Canonical move pruning: never the same face twice, opposite faces in one order.
function moveAllowed(face, prevFace) {
  if (prevFace < 0) return true;
  if (face === prevFace) return false;
  if (face % 3 === prevFace % 3 && face < prevFace) return false;
  return true;
}

// ------------------------------------------------------------------ facelets
const FACES = 'URFDLB';
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)], [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)], [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)], [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)], [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)], [fidx('U', 8), fidx('F', 2)], [fidx('U', 4), fidx('L', 2)], [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)], [fidx('D', 2), fidx('F', 8)], [fidx('D', 4), fidx('L', 8)], [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)], [fidx('F', 4), fidx('L', 6)], [fidx('B', 6), fidx('L', 4)], [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const usedC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const a = s[CORNER_FACELET[i][ori]], b = s[CORNER_FACELET[i][(ori + 1) % 3]], d = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === d);
    if (j < 0 || usedC.has(j)) return null;
    usedC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const usedE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || usedE.has(j)) return null;
    usedE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// Rotations of the whole cube, built from 3D facelet coordinates so the three
// phase-one axes can be tried. Axes: x L->R, y D->U, z B->F.
const FACELET_POS = [];
const FACELET_NORM = [];
{
  const normOf = { U: [0, 1, 0], R: [1, 0, 0], F: [0, 0, 1], D: [0, -1, 0], L: [-1, 0, 0], B: [0, 0, -1] };
  const posOf = (face, r, c) => {
    if (face === 'U') return [c - 1, 1, r - 1];
    if (face === 'D') return [c - 1, -1, 1 - r];
    if (face === 'F') return [c - 1, 1 - r, 1];
    if (face === 'B') return [1 - c, 1 - r, -1];
    if (face === 'R') return [1, 1 - r, 1 - c];
    return [-1, 1 - r, c - 1]; // L
  };
  for (let fi = 0; fi < 6; fi++) {
    for (let n = 0; n < 9; n++) {
      FACELET_POS.push(posOf(FACES[fi], (n / 3) | 0, n % 3));
      FACELET_NORM.push(normOf[FACES[fi]]);
    }
  }
}
const ROTATIONS = [
  (p) => p,
  (p) => [p[0], -p[2], p[1]], // about x: UD axis -> FB axis
  (p) => [-p[1], p[0], p[2]], // about z: UD axis -> RL axis
];
function rotationPerm(rot) {
  const key = (p, n) => p.join(',') + '|' + n.join(',');
  const at = new Map();
  for (let i = 0; i < 54; i++) at.set(key(FACELET_POS[i], FACELET_NORM[i]), i);
  const perm = new Int8Array(54);
  for (let i = 0; i < 54; i++) perm[i] = at.get(key(rot(FACELET_POS[i]), rot(FACELET_NORM[i])));
  return perm;
}
// For each rotation: facelet perm, faceMap[viewFace] = original face, and
// relabel[letterFace] = the face whose centre the letter's colour sits on
// after the rotation (rotating stickers moves the centres too, so colours
// must be relabelled to keep the fixed-centre representation).
const VIEWS_ROT = ROTATIONS.map((rot) => {
  const perm = rotationPerm(rot);
  const faceMap = new Int8Array(6);
  const relabel = new Int8Array(6);
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  for (let f = 0; f < 6; f++) {
    for (let g = 0; g < 6; g++) {
      if (rot(normals[g]).join(',') === normals[f].join(',')) {
        faceMap[f] = g;
        relabel[g] = f;
      }
    }
  }
  return { perm, faceMap, relabel };
});
function rotateFacelets(s, view) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[view.perm[i]] = FACES[view.relabel[FACES.indexOf(s[i])]];
  return out.join('');
}

// ------------------------------------------------------------------ coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push(new Array(13).fill(0));
  BINOM[n][0] = 1;
  for (let k = 1; k <= n; k++) BINOM[n][k] = (BINOM[n - 1][k - 1] || 0) + (BINOM[n - 1][k] || 0);
}
function encTwist(co) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t; }
function decTwist(t, co) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function encFlip(eo) { let f = 0; for (let i = 0; i < 11; i++) f = f * 2 + eo[i]; return f; }
function decFlip(f, eo) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum & 1;
}
// Slice coordinate: rank of the positions of the four slice edges, flipped so
// the solved arrangement (positions 8..11) is 0.
function sliceRankOfPositions(p0, p1, p2, p3) {
  return BINOM[p0][1] + BINOM[p1][2] + BINOM[p2][3] + BINOM[p3][4];
}
function encSlice(ep) {
  let k = 0;
  const p = [0, 0, 0, 0];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p[k++] = i;
  return 494 - sliceRankOfPositions(p[0], p[1], p[2], p[3]);
}
function decSlicePositions(coord, p) {
  let r = 494 - coord;
  for (let k = 3; k >= 0; k--) {
    let pos = k;
    while (BINOM[pos + 1][k + 1] <= r) pos++;
    p[k] = pos;
    r -= BINOM[pos][k + 1];
  }
}
function decSlice(coord, ep) {
  const p = [0, 0, 0, 0];
  decSlicePositions(coord, p);
  let ud = 0, sl = 0;
  for (let i = 0; i < 12; i++) {
    if (sl < 4 && i === p[sl]) { ep[i] = 8 + sl; sl++; }
    else ep[i] = ud++;
  }
}
function encPermFrom(arr, off, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (arr[off + j] < arr[off + i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function decPerm(idx, n, out) {
  const elems = [];
  for (let i = 0; i < n; i++) elems.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = elems.splice(q, 1)[0];
  }
}
function encCornerPerm(cp) { return encPermFrom(cp, 0, 8); }
function encUDEdgePerm(ep) { return encPermFrom(ep, 0, 8); }
function encSlicePerm(ep) {
  const t = [ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8];
  return encPermFrom(t, 0, 4);
}
// Joint slice coordinate: slice positions (495) x order of the slice cubies
// read by position (24). Unlike the order alone, the pair has exact move
// transitions, so bounds built on it are sound.
const ordTmp = new Int8Array(4);
function encSliceJoint(ep) {
  let t = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) ordTmp[t++] = ep[i] - 8;
  return encSlice(ep) * 24 + encPermFrom(ordTmp, 0, 4);
}
function decSliceJoint(joint, ep) {
  const sl = (joint / 24) | 0;
  const so = joint - sl * 24;
  const p = [0, 0, 0, 0];
  decSlicePositions(sl, p);
  const so4 = [0, 0, 0, 0];
  decPerm(so, 4, so4);
  let ud = 0, k = 0;
  for (let i = 0; i < 12; i++) {
    if (k < 4 && i === p[k]) { ep[i] = 8 + so4[k]; k++; }
    else ep[i] = ud++;
  }
}
const JOINT_SL = new Uint16Array(11880);
for (let j = 0; j < 11880; j++) JOINT_SL[j] = (j / 24) | 0;

// ------------------------------------------------------------------ tables
let twistMove, flipMove, sliceMove, sliceJointMove, cornerMove, udMove, slicePermMove;
let flipTwistDist, flipSlicePrune, twistSlicePrune, cornerSlicePrune, edgeSlicePrune;
let sliceOrderLB, sliceOrderLB8, sliceOrderLB7, sliceOrderLB6, sliceOrderLB5, cornerLB, cornerLB8, cornerLB7, cornerLB6, cornerLB5;
let mitmKeyA, mitmKeyB, mitmVals;
const MITM_SIZE = 1 << 23;
const MITM_DEPTH = 8;

function mitmSlot(keyA, keyB) {
  let h = (Math.imul(keyA + 1, 2654435761) ^ Math.imul(keyB + 1, 40503)) >>> 0;
  h &= MITM_SIZE - 1;
  while (true) {
    const k = mitmKeyA[h];
    if (k === -1 || (k === keyA && mitmKeyB[h] === keyB)) return h;
    h = (h + 1) & (MITM_SIZE - 1);
  }
}
function mitmGet(cp, ud, sp) {
  const keyA = cp * 40320 + ud;
  const s = mitmSlot(keyA, sp);
  return mitmKeyA[s] === keyA ? mitmVals[s] : -1;
}

// Direct two-coordinate BFS: state a*B+b, neighbours from two move tables.
function bfs2(sizeA, sizeB, moveA, movesA, moveB, movesB) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  const scaledA = new Int32Array(sizeA * movesA);
  for (let a = 0; a < sizeA; a++) for (let m = 0; m < movesA; m++) scaledA[a * movesA + m] = moveA[a * movesA + m] * sizeB;
  let head = 0, tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const idx = q[head++];
    const d = dist[idx] + 1;
    const a = (idx / sizeB) | 0, b = idx - a * sizeB;
    const ab = a * movesA, bb = b * movesB;
    for (let m = 0; m < movesA; m++) {
      const nidx = scaledA[ab + m] + moveB[bb + m];
      if (dist[nidx] === 255) { dist[nidx] = d; q[tail++] = nidx; }
    }
  }
  return dist;
}
// out[x] = min over y of dist(x,y) + seed[y] on a unit-weight move graph (Dial).
function distTransform(seed, size, moveTable, movesPer) {
  const out = new Uint8Array(size).fill(255);
  const buckets = [];
  for (let d = 0; d < 80; d++) buckets.push({ a: new Int32Array(1024), n: 0 });
  const pushB = (d, x) => {
    const b = buckets[d];
    if (b.n === b.a.length) { const na = new Int32Array(b.a.length * 2); na.set(b.a); b.a = na; }
    b.a[b.n++] = x;
  };
  for (let x = 0; x < size; x++) {
    if (seed[x] < 80) { out[x] = seed[x]; pushB(seed[x], x); }
  }
  for (let d = 0; d < 80; d++) {
    const b = buckets[d];
    for (let bi = 0; bi < b.n; bi++) {
      const x = b.a[bi];
      if (out[x] !== d) continue;
      const xb = x * movesPer;
      for (let m = 0; m < movesPer; m++) {
        const nx = moveTable[xb + m];
        if (out[nx] > d + 1) {
          out[nx] = d + 1;
          if (d + 1 < 80) pushB(d + 1, nx);
        }
      }
    }
  }
  return out;
}

function buildTables() {
  twistMove = new Uint16Array(2187 * 18);
  {
    const co = new Array(8), co2 = new Array(8);
    for (let t = 0; t < 2187; t++) {
      decTwist(t, co);
      for (let m = 0; m < 18; m++) {
        const mv = MOVE[m];
        for (let to = 0; to < 8; to++) co2[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
        twistMove[t * 18 + m] = encTwist(co2);
      }
    }
  }
  flipMove = new Uint16Array(2048 * 18);
  {
    const eo = new Array(12), eo2 = new Array(12);
    for (let f = 0; f < 2048; f++) {
      decFlip(f, eo);
      for (let m = 0; m < 18; m++) {
        const mv = MOVE[m];
        for (let to = 0; to < 12; to++) eo2[to] = (eo[mv.ep[to]] + mv.eo[to]) & 1;
        flipMove[f * 18 + m] = encFlip(eo2);
      }
    }
  }
  sliceMove = new Uint16Array(495 * 18);
  {
    const ep = new Array(12), ep2 = new Array(12);
    for (let s = 0; s < 495; s++) {
      decSlice(s, ep);
      for (let m = 0; m < 18; m++) {
        const mv = MOVE[m];
        for (let to = 0; to < 12; to++) ep2[to] = ep[mv.ep[to]];
        sliceMove[s * 18 + m] = encSlice(ep2);
      }
    }
  }
  sliceJointMove = new Uint16Array(11880 * 18);
  {
    const ep = new Array(12), ep2 = new Array(12);
    for (let s = 0; s < 11880; s++) {
      decSliceJoint(s, ep);
      for (let m = 0; m < 18; m++) {
        const mv = MOVE[m];
        for (let to = 0; to < 12; to++) ep2[to] = ep[mv.ep[to]];
        sliceJointMove[s * 18 + m] = encSliceJoint(ep2);
      }
    }
  }
  cornerMove = new Uint16Array(40320 * 18);
  {
    const perm = new Array(8), perm2 = new Array(8);
    for (let c = 0; c < 40320; c++) {
      decPerm(c, 8, perm);
      for (let m = 0; m < 18; m++) {
        const mv = MOVE[m];
        for (let to = 0; to < 8; to++) perm2[to] = perm[mv.cp[to]];
        cornerMove[c * 18 + m] = encCornerPerm(perm2);
      }
    }
  }
  udMove = new Uint16Array(40320 * 10);
  {
    const ep = new Array(12), ep2 = new Array(12);
    const perm = new Array(8);
    for (let u = 0; u < 40320; u++) {
      decPerm(u, 8, perm);
      for (let i = 0; i < 8; i++) ep[i] = perm[i];
      for (let i = 0; i < 4; i++) ep[8 + i] = 8 + i;
      for (let k = 0; k < 10; k++) {
        const mv = MOVE[P2[k]];
        for (let to = 0; to < 12; to++) ep2[to] = ep[mv.ep[to]];
        udMove[u * 10 + k] = encUDEdgePerm(ep2);
      }
    }
  }
  slicePermMove = new Uint8Array(24 * 10);
  {
    const ep = new Array(12), ep2 = new Array(12);
    const perm = new Array(4);
    for (let s = 0; s < 24; s++) {
      decPerm(s, 4, perm);
      for (let i = 0; i < 8; i++) ep[i] = i;
      for (let i = 0; i < 4; i++) ep[8 + i] = 8 + perm[i];
      for (let k = 0; k < 10; k++) {
        const mv = MOVE[P2[k]];
        for (let to = 0; to < 12; to++) ep2[to] = ep[mv.ep[to]];
        slicePermMove[s * 10 + k] = encSlicePerm(ep2);
      }
    }
  }

  flipSlicePrune = bfs2(2048, 495, flipMove, 18, sliceMove, 18);
  twistSlicePrune = bfs2(2187, 495, twistMove, 18, sliceMove, 18);
  flipTwistDist = bfs2(2048, 2187, flipMove, 18, twistMove, 18);
  {
    const cornerMoveP2 = new Uint16Array(40320 * 10);
    for (let c = 0; c < 40320; c++) for (let k = 0; k < 10; k++) cornerMoveP2[c * 10 + k] = cornerMove[c * 18 + P2[k]];
    cornerSlicePrune = bfs2(40320, 24, cornerMoveP2, 10, slicePermMove, 10);
  }
  edgeSlicePrune = bfs2(40320, 24, udMove, 10, slicePermMove, 10);

  // Cheapest phase-two slice cost per slice permutation, from either side.
  const spLB = new Uint8Array(24);
  for (let sp = 0; sp < 24; sp++) {
    let mc = 255, me = 255;
    for (let cp = 0; cp < 40320; cp++) { const v = cornerSlicePrune[cp * 24 + sp]; if (v < mc) mc = v; }
    for (let ud = 0; ud < 40320; ud++) { const v = edgeSlicePrune[ud * 24 + sp]; if (v < me) me = v; }
    spLB[sp] = mc > me ? mc : me;
  }
  // Slice-order total bound: cheapest route to the slice (any order) plus
  // that order's phase-two slice cost. Dial over the joint slice graph.
  // The restricted variants seed only orders whose cheapest exact finish
  // (from the MITM table, filled in below) fits the phase-two budget;
  // they are built after the MITM table exists.
  const buildSliceOrder = (seedArr) => {
    const out = new Uint8Array(11880).fill(255);
    const buckets = [];
    for (let d = 0; d < 40; d++) buckets.push({ a: new Int32Array(4096), n: 0 });
    for (let j = 0; j < 24; j++) {
      if (seedArr[j] >= 40) continue;
      out[j] = seedArr[j];
      const b = buckets[seedArr[j]];
      b.a[b.n++] = j;
    }
    for (let d = 0; d < 39; d++) {
      const b = buckets[d], nb = buckets[d + 1];
      for (let bi = 0; bi < b.n; bi++) {
        const x = b.a[bi];
        if (out[x] !== d) continue;
        const xb = x * 18;
        for (let m = 0; m < 18; m++) {
          const nx = sliceJointMove[xb + m];
          if (out[nx] > d + 1) {
            out[nx] = d + 1;
            if (nb.n === nb.a.length) {
              const na = new Int32Array(nb.a.length * 2);
              na.set(nb.a);
              nb.a = na;
            }
            nb.a[nb.n++] = nx;
          }
        }
      }
    }
    return out;
  };
  sliceOrderLB = buildSliceOrder(spLB);

  // Corner total bound: cheapest route (any phase-one moves) to an ending whose
  // corner permutation costs csMin in phase two.
  const csMin = new Uint8Array(40320);
  for (let cp = 0; cp < 40320; cp++) {
    let mn = 255;
    for (let sp = 0; sp < 24; sp++) {
      const v = cornerSlicePrune[cp * 24 + sp];
      if (v < mn) mn = v;
    }
    csMin[cp] = mn;
  }
  cornerLB = distTransform(csMin, 40320, cornerMove, 18);

  // Meet in the middle: exact phase-two distance and a shortest finish for
  // every phase-two state within MITM_DEPTH moves of solved, by layered BFS
  // over the state graph (no move pruning, so distances are exact).
  mitmKeyA = new Int32Array(MITM_SIZE).fill(-1);
  mitmKeyB = new Uint8Array(MITM_SIZE);
  mitmVals = new Int32Array(MITM_SIZE);
  {
    const insert = (cp, ud, sp, code, len) => {
      const keyA = cp * 40320 + ud;
      const s = mitmSlot(keyA, sp);
      if (mitmKeyA[s] === keyA) return false;
      mitmKeyA[s] = keyA;
      mitmKeyB[s] = sp;
      mitmVals[s] = len * 100000000 + code;
      return true;
    };
    const INVK = P2.map((m) => P2.indexOf(invMove(m)));
    insert(0, 0, 0, 0, 0);
    let fCp = new Int32Array(1 << 21), fUd = new Int32Array(1 << 21), fSp = new Int32Array(1 << 21), fCode = new Int32Array(1 << 21);
    let nCp = new Int32Array(1 << 21), nUd = new Int32Array(1 << 21), nSp = new Int32Array(1 << 21), nCode = new Int32Array(1 << 21);
    let fLen = 1;
    for (let len = 1; len <= MITM_DEPTH; len++) {
      let nLen = 0;
      for (let i = 0; i < fLen; i++) {
        const cp = fCp[i], ud = fUd[i], sp = fSp[i], code = fCode[i];
        const cb = cp * 18, ub = ud * 10, sb = sp * 10;
        for (let k = 0; k < 10; k++) {
          const m = P2[k];
          const ncp = cornerMove[cb + m], nud = udMove[ub + k], nsp = slicePermMove[sb + k];
          const ncode = INVK[k] + 10 * code;
          if (insert(ncp, nud, nsp, ncode, len)) {
            if (nLen === nCp.length) {
              const grow = (a) => { const na = new Int32Array(a.length * 2); na.set(a); return na; };
              nCp = grow(nCp); nUd = grow(nUd); nSp = grow(nSp); nCode = grow(nCode);
            }
            nCp[nLen] = ncp; nUd[nLen] = nud; nSp[nLen] = nsp; nCode[nLen] = ncode;
            nLen++;
          }
        }
      }
      const tCp = fCp, tUd = fUd, tSp = fSp, tCode = fCode;
      fCp = nCp; fUd = nUd; fSp = nSp; fCode = nCode;
      nCp = tCp; nUd = tUd; nSp = tSp; nCode = tCode;
      fLen = nLen;
    }
  }
  // Restricted bounds for searches whose phase-two budget is at most 8:
  // endings must then be MITM states, so seed only from those. csMinB[cp]
  // is the cheapest exact finish among endings with corner perm cp and
  // distance at most B; spMinB[o] the same by slice order. The
  // unrestricted corner bound also takes the exact seed where the MITM
  // table proves one (a larger, still sound seed).
  const csMin8 = new Uint8Array(40320).fill(255);
  const csMin7 = new Uint8Array(40320).fill(255);
  const csMin6 = new Uint8Array(40320).fill(255);
  const csMin5 = new Uint8Array(40320).fill(255);
  const spMin8 = new Uint8Array(24).fill(255);
  const spMin7 = new Uint8Array(24).fill(255);
  const spMin6 = new Uint8Array(24).fill(255);
  const spMin5 = new Uint8Array(24).fill(255);
  for (let s = 0; s < MITM_SIZE; s++) {
    const keyA = mitmKeyA[s];
    if (keyA === -1) continue;
    const dist = (mitmVals[s] / 100000000) | 0;
    const cp = (keyA / 40320) | 0;
    const sp = mitmKeyB[s];
    if (dist < csMin8[cp]) csMin8[cp] = dist;
    if (dist < spMin8[sp]) spMin8[sp] = dist;
    if (dist <= 7) {
      if (dist < csMin7[cp]) csMin7[cp] = dist;
      if (dist < spMin7[sp]) spMin7[sp] = dist;
    }
    if (dist <= 6) {
      if (dist < csMin6[cp]) csMin6[cp] = dist;
      if (dist < spMin6[sp]) spMin6[sp] = dist;
    }
    if (dist <= 5) {
      if (dist < csMin5[cp]) csMin5[cp] = dist;
      if (dist < spMin5[sp]) spMin5[sp] = dist;
    }
  }
  cornerLB8 = distTransform(csMin8, 40320, cornerMove, 18);
  cornerLB7 = distTransform(csMin7, 40320, cornerMove, 18);
  cornerLB6 = distTransform(csMin6, 40320, cornerMove, 18);
  cornerLB5 = distTransform(csMin5, 40320, cornerMove, 18);
  {
    const csExact = new Uint8Array(40320);
    for (let cp = 0; cp < 40320; cp++) csExact[cp] = csMin8[cp] !== 255 ? csMin8[cp] : csMin[cp];
    cornerLB = distTransform(csExact, 40320, cornerMove, 18);
    const spExact = new Uint8Array(24);
    for (let o = 0; o < 24; o++) spExact[o] = spMin8[o] !== 255 ? spMin8[o] : spLB[o];
    sliceOrderLB = buildSliceOrder(spExact);
  }
  sliceOrderLB8 = buildSliceOrder(spMin8);
  sliceOrderLB7 = buildSliceOrder(spMin7);
  sliceOrderLB6 = buildSliceOrder(spMin6);
  sliceOrderLB5 = buildSliceOrder(spMin5);
}

function h2(cp, ud, sp) {
  const a = cornerSlicePrune[cp * 24 + sp];
  const b = edgeSlicePrune[ud * 24 + sp];
  return a > b ? a : b;
}
// Total-length lower bound from a phase-one state (valid for the whole
// solve). budget is the phase-two length still allowed; restricted
// tables seed only from endings whose exact finish fits it.
function cornerTableFor(budget) {
  return budget <= 5 ? cornerLB5 : budget === 6 ? cornerLB6 : budget === 7 ? cornerLB7 : budget === 8 ? cornerLB8 : cornerLB;
}
function sliceTableFor(budget) {
  return budget <= 5 ? sliceOrderLB5 : budget === 6 ? sliceOrderLB6 : budget === 7 ? sliceOrderLB7 : budget === 8 ? sliceOrderLB8 : sliceOrderLB;
}
function totalBound(tw, fl, joint, cp, budget) {
  const sl = JOINT_SL[joint];
  let b = flipSlicePrune[fl * 495 + sl];
  const t = twistSlicePrune[tw * 495 + sl];
  if (t > b) b = t;
  const f = flipTwistDist[fl * 2187 + tw];
  if (f > b) b = f;
  const s = sliceTableFor(budget)[joint];
  if (s > b) b = s;
  const c = cornerTableFor(budget)[cp];
  if (c > b) b = c;
  return b;
}

// ------------------------------------------------------------------ search state
let NODES = 0;
let NODE_LIMIT = 0;
let OUT_OF_BUDGET = false;
let BEST_LEN = 100;
let BEST_MOVES = null; // in original orientation
let ORIG_CUBE = null;
let CUR_VIEW = null;

// Candidate handling runs on fixed buffers so the hot path allocates nothing.
const candBuf = new Int8Array(48);
const mapBuf = new Int8Array(48);
const simpBuf = new Int8Array(48);
const MOVE_CP = MOVE.map((mv) => Int8Array.from(mv.cp));
const MOVE_CO = MOVE.map((mv) => Int8Array.from(mv.co));
const MOVE_EO = MOVE.map((mv) => Int8Array.from(mv.eo));
const vCp = new Int8Array(8), vCo = new Int8Array(8), vEp = new Int8Array(12), vEo = new Int8Array(12);
const vCp2 = new Int8Array(8), vCo2 = new Int8Array(8), vEp2 = new Int8Array(12), vEo2 = new Int8Array(12);

function verifySolved(moves, n) {
  for (let i = 0; i < 8; i++) { vCp[i] = ORIG_CUBE.cp[i]; vCo[i] = ORIG_CUBE.co[i]; }
  for (let i = 0; i < 12; i++) { vEp[i] = ORIG_CUBE.ep[i]; vEo[i] = ORIG_CUBE.eo[i]; }
  for (let k = 0; k < n; k++) {
    const m = moves[k];
    const mcp = MOVE_CP[m], mco = MOVE_CO[m], mep = MOVE_EP[m], meo = MOVE_EO[m];
    for (let to = 0; to < 8; to++) { const fr = mcp[to]; vCp2[to] = vCp[fr]; vCo2[to] = (vCo[fr] + mco[to]) % 3; }
    for (let to = 0; to < 12; to++) { const fr = mep[to]; vEp2[to] = vEp[fr]; vEo2[to] = (vEo[fr] + meo[to]) & 1; }
    vCp.set(vCp2); vCo.set(vCo2); vEp.set(vEp2); vEo.set(vEo2);
  }
  for (let i = 0; i < 8; i++) if (vCp[i] !== i || vCo[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (vEp[i] !== i || vEo[i] !== 0) return false;
  return true;
}

// Merge same-face neighbours and A B A (B opposite A) patterns, in place.
function simplifyBuf(buf, n) {
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < n; i++) {
      if (FACE_OF[buf[i]] === FACE_OF[buf[i + 1]]) {
        const q = (QUARTERS[buf[i] % 3] + QUARTERS[buf[i + 1] % 3]) % 4;
        if (q === 0) {
          for (let j = i; j + 2 < n; j++) buf[j] = buf[j + 2];
          n -= 2;
        } else {
          buf[i] = FACE_OF[buf[i]] * 3 + (q === 1 ? 0 : q === 2 ? 1 : 2);
          for (let j = i + 1; j + 1 < n; j++) buf[j] = buf[j + 1];
          n -= 1;
        }
        changed = true;
        break;
      }
    }
    if (changed) continue;
    for (let i = 0; i + 2 < n; i++) {
      const f0 = FACE_OF[buf[i]], f1 = FACE_OF[buf[i + 1]], f2 = FACE_OF[buf[i + 2]];
      if (f2 === f0 && f1 % 3 === f0 % 3 && f1 !== f0) {
        const q = (QUARTERS[buf[i] % 3] + QUARTERS[buf[i + 2] % 3]) % 4;
        const mid = buf[i + 1];
        if (q === 0) {
          buf[i] = mid;
          for (let j = i + 1; j + 2 < n; j++) buf[j] = buf[j + 2];
          n -= 2;
        } else {
          buf[i] = mid;
          buf[i + 1] = f0 * 3 + (q === 1 ? 0 : q === 2 ? 1 : 2);
          for (let j = i + 2; j + 1 < n; j++) buf[j] = buf[j + 1];
          n -= 1;
        }
        changed = true;
        break;
      }
    }
  }
  return n;
}

// candBuf[0..n] holds a solution in the current view's frame.
function considerCandidate(n) {
  if (CUR_VIEW.inv) {
    for (let i = 0; i < n; i++) mapBuf[i] = invMove(candBuf[n - 1 - i]);
  } else {
    for (let i = 0; i < n; i++) mapBuf[i] = candBuf[i];
  }
  const fm = CUR_VIEW.faceMap;
  for (let i = 0; i < n; i++) mapBuf[i] = fm[FACE_OF[mapBuf[i]]] * 3 + (mapBuf[i] % 3);
  for (let i = 0; i < n; i++) simpBuf[i] = mapBuf[i];
  const sl = simplifyBuf(simpBuf, n);
  if (sl >= BEST_LEN && sl >= CUR_VIEW.ownBest) return;
  if (!verifySolved(simpBuf, sl)) return;
  if (sl < CUR_VIEW.ownBest) CUR_VIEW.ownBest = sl;
  if (sl >= BEST_LEN) return;
  BEST_LEN = sl;
  BEST_MOVES = Array.from(simpBuf.slice(0, sl));
}

// ------------------------------------------------------------------ phase two
const p2Stack = new Int8Array(24);
let p2FoundLen = 0;
const p2OrdMove = [];
const p2OrdScore = [];
for (let d = 0; d < 24; d++) { p2OrdMove.push(new Int8Array(10)); p2OrdScore.push(new Int32Array(10)); }

// Per-call transposition table for phase-two proofs: a state already
// proven unsolvable within r moves prunes any revisit with rem <= r.
const TT_SIZE = 1 << 17;
const ttKeyA = new Int32Array(TT_SIZE);
const ttKeyB = new Uint8Array(TT_SIZE);
const ttRem = new Int8Array(TT_SIZE);
const ttGenArr = new Int32Array(TT_SIZE);
let ttGen = 0;
function ttProbe(cp, ud, sp, rem) {
  const keyA = cp * 40320 + ud;
  let h = (Math.imul(keyA + 1, 2654435761) ^ Math.imul(sp + 1, 40503)) >>> 0;
  h &= TT_SIZE - 1;
  while (ttGenArr[h] === ttGen) {
    if (ttKeyA[h] === keyA && ttKeyB[h] === sp) return ttRem[h] >= rem;
    h = (h + 1) & (TT_SIZE - 1);
  }
  return false;
}
function ttStore(cp, ud, sp, rem) {
  const keyA = cp * 40320 + ud;
  let h = (Math.imul(keyA + 1, 2654435761) ^ Math.imul(sp + 1, 40503)) >>> 0;
  h &= TT_SIZE - 1;
  while (ttGenArr[h] === ttGen) {
    if (ttKeyA[h] === keyA && ttKeyB[h] === sp) {
      if (rem > ttRem[h]) ttRem[h] = rem;
      return;
    }
    h = (h + 1) & (TT_SIZE - 1);
  }
  ttGenArr[h] = ttGen;
  ttKeyA[h] = keyA;
  ttKeyB[h] = sp;
  ttRem[h] = rem;
}
function ttNewCall() {
  ttGen++;
  if (ttGen > 1000000000) { ttGenArr.fill(0); ttGen = 1; }
}

function dfs2(cp, ud, sp, rem, prevFace, depth, hh) {
  if (++NODES > NODE_LIMIT) { OUT_OF_BUDGET = true; return false; }
  if (cp === 0 && ud === 0 && sp === 0) { p2FoundLen = depth; return true; }
  if (rem === 0) return false;
  if (hh > rem) return false;
  if (hh <= MITM_DEPTH) {
    const mitmVal = mitmGet(cp, ud, sp);
    if (mitmVal >= 0) {
      const mlen = (mitmVal / 100000000) | 0;
      if (mlen > rem) { ttStore(cp, ud, sp, rem); return false; } // exact distance (layered BFS)
      let code = mitmVal - mlen * 100000000;
      for (let i = 0; i < mlen; i++) { p2Stack[depth + i] = P2[code % 10]; code = (code / 10) | 0; }
      p2FoundLen = depth + mlen;
      return true;
    }
    if (rem <= MITM_DEPTH) { ttStore(cp, ud, sp, rem); return false; } // not within MITM_DEPTH of solved
  }
  if (ttProbe(cp, ud, sp, rem)) return false;
  const ordM = p2OrdMove[depth], ordS = p2OrdScore[depth];
  let cnt = 0;
  const cb = cp * 18, ub = ud * 10, sb = sp * 10;
  for (let k = 0; k < 10; k++) {
    const m = P2[k];
    if (!moveAllowed(FACE_OF[m], prevFace)) continue;
    const h = h2(cornerMove[cb + m], udMove[ub + k], slicePermMove[sb + k]);
    if (h > rem - 1) continue;
    let pos = cnt++;
    while (pos > 0 && ordS[pos - 1] > h) { ordS[pos] = ordS[pos - 1]; ordM[pos] = ordM[pos - 1]; pos--; }
    ordS[pos] = h; ordM[pos] = k;
  }
  for (let i = 0; i < cnt; i++) {
    const k = ordM[i];
    const m = P2[k];
    p2Stack[depth] = m;
    if (dfs2(cornerMove[cb + m], udMove[ub + k], slicePermMove[sb + k], rem - 1, FACE_OF[m], depth + 1, ordS[i])) return true;
    if (OUT_OF_BUDGET) return false;
  }
  ttStore(cp, ud, sp, rem);
  return false;
}

// Phase-two cache in fixed typed arrays: one entry holds a known finish
// (packed base-10 P2 indices, two words), a proven lower bound, and whether
// the finish is shortest. Phase-two states are frame-abstract, so one cache
// serves every cube and view.
const P2C_SIZE = 1 << 19;
const p2cKeyA = new Int32Array(P2C_SIZE).fill(-1);
const p2cKeyB = new Uint8Array(P2C_SIZE);
const p2cCode1 = new Int32Array(P2C_SIZE);
const p2cCode2 = new Int32Array(P2C_SIZE);
const p2cMeta = new Int32Array(P2C_SIZE); // lb + len*64 + exact*4096; len 63 = no finish stored
let p2cCount = 0;
const P2_INDEX = new Int8Array(18).fill(-1);
for (let k = 0; k < 10; k++) P2_INDEX[P2[k]] = k;
const POW10 = [1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000];

function p2cSlot(keyA, keyB) {
  let h = (Math.imul(keyA + 1, 2654435761) ^ Math.imul(keyB + 1, 40503)) >>> 0;
  h &= P2C_SIZE - 1;
  while (true) {
    const k = p2cKeyA[h];
    if (k === -1 || (k === keyA && p2cKeyB[h] === keyB)) return h;
    h = (h + 1) & (P2C_SIZE - 1);
  }
}
// Returns the slot when an entry exists, else -1.
function p2cGet(cp, ud, sp) {
  const keyA = cp * 40320 + ud;
  const s = p2cSlot(keyA, sp);
  return p2cKeyA[s] === keyA ? s : -1;
}
function p2cSet(cp, ud, sp, code1, code2, len, lb, exact) {
  if (p2cCount > P2C_SIZE * 0.7) {
    p2cKeyA.fill(-1);
    p2cCount = 0;
  }
  const keyA = cp * 40320 + ud;
  const s = p2cSlot(keyA, sp);
  if (p2cKeyA[s] === -1) p2cCount++;
  p2cKeyA[s] = keyA;
  p2cKeyB[s] = sp;
  p2cCode1[s] = code1;
  p2cCode2[s] = code2;
  p2cMeta[s] = lb + len * 64 + (exact ? 4096 : 0);
}
function packP2Stack(len) {
  let c1 = 0, c2 = 0;
  for (let i = 0; i < len; i++) {
    if (i < 9) c1 += P2_INDEX[p2Stack[i]] * POW10[i];
    else c2 += P2_INDEX[p2Stack[i]] * POW10[i - 9];
  }
  return [c1, c2];
}
function unpackToP2Stack(code1, code2, len) {
  for (let i = 0; i < len; i++) {
    const digit = i < 9 ? ((code1 / POW10[i]) | 0) % 10 : ((code2 / POW10[i - 9]) | 0) % 10;
    p2Stack[i] = P2[digit];
  }
}

// One bounded DFS for any finish of length <= maxDepth. Returns the finish
// length (moves in p2Stack) or -1. A complete failure proves
// lb = maxDepth + 1; a success caches the finish without claiming it is
// shortest unless it meets the proven bound.
let P2_CAPPED = false;
function phase2GreedyFirst(cp, ud, sp, maxDepth) {
  P2_CAPPED = false;
  ttNewCall();
  const slot = p2cGet(cp, ud, sp);
  let lb0 = h2(cp, ud, sp);
  let keepCode1 = 0, keepCode2 = 0, keepLen = 63;
  if (slot >= 0) {
    const meta = p2cMeta[slot];
    const lb = meta & 63;
    const len = (meta >> 6) & 63;
    if (lb > lb0) lb0 = lb;
    if (len !== 63) {
      if (len <= maxDepth) {
        unpackToP2Stack(p2cCode1[slot], p2cCode2[slot], len);
        return len;
      }
      keepCode1 = p2cCode1[slot]; keepCode2 = p2cCode2[slot]; keepLen = len;
    }
  }
  if (lb0 > maxDepth) return -1;
  p2FoundLen = -1;
  if (dfs2(cp, ud, sp, maxDepth, -1, 0, lb0)) {
    const [c1, c2] = packP2Stack(p2FoundLen);
    p2cSet(cp, ud, sp, c1, c2, p2FoundLen, lb0, p2FoundLen <= lb0);
    return p2FoundLen;
  }
  if (OUT_OF_BUDGET) {
    P2_CAPPED = true;
    return -1;
  }
  p2cSet(cp, ud, sp, keepCode1, keepCode2, keepLen, maxDepth + 1, false);
  return -1;
}

// Shortest phase-two solution of length <= maxDepth: returns its length
// (moves in p2Stack) or -1. Sets P2_CAPPED when the node cap (not the
// bound) stopped the proof.
function phase2Solve(cp, ud, sp, maxDepth) {
  if (maxDepth > 18) maxDepth = 18;
  P2_CAPPED = false;
  ttNewCall();
  const slot = p2cGet(cp, ud, sp);
  let startBound = h2(cp, ud, sp);
  let keepCode1 = 0, keepCode2 = 0, keepLen = 63;
  if (slot >= 0) {
    const meta = p2cMeta[slot];
    const lb = meta & 63;
    const len = (meta >> 6) & 63;
    if (len !== 63) {
      if (len <= maxDepth) {
        unpackToP2Stack(p2cCode1[slot], p2cCode2[slot], len);
        return len;
      }
      keepCode1 = p2cCode1[slot]; keepCode2 = p2cCode2[slot]; keepLen = len;
    }
    if (lb > maxDepth) return -1;
    if (lb > startBound) startBound = lb;
  }
  if (startBound > maxDepth) {
    p2cSet(cp, ud, sp, keepCode1, keepCode2, keepLen, startBound, false);
    return -1;
  }
  for (let bound = startBound; bound <= maxDepth; bound++) {
    p2FoundLen = -1;
    if (dfs2(cp, ud, sp, bound, -1, 0, bound)) {
      const [c1, c2] = packP2Stack(p2FoundLen);
      p2cSet(cp, ud, sp, c1, c2, p2FoundLen, p2FoundLen, true);
      return p2FoundLen;
    }
    if (OUT_OF_BUDGET) {
      p2cSet(cp, ud, sp, keepCode1, keepCode2, keepLen, bound, false);
      P2_CAPPED = true;
      return -1;
    }
  }
  p2cSet(cp, ud, sp, keepCode1, keepCode2, keepLen, maxDepth + 1, false);
  return -1;
}

// ------------------------------------------------------------------ phase one
// Leaves live in flat per-bound buckets: five Int32 words per leaf
// (cp, ud, sp, packed phase-one moves in two base-18 words).
const p1Stack = new Int8Array(20);
const epStack = new Int8Array(17 * 12); // edge perm per depth, maintained incrementally
const POW18 = [1, 18, 324, 5832, 104976, 1889568, 34012224];
const leafData = [];
const leafCount = new Int32Array(20);
for (let i = 0; i < 20; i++) leafData.push(new Int32Array(5 * 1024));

function resetLeaves() {
  leafCount.fill(0);
}
function pushLeaf(lb2, cp, ud, sp, pk1, pk2) {
  let data = leafData[lb2];
  const n = leafCount[lb2];
  if (n * 5 + 5 > data.length) {
    const nd = new Int32Array(data.length * 2);
    nd.set(data);
    leafData[lb2] = nd;
    data = nd;
  }
  const o = n * 5;
  data[o] = cp; data[o + 1] = ud; data[o + 2] = sp; data[o + 3] = pk1; data[o + 4] = pk2;
  leafCount[lb2] = n + 1;
}

function leafPhase1(d1, cp, epOff) {
  if (d1 > 0 && IS_P2[p1Stack[d1 - 1]]) return; // covered by the d1-1 sweep
  const ep = epStack.subarray(epOff, epOff + 12);
  const ud = encUDEdgePerm(ep);
  const sp = encSlicePerm(ep);
  const lb2 = h2(cp, ud, sp);
  let pk1 = 0, pk2 = 0;
  for (let i = 0; i < d1; i++) {
    if (i < 7) pk1 += p1Stack[i] * POW18[i];
    else pk2 += p1Stack[i] * POW18[i - 7];
  }
  pushLeaf(lb2, cp, ud, sp, pk1, pk2);
}
function decodeLeafPk(pk1, pk2, d1, out) {
  for (let i = 0; i < d1; i++) {
    out[i] = i < 7 ? ((pk1 / POW18[i]) | 0) % 18 : ((pk2 / POW18[i - 7]) | 0) % 18;
  }
}
// Build a candidate from a leaf plus the phase-two finish in p2Stack.
function candidateFromLeafPk(pk1, pk2, d1, len2) {
  if (d1 + len2 < CUR_VIEW.minLbTotal) CUR_VIEW.minLbTotal = d1 + len2;
  decodeLeafPk(pk1, pk2, d1, candBuf);
  for (let i = 0; i < len2; i++) candBuf[d1 + i] = p2Stack[i];
  considerCandidate(d1 + len2);
}

const chM = new Int32Array(16 * 18), chTw = new Int32Array(16 * 18), chFl = new Int32Array(16 * 18);
const chJ = new Int32Array(16 * 18), chCp = new Int32Array(16 * 18), chLb = new Int32Array(16 * 18);

// Enumerate phase-one endings at exact depth `target1`, keeping only branches
// that can still finish within `target` total moves. epStack[depth] holds
// the edge permutation at this node.
function dfs1Enum(tw, fl, joint, cp, rem, prevFace, depth, target1, target, budget) {
  if (++NODES > NODE_LIMIT) { OUT_OF_BUDGET = true; return; }
  const sliceTab = sliceTableFor(budget);
  const cornerTab = cornerTableFor(budget);
  const sl = JOINT_SL[joint];
  if (tw === 0 && fl === 0 && sl === 0) {
    if (rem === 0) leafPhase1(target1, cp, depth * 12);
    return; // shallower endings belong to shallower sweeps
  }
  if (rem === 0) return;
  const base = depth * 18;
  const tb = tw * 18, fb = fl * 18, jb = joint * 18, cb = cp * 18;
  const nd = depth + 1;
  const epOff = depth * 12, nepOff = nd * 12;
  let cnt = 0;
  for (let m = 0; m < 18; m++) {
    if (!moveAllowed(FACE_OF[m], prevFace)) continue;
    const ntw = twistMove[tb + m], nfl = flipMove[fb + m], nj = sliceJointMove[jb + m], ncp = cornerMove[cb + m];
    const nsl = JOINT_SL[nj];
    let lb = flipSlicePrune[nfl * 495 + nsl];
    if (lb > rem - 1) continue;
    const ts = twistSlicePrune[ntw * 495 + nsl];
    if (ts > lb) { lb = ts; if (lb > rem - 1) continue; }
    const ft = flipTwistDist[nfl * 2187 + ntw];
    if (ft > lb) { lb = ft; if (lb > rem - 1) continue; }
    if (nd + lb > target) continue;
    const so = sliceTab[nj];
    if (so > lb) { lb = so; if (nd + lb > target) continue; }
    const cl = cornerTab[ncp];
    if (cl > lb) { lb = cl; if (nd + lb > target) continue; }
    let pos = cnt++;
    while (pos > 0 && chLb[base + pos - 1] > lb) {
      chLb[base + pos] = chLb[base + pos - 1];
      chM[base + pos] = chM[base + pos - 1];
      chTw[base + pos] = chTw[base + pos - 1];
      chFl[base + pos] = chFl[base + pos - 1];
      chJ[base + pos] = chJ[base + pos - 1];
      chCp[base + pos] = chCp[base + pos - 1];
      pos--;
    }
    chLb[base + pos] = lb;
    chM[base + pos] = m;
    chTw[base + pos] = ntw;
    chFl[base + pos] = nfl;
    chJ[base + pos] = nj;
    chCp[base + pos] = ncp;
  }
  for (let i = 0; i < cnt; i++) {
    const m = chM[base + i];
    p1Stack[depth] = m;
    const src = MOVE_EP[m];
    for (let to = 0; to < 12; to++) epStack[nepOff + to] = epStack[epOff + src[to]];
    dfs1Enum(chTw[base + i], chFl[base + i], chJ[base + i], chCp[base + i], rem - 1, FACE_OF[m], nd, target1, target, budget);
    if (OUT_OF_BUDGET) return;
  }
}

// Resumable phase-one enumeration for main tasks: the DFS stack lives in the
// task, so a chunk can pause mid-sweep and the next chunk continues where it
// stopped instead of re-walking the covered region. Leaves found are pushed
// to the flat buckets exactly as in dfs1Enum. Returns true when done.
function enumResumable(task, target, nodeLimit) {
  const view = task.view;
  const d1 = task.d1;
  const budget = target - d1;
  const sliceTab = sliceTableFor(budget);
  const cornerTab = cornerTableFor(budget);
  if (!task.st) {
    task.st = {
      tw: new Int32Array(16), fl: new Int32Array(16), j: new Int32Array(16), cp: new Int32Array(16),
      ep: new Int8Array(16 * 12),
      prev: new Int8Array(16), idx: new Int8Array(16), cnt: new Int8Array(16),
      chM: new Int32Array(16 * 18), chTw: new Int32Array(16 * 18), chFl: new Int32Array(16 * 18),
      chJ: new Int32Array(16 * 18), chCp: new Int32Array(16 * 18), chLb: new Int32Array(16 * 18),
      depth: 0,
    };
    const st = task.st;
    st.tw[0] = view.tw; st.fl[0] = view.fl; st.j[0] = view.joint; st.cp[0] = view.cp;
    for (let i = 0; i < 12; i++) st.ep[i] = view.rootEp[i];
    st.prev[0] = -1; st.idx[0] = -1; st.cnt[0] = 0;
  }
  const st = task.st;
  while (true) {
    if (st.depth < 0) return true;
    const depth = st.depth;
    if (st.idx[depth] === -1) {
      if (++NODES > nodeLimit) return false;
      const tw = st.tw[depth], fl = st.fl[depth], joint = st.j[depth], cp = st.cp[depth];
      const sl = JOINT_SL[joint];
      const rem = d1 - depth;
      if (tw === 0 && fl === 0 && sl === 0) {
        if (rem === 0) {
          // leafPhase1 reads p1Stack + an ep slice; stage the ep into epStack.
          for (let i = 0; i < 12; i++) epStack[depth * 12 + i] = st.ep[depth * 12 + i];
          leafPhase1(d1, cp, depth * 12);
        }
        st.depth--;
        continue;
      }
      if (rem === 0) { st.depth--; continue; }
      const base = depth * 18;
      const tb = tw * 18, fb = fl * 18, jb = joint * 18, cb = cp * 18;
      const nd = depth + 1;
      const prevFace = st.prev[depth];
      let cnt = 0;
      for (let m = 0; m < 18; m++) {
        if (!moveAllowed(FACE_OF[m], prevFace)) continue;
        const ntw = twistMove[tb + m], nfl = flipMove[fb + m], nj = sliceJointMove[jb + m], ncp = cornerMove[cb + m];
        const nsl = JOINT_SL[nj];
        let lb = flipSlicePrune[nfl * 495 + nsl];
        if (lb > rem - 1) continue;
        const ts = twistSlicePrune[ntw * 495 + nsl];
        if (ts > lb) { lb = ts; if (lb > rem - 1) continue; }
        const ft = flipTwistDist[nfl * 2187 + ntw];
        if (ft > lb) { lb = ft; if (lb > rem - 1) continue; }
        if (nd + lb > target) continue;
        const so = sliceTab[nj];
        if (so > lb) { lb = so; if (nd + lb > target) continue; }
        const cl = cornerTab[ncp];
        if (cl > lb) { lb = cl; if (nd + lb > target) continue; }
        let pos = cnt++;
        while (pos > 0 && st.chLb[base + pos - 1] > lb) {
          st.chLb[base + pos] = st.chLb[base + pos - 1];
          st.chM[base + pos] = st.chM[base + pos - 1];
          st.chTw[base + pos] = st.chTw[base + pos - 1];
          st.chFl[base + pos] = st.chFl[base + pos - 1];
          st.chJ[base + pos] = st.chJ[base + pos - 1];
          st.chCp[base + pos] = st.chCp[base + pos - 1];
          pos--;
        }
        st.chLb[base + pos] = lb;
        st.chM[base + pos] = m;
        st.chTw[base + pos] = ntw;
        st.chFl[base + pos] = nfl;
        st.chJ[base + pos] = nj;
        st.chCp[base + pos] = ncp;
      }
      st.cnt[depth] = cnt;
      st.idx[depth] = 0;
    }
    const base = depth * 18;
    if (st.idx[depth] < st.cnt[depth]) {
      const i = st.idx[depth]++;
      const m = st.chM[base + i];
      p1Stack[depth] = m;
      const nd = depth + 1;
      st.tw[nd] = st.chTw[base + i];
      st.fl[nd] = st.chFl[base + i];
      st.j[nd] = st.chJ[base + i];
      st.cp[nd] = st.chCp[base + i];
      st.prev[nd] = FACE_OF[m];
      st.idx[nd] = -1;
      const src = MOVE_EP[m];
      const epOff = depth * 12, nepOff = nd * 12;
      for (let to = 0; to < 12; to++) st.ep[nepOff + to] = st.ep[epOff + src[to]];
      st.depth = nd;
    } else {
      st.depth--;
    }
  }
}

// Solve phase two for collected endings, cheapest bound first. Leaves whose
// proof hit the per-leaf cap are returned (as flat 5-word arrays) for a
// later, larger retry.
function processLeaves(d1, target, greedy, retryOut) {
  const bound = target - d1;
  const globalLimit = NODE_LIMIT;
  let stopped = false;
  for (let lb2 = 0; lb2 < 20; lb2++) {
    const data = leafData[lb2];
    const nLeaf = leafCount[lb2];
    for (let li = 0; li < nLeaf; li++) {
      const o = li * 5;
      const lcp = data[o], lud = data[o + 1], lsp = data[o + 2], pk1 = data[o + 3], pk2 = data[o + 4];
      const effBound = Math.min(bound, BEST_LEN - 1 - d1);
      if (lb2 > effBound) continue; // cannot improve any more; best only drops
      if (stopped) {
        if (retryOut) retryOut.push(lcp, lud, lsp, pk1, pk2);
        continue;
      }
      const slot = p2cGet(lcp, lud, lsp);
      if (slot >= 0) {
        const meta = p2cMeta[slot];
        const clen = (meta >> 6) & 63;
        if (clen !== 63 && clen <= effBound) {
          unpackToP2Stack(p2cCode1[slot], p2cCode2[slot], clen);
          candidateFromLeafPk(pk1, pk2, d1, clen);
          continue;
        }
        if ((meta & 63) > effBound) continue;
      }
      const slack = effBound - lb2;
      if (greedy) {
        const leafLimit = Math.min(globalLimit, NODES + 4000);
        NODE_LIMIT = leafLimit;
        const len2 = phase2GreedyFirst(lcp, lud, lsp, effBound);
        NODE_LIMIT = globalLimit;
        if (len2 >= 0) candidateFromLeafPk(pk1, pk2, d1, len2);
        if (OUT_OF_BUDGET) {
          if (leafLimit < globalLimit) OUT_OF_BUDGET = false;
          else stopped = true;
        }
      } else {
        // Greedy first: one bounded DFS usually settles the leaf for a
        // fraction of an optimality proof. Only a capped greedy search
        // falls back to IDA*, and only a capped IDA* earns a retry.
        const cap1 = 15000 + 6000 * slack;
        let leafLimit = Math.min(globalLimit, NODES + cap1);
        NODE_LIMIT = leafLimit;
        let len2 = phase2GreedyFirst(lcp, lud, lsp, effBound);
        NODE_LIMIT = globalLimit;
        if (len2 >= 0) {
          candidateFromLeafPk(pk1, pk2, d1, len2);
        } else if (OUT_OF_BUDGET && leafLimit < globalLimit) {
          OUT_OF_BUDGET = false;
          const cap2 = Math.min(240000, cap1 * 6);
          leafLimit = Math.min(globalLimit, NODES + cap2);
          NODE_LIMIT = leafLimit;
          len2 = phase2Solve(lcp, lud, lsp, effBound);
          NODE_LIMIT = globalLimit;
          if (len2 >= 0) candidateFromLeafPk(pk1, pk2, d1, len2);
          if (OUT_OF_BUDGET) {
            if (leafLimit < globalLimit) {
              OUT_OF_BUDGET = false;
              if (retryOut) retryOut.push(lcp, lud, lsp, pk1, pk2);
            } else {
              stopped = true;
              if (retryOut) retryOut.push(lcp, lud, lsp, pk1, pk2);
            }
          }
        } else if (OUT_OF_BUDGET) {
          stopped = true;
          if (retryOut) retryOut.push(lcp, lud, lsp, pk1, pk2);
        }
        // Near-miss signal for ordering deeper sweeps: the cheapest proven
        // total this view has produced so far.
        const s2 = p2cGet(lcp, lud, lsp);
        if (s2 >= 0) {
          const t = d1 + (p2cMeta[s2] & 63);
          if (t < CUR_VIEW.minLbTotal) CUR_VIEW.minLbTotal = t;
        }
      }
      if (greedy && BEST_LEN <= target) stopped = true;
    }
  }
}

// ------------------------------------------------------------------ allocation
function makeViews(facelets) {
  const views = [];
  for (let r = 0; r < 3; r++) {
    const { faceMap } = VIEWS_ROT[r];
    const rotated = r === 0 ? facelets : rotateFacelets(facelets, VIEWS_ROT[r]);
    const cubie = parseFacelets(rotated);
    for (const inv of [false, true]) {
      const vc = inv ? invertCubie(cubie) : cubie;
      const tw = encTwist(vc.co), fl = encFlip(vc.eo), joint = encSliceJoint(vc.ep), cp = encCornerPerm(vc.cp);
      const sl = JOINT_SL[joint];
      const lb1 = Math.max(flipSlicePrune[fl * 495 + sl], twistSlicePrune[tw * 495 + sl], flipTwistDist[fl * 2187 + tw]);
      views.push({
        cubie: vc, faceMap, inv, tw, fl, joint, cp, lb1, minLbTotal: 100, ownBest: 100,
        totalLB: totalBound(tw, fl, joint, cp, 18),
        rootEp: Int8Array.from(vc.ep),
      });
    }
  }
  return views;
}

function setView(view) {
  CUR_VIEW = view;
  for (let i = 0; i < 12; i++) epStack[i] = view.rootEp[i];
}

function runSweep(view, d1, target, greedy, retryOut, enumLimit, leafLimit) {
  setView(view);
  resetLeaves();
  const budget = target - d1;
  NODE_LIMIT = enumLimit;
  OUT_OF_BUDGET = false;
  dfs1Enum(view.tw, view.fl, view.joint, view.cp, d1, -1, 0, d1, target, budget);
  const enumDone = !OUT_OF_BUDGET;
  NODE_LIMIT = leafLimit;
  OUT_OF_BUDGET = false;
  processLeaves(d1, target, greedy, retryOut);
  return enumDone && !OUT_OF_BUDGET;
}

function solveCubeSeed(cube) {
  // Shallow greedy sweeps in every view; the target tightens as the incumbent
  // drops, and the seed stops once it has spent its allowance.
  const seedStart = NODES;
  for (const view of cube.views) {
    view.seedBest = 100;
    view.ownBest = 100;
    for (let d1 = view.lb1; d1 <= 11; d1++) {
      if (NODES - seedStart > SEED_CAP) return;
      const target = BEST_LEN <= 26 ? BEST_LEN - 1 : 26;
      if (d1 > target) continue;
      const enumLimit = Math.min(TOTAL_NODES - FALLBACK_RESERVE, NODES + 60000);
      const leafLimit = Math.min(TOTAL_NODES - FALLBACK_RESERVE, enumLimit + 60000);
      runSweep(view, d1, target, true, null, enumLimit, leafLimit);
      view.seedBest = view.ownBest;
      if (NODES >= TOTAL_NODES - FALLBACK_RESERVE) return;
    }
  }
}

function solveCubeFallback(cube) {
  // Plain two-phase: first phase-one ending, then an exact phase-two solve.
  const view = cube.views[0];
  setView(view);
  for (let d1 = view.lb1; d1 <= 12 && BEST_MOVES === null; d1++) {
    resetLeaves();
    NODE_LIMIT = TOTAL_NODES;
    OUT_OF_BUDGET = false;
    dfs1Enum(view.tw, view.fl, view.joint, view.cp, d1, -1, 0, d1, d1 + 18, 18);
    for (let lb2 = 0; lb2 < 20 && BEST_MOVES === null; lb2++) {
      const data = leafData[lb2];
      for (let li = 0; li < leafCount[lb2]; li++) {
        const o = li * 5;
        NODE_LIMIT = TOTAL_NODES;
        OUT_OF_BUDGET = false;
        const len2 = phase2Solve(data[o], data[o + 1], data[o + 2], 18);
        if (len2 >= 0) candidateFromLeafPk(data[o + 3], data[o + 4], d1, len2);
        if (BEST_MOVES !== null) break;
      }
    }
  }
}

function cubePriority(cube) {
  const m = cube.bestLen;
  if (m <= cube.lb) return -1;
  // Expected score gain of the next chunk: the score value of one move
  // less (the par^2 factor is unknown and common enough to drop) times
  // the chance a chunk finds it. Cubes at 20+ moves for these scrambles
  // almost always still hide a shorter solution; a cube at 16-17 is
  // usually already at or near its optimum.
  const delta = 1 / ((m - 1) * (m - 1)) - 1 / (m * m);
  const chance = m >= 22 ? 1.0 : m === 21 ? 0.9 : m === 20 ? 0.78 : m === 19 ? 0.6 : m === 18 ? 0.45 : m === 17 ? 0.3 : 0.18;
  let focus = 1;
  const task = cube.tasks[cube.taskIdx];
  if (task !== undefined && task.d1 <= 11) {
    // Shallow exact sweeps are cheap and often settle a cube the greedy
    // seed priced loosely; finish them before deep sweeps elsewhere
    // consume the pool.
    focus *= 3;
  }
  if (task !== undefined && task.d1 >= 12 && task.view.minLbTotal < 100) {
    // Deep sweeps pay off mainly in views that already came within a move
    // of improving at shallower depths.
    const g = task.view.minLbTotal - m;
    focus = g <= 0 ? 1.6 : g === 1 ? 1.25 : g === 2 ? 0.9 : 0.7;
  }
  // Starvation guard: a cube left unpicked for millions of nodes climbs
  // back into contention instead of waiting for the spent discount alone.
  const age = Math.min(3, 1 + (NODES - cube.lastChunkAt) / 8000000);
  return (delta * chance * focus * age) / (1 + cube.spent / 1200000);
}

function processRetries(cube, chunkNodes) {
  const start = NODES;
  const still = [];
  for (const entry of cube.retries) {
    if (NODES - start >= chunkNodes) { still.push(entry); continue; }
    const target = cube.bestLen - 1;
    const bound = target - entry.d1;
    if (bound < 0) continue;
    const lf = entry.leaf; // flat [cp, ud, sp, pk1, pk2]
    const slot = p2cGet(lf[0], lf[1], lf[2]);
    if (slot >= 0) {
      const meta = p2cMeta[slot];
      const clen = (meta >> 6) & 63;
      if (clen !== 63 && clen <= bound) {
        setView(entry.view);
        unpackToP2Stack(p2cCode1[slot], p2cCode2[slot], clen);
        candidateFromLeafPk(lf[3], lf[4], entry.d1, clen);
        continue;
      }
      if ((meta & 63) > bound) continue;
    }
    setView(entry.view);
    const globalLimit = NODE_LIMIT;
    NODE_LIMIT = Math.min(globalLimit, NODES + entry.cap);
    const len2 = phase2Solve(lf[0], lf[1], lf[2], bound);
    const capped = OUT_OF_BUDGET && NODES < globalLimit;
    NODE_LIMIT = globalLimit;
    if (capped) {
      OUT_OF_BUDGET = false;
      if (entry.cap < 1200000) still.push({ view: entry.view, d1: entry.d1, leaf: lf, cap: entry.cap * 2 });
    }
    if (len2 >= 0) candidateFromLeafPk(lf[3], lf[4], entry.d1, len2);
    if (OUT_OF_BUDGET) {
      // Global budget reached mid-retry: keep the rest for a later chunk.
      const idx = cube.retries.indexOf(entry);
      for (let i = idx + 1; i < cube.retries.length; i++) still.push(cube.retries[i]);
      break;
    }
  }
  cube.retries = still;
}

function runChunk(cube, poolLimit) {
  const start = NODES;
  NODE_LIMIT = poolLimit;
  OUT_OF_BUDGET = false;
  BEST_LEN = cube.bestLen;
  BEST_MOVES = cube.bestMoves;
  ORIG_CUBE = cube.orig;
  if (cube.retries.length > 0 && (cube.taskIdx >= cube.tasks.length || (cube.retryTurn && cube.retrySpent < 0.35 * Math.max(1, cube.spent)))) {
    const rStart = NODES;
    processRetries(cube, 400000);
    cube.retrySpent += NODES - rStart;
    cube.retryTurn = false;
  } else if (cube.taskIdx < cube.tasks.length) {
    const task = cube.tasks[cube.taskIdx];
    let target = cube.bestLen - 1;
    if (task.d1 >= 12 && !cube['reordered' + task.d1]) {
      // Order deep sweeps by each view's cheapest proven total so far.
      cube['reordered' + task.d1] = true;
      const rest = cube.tasks.slice(cube.taskIdx).sort((a, b) => (a.d1 >= 12 && b.d1 >= 12 ? a.view.minLbTotal - b.view.minLbTotal || a.d1 - b.d1 : a.d1 - b.d1));
      for (let i = 0; i < rest.length; i++) cube.tasks[cube.taskIdx + i] = rest[i];
    }
    if (task.d1 > target || task.view.totalLB > target) {
      cube.taskIdx++;
    } else {
      // Enumerate in slices, pricing endings between slices so a better
      // incumbent tightens the target for the rest of the sweep.
      setView(task.view);
      const chunkEnd = Math.min(poolLimit, NODES + (task.d1 >= 12 ? 1200000 : 600000));
      const retryFlat = [];
      let done = false;
      while (NODES < chunkEnd) {
        resetLeaves();
        done = enumResumable(task, target, Math.min(chunkEnd, NODES + 250000));
        NODE_LIMIT = chunkEnd;
        OUT_OF_BUDGET = false;
        processLeaves(task.d1, target, false, retryFlat);
        target = BEST_LEN - 1;
        if (done || target < task.d1) { done = true; break; }
        if (OUT_OF_BUDGET) break;
      }
      for (let i = 0; i + 4 < retryFlat.length; i += 5) {
        cube.retries.push({ view: task.view, d1: task.d1, leaf: [retryFlat[i], retryFlat[i + 1], retryFlat[i + 2], retryFlat[i + 3], retryFlat[i + 4]], cap: 200000 });
      }
      if (cube.retries.length > 3000) {
        cube.retries.sort((a, b) => (a.d1 + h2(a.leaf[0], a.leaf[1], a.leaf[2])) - (b.d1 + h2(b.leaf[0], b.leaf[1], b.leaf[2])));
        cube.retries.length = 3000;
      }
      if (done) cube.taskIdx++;
      cube.retryTurn = cube.retries.length > 0;
    }
  }
  cube.bestLen = BEST_LEN;
  cube.bestMoves = BEST_MOVES;
  cube.spent += NODES - start;
  cube.lastChunkAt = NODES;
  cube.done = cube.bestLen <= cube.lb || (cube.taskIdx >= cube.tasks.length && cube.retries.length === 0);
}

function mainLoop(poolLimit) {
  while (NODES < poolLimit) {
    let pick = null, pickPrio = -1;
    for (const cube of cubes) {
      if (cube.done) continue;
      const p = cubePriority(cube);
      if (p > pickPrio) { pickPrio = p; pick = cube; }
    }
    if (pick === null) break;
    runChunk(pick, poolLimit);
  }
}

// ------------------------------------------------------------------ main
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();

const ids = readdirSync(INPUT_DIR).sort();
const cubes = [];
for (const id of ids) {
  const facelets = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const orig = parseFacelets(facelets);
  const views = makeViews(facelets);
  const lb = Math.max(...views.map((v) => v.totalLB));
  cubes.push({
    id, orig, views, lb,
    bestLen: 100, bestMoves: null, spent: 0, retrySpent: 0, lastChunkAt: 0,
    tasks: [], taskIdx: 0, retries: [], retryTurn: false, done: false,
  });
}

function writeOutputs() {
  for (const cube of cubes) {
    mkdirSync(join(OUTPUT_DIR, cube.id), { recursive: true });
    const text = cube.bestMoves === null ? '\n' : cube.bestMoves.map((m) => FACES[FACE_OF[m]] + ['', '2', "'"][m % 3]).join(' ') + '\n';
    writeFileSync(join(OUTPUT_DIR, cube.id, 'solution.txt'), text);
  }
}

// Seed every cube first so each one holds a valid solution.
for (const cube of cubes) {
  BEST_LEN = 100;
  BEST_MOVES = null;
  ORIG_CUBE = cube.orig;
  const start = NODES;
  solveCubeSeed(cube);
  if (BEST_MOVES === null) solveCubeFallback(cube);
  cube.bestLen = BEST_LEN;
  cube.bestMoves = BEST_MOVES;
  cube.spent += NODES - start;
  for (const view of cube.views) {
    if (view.ownBest < view.minLbTotal) view.minLbTotal = view.ownBest;
  }
  // Main tasks: views ranked by what the seed found in them; deep sweeps in
  // strong views interleave ahead of shallow sweeps in weak ones.
  const ranked = cube.views.slice().sort((a, b) => (a.seedBest ?? 100) - (b.seedBest ?? 100) || a.totalLB - b.totalLB);
  const rankOf = new Map(ranked.map((v, i) => [v, i]));
  for (let d1 = 0; d1 <= 13; d1++) {
    for (const view of ranked) {
      if (d1 < view.lb1) continue;
      cube.tasks.push({ view, d1, cap: d1 >= 13 ? 1800000 : d1 === 12 ? 900000 : d1 === 11 ? 400000 : 150000 });
    }
  }
  for (const view of ranked.slice(0, 3)) {
    if (14 >= view.lb1) cube.tasks.push({ view, d1: 14, cap: 3000000 });
  }
  for (const view of ranked.slice(0, 2)) {
    if (15 >= view.lb1) cube.tasks.push({ view, d1: 15, cap: 3000000 });
  }
  cube.tasks.sort((a, b) => (a.d1 * 100 + rankOf.get(a.view)) - (b.d1 * 100 + rankOf.get(b.view)));
  cube.done = cube.bestLen <= cube.lb;
}
writeOutputs();

mainLoop(TOTAL_NODES - FALLBACK_RESERVE);
writeOutputs();
