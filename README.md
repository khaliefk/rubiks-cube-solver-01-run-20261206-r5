# Rubik's Cube Solver

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/khaliefk/rubiks-cube-solver-01-run-20261206-r5/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/khaliefk/rubiks-cube-solver-01-run-20261206-r5/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

A Node 22 program that solves ten scrambled 3x3x3 cubes in one run. It reads each cube's 54-letter facelet string from `<input>/<id>/cube.txt`, creates `<output>/<id>/`, and writes the solution as space-separated moves in `solution.txt`. Moves count in the half-turn metric, so U, U2 and U' each cost one move, and the score rewards short solutions.

## How it works

The search is a two-phase branch and bound in the style of Kociemba's algorithm. Phase one orients every corner and edge and gathers the four slice edges into the middle slice. Phase two finishes the cube with moves that preserve those properties. Each cube is searched in six views: three choices of phase-one axis, each also inverted. A solution found in any view is mapped back to the original frame, simplified, and replayed on the original cube before it may replace the incumbent.

A seed stage runs first. Shallow phase-one sweeps (depth at most eleven) with a greedy phase-two finish give every cube a starting solution. Each view is ranked by the best solution that view itself produced, verified or not against the cube's overall best, so a view that found nothing cannot borrow another view's result and crowd out the views that work. The main stage then enumerates phase-one endings depth by depth, shallow sweeps in every view before deep sweeps in any view, and within one depth the stronger views go first. Enumeration is resumable: the depth-first stack lives in the task, so a chunk can pause mid-sweep and the next chunk continues where it stopped. Endings are priced between enumeration slices, cheapest phase-two bound first, so a better incumbent tightens the target for the rest of the sweep.

Phase two prices each ending in two steps. A greedy depth-first pass with a cap scaled by the ending's slack finds most finishes cheaply. Endings it cannot settle go to an IDA* search backed by a meet-in-the-middle table that holds an exact shortest finish for every phase-two state within eight moves of solved. The IDA* keeps a transposition table of proven lower bounds, so a state reached twice in one search is priced once. Endings whose search hits its cap are queued and retried with a larger cap once the incumbent has dropped; retries take at most a third of a cube's spend until its main sweeps are done. Exact results and proven lower bounds are cached in a fixed-size typed-array table shared by all cubes and views, since phase-two states do not depend on the frame they came from.

The pruning bounds are all exact where they claim to be. Slice position and slice order move together in one joint coordinate of 495 by 24 states, and a Dijkstra pass over that joint graph prices every phase-one state by the cheapest route into the slice plus the cheapest phase-two slice cost of the order it lands in. The corner and slice-order bounds also come in restricted variants for phase-two budgets of five, six, seven and eight: their seeds come only from endings whose exact finish, read from the meet-in-the-middle table, fits the budget, which makes the deep sweeps prune harder than the unrestricted tables can. Where the meet-in-the-middle table proves an exact cheapest finish for a corner permutation or a slice order, the unrestricted tables take that exact value as their seed instead of a weaker estimate. The meet-in-the-middle table is built breadth-first layer by layer, so every stored finish has its true shortest length.

One node pool of 32 million nodes serves all ten cubes. Chunks go to the cube whose incumbent is worth most to shorten: the score gain of one move less, weighted by how likely an improvement still exists at that length, boosted for cubes whose current sweep runs in a view that already came within a move of improving, discounted by what the cube has already spent, and aged upward the longer a cube has waited so no cube starves while others spend. A cube still on a shallow sweep (phase-one depth at most eleven) gets a further priority boost: those exact sweeps are cheap, they often settle a cube the greedy seed priced loosely, and finishing them early stops deep sweeps in other cubes from consuming the pool first. A plain two-phase solve stands by as fallback on a reserved slice of the pool. All budgets count search nodes, never the clock, and two runs on the same input produce identical output.

## Measured results

Local runs with the kit's checker:

| set | score | moves |
| --- | --- | --- |
| practice | 716323 | 19 20 19 19 19 19 20 18 19 16 |
| fresh set 1 | 773034 | 19 17 18 16 20 17 19 16 16 18 |
| fresh set 2 | 814802 | 19 19 15 18 18 14 18 18 18 17 |
| fresh set A | 735392 | 19 20 19 17 19 17 16 19 16 19 |
| fresh set B | 698465 | 18 19 19 20 18 19 19 17 19 20 |
| fresh set C | 713058 | 19 17 19 17 20 19 19 19 19 19 |

The fresh sets were drawn with the kit's own generator. For comparison, the previous entry scored 710629 on practice, 773034 on fresh set 1, 814802 on fresh set 2, 728663 on fresh set A, 692771 on fresh set B and 700636 on fresh set C. Measured back to back on the same machine in the same windows, this entry's worst-set CPU stayed within about a quarter more than the previous entry's (the previous entry measured 26.0 s worst-set CPU for the entry before it, and about 22 s for itself on that basis), keeping the slowest set well inside the 60 s wall. Peak memory measured about 315 MB.
