# Reweighting the search after fixing a heaviest rectangle

Each row and each column of the board has sixteen zeros. A legal rectangle is any product of row and column sets on which every entry is zero. We work on the inclusion-maximal rectangles. There are 168 maxima of area 36 and 25,067 other maximal rectangles, called exceptions.

The [Checkpoint 142 reduction](../checkpoint-142/frontier.md) partitions all 776,216 unordered triples of maxima into twenty orbits. In a cover with exactly three maxima, the other eleven rectangles must be exceptions. Each triple has a [nonnegative integer weighting](../checkpoint-142/completed14/three-weights.json.gz) on its residual zeros. The [board code](../checkpoint-142/frontier.py) averages weights over the symmetries preserving the triple, rounds down and divides by the common divisor. It verifies the orbits of all eligible heaviest exceptions, called marks. The union of the twenty lists has 6,863 entries. A single cover could have more than one heaviest exception, so excluding all marks proves the required negative result without counting covers.

## The original weights decide the split

Suppose $s$ slots must supply total weight $W$. In the three-maximum search $s=11$, and in the [two-maximum search](two-maximum.md) $s=12$. Some chosen rectangle $e$ of greatest weight $c$ has $sc\ge W$. Every other chosen rectangle has weight at most $c$, including ties. Its contribution outside $e$ is at least $W-(s-1)c$, since the other $s-2$ remaining members together contribute at most $(s-2)c$ outside $e$. The program constructs the initial pool of all exceptions other than $e$ satisfying these two tests. All marks are numbered in lexicographic order of the pair of bit masks, starting at zero.

## New weights decide subsequent pruning

After fixing $e$, the remaining $s-1$ slots have a different set of cells to cover. We now discard the original weights and assign an independently chosen nonnegative integer weight to each remaining cell. The original *pool restriction* remains in effect throughout the search. No replacement weight participates in electing $e$.

To find useful weights we approximately maximized the sum of weights on uncovered cells subject to a unit upper bound on each remaining rectangle. We iteratively added violated constraints, rounded entries to integer millionths and stored the integers. Some proposals used a smaller pool obtained by repeated capacity filtering. The checker starts again with the full initial pool and recomputes all bounds. Neither accuracy nor optimality of the linear program is assumed. Even a proposal whose total is below the slot bound can be useful for pruning descendant searches.

For a residual demand $D$, maximum available weight $C$ and $k$ slots, a necessary condition is $D\le kC$. A usable member must supply at least $D-(k-1)C$. The same tests apply to residual area. A member covering no remaining cell is unnecessary. The solver can raise individual cell weights by the slack common to all live rectangles containing that cell, and can try alternate nonnegative weights. It rejects a branch only on an integer capacity violation, an uncovered cell with no candidate, or exhaustion of the remaining choices.

If a node survives, the algorithm branches on the candidates covering a least-supported cell, or on candidates carrying at least $D/k$ of the current weight. Every completion must use some member of either list. Later children omit candidates already tried in earlier children of that node. Ordering the children in this way preserves at least one branch of every completion. The search returns an explicit witness if successful.

## Verifying the full three-maximum calculation

The [checker](fourteen.py) reconstructs all twenty orbits from the board, checks their disjointness and their coverage of all triples, then recomputes the marks. It requires an exact disjoint partition into three methods.

| Method | Marks | Evidence |
| --- | ---: | --- |
| Iterated area and weight filtering | 155 | [Filter records](../checkpoint-142/completed14/three-filter.tsv) |
| Strict integer weight inequalities | 5,185 | [Weight certificates](../checkpoint-143/three-dual.json.gz) |
| Exhaustive searches after reweighting | 1,523 | [Inputs](tree-weights.json.gz) and [decisions](trees.tsv) |

The 1,523 trees include 297 previously decided marks and all 1,226 marks left open at Checkpoint 147. Some early searches duplicated other exclusion methods. The new partition does not count any mark twice. Historical journals label which cases are new. Their decisions are unnecessary for the mathematical exclusion because every case has fresh tree evidence or a directly rechecked obstruction.

Each compressed input record contains the orbit number, the mark index and 336 cell weights in row-major order on the zeros. Each journal line records the decision, orbit, mark, orbit size of the mark, original load, initial pool size, nodes, capacity terminations, missing-cell terminations and branch count. The checker also reconstructs every initial pool size using an independent sparse incidence matrix.

The [C++20 solver](marked.cpp) compacts rectangle and cell indices, stores one list of candidates per cell and depth, and tests reachability with bit sets. At most 25,067 live indices fit in an unsigned 16-bit entry. Initial loads are at most 28,000,000 and the lifting step preserves that upper bound. The additional normalized weighting uses at most 1,012,000 per cell. Totals and capacity products use 64-bit integers. Compiling with `-DREFERENCE` substitutes the unmodified [Checkpoint 141 engine](../checkpoint-141/cover.cpp). [Control tests](search_controls.py) compare both versions with direct unions of all eligible traces on seven to ten residual cells and reject malformed inputs. Equal-load ordering under `std::sort` can affect tree counters across C++ libraries.

Run `python3 -B fourteen.py --jobs 3` for the full replay. Use `--audit-only` for the numerical certificates, membership and pool checks without the long searches. Use `--reference --sample 64` for a cross-check across the participating orbits. To rebuild the complete journal without reading its decisions, run `python3 -B fourteen.py --jobs 3 --generate /tmp/regenerated.tsv` with a new output path and compare it byte for byte with `trees.tsv`.
