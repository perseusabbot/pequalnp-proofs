# Fixing exactly two maximum rectangles

Enlarge a proposed 14-cover to maximal rectangles. If exactly two have area 36, the other twelve come from the 25,067 exceptional maximal rectangles. The 14,028 unordered pairs of maxima split into four symmetry classes. The [checker](two_maximum.py) rebuilds the images of each pair and verifies that they partition the entire list. Each class has a different intersection size.

## Exact fractional minima

Give each exceptional rectangle a nonnegative fractional coefficient. At every cell outside the fixed pair, the sum of coefficients of rectangles containing the cell must be at least one. The minimum total coefficient needed on these cells is as follows. The two fixed rectangles are excluded from the cost.

| Maximum IDs | Shared cells | Pairs | Minimum fractional cost | Marked cases | Direct exclusions | Passed to search |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0, 1 | 1 | 6,048 | 448095/41656 | 140 | 55 | 85 |
| 0, 2 | 9 | 3,360 | 3095/288 | 104 | 46 | 58 |
| 1, 2 | 4 | 3,780 | 98530/9199 | 125 | 54 | 71 |
| 13, 14 | 0 | 840 | 78/7 | 31 | 14 | 17 |

The [fractional certificates](two-maximum-fractions.json) give both sides of every equality. The dual assigns one weight to each orbit of uncovered cells under the setwise stabilizer of the pair. The checker orders these orbits by their first cell in row-major order. Every exceptional rectangle has weight at most the stated capacity. Dividing total cell weight by capacity therefore gives a lower bound, even for fractional covers.

For the reverse inequality, each entry of the form `[e,n]` distributes a total coefficient of `n / denominator` equally over the orbit of exceptional rectangle `e`. The checker expands all such orbits, sums these rational coefficients cell by cell, and checks that their total cost equals the dual lower bound. Every optimum is below twelve. Thus even the best single nonnegative weighting of the residual cells cannot rule out twelve exceptional companions. The disjoint pair still requires at least twelve integral companions, since its optimum is strictly above eleven.

## First exclusions for integral covers

To break some ties, rescale the certified dual to capacity one million, round each cell weight to the nearest integer with halves rounded up, and recompute every rectangle weight. If the new total is $W$, some exceptional member must have weight at least $W/12$. Choose a heaviest member and map it to its orbit representative $e$ under the pair stabilizer. The representative is the least index in the orbit, using the lexicographic order of the two row and column masks. Ties among heaviest members are allowed. The 400 resulting marked cases may overlap.

Discard $e$ and every rectangle heavier than $e$. The eleven remaining companions must cover the cells outside the fixed pair and $e$. If the maximum residual weight of any remaining rectangle is $C$ and the residual demand is $D$, any companion must supply at least $D-10C$. Apply this test to both weights and areas, updating the bounds until no further rectangles are removed. A rectangle covering no new cell would imply a cover with at most thirteen members, already [excluded](../checkpoint-146/README.md).

Seven marked cases leave a cell that no surviving companion can cover. In another 162 cases a new integer weighting on the residual cells has total strictly greater than eleven times the largest surviving rectangle weight. Together these checks exclude 169 of the 400 cases. This leaves 231 searches for the next step.

Run `python3 -B two_maximum.py` with NumPy and SciPy. The [receipt](two-maximum.json) records every eligible orbit, multiplicity, root load, final pool size and decision. Each [integer certificate](two-maximum-duals.json.gz) lists the zero-based pair class in table order, the mark index and 336 cell weights in row-major order on zeros. Linear programming suggested the weights. The replay uses only integer and rational arithmetic.

## Further exclusions by exhaustive search

The [second-stage checker](pair_trees.py) reconstructs the four roots, rechecks every direct exclusion, and then applies [residual reweighting](marked-search.md) with eleven slots after the mark. The [journal](pair-trees.tsv) records 108 additional exclusions over 5,445,666 search nodes. The [current inventory](pair-progress.json) has **123 of the 400 marks still open**.

| Class | Maximum IDs | Original marks | Direct exclusions | Trees excluded | Still open |
| --- | --- | ---: | ---: | ---: | ---: |
| 0 | 0, 1 | 140 | 55 | 43 | 42 |
| 1 | 0, 2 | 104 | 46 | 27 | 31 |
| 2 | 1, 2 | 125 | 54 | 31 | 40 |
| 3 | 13, 14 | 31 | 14 | 7 | 10 |

The [tree weights](pair-tree-weights.json.gz) cover all 231 cases that passed the direct tests, including those still open. The initial pool recorded in the tree journal precedes the extra iterative filters in the first receipt. Thus these pool sizes can be larger.

Run `python3 -B pair_trees.py --jobs 2` to verify all recorded searches. To continue a case use `python3 -B pair_trees.py --case CLASS MARK`, substituting the numeric pair class and an index in its `open_marks` list. The program prints a new exclusion line or checks and returns a full cover. It leaves the published journal unchanged. The unresolved cases can take substantially longer than the completed ones.
