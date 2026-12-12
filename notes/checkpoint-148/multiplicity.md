# Where the largest overlaps can occur

In a fourteen-rectangle cover of all 336 zeros, **no cell can be covered more than six times**. All cells covered at least five times fit together in a legal rectangle. All cells covered six times share one row or one column.

These are computational consequences of the bound of two maximum rectangles. Enlarge the family to nonempty maximal rectangles, using a 6 × 6 whenever possible. The [fourteen-rectangle lower bound](../checkpoint-146/README.md) prevents merges, and the [maximum-count argument](README.md) bounds the number of 6 × 6 members by two. Upper bounds on cell multiplicities pass back to the original family because enlargement only increases them.

## A bound of six

Fix the zero at row 0, column 1. The [checker](multiplicity.py) verifies transitivity on all 336 choices. Give every cell in its row or column weight zero. For any other zero, inspect the two crossed entries with the fixed zero. Give it weight 2 if both crosses are legal, 7 if exactly one is legal, and zero otherwise. The positive part has 165 cells of weight 2 and 120 of weight 7, totaling 1,170. Now add 90 to the weight of the fixed cell.

The 25,067 maximal exceptions have weight at most 126 each. The 168 maximum rectangles have weight at most 144 each. A cover in which the fixed cell is hit $t$ times therefore obeys

$$1170+90t \le 12\cdot126+2\cdot144=1800.$$

For $t=7$, equality forces two maximum rectangles, attainment of every individual capacity and no duplicates on the 285 cells with positive original weight. Among the 770 rectangles attaining their capacity, 90 are maximum. Try each of these 90 as a first member. Keep only rectangles disjoint from its support on the 285 cells. Choose the uncovered cell with the fewest available rectangles and branch on its covering rectangle. For each of the 90 starts there are two choices. All 180 branches leave a cell without any candidate. Thus equality is impossible. This last search relaxes the rectangle count and merely tests whether an exact partition of the 285 cells is possible from each start.

## Two different rows and columns

Fix the same first cell. The 720 symmetries fixing it partition the 305 zeros outside its axes into four classes. For each representative pair $(x,y)$ use the [stored vector](pair-weights.json) of base weights with total $W$. Add a bonus $b$ at each of the two cells. Let $C$ be the largest resulting weight on a maximal exception and $D$ the larger of $C$ and the largest weight on a maximum. The sum of the two multiplicities is at most $\lfloor(12C+2D-W)/b\rfloor$.

| Second zero | Orbit size | Forbidden crosses | $W$ | $b$ | $C$ | $D$ | Multiplicity sum at most |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| (1, 2) | 120 | 1 | 15 | 3 | 3 | 3 | 9 |
| (17, 0) | 20 | 2 | 2,871 | 386 | 477 | 503 | 9 |
| (3, 4) | 120 | 0 | 2,175 | 106 | 241 | 277 | 11 |
| (8, 2) | 45 | 0 | 5,854 | 288 | 654 | 730 | 11 |

Any two cells hit at least five times must have both crosses legal, since their multiplicities sum to at least ten. Cells sharing a row or column automatically have legal crosses. Hence taking the product of all rows and columns used by these high-multiplicity cells gives a legal rectangle. Any two sixfold cells must share an axis since their sum is twelve. If two distinct ones share a row, every other sixfold cell must lie in the same row to meet both, and likewise for a shared column.

Run `python3 -B multiplicity.py` and compare with [the recorded checks](multiplicity.json). No floating-point inequality enters the verification.
