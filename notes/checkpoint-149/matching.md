# Fivefold cells lie in the union of at most three rows or columns

For any fourteen-cover, there is a choice of at most **three labels in total**, each a row or a column, whose union contains every fivefold cell. If the family has at most one member that fits inside a legal 6 × 6, **two labels suffice**. Any three fivefold cells on distinct rows and distinct columns must all be covered by at least one common member. Consequently one of the fourteen rectangles contains the entire 3 × 3 product of those rows and columns.

View fivefold cells as edges of a bipartite graph on rows and columns. A matching of size $n$ consists of $n$ cells with distinct rows and distinct columns. By König’s bipartite matching theorem, the minimum number of row and column labels covering all edges equals the maximum matching size. We exclude size four and restrict size three.

As in [the pair argument](five-pairs.md), enlargement to maximal rectangles preserves the positions covering each fivefold cell because of the [upper bound of five](five-hits.md). Pairwise compatibility forces every cross of the matched cells to be legal. The [checker](matching.py) fixes the zero at (0,1), builds every compatible matching of size three or four containing it, and partitions them under all board symmetries taking one of the matching’s cells to (0,1). A size-$n$ matching contributes $n$ choices of distinguished cell to the count, so the physical count equals the count containing (0,1) times $336/n$.

| Size | Containing (0,1) | Physical matchings | Symmetry classes |
| ---: | ---: | ---: | ---: |
| 3 | 5,670 | 635,040 | 11 |
| 4 | 39,630 | 3,328,920 | 31 |

## Weight tests

Give each matched cell demand five and every other zero demand one. For nonnegative integer cell weights $w$, let $D$ be the sum of weights multiplied by demands. Any completion needs total rectangle weight at least $D$, since all repetitions count. Let $C$ and $B$ be the maximum weights of a maximal exception and a 6 × 6 respectively.

**Four matched cells.** For each of the 31 classes, a vector satisfies $D>12C+2\max(B,C)$. The upper bound of two 6 × 6 members therefore rules out the matching. The minimum margin in the supplied integer units is 111,505.

**Three matched cells require two maxima.** For each class, three weight vectors suffice to exclude the all-exceptional case and restrict the possibilities with one designated 6 × 6. Some vector has $D>14C$. A single maximum $E$ must satisfy $D\le w(E)+13C$ for every vector. Across the eleven representatives only 111 choices remain. The symmetries preserving the matched triple reduce these to 30 cases. In each there is another vector with $D>w(E)+13C$.

**Three matched cells require a common member.** For each triple the certificate specifies an upper limit $l$ on the number of common members to test, a price $p$ for maxima and a price $q$ for common members. Subtract each applicable price from each rectangle’s weight. When $l=0$ simply omit the rectangles containing the triple. If the largest adjusted weight is $L$, a completion satisfying the proposed limit has total weight at most $14L+2p+lq$. Each vector gives $D>14L+2p+lq$. For six classes the excluded limit is zero, and for five classes it is one.

## Replay

Run `python3 -B matching.py | diff matching.json -` to compare with the [receipt](matching.json). The [weights](matching-weights.json.gz) use the row-major order on the board’s 336 zeros. For each triple, `common` contains the limit, the two prices and a weight vector. The `first` vectors constrain the maximum count, and `fixed` contains pairs of maximum ID and weight vector. Each quadruple has a single vector. All arithmetic in the tests is integral.
