# One maximum and thirteen exceptional rectangles

Suppose a fourteen-cover has exactly one member contained in a legal 6 × 6. Enlarge that member to a maximum and each other member to an inclusion-maximal rectangle. All thirteen companions are exceptional, meaning they fit inside no legal 6 × 6. The [lower bound of fourteen](../checkpoint-146/README.md) rules out coincident extensions.

The [checker](single.py) reconstructs the board and verifies that the 168 maxima form a single orbit. Fix maximum 0, with rows $R$ and columns $C$. The 1,440 symmetries preserving it have two orbits on the 300 uncovered cells. The first contains 120 cells with a row in $R$ or a column in $C$. The other 180 use neither. The same symmetries partition all 25,067 exceptional maximal rectangles into 58 orbits.

## Exact fractional minimum

Give the two uncovered cell orbits respective weights 8 and 5. Every exceptional rectangle has load at most 164. The cost of any nonnegative fractional cover by exceptions is therefore at least

$$
(120\cdot 8+180\cdot 5)/164=465/41.
$$

Distribute total coefficients $240/41$ and $225/41$ uniformly within the two rectangle orbits below. The IDs use the lexicographic order of pairs of bit masks, starting at zero.

| Representative | Orbit size | Cells in first orbit per rectangle | Cells in second orbit per rectangle |
| ---: | ---: | ---: | ---: |
| 1265 | 240 | 13 | 12 |
| 2392 | 90 | 8 | 20 |

The checker expands the orbits and verifies with rational arithmetic that each uncovered cell receives total coefficient one. This attains $465/41$. In particular this bound requires at least twelve integral companions and cannot alone exclude thirteen.

## Choosing one heaviest companion

Round the two normalized weights to the nearest millionth and work with the integers 48,780 and 30,488. This step determines the ranking only. The total is $W=11,341,440$. Any thirteen companions include one with load $L\ge W/13$. Of the exceptional rectangles, 11,110 meet that threshold. They form 21 orbits. Pick one heaviest companion, called the mark, and move it to the orbit representative $e$. Ties are allowed, so the cases can overlap.

Each remaining member has load at most $L$ and must contribute at least $W-12L$ outside the mark. The checker retains every exception other than $e$ passing both tests. If twelve remaining members must supply weight $D$ and each can give at most $B$, each must give at least $D-11B$. Apply that filter and its area counterpart until stable. An exception with zero new cells would give a thirteen-cover by deletion.

For each mark, a [replacement vector](one-weights.json.gz) puts nonnegative integer weights only on the remaining cells. Let $D'$ be their sum and $B'$ the largest replacement load in the filtered pool. A positive margin $D'-12B'$ rules out the mark.

| Mark | Orbit size | Pool size | $D'$ | $B'$ | Margin |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 119 | 360 | 6,771 | 12,282,480 | 1,000,004 | 282,432 |
| 153 | 1,440 | 7,232 | 12,167,709 | 1,000,004 | 167,661 |
| 420 | 360 | 7,204 | 12,232,215 | 1,000,005 | 232,155 |
| 437 | 720 | 7,247 | 12,183,035 | 1,000,003 | 182,999 |
| 1471 | 360 | 7,148 | 12,174,144 | 1,000,005 | 174,084 |

These five direct exclusions leave sixteen marks to pass to the tree search. A nonpositive margin gives no decision. The [inventory](single.json) records the initial and filtered pool sizes separately. Each compressed record contains a root index of zero, mark ID and a list of 336 integer weights in row-major order on zeros. Linear programming suggested the vectors. Only the exact checks are needed for replay.

Run `python3 -B single.py | diff single.json -` with NumPy and SciPy from this directory.
