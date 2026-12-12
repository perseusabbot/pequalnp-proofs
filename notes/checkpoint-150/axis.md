# At least six rectangles miss each row and each column

In any fourteen-cover, **each row and each column belongs to at most eight rectangles**. Thus any family of cells on one axis, including fivefold cells, is covered by at most eight distinct members in total. This counts the union of the sets of members containing the cells.

Enlarge to maximal rectangles, preferring a 6 × 6 extension whenever possible. The [lower bound of fourteen](../checkpoint-146/README.md) prevents empty members or duplicate extensions. At most two rectangles are [maxima](../checkpoint-148/README.md) of area 36, and the [five-hit bound](../checkpoint-149/five-hits.md) applies to the enlarged cover. An upper bound on the number of members through any axis transfers to the original family. We use all intersection sizes of pairs of maxima.

## Five incomparable subsets

By symmetry fix row 0. Write $F$ for the five forbidden columns on that row. The other twenty rows split into five classes $B_i$ of four rows each. A row in $B_i$ has its unique forbidden entry in $F$ at column $i$. Every column outside $F$ has a forbidden entry in each class, by the projective-plane incidence parameters.

Suppose at most five members miss row 0. Write $n$ for their number, and let $S_i$ be the subset of these positions using column $i\in F$. To cover every cell in $B_i$ at column $j\ne i$ requires some member in $S_j\setminus S_i$. Consequently the five subsets form an antichain of nonempty proper subsets. If $S_j\setminus S_i=\{k\}$, member $k$ must use every row of $B_i$ and therefore no column outside $F$.

Call a position **free** when no such singleton difference forces it. Enumerating unordered antichains gives the following table.

| Positions missing row 0 | No free positions | One free | Two free |
| ---: | ---: | ---: | ---: |
| 0 to 3 | 0 | 0 | 0 |
| 4 | 6 | 0 | 0 |
| 5 | 1,246 | 840 | 60 |

There are no other cases. Whenever two positions are free they use the same subset $Q$ of $F$, of size two or three. For every $i\in F\setminus Q$ there is a $j\in Q$ with $S_j\setminus S_i$ exactly those two positions. Their row sets must therefore have union $\bigcup_{i\in F\setminus Q}B_i$. The checker tests all these assertions. Sorting the five subsets discards no relevant information since these properties are invariant under renaming $F$.

## The residual 20 × 16 board needs more than ten projections

Delete row 0 and columns $F$. Only the members through row 0 and the free members can contribute. Unless both free members in the last case use columns outside $F$, there are at most ten nonempty projections.

Let $N$ be the forbidden-entry matrix on the remaining board, $X$ its hit counts and $A$ their sum. There are 240 zeros. Set $G=10J-36N$. Each column of $N$ has five forbidden entries and each pair meets once. Therefore $G^TG=5184I-304J$. Let $d_i$ be the row totals of $X$ and $L$ the sum over the 240 zeros of $\binom{t-1}{2}$ for multiplicity $t$.

With at most ten projections, $XG^T$ has rank at most ten. Its trace is $10A$ because all hits are legal. By Cauchy–Schwarz against the orthogonal projection onto its column space,

$$
10A^2 \le \|XG^T\|_F^2
=5184(3A-480+2L)-304\sum_i d_i^2.
$$

Each $d_i$ is an integer at least 12, so $\sum_i d_i^2\ge2880+25(A-240)$. Write $A-240=4u+v$ with $0\le v<4$. Since every multiplicity is at most five, $L\le6u+\binom v2$. Indeed moving one unit of excess from a smaller positive excess to a larger unsaturated one increases the sum. Substitution contradicts the inequality throughout $240\le A\le251$.

The maximal catalog gives projected area at most 30 for maxima and at most 24 otherwise. Thus the only remaining possibility is $A=252$ with two maxima, eight other members and every cap attained. At least seven of those eight ordinary members pass through row 0, since at most one projection can come from a member missing that row in this part of the argument. Their projected widths are at most four. The other three widths are at most six, so the total width is at most 46. However, on each of the 16 columns even two projections attaining their area caps cover at most 14 of the 15 required rows. The checker tests each pair of row masks, including equal masks. Every column thus needs at least three projections, requiring total width at least 48.

## The two exceptional positions

It remains to consider two free members using columns outside $F$. Nine members pass through row 0. Fix $Q$ by symmetry and enumerate the pairs of maximal rectangles satisfying the conditions above. There are 796 pairs for $|Q|=2$ and 1,250 for $|Q|=3$, giving eight and thirteen symmetry classes respectively.

On the 240 zeros remove those covered by the chosen pair. Put nonnegative integer weights on the remainder. Let $W$ be their total and $C$ their largest load on any of the 6,247 ordinary rectangles through row 0. Let $D$ be the larger of $C$ and the largest load on any of the 48 maxima through that row. Each class has $W>8C+D$. Thus the nine positions require two maxima. Thirteen classes even satisfy $W>7C+2D$.

For the remaining eight classes, enumerate all 1,128 pairs of maxima through row 0 per class, reducing by the symmetries preserving the free pair before applying the weights. Remove their covered cells as well. Seven ordinary members must cover the remainder. Apply necessary conditions to both area and weight. If the residual demand is $T$ and the largest remaining load is $B$, a usable member must supply at least $T-6B$. A member supplying no new cell is unnecessary for this residual covering problem. One can keep its slot unused, or work with a minimal residual subcover of size at most seven. Repeat the tests until no further removals are possible.

| Exclusion | Maximum pairs across these eight representatives |
| --- | ---: |
| Initial area or weight insufficient | 7,281 |
| Empty pool or unreachable cell after filtering | 1,655 |
| Final integer weight inequality | 88 |

The last 88 reduce to five cases under symmetry. For each one, new weights on the remaining cells give $T>7B$ for the filtered pool. All branches are therefore impossible.

## Verification

Run `python3 -B axis.py | diff axis.json -` here. The [checker](axis.py) rebuilds the board and the symmetries. The [certificates](axis-weights.json.gz) list each size of $Q$, a pair of rectangle IDs, 336 integer weights, and any final records containing two maximum IDs and replacement weights. The rectangle order places the 25,067 ordinary members before the 168 maxima. Cell order is row-major on the 336 zeros. The [receipt](axis.json) reports the margins and case counts. All weight sums and products use signed 64-bit integers or Python integers. Individual weights are at most ten million.
