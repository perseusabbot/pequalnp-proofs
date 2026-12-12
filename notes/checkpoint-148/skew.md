# Degree profiles of covers with few maximum rectangles

For a cover by fourteen nonempty inclusion-maximal rectangles, let $m$ count the area-36 rectangles. Let $F$ be the excess-pair count from [the shifted trace bound](shifted-trace.md). Then

| $m$ | Area cap | Lower bound on $F$ | Sorted profiles passing the square bound | Passing the residue bound | Ordered pairs left for the shape argument |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 392 | 7 | 0 | 0 | 0 |
| 1 | 400 | 6 | 50 | 4 | 2 |
| 2 | 408 | 5 | 164 | 0 | 0 |
| 3 | 416 | 4 | 120 | 3 | 1 |

Each row tests the negation of the stated lower bound. The area caps use the [maximal rectangle catalog](../checkpoint-147/catalog.py). The only shapes of area at least 27, up to transpose, are $3×9$, $4×7$, and $6×6$. For $m=0$ and $m=2$ the corresponding area cap alone suffices for the bound on $F$, even for arbitrary covers by at most fourteen rectangles. Enlarging rectangles can increase $F$, so the conclusions that use the shapes apply to the normalized cover.

This is a mathematical argument with an exact Python enumeration. The [Lean proof](src/ShiftedTrace.lean) covers the separate shifted trace bounds. Run `python3 -B skew.py` from this directory to reproduce [the enumeration](skew.json).

## Skew part of the matrix

Keep $M,X,A,G,Z,d$ as in [the shifted trace bound](shifted-trace.md). Denote the column sums of $X$ by $c$ and the incidence matrix $J-M$ by $N$. Each row and column of $N$ has five ones, with one common incidence for each distinct pair on either axis. Thus $G=10J-39N$ satisfies $G^T G=GG^T=6084I-279J$.

Let $P$ be the orthogonal projection onto a 14-dimensional space containing the columns of $Z$, possible since $Z$ has rank at most 14. For $a=10A/14$ we have $PZ=Z$, $P^T=P$ and

$$
\|Z-aP\|_F^2=\|Z\|_F^2-(10A)^2/14
\ \ge\ \tfrac12 \sum_{i<j}(Z_{ij}-Z_{ji})^2.
$$

Indeed $\langle P,Z\rangle=\operatorname{tr} Z=10A$, $\|P\|_F^2=14$, and the difference of opposite entries of $Z-aP$ is unchanged by the symmetric shift. The inequality follows from $2(u^2+v^2)\ge(u-v)^2$ on each pair.

Write $\Delta=Z-Z^T$. With a proposed upper bound $f$ on $F$, multiplying by fourteen and substituting the formula for $\|Z\|_F^2$ gives

$$
14\cdot279\sum_i d_i^2+7\sum_{i<j}\Delta_{ij}^2
\ \le\ B(A,f)=14\cdot6084(3A-672+2f)-100A^2.
$$

Now $Z_{ij}=10d_i-39(XN^T)_{ij}$. Define $h_{ij}=\lfloor(10(d_i-d_j)+19)/39\rfloor$ and $r_{ij}=10(d_i-d_j)-39h_{ij}$. Then $r_{ij}$ is the unique residue in $[-19,19]$ congruent to $\Delta_{ij}$ modulo 39. In particular $\Delta_{ij}^2\ge r_{ij}^2$. The same tests hold for $c$ by transposing $X$ and $N$ together.

For each integer area from 336 to the cap, [the checker](skew.py) enumerates nondecreasing lists of 21 integers at least 16 summing to $A$ with $14\cdot279\sum d_i^2\le B(A,f)$. Every row covers sixteen zeros, hence the lower limit. At a recursion node with $k$ entries and sum $s$ remaining, the next value ranges from the previous value to $\lfloor s/k\rfloor$. A remaining square budget $b$ with $s^2>kb$ rules out the whole node by Cauchy–Schwarz. The checker next subtracts $7\sum_{i<j}r_{ij}^2$ from the remaining budget in the displayed inequality. This leaves only the seven profiles counted in the table.

## Correcting the residue sums

For every ordered pair of surviving row and column profiles with the same area, set $n_{ij}=(\Delta_{ij}-r_{ij})/39$. These integers are skew-symmetric. Since $Z\mathbf1=15d$ and $Z^T\mathbf1=10A\mathbf1-39Nc$, summing each row gives

$$
\sum_j n_{ij}=(Nc)_i-\left(5d_i-\sum_j h_{ij}\right).
$$

Let $S$ be all indices of minimum $d_i$, and let $T=\sum_{i\in S}(5d_i-\sum_j h_{ij})$. Internal terms cancel, so $\sum_{i\in S,j\notin S} n_{ij}=\sum_{i\in S}(Nc)_i-T$. For sorted $c$ the first sum on the right lies between $|S|$ times the sum of the smallest five column totals and $|S|$ times the sum of the largest five. If $T$ lies outside that interval, the distance to it is a lower bound on the required number of unit changes across the cut in the indicated direction.

For sign $\sigma=\pm1$, the first unit on an edge costs $39^2+78\sigma r_{ij}$ in squared skew. Further units of the same sign each cost at least $3\cdot39^2-78\cdot19=3081$, more than any first price. Opposite changes on other edges can only increase the required number and have positive cost. Taking the cheapest first prices in the required direction, then charging 3081 per additional unit if needed, gives a lower bound on the cost. The checker multiplies this by seven, compares it with the slack, and also tests the transpose. For example, at $A=400$ with minimum 18 on each axis the minimum cost is at least 10374 against a slack of 10302.

## The three remaining pairs

The sorted row and column lists coincide in every remaining pair.

* At $A=399$ all totals are 19. The sole maximum leaves twelve area-28 rectangles and one area-27 rectangle. Choose the axis on which the latter touches only three labels. At least three of the six labels of the maximum must then satisfy $6+4u+7v=19$ with nonnegative integers $u,v$, which is impossible.
* At $A=400$ twenty totals are 19 and one is 20. The sole maximum leaves thirteen area-28 rectangles. At least five labels on it would need the same impossible sum.
* At $A=416$ one total is 16 and twenty are 20. Three maxima leave eleven area-28 rectangles. On either axis let $u,v,w$ count memberships contributing widths four, seven and six respectively. For $4u+7v+6w\in\{16,20\}$ the only possible $(v,w)$ are $(0,0),(2,1),(0,2)$. Hence no label lies in three maxima. Each label in exactly one maximum receives two width-seven contributions, and all other labels receive none.

In the last case, if $r$ of the eleven rectangles have four rows and seven columns, there are $4r$ width-seven contributions on rows and $4(11-r)$ on columns. The numbers of labels in a single maximum are therefore $2r$ and $2(11-r)$. Every pair of maxima meets in equally many rows and columns, verified by the checker for all distinct pairs in the catalog and automatic for equal rectangles. With no triple memberships, summing these intersections gives the same number of double memberships on both axes. The total number of memberships in maxima on each axis is 18. Single memberships must therefore also agree, forcing $2r=2(11-r)$, impossible for integer $r$.

These bounds constrain the multiplicity pattern of a fourteen-rectangle cover. Existence of such a cover remains open.
