# Fourteen maximal exceptions require a 4 × 7 or 7 × 4

Suppose fourteen inclusion-maximal exceptional rectangles cover all zeros. By [the area bound](area.md), their total area is at least 372. If none has area 28, the [maximal catalog](../checkpoint-147/catalog.py) bounds every area by 27. The total loss below $14\cdot27=378$ is at most six. The only possible shapes are $3\times9$, $9\times3$ and at most three smaller members of area 24 or 25.

Let $m,n$ count the first two shapes in that order. Write $k=14-m-n$, and write $E=A-336$ for the total excess. A triple of rows defining a $3\times9$ is noncollinear in the projective plane. Indeed the forbidden columns on three collinear points have union of size 13, leaving only eight legal columns. The nine legal columns of a noncollinear triple must all be used. The transpose statement holds for a $9\times3$.

## Repeated short sides

At row $i$ let $f_i$ count memberships in the short sides of the $3\times9$ rectangles and $h_i$ memberships in the long sides of the $9\times3$ rectangles. Let $q_i$ be the sum of widths of all smaller members through this row. Then the row excess is $D_i=9f_i+3h_i+q_i-16$. For columns use $g_j$ for the short count and $p_j$ for the long count, interchanging the orientations.

When $f_i\ge2$, two width-nine rectangles through this row necessarily share at least three cells in the row. To see this, let the row be point $i$ and choose one of the two other points from each triple so that the chosen points lie on different lines through $i$. This choice is possible by noncollinearity. The line joining them misses $i$ but is forbidden for both triples. Thus the two width-nine sets cover at most 15 of the 16 legal columns of the row. Another rectangle must meet the row and every available width is at least two. Hence $D_i\ge4$, with excess on at least three cells.

Define the nonnegative integer
$$
a_i=3f_i+h_i+\sum_{R\text{ small through }i}\left\lceil w_R/3\right\rceil-6.
$$
Nonnegativity follows by rounding each width up to a multiple of three and using coverage. Its sum over rows is
$$
S=\sum_{R\text{ small}}(r_R\lceil w_R/3\rceil-9),
$$
where $r_R,w_R$ are height and width. When $f_i=2$ the extra member gives $a_i\ge1$. When $f_i\ge3$ we have $a_i\ge3$. If $E>38$, the possibilities with nonnegative $S$ on both axes have $S\le1$ on each axis. Indeed they have no small member or one of area 25, since a single area-24 member has a dimension divisible by three and gives negative $S$ on one axis.

We now prove in all cases that $f_i\le2$ and at most one row has $f_i=2$. The same bounds hold on columns. In the case $k=3$ there are **no** such repetitions.

For $E\le38$, use the reflection $B$ and excess matrix $D$ in [the area argument](area.md). Cauchy–Schwarz on each row of norm six gives
$$
\sum_i \left(D_i-\|D_{i,\cdot}\|_2\right)\le (5E-168)/6\le11/3.
$$
If $f_i\ge3$, just three of these members give 27 hits on 16 cells, hence at least six cells with excess since these three alone give at most two excess hits per cell. The row has $D_i\ge11$. The smallest loss with at least six positive integer entries is attained by concentrating all but five units on one entry. Thus the loss is at least $11-\sqrt{41}>11/3$. Here and below the function $v-\sqrt{(v-c)^2+c}$ increases for $v\ge c$ when $c>0$.

If $f_i=2$, the row has at least three positive excess entries and $D_i\ge4$, so the loss is at least $4-\sqrt6>3/2$. Two such rows are impossible for $E\le37$.

For $E=38$ or $k=3$ the smaller members are all $5\times5$. Thus $f_i=2$ implies $D_i\ge5$ and each individual excess is at most $1+(D_i-2)/3$ because the other members have width at least three. At $D_i\ge6$ the loss is at least $D_i-\sqrt{D_i(D_i+1)/3}>2$, by bounding the sum of squares by the largest entry times the sum. At $D_i=5$ each excess is at most two. The largest norm is three, attained only by $(2,2,1)$ up to order and zeros. The loss is therefore at least two, ruling out two such rows for $E=38$.

For $k=3$ we have $E=36$, so even one repeated short label forces equality with loss two. Equality gives $P\mathbf1=0$ and equality in every row's Cauchy–Schwarz bound. On the repeated row $i$ the row vector of $B$ must be twice the row of excesses, so it sums to ten. But $B\mathbf1=(I-2P)U\mathbf1=6\mathbf1$, a contradiction.

## Counting overlaps of opposite shapes

Let $G$ be the sum of intersection sizes over the $mn$ opposite pairs of area-27 rectangles. Fix such a pair and consider the $3\times3$ product of their short sides. Let $x$ be the number of its columns contained in the width-nine rectangle, and $y$ the number of its rows contained in the height-nine rectangle. Their intersection has area $xy$. We have $xy\ge x+y-1$. Indeed, if $x=0$, every column in the triple meets a forbidden position on the three rows. If also $y\ge2$, all three forbidden positions must lie on one row, contradicting nonconcurrency of the column triple. Interchanging the two axes handles $y=0$. When both counts are positive the inequality is immediate. Summing gives
$$
G\ge\sum_i f_i h_i+\sum_j g_j p_j-mn.
$$

Let $d,e$ count the repeated short labels on the row and column axes respectively. At most one of each is possible. The $h_i$ triples of columns through row $i$ occupy at most 16 distinct columns, with at most $e$ repetitions. Hence $3h_i\le16+e$ and $h_i\le5$.

Write $G_i$ for row $i$'s contribution to $G$. Clearly $G_i\le3f_i h_i$. At a cell hit by $u$ width-nine and $v$ height-nine members, the contribution to $G_i$ is $uv$. This is at most the cell excess unless $u=v=2$, when it can exceed the excess by at most one. This exception requires both short labels repeated. Hence
$$
D_i-G_i\ge L_i=\max(D_i-3f_i h_i,-\mathbf1_{f_i=2}e).
$$
Use the analogous column bound $L'_j$. Summing on both axes and using the lower bound on $G$ gives the necessary inequality
$$
\sum_i (2f_i h_i+L_i)+\sum_j (2g_j p_j+L'_j)\le2mn+2E.
$$

## Finite check

The [checker](large.py) enumerates oriented multisets of smaller shapes. After transposing if necessary, $m\ge n$ and $3m\le22$, so $\lceil(14-k)/2\rceil\le m\le7$. For each choice of $d,e$ it minimizes the row and column sums independently. For each row it permits all $f_i=0,1,2$ and $0\le h_i\le\min(5,n)$, and chooses how many small members of each width meet it, up to the available counts. It enforces the bounds on $D_i$ and $a_i$. The dynamic program tracks rows remaining, the remaining totals of $f_i$ and $a_i$ (initially $3m$ and $S$), small memberships by width (initially the sums of heights), and repeated short labels still required. These totals imply $\sum_i h_i=9n$. Counts by width relax any constraints from individual member identities.

| Smaller members | Shape multisets after area and rounding tests | Pairs of finite minima | Smallest violation |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 70 |
| 1 | 1 | 4 | 37 |
| 2 | 11 | 62 | 10 |
| 3 | 1 | 2 | 3 |

Every pair of finite minima violates the necessary inequality. Run the following to reproduce the [record](large.json).

~~~sh
python3 -B large.py | diff large.json -
~~~
