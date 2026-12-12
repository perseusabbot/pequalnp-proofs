# Coupling the row and column counts

For a row $p$ let $h$ be the number of members of a fourteen-cover containing that row. For a column $q$ let $k$ count members containing that column. At a zero $(p,q)$ of multiplicity $t$ we have

$$h+k\le 10+t.$$

Indeed consider the five rows forbidden at $q$ and the five columns forbidden at $p$. Their product contains exactly one forbidden entry on each row and each column. This follows from the unique intersections of rows and the dual property of columns, since $(p,q)$ itself is a zero. Relabel this submatrix to put the five forbidden entries on its diagonal.

Every rectangle covering an off-diagonal entry of this submatrix misses both $p$ and $q$. The five sets of positions using each of its columns, restricted to positions missing both labels, must be pairwise incomparable. If one set were contained in another, the off-diagonal entry on the second column’s forbidden row in the first column could not be covered. Five incomparable subsets require at least four positions by Sperner’s theorem. The number of positions missing both labels equals $14-h-k+t$, proving the bound.

When equality holds, the five incomparable subsets of four positions are distinct two-element sets. To see this, a singleton would leave four incomparable subsets on three positions and complementation rules out a three-element set. Thus each of the four rectangles uses either two or three of these five columns. The same holds for rows. In fact a position using $b$ of the columns must use all $5-b$ unblocked rows. For a column omitting the position, its two other positions meet the two or three possible partners of the given position among the other three positions. So some column using the given position has that position as its only difference from the omitted column’s set. This forces the corresponding row.

At a forbidden cell the row and column supports are disjoint, giving $h+k\le14$. At a zero the [five-hit bound](../checkpoint-149/five-hits.md) gives $h+k\le15$. Combining this with [the separate eight-member bounds](axis.md), labels used eight times can occur on only one side of the board. If a row is used eight times, any column used seven times meets that row at a fivefold zero, and any column used six times meets it either at a forbidden entry or at a zero of multiplicity at least four. The same conclusions hold with rows and columns exchanged.
