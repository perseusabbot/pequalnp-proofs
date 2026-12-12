# Every fourteen-cover has total area at least 372

Count repeated coverage in the total area $A$. Any fourteen legal rectangles covering all 336 zeros must give $A\ge372$, so there are at least 36 hits beyond the first ones. This improves [the previous bound of 370](../checkpoint-141/README.md). The following argument works directly on the original rectangles. It uses no exhaustive search, no bound on maximum multiplicity and no restriction on the shapes.

## A reflection with a small deficit

Write $M$ for the indicator of the 336 zeros, $X$ for the matrix of multiplicities and $D=X-M$. Then $D$ is a nonnegative integer matrix supported on the zeros. Set $E=\sum_{ij}D_{ij}=A-336$. The projective plane incidence parameters give
$$
MM^T=M^TM=4I+12J,\qquad U=3M-2J,\qquad
MU^T=12I+4J,\qquad U^TU=UU^T=36I.
$$
Here $J$ is the all-ones matrix. Since each rectangle has rank at most one, $\operatorname{rank}X\le14$, while $M$ has rank 21. Consequently $D$ has rank at least seven.

Let $P$ project orthogonally onto any seven-dimensional subspace of the left nullspace of $X$. Write $s=P\mathbf 1$, $Q=I-P$ and $B=(I-2P)U$. The reflection preserves the row and column norms of $U$ and $PX=0$, giving
$$
BB^T=B^TB=36I,\qquad B=U+6PD+4s\mathbf1^T.
$$
Since $\langle D,U\rangle=E$ and $\langle D,PU\rangle=-\operatorname{tr}(PMU^T)=-84-4\|s\|^2$, we obtain
$$
\sum_{ij}D_{ij}(6-B_{ij})+8\|s\|^2=5E-168=L.
$$
All terms on the left are nonnegative. In particular $E\ge34$. Suppose $E\le35$, so $L\le7$.

## At least two columns have no excess

A row of $D$ with at least $h$ positive entries contributes at least $6h-6\sqrt h$ to the deficit by Cauchy–Schwarz on the corresponding entries of $B$. This also holds for columns. Since $18-6\sqrt3>7$ and $2(12-6\sqrt2)>7$, on either axis at most one line has multiple positive entries, and that line has at most two.

Suppose $D$ has $n\ge20$ occupied rows. Discard the $b\le2$ rows meeting the one possible column with multiple entries. For each remaining occupied row $i$, choose a column $j(i)$ with $D_{i,j(i)}=t_i>0$. These columns have no other positive entry. Consequently
$$
\delta_i=6-B_{i,j(i)}=5-6t_iP_{ii}-4s_i.
$$
Summing the rearranged equation and using $\delta_i/t_i\le t_i\delta_i$, $4s_i/t_i\le8s_i^2+1/(2t_i^2)$ and $\operatorname{tr}P=7$ yields
$$
\sum_i\left(\frac5{t_i}-\frac1{2t_i^2}\right)\le42+L\le49.
$$
For positive integers $t$, the summand is at least $(53-17t)/8$. After clearing denominators the difference has numerator $(t-1)(t-2)(17t-2)$. Since $\sum_i t_i\le E-b$, the sum is at least
$$
\frac{53(n-b)-17(E-b)}8\ge\frac{1060-595-72}8=\frac{393}8>49.
$$
Thus $n\le19$. The same argument on the transpose gives at most 19 occupied columns. By the rank bound on $D$, the number $l$ of columns with no excess lies between two and fourteen. Transpose if needed so there are at most $l$ rows with no excess.

## Projecting onto known columns

The budget for the following estimates is $12L\le84$. For $D_{ij}>0$ let $u_j$ be column $j$ of $U$, and $e_i$ a standard basis vector. Then
$$
12(6-B_{ij})=\|Q(6e_i-u_j)\|^2+\|P(6e_i+u_j)\|^2.
$$
The vectors in the two squared norms are orthogonal, and their sum is $6e_i-(I-2P)u_j$. Thus each entry with $D_{ij}=t>0$ costs at least $t$ times the squared projection of $v=6e_i-u_j$ onto any span of columns of $X$. This is because $PX=0$.

Let $H$ denote the $l$ columns of $D$ with no excess, called blank columns. Take a subset of $h$ blank columns and let $k$ be the number of forbidden entries on row $i$ within it. The corresponding columns of $X$ equal those of $M$. Their Gram matrix is $4I+12J$, with inverse $G=(I-3J/(1+3h))/4$. The vector $a$ of their inner products with $v$ has $k$ entries $-4$ and $h-k$ entries $2$, since $j$ is outside this subset. The squared projection onto their span is
$$
p=a^TGa=h+3k-\frac{3(h-3k)^2}{1+3h}
=\frac{9k(h-k)}{h}+\frac{(h-3k)^2}{h(1+3h)}.
$$

If column $j$ has just one positive excess, then $X_j=M_j+t e_i$. Its inner product with $v$ is $5(t-2)$. Its inner products with the blank columns form the vector $b$ with value 12 where $a=-4$ and $12+t$ where $a=2$. Adjoining $X_j$ to the projection span therefore gives the cost bound
$$
c(h,k,t)=t\left(p+\frac{(5(t-2)-a^TGb)^2}{16+2t+t^2-b^TGb}\right).
$$
The fraction is the squared projection onto the component of $X_j$ orthogonal to the blank columns. The denominators are positive in the cases used below. For any $t$ the simpler lower bound $tp$ is available.

| $h$ | $k$ | $p$ | $c(h,k,1)$ | $c(h,k,2)$ | $c(h,k,3)$ | $c(h,k,4)$ | Lower bound for all $t\ge1$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 2/7 | 686/97 | 48/35 | 522/209 | 230/19 | 4/3 |
| 2 | 1 | 32/7 | 206/27 | | | | 15/2 |
| 2 | 2 | 8/7 | 87/61 | | | | 4/3 |
| 3 | 1 | 6 | 192/17 | | | | 17/2 |
| 3 | 2 | 63/10 | 2560/297 | | | | 17/2 |
| 4 | 1 | 88/13 | 562/41 | | | | 91/10 |
| 4 | 2 | 118/13 | 2386/175 | | | | 91/10 |
| 4 | 3 | 94/13 | 248/27 | | | | 91/10 |
| 5 | 1 | 29/4 | 185/12 | 592/35 | | | 15 |

For omitted entries use $tp$. The first three rows give a universal cost of at least $4/3$ per occupied row that meets a column with just one positive entry. The other rows can strengthen the cost by using more blank columns.

## Summing the costs

Put $k_i$ equal to the number of forbidden entries in row $i$ among all $l$ blank columns. The incidence parameters give $\sum_i k_i=5l$ and $\sum_i k_i(k_i-1)=l(l-1)$, whence $\sum_i k_i(l-k_i)=4l(l-1)$.

**Five to eleven blank columns.** Use the projection onto the blank columns alone, with $h=l$, on one positive entry per occupied row. The terms $9k_i(l-k_i)/l$ sum to $36(l-1)$ over all rows. At most $l$ rows are absent, each costing at most $9l/4$ in this sum. The remaining cost is at least $36(l-1)-9l^2/4\ge351/4>84$.

**Other values of $l$.** Let $z$ be 1 if there is a column with two positive entries and 0 otherwise. That column by itself costs at least $12(12-6\sqrt 2)>42$ in the scaled budget when $z=1$. Discard its two rows, leaving at least $21-l-2z$ occupied rows. For each remaining occupied row use one positive entry, which must be alone in its column. This avoids any double counting.

* If $l=2$, then $n=19$ and $z=1$, since the earlier singleton-column bound at $n=19,b=0$ would give $(53\cdot19-17\cdot35)/8>49$. Exactly eight rows have $k_i=1$. At least four of these remain. The cost is at least $42+4(15/2)+13(4/3)>84$.
* If $l=3$ or $4$, at least twelve rows have $0<k_i<l$, by the sum of $k_i(l-k_i)$ and the individual upper bounds of 2 and 4 respectively. At least $12-l-2z$ of these remain. Their costs are at least $17/2$ each for $l=3$ and $91/10$ each for $l=4$. Denote these two lower bounds by $c_l$. The total is at least $42z+(12-l-2z)c_l+9(4/3)>84$ in both cases.
* If $12\le l\le14$, at least six occupied rows have $k_i\ge1$ before discarding any rows. Indeed rows with $k_i=0$ must have all five forbidden positions among the $21-l$ nonblank columns. Two such rows use nine columns and three use at least twelve. Thus there are at most two such rows for $l=12$ and at most one for $l=13,14$. On each of the at least $6-2z$ remaining rows with $k_i\ge1$, take five blank columns including exactly one forbidden position. This is possible since $k_i\le5$. The cost is at least $42z+(6-2z)15>84$.

All cases contradict $12L\le84$. Therefore $E\ge36$ and $A\ge372$.

Run `python3 -B area.py | diff area.json -` to reproduce the [rational table](area.json) and final numerical bounds. The [arithmetic check](area.py) is separate from the linear algebra argument above.
