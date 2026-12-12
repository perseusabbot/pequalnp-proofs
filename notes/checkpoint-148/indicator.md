# A weighted bound from rectangle indicators

In a cover by fourteen nonempty inclusion-maximal rectangles, let $m$ count the rectangles of area 36, let $A$ be total area and let $F$ count excess pairs as in [the shifted trace bound](shifted-trace.md). The following bounds strengthen [the profile test](skew.md) at low area.

| $m$ | Area condition | Lower bound on $F$ | Unordered profile pairs tested | Smallest contradiction margin |
| ---: | --- | ---: | ---: | ---: |
| 0 | All possible areas ($A\le392$) | 8 | 208 | 2670 |
| 1 | $A\le398$ | 7 | 1198 | 1860 |
| 2 | $A\le404$ | 6 | 670 | 862 |

In particular a normalized all-exceptional cover with multiplicity at most three must have at least eight distinct triply covered cells. The argument uses a hand derivation and [an exact integer checker](indicator.py). Run `python3 -B indicator.py` here to reproduce [the output](indicator.json).

## Fixing all the row indicators

Use $M,X,G,Z,d,c$ from the profile test. Choose a 14-dimensional subspace containing **all fourteen row indicators** of the rectangles, and write $P$ for the orthogonal projection onto it. This is possible even with dependent indicators. All columns of $Z$ belong to this space. For an integer shift $a$, set $E=Z-aP$. If $F\le f$, then

$$
\|E\|_F^2\le U(d)=6084(3A-672+2f)-279\sum_i d_i^2-20aA+14a^2.
$$

Consider a rectangle with row set $R$, row indicator $u$, height $r$ and width $w$. Let $D_R=\sum_{i\in R}d_i$. Weighted Cauchy–Schwarz gives

$$
\frac{w}{D_R}\|E^Tu\|^2
\le w\sum_{i\in R}\frac{\|E^Te_i\|^2}{d_i},
$$

where $e_i$ is a coordinate vector. Summing over rectangles gives an upper bound of $\|E\|_F^2$ because the widths at each row $i$ sum to $d_i$. Every $d_i\ge16$. On the column side apply the same argument to the transposed board with its own projection and upper bound $U(c)$.

## Minimum contribution of one rectangle

Write $z=(X-M)^Tu$ and $x=\sum_q z_q=D_R-16r$. The entries of $z$ are nonnegative integers by legality and coverage. Define $i_q=(M^Tu)_q$, the number of allowed cells of column $q$ on these rows. The identities $Pu=u$, $GM^T=156I+4J$ and $G^T\mathbf1=15\mathbf1$ give, with $b=156-a$,

$$
E^Tu=bu+4r\mathbf1+Gz,
$$

$$
\|E^Tu\|^2=b^2r+8br^2+336r^2+120rx-279x^2
+\sum_q\left(6084z_q^2+2b(39i_q-29r)z_q\right).
$$

The checker verifies over [the catalog](../checkpoint-147/catalog.py) that on either axis the histogram of $i_q$ depends only on $(r,w)$. For fixed $x$, increasing an entry of $z$ from $k$ to $k+1$ changes the final sum by

$$
6084(2k+1)+2b(39i_q-29r).
$$

These costs are increasing within each column. Taking the $x$ cheapest increments across the 21 columns for $0\le k<x$ therefore minimizes the sum, since each earlier increment on a selected column costs strictly less. This relaxation permits every nonnegative integer vector with total $x$. Multiplying the resulting minimum by $w/(16r+x)$ and rounding down preserves a lower bound.

For each sorted row profile $d$, the smallest and largest possible $x$ are bounded by the sums of the first and last $r$ entries respectively, minus $16r$. Minimize over all integers in this interval to obtain $L_d(r,w)$. The column calculation gives $L_c(w,r)$.

## Checking all shape choices

For each area from 336 through the relevant cap, the checker tests the proposed upper bound $f$ one below the table entry. It starts with every sorted degree profile passing the square and residue inequalities from [the skew argument](skew.md). For this new test it uses the nearest integer to $10A/14$ as $a$. The projections in the two tests can use different shifts.

A rectangle contributes at least $L_d(r,w)+L_c(w,r)$ to the combined sum. The checker takes the cheapest oriented shape at each area. It starts with $m$ maxima, then adds $14-m$ rectangles of areas at most 28. After each addition it retains the minimum combined bound at each cumulative deficit from area 28. The required final deficit is $392+8m-A$. Both orientations are available at every step, so interchanging the two profiles leaves the minimum unchanged.

For every same-area pair, including equal profiles, the resulting minimum exceeds $U(d)+U(c)$. The last column of the table gives the smallest difference in each case. Thus none of the tested upper bounds on $F$ is possible. For one or two maxima the higher-area cases remain subject to the [earlier bounds](skew.md).
