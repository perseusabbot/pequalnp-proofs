# Overlap is necessary even before enlargement

Consider any cover of the 336 zeros by fourteen legal rectangles. Let $m$ count the members that fit inside some legal 6 × 6, including the 6 × 6 rectangles themselves. Write $t_z$ for the multiplicity of a zero and $A=\sum_z t_z$ for total area including repetitions. Then

$$
F=\sum_z \binom{t_z-1}{2}\ \ge\ 8-m,\qquad m\in\{0,1,2\}.
$$

The [earlier reduction](../checkpoint-148/README.md) gives $m\le 2$. In particular **every fourteen-cover has $F\ge 6$**. If all multiplicities are at most three, there must be at least six distinct triply covered cells. A cell with four hits contributes three to $F$, and a cell with five contributes six. The general result counts excess pairs and does not require six distinct cells.

The argument below uses exact integer enumeration with three short programs. It needs neither the new pair searches nor the new bound on peak multiplicity.

| Members fitting a 6 × 6 | Impossible upper bound on $F$ | [Original rectangles](original.py) | [Fixed sum test](tilt.md) | [Membership calculation](profiled.py) |
| ---: | ---: | --- | --- | --- |
| 0 | 7 | $336\le A\le392$ | | |
| 1 | 6 | $336\le A\le398$ | 399 | 400 |
| 2 | 5 | $336\le A\le404$ | 405, 406 | 407, 408 |

## Keeping track of proper subsets

For classification only, choose a 6 × 6 extension whenever possible and an inclusion-maximal extension otherwise. These extensions must be distinct since merging any duplicates would contradict [the lower bound of fourteen](../checkpoint-146/README.md). The two area caps are 36 and 28, so the total deficit from the caps is $392+8m-A$. All multiplicities, row totals and indicators below refer to the **original rectangles**. Enlarging them could increase $F$.

A proper subrectangle of a 6 × 6 has area at most 30. For each other maximal shape $r\times w$ the [catalog](../checkpoint-147/catalog.py) gives $rw-\min(r,w)\le24$. Thus a proper subset costs at least six or four units of deficit respectively. In particular the last two columns of the table always deal with actual maximal rectangles.

For the lower areas we reuse the [indicator argument](../checkpoint-148/indicator.md) and the [square and residue restrictions](../checkpoint-148/skew.md) on the sorted row and column totals. The latter use only the incidence parameters, rank, coverage and integrality, so they still apply. For a sorted row profile $d$ let $x_R=\sum_{i\in R}(d_i-16)$ on a rectangle with row set $R$, width $w$ and area $B$. Apply the [fixed sum identity](tilt.md) at multiplier $\lambda\le0$. For a proper subset, drop the nonnegative squared norm term. Its remaining contribution after the subtraction is at least

$$
-\lambda w x_R\ge -\lambda B(d_1-16)
$$

with $d_1$ the smallest row total. Use the corresponding estimate on the column side. For a full extension use both indicator bounds with the same multiplier. The dynamic program minimizes their combined cost at each deficit, allowing every proper-subset deficit at or above the stated thresholds. It processes $m$ positions with cap 36 and the remaining positions with cap 28. At $A=404$ use shift 294 and multiplier $-14$. Elsewhere use the nearest integer to $10A/14$ and multiplier zero. All surviving pairs of profiles give strict contradictions. The smallest margins for $m=0,1,2$ are 2,670, 1,860 and 4,816. See [the calculation](original.json).

## A different weighting at the largest areas

For the last column, only 6 × 6, 4 × 7 and 7 × 4 shapes occur, plus one 3 × 9 or 9 × 3 at area 407. Transpose the board if needed so that this last rectangle has width three. The [histogram test](../checkpoint-148/indicator.py) checks both orientations of the board. Two distinct maxima meet in the same number $t$ of rows and columns. The checker considers every $t=0,1,2,3$.

Write $N$ for the forbidden-cell matrix, $M=J-N$ for the zero indicator and $X$ for the matrix of hit counts. Let $G=10J-38N$, $Z=XG^T$ and $E=Z-aP$, where $P$ is the orthogonal projection onto any 14-dimensional space containing the row indicators of all rectangles. Such a space exists even for dependent indicators. With $f$ the proposed upper bound on $F$, we have

$$
G^T G=5776I-256J,\quad GM^T=152I+8J,\quad G^T\mathbf1=20\mathbf1,
$$

$$
\|E\|_F^2 \le U(d)=5776(3A-672+2f)-256\sum_i d_i^2-20aA+14a^2.
$$

Indeed $PZ=Z$, $\operatorname{tr} Z=10A$, and $\|X\|_F^2=3A-672+2F$. The previous residue test with coefficient 39 is a separate necessary condition. We use coefficient 38 only in this second calculation.

Give a width-seven rectangle weight $k=14$ and all other rectangles weight $k=w$. Let $v_i$ count width-seven rectangles through row $i$, and $d'_i=d_i+7v_i$ be the sum of weights through it. Write $u$ for a rectangle's row indicator, $r$ for its height, $x=x_R$, and $y=\sum_{i\in R}v_i$. Weighted Cauchy–Schwarz gives

$$
\sum_{(R,C)} \frac{k\|E^Tu\|^2}{16r+x+7y}
\ \le\ \sum_{(R,C)} k \sum_{i\in R} \frac{\|E^Te_i\|^2}{d'_i}
\ =\ \|E\|_F^2.
$$

To bound each numerator put $b=152-a$, $z=(X-M)^Tu$, and $i_q=(M^Tu)_q$. Here $z$ is a nonnegative integer vector of sum $x$. Expanding $E^Tu=bu+8r\mathbf1+Gz$ gives

$$
\|E^Tu\|^2=b^2r+16br^2+1344r^2+320rx-256x^2
+\sum_q \left(5776z_q^2+2b(38i_q-28r)z_q\right).
$$

Take the $x$ cheapest increments of the last sum over all coordinates. Each coordinate's increments strictly increase, so these choices give a valid minimum for the relaxed problem. The histogram of $i_q$ is checked for each oriented shape.

## Accounting for memberships

For widths $3,4,6,7,9$ use coefficients $\mu_w=40,34,51,144,100$ respectively. Add $\mu_w y$ to each rounded-down contribution before minimizing over $0\le y\le4r$. The checker verifies $v_i\le4$ on every profile. These added amounts will be subtracted as a total.

For each row enumerate all solutions
$$
4u_i+7v_i+6c_i+s h_i=d_i,
$$
where $u_i,v_i,c_i$ count memberships of widths four, seven and six. Here $0\le c_i\le m$, and $h_i$ is the indicator of membership in the optional area-27 rectangle of width $s$. Without it set $s=h_i=0$ and use $\mu_0=0$. The amount to subtract is exactly

$$
\sum_i v_i(\mu_4u_i+\mu_7v_i+\mu_6c_i+\mu_s h_i).
$$

The first dynamic program keeps the **largest** such amount for each state. A state records the number of rows with $c_i=2$, sums of $c_i,v_i,h_i$, and sums of each multiplied by $d_i-16$. The total of $c_i$ is $6m$, and the total of $v_i$ must equal $4n$ for $n$ rectangles of width seven. The last three sums give the required totals of $x$ by shape, except for width four. Its total follows by subtraction from $\sum w x=\sum d_i^2-16A$.

For each shape the second program minimizes the sum of the priced contributions at its required total $x$. Each individual $x$ ranges from the excess on the smallest $r$ rows to the excess on the largest $r$. Subtract the stored amount and $U(d)$, then minimize over states and profiles with the prescribed $t,n$. The column calculation uses the same $t$ and complementary orientation count $14-m-n$ minus one if the area-27 rectangle is present. The two minima may use different profiles. Their sum must be nonpositive in any cover.

| Area | Shift | Profiles after residue test | Minimum combined margin for $t=0,1,2,3$ |
| ---: | ---: | ---: | --- |
| 400 | 287 | 142 | 6,037 (one maximum) |
| 407 | 292 | 180 | 4,313 · 3,746 · 2,907 · 2,832 |
| 408 | 292 | 317 | 1,770 · 1,322 · 449 · 37 |

Every margin is positive. [Full results by orientation](profiled.json)

## Replay

Run the three comparisons from this directory with Python 3.

~~~sh
python3 -B original.py | diff original.json -
python3 -B tilt.py | diff tilt.json -
python3 -B profiled.py | diff profiled.json -
~~~
