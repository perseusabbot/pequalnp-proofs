# No row or column can occur in eight rectangles

In any fourteen-cover of the 336 zeros, **each row and each column occurs in at most seven rectangles**. The proof uses this checkpoint’s [exclusion of two maxima](README.md) and an [integer enumeration](seven.py). It gives a separate argument from [the eight-member bound](axis.md). In particular it needs no upper bound on cell multiplicity.

Enlarge to inclusion-maximal members, using a legal 6 × 6 whenever possible. Duplicate extensions would contradict [the lower bound of fourteen](../checkpoint-146/README.md). At most one member can be a 6 × 6. The number of members through an axis only increases under enlargement, so it suffices to exclude eight or more through a fixed row of the enlarged family. The checker verifies transitivity on the 42 labels.

## An affine area inequality

Delete row 0 and its five forbidden columns $F$. The remaining 20 × 16 board has 240 zeros. Write $M$ for their indicator and $X$ for the number of projected rectangles through each cell. Let $k$ bound the number of nonempty projections. Then

$$
A=\sum_{i,c} X_{ic} \ \ge\ 240+\frac{60(16-k)}{11}.
$$

To prove this, write $Y=X-M$, a nonnegative matrix supported on the allowed cells. Its entries sum to $E=A-240$. Every column of $M$ has fifteen ones, and any two meet in eleven. Hence $M^TM=4I+11J$. The matrix

$$
B=\tfrac14 M^T-\tfrac{11}{60}J
$$

satisfies $BM=I$ since $JM=15J$. Here each $J$ is the all-ones matrix of the indicated size. Every column $v_i$ of $B$ has twelve entries $4/60$ and four entries $-11/60$, so $\|v_i\|=26/60=13/30$.

Let $P$ project orthogonally onto the kernel of $BX=I+BY$, of dimension $d\ge16-k$ since $X$ is a sum of at most $k$ rank-one matrices. Thus $BYP=-P$. The reflection $U=I-2P$ is orthogonal. Taking traces gives

$$
\frac E{15}+2d
=\operatorname{tr}(UBY)
=\sum_{i,c}Y_{ic}(Uv_i)_c
\le \frac{13}{30}E.
$$

The first equality uses $\operatorname{tr}(BY)=E/15$ since $Y$ vanishes on forbidden cells. This proves the area inequality. It implies $A\ge273,268,262$ for $k=10,11,12$ respectively.

**Near equality when $k=12$ and $A=262$.** In each column at most one row has a repeated hit. Indeed the total slack in the last inequality is at most $22\cdot11/30-8=1/15$. If two distinct rows $i,j$ of a column $c$ both have positive surplus, consider one unit from each. The forbidden sets of the two rows on the residual board each have size four and meet at most once by projective incidence. Hence $\|v_i-v_j\|^2\ge 6/16$. Together the two units contribute at most

$$
\|v_i+v_j\|\le \sqrt{4(13/30)^2-6/16}<4/5.
$$

Their slack alone is strictly greater than $2(13/30)-4/5=1/15$, a contradiction.

## Restricting the projections

Suppose $n\le6$ rectangles miss row 0. Call the $14-n$ others central. For each $j\in F$ let $S_j$ consist of the missing positions using that column. In the four-row class $B_i$ whose only forbidden column in $F$ is $i$, column $j\ne i$ must be covered by members in $S_j\setminus S_i$. The five sets form an antichain. A singleton difference forces the corresponding member to contain all four rows of that class, hence to have no columns outside $F$. Call the remaining missing positions free. Only central and free positions have potentially nonempty projections.

The checker enumerates the antichains on up to six positions. Each missing position uses at least one column of $F$ by maximality and cannot use all five. We may reorder $F$ because the stabilizer of row 0 induces all 120 permutations. For each position define its adjusted area as the projected area minus six if the original rectangle is a 6 × 6. The checker bounds this by 24 per central position, and computes the best adjusted area at each free position given its exact column subset in $F$. Add six once to the total bound because there is at most one maximum.

For $k\le10$ the cap $24k+6$ contradicts the area inequality. For $k=11$ the antichain-specific cap is at most 267. [The enumeration](seven.json) leaves only $n=6$ with four free positions. There are 810 antichains of this type, reducing to six classes by relabeling the six missing positions. In these classes each free position has adjusted area at most 21. If any free projection were empty we would have $k\le11$ and $A\le198+3\cdot21=261$. Thus all four must be nonempty and their adjusted areas must sum to at least $262-198=64$.

## Checking the six classes

For each free position take every maximal rectangle having the prescribed columns in $F$ and a nonempty projection. Whenever $S_j\setminus S_i$ contains only free positions, their row sets must together cover $B_i$. Each such requirement concerns either two or four positions. The checker splits the positions into two constrained pairs, enumerates all assignments to each pair, and joins them subject to the area bound, the one-maximum limit and every remaining requirement.

Three classes have no assignments. The other three have 96, 1,296 and 1,296 ordered assignments respectively. Every surviving assignment attains adjusted sum exactly 64. This forces $A=262$, one maximum and every central member attaining its adjusted cap. All 96 assignments in the first group already repeat two rows in one column, impossible by near equality.

In each of the last two groups, the four free projections are 4 × 4 squares. Each residual column meets at most two squares. The number $z$ of columns meeting two squares also counts columns meeting none, since their total width is 16. The only values found are $0,2,4,8$.

The central projections are one 5 × 6 maximum projection and seven members each 6 × 4 or 8 × 3. Every column must meet exactly three projections.

* Two cannot suffice. The only heights that could cover fifteen rows with two members are eight and eight. The checker directly tests every pair of height-eight central projections meeting that column.
* Four hits by rectangles in the same column would supply at least $4+4+5+6=19$ incidences. Yet among any four projections at most one row may be repeated, allowing at most $15+3=18$ incidences.

Thus the total width is 48, forcing exactly two 8 × 3 projections. Any column meeting no square needs the 5 × 6 projection, since three heights at least six would exceed $15+2=17$. Thus $z\le6$.

Finally, a height-eight member can only occur in a column meeting two squares. With no squares the height sum would be at least $8+5+6=19$. With one square the only possible heights are eight, five and four. Covering fifteen rows with seventeen incidences concentrated at one repeated row requires precisely one triple hit. For every column and every pair of height-eight and height-five projections there, the checker verifies that no available square has the required four rows. The two height-eight members cannot share a column since even with a square the sum would exceed seventeen. Hence their six distinct columns all meet two squares. This forces $z=6$, contradicting the list above.

Run `python3 -B seven.py | diff seven.json -` from this directory. The checker uses the catalog and helper definitions in the sibling modules. The area derivation and reflection argument above use exact real inequalities, and the finite enumeration uses integer arithmetic.
