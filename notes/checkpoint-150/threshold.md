# Seven excess-pair bounds from one row threshold

Consider any cover of the 336 zeros on this board by at most fourteen legal rectangles. Let $t_z$ count how many members hit zero $z$. Put $A=\sum_z t_z$ and $F=\sum_z \binom{t_z-1}{2}$. Both counts use the original rectangles, with repetitions.

The Lean theorem [fourteenThresholds](src/Threshold.lean) gives these implications. Each row is independent of rectangle maximality, the catalog, or any search over covers.

| If $A$ is at most | Then $F$ is at least | Shift $a$ | Cutoff $b$ | Upper budget at the cap | Smallest lower bound at the cap |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 429 | 3 | 306 | 20 | 4,869 | 5,130 |
| 415 | 4 | 296 | 19 | 3,265 | 3,586 |
| 408 | 5 | 291 | 19 | 4,986 | 5,400 |
| 398 | 6 | 284 | 18 | 456 | 1,000 |
| 394 | 7 | 281 | 18 | 3,538 | 3,586 |
| 389 | 8 | 278 | 18 | 4,023 | 5,500 |
| 384 | 9 | 274 | 18 | 4,154 | 4,156 |

For example, with $A\le408$ and every multiplicity at most three, there are at least **five distinct triply covered cells**. This improves the [previous Lean bound](../checkpoint-148/shifted-trace.md) of four under that area hypothesis. The [separate computation](../checkpoint-149/profiled.md) that gives six uses additional information about the maximal rectangles and their number. The proof here is entirely in Lean and assumes the area cap as a hypothesis.

## A skew penalty in the trace bound

Use the notation of [the shifted trace proof](../checkpoint-148/src/ShiftedTrace.lean). The matrix $X$ records hit counts, $G$ is 10 at zeros and $-29$ elsewhere, $Z=XG^T$, and $d_i$ is the total in row $i$ of $X$. Set $S=\sum_{i,j}(Z_{ij}-Z_{ji})^2$ over **ordered** pairs.

Let $P$ be the orthogonal projection onto the span of the rectangle row indicators. It has rank at most fourteen, satisfies $PZ=Z$, and is symmetric. Thus $T=Z-aP$ has the same skew part as $Z$. From $(T_{ij}-T_{ji})^2\le2T_{ij}^2+2T_{ji}^2$ and the diagonal and Gram identities we obtain

$$
S/4\le\|T\|_F^2\le
6084(3A-672+2F)-279\sum_i d_i^2-20aA+14a^2.
$$

[Skew.lean](src/Skew.lean) constructs $T$ using an orthonormal basis of the orthogonal complement and proves the estimate even for dependent indicators.

## Counting the rows above a cutoff

For an integer $b$, put $x_i=d_i-b$ and let $u_i$ equal one if $x_i\ge1$ and zero otherwise. Write
$$
n=\sum_i u_i,\qquad E=\sum_i x_i=A-21b,\qquad Q=\sum_i x_i(x_i-1).
$$
Integrality gives $Q\ge0$. Substituting $\sum_i d_i^2=Q+(2b+1)A-21b(b+1)$ shows that $279Q+S/4$ is bounded above by
$$
U(A,F)=6084(3A-672+2F)-279((2b+1)A-21b(b+1))-20aA+14a^2.
$$

To lower-bound the same quantity, take any two rows with offsets $x,y$ and bits $u,v$. Their skew difference $z=Z_{ij}-Z_{ji}$ is congruent to $10(x-y)$ modulo 39. Write $c(x)=x(x-1)$. The key inequality in [Residue.lean](src/Residue.lean) is
$$
100(u-v)^2+52(x-u+y-v)\le z^2+26(c(x)+c(y)).
$$
For equal bits use $2(x-u)\le c(x)$ and the corresponding bound for $y$. Otherwise interchange the rows if necessary so that $x\le0<y$. A gap $y-x$ of one or two forces $|z|\ge10$. For a gap of three we have $|z|\ge9$ and $c(x)+c(y)-2(x+y-1)\ge2$. With a gap of at least four, the latter difference is at least four by considering $x\le-2$ and $x\ge-1$ separately.

Replacing $x,y,z$ by $1-x,1-y,-z$ preserves both quadratic costs and reverses the sign of the linear correction. Sum the two versions separately over all ordered pairs. Since $\sum_{i,j}(u_i-u_j)^2=2n(21-n)$, [Degree.lean](src/Degree.lean) obtains
$$
U(A,F)\ge279Q+S/4\ge50n(21-n)+546|E-n|+6Q.
$$

The pointwise integer inequalities $c(x)\ge 4x-6u$ and $c(x)\ge 2x-2u$, together with their reflections, give
$$
Q\ge q(E,n)=\max(0,4E-6n,6n-4E-42,2(E-n),2(n-E)).
$$

## Checking a whole interval at its upper endpoint

Let $B$ be the area cap, $f$ one below the proposed bound, and $e=B-21b$. The slope of $U$ in area is $s=18252-279(2b+1)-20a$. If $A\le B$ and $F\le f$, then $U(A,F)\le U(B,f)-s(B-A)$. Also $q(e,n)\le Q+4(B-A)$.

Every row in the table has $s\ge570$. Hence
$$
U(B,f)\ge50n(21-n)+546|e-n|+6q(e,n)
$$
because the right side can increase by at most $(546+6\cdot4)(B-A)$ from the actual values. When $s\ge1116$ we can also require $U(B,f)\ge279q(e,n)$. The last column takes the larger applicable lower bound for each $n$ and then the smallest over $0\le n\le21$. It always exceeds the upper budget. [Threshold.lean](src/Threshold.lean) proves the reduction and checks all 22 values for each cap by kernel evaluation.

## Replay

Use Lean 4.36.0 with the dependencies of the upstream checkout at commit 501dda8586110abcaebe0ea32060309d020bb2ee. Put its toolchain binaries on the path. From this checkpoint, with the upstream repository root in the shell variable upstream, run

~~~sh
python3 -B threshold_proof.py "$upstream" | diff threshold-proof.json -
~~~

The [driver](threshold_proof.py) builds three earlier modules and the four here in a temporary directory. It checks declared axiom dependencies and replays each compiled object with leanchecker. [Verification record](threshold-proof.json)
