# An exact sum constraint for the rectangle indicators

Consider a cover of the 336 zeros by fourteen nonempty inclusion-maximal rectangles. Write $m$ for the number of 6 × 6 rectangles, $A$ for total area including overlaps, and $F$ for the sum of $\binom{t-1}{2}$ over zeros hit $t$ times. The [integer checker](tilt.py) proves the following three bounds.

| $m$ | $A$ | Lower bound on $F$ | Square profiles | Residue survivors | Oriented shape multisets | Smallest margin |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 399 | 7 | 2,354 | 76 | 26 | 1,510 |
| 2 | 405 | 6 | 1,996 | 58 | 52 | 3,607 |
| 2 | 406 | 6 | 3,194 | 111 | 33 | 1,190 |

Together with [Checkpoint 148](../checkpoint-148/indicator.md), this gives $F\ge7$ for one maximum through area 399, and $F\ge6$ for two maxima through area 406. Each calculation here tests $F\le f$ for $f$ one below the claimed bound.

## The identity

Let $d_i$ be the total number of hits in row $i$, with repetitions. A rectangle of height $r$, width $w$ and row set $R$ has associated excess $x_R=\sum_{i\in R}(d_i-16)$. The sum of the widths of all rectangles meeting row $i$ is $d_i$. Consequently the rectangle excesses satisfy

$$
\sum_{(R,C)} |C| x_R
=\sum_i d_i(d_i-16)
= B(d) := \sum_i d_i^2 - 16A.
$$

This constrains the simultaneous choices of the excesses, even though the locations of the rows inside the rectangles are unknown.

## Using the constraint

Use the [rectangle indicator bound](../checkpoint-148/indicator.md) with shift $a=294$. Its function `contribution` gives a rounded-down integer $p(r,w,x)$ bounding the contribution of one rectangle from below. On the row side,

$$
\sum_{(R,C)} p(|R|,|C|,x_R) \le
U(d)=6084(3A-672+2f)-279\sum_i d_i^2-20aA+14a^2.
$$

Sort $d$ in nondecreasing order. For a height $r$ let $I_r$ be the integer interval between the sums of the smallest and largest $r$ entries of $d$, subtracting $16r$ from each endpoint. Then $x_R\in I_r$.

For any integer $t$, subtract $twx_R$ from each contribution and add $tB(d)$ to the sum. The identity makes the net change zero. If $n_{r,w}$ counts the rectangles of each oriented shape, a necessary inequality is therefore

$$
tB(d)-U(d)+\sum_{r,w}n_{r,w}
\min_{x\in I_r}\bigl(p(r,w,x)-twx\bigr)\le 0.
$$

The checker takes the largest left side over the thirteen even integers from $-24$ to $0$. It then takes the smallest such result over all sorted profiles surviving the [square and residue tests](../checkpoint-148/skew.md). This gives a lower bound on the row expression for any feasible profile. The column calculation uses the transposed shape counts and may choose its own profile and multiplier. The sum of these two lower bounds must be nonpositive for a cover.

The checker enumerates every oriented multiset from the maximal shape catalog, retaining exactly the specified total area and number of maxima. A deficit of $392+8m-A$ below the area cap excludes any ordinary shape whose individual deficit from 28 exceeds that amount. In every multiset the combined margin is positive, giving the contradictions in the table.

Run `python3 -B tilt.py | diff tilt.json -` from this directory. The calculation uses Python integers throughout. [Recorded output](tilt.json)
