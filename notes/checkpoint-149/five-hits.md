# A zero can be covered at most five times

In any cover of all 336 zeros by fourteen legal rectangles, **every zero has multiplicity at most five**. This strengthens the [previous bound of six](../checkpoint-148/multiplicity.md). The computation uses the [two-maximum bound](../checkpoint-148/README.md) but does not require the earlier upper bound on multiplicity.

Enlarge each rectangle to a legal 6 × 6 when possible, otherwise to an inclusion-maximal exceptional rectangle. The [lower bound of fourteen](../checkpoint-146/README.md) prevents duplicate extensions. At most two maxima are possible. Since enlargement cannot decrease multiplicity, it suffices to exclude any cell covered six or more times in the enlarged family.

## A designated cell with demand six

Fix the cell $z=(0,1)$ using transitivity on all 336 zeros. The 720 board symmetries fixing $z$ partition the $1+168+\binom{168}{2}=14,197$ choices of zero, one or two distinct maxima into 51 classes.

For a representative with $m$ fixed maxima, let $h$ of them contain $z$. There are $s=14-m$ exceptional slots. Use nonnegative integer weights $w$ on the zeros. Every cell already covered by a fixed maximum has weight zero except possibly $z$. Write

$$D=\sum_{u\ne z}w(u)+(6-h)w(z).$$

Any completion reaching six hits at $z$ has total exceptional weight at least $D$. Every rectangle containing $z$ contributes its weight at $z$ again, even if the cell is already covered. For $C$ the largest weight of any of the 25,067 maximal exceptions, 46 representatives satisfy $D>sC$. Each of the other five satisfies $D+w(z)>sC$, so seven or more hits are also impossible there. The latter representatives all have $h=m$.

## Marking a rectangle that misses the cell

In each remaining case a completion would therefore use exactly $q=6-m$ exceptional rectangles through $z$ and eight exceptional rectangles missing $z$. Let $B$ be the maximum weight of an exceptional rectangle through $z$. If $e$ is a heaviest chosen member missing $z$, then $8w(e)+qB\ge D$. The root weights are invariant under the symmetries fixing $z$ and preserving the set of maxima. We need only one mark per orbit.

| Maximum IDs | Physical choices | Eligible marks | Mark orbits | Smallest final margin |
| --- | ---: | ---: | ---: | ---: |
| None | 1 | 1,460 | 9 | 9,091 |
| 0 | 18 | 760 | 23 | 111,177 |
| 0, 10 | 90 | 390 | 61 | 348,851 |
| 0, 13 | 18 | 220 | 7 | 474,816 |
| 0, 74 | 45 | 368 | 35 | 277,584 |

After fixing $e$, assign new nonnegative integer weights $v$, again zero outside the remaining demand except at $z$. Let $B'$ be the largest new load of any exceptional rectangle through $z$. Let $C'$ be the largest new load of an exceptional rectangle other than $e$ missing $z$ whose **original** load is at most $w(e)$. This includes all ties. For all 135 marks the checker verifies

$$\sum_{u\ne z}v(u)+qv(z) > qB'+7C'.$$

The margin is the left side minus the right side in the stored integer units. This excludes every completion.

## Replay

The [weight file](five-hit-weights.json.gz) was suggested by linear programming. Its roots contain the maximum IDs, orbit size and 336 integer weights. Each branch contains a zero-based root index, mark ID, mark orbit size and replacement vector. Cell order is row-major on the zeros. The [checker](five_hits.py) reconstructs all orbits, verifies invariance and checks the strict inequalities with integers. Terms are at most one million, each sum of cell weights at most 336 million, and each rectangle load at most 28 million. Run `python3 -B five_hits.py | diff five-hits.json -` to compare with the [recorded calculation](five-hits.json).
