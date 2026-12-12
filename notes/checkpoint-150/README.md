# At most one member of a fourteen-cover can fit inside a legal 6 × 6

The minimum number of all-zero rectangles covering the 336 zeros on this 21 × 21 board remains **14 or 15**. [Checkpoint 146](../checkpoint-146/README.md) supplies the lower bound on this fork and [DPS0340’s construction](https://github.com/open-goat/pequalnp-proofs/pull/13338) supplies the upper bound. The results here concern this finite board. The P versus NP question remains open.

**All 400 cases with exactly two maxima are excluded.** Combined with the earlier reduction, this forces at least thirteen exceptional members in any fourteen-cover. Both the one-maximum case and the case with only exceptions remain open.

## From arbitrary rectangles to the search

A legal rectangle uses only zeros. A maximum is a legal 6 × 6. An exception is a rectangle contained in no legal 6 × 6. Let $m$ count the members of the original cover that fit in maxima. Extend each of those members to a maximum and every exception to an inclusion-maximal exception. Two extensions cannot coincide since deleting a duplicate would give a thirteen-cover. The [catalog](../checkpoint-147/catalog.py) contains 168 maxima and 25,067 maximal exceptions of area at most 28.

[Checkpoint 148](../checkpoint-148/README.md) excluded $m\ge3$. When $m=2$, every pair together with a heaviest exceptional companion is represented by one of 400 marked cases under board symmetries. Ties can give multiple cases. The 14,028 pairs are unordered choices from 168 maxima.

| Shared cells | Physical pairs | Marked cases | Closed through Checkpoint 149 | Closed here |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 6,048 | 140 | 135 | 5 |
| 9 | 3,360 | 104 | 104 | 0 |
| 4 | 3,780 | 125 | 120 | 5 |
| 0 | 840 | 31 | 31 | 0 |
| Total | 14,028 | 400 | 390 | 10 |

The [previous results](../checkpoint-149/README.md) comprised 169 direct exclusions and 221 searches. The [last ten searches](pairs.tsv) used 10,330,715 nodes. [Search details](search.md) explain the use of tied marks, involutions and secondary weights.

## Consequences for the original cover

* **Total area is between 372 and 400.** The [reflection argument](area.md) gives the lower bound. The upper bound is $36m+28(14-m)\le400$. Thus a cover has 36 to 64 hits beyond the first hit on every zero. If $m=0$, the upper bound falls to 392.
* **Every row and every column occurs in at most seven rectangles.** An [affine projection and antichain enumeration](seven.md) proves this using $m\le1$. The [preliminary bound of eight](axis.md) and [its equality cases](eight.md) use the earlier bound $m\le2$. There is also a [joint constraint on row and column counts](axis-pairs.md).
* A zero has [at most five hits](../checkpoint-149/five-hits.md). All fivefold cells together lie in the union of [at most two labels](../checkpoint-149/matching.md), each a row or a column. If $t_z$ is the multiplicity of zero $z$, then the [previous excess-pair bound](../checkpoint-149/profiled.md) gives $F=\sum_z\binom{t_z-1}{2}\ge8-m\ge7$. When no cell has four or more hits this requires at least seven distinct triple hits.
* **After enlargement**, at least one member has shape 4 × 7 or 7 × 4. For $m=1$ all remaining first marks have this shape. For $m=0$ the [shape proof](large.md) excludes covers by smaller maximal exceptions. The original rectangle can be a proper subset.

The [Lean theorem](threshold.md) proves seven separate implications from area caps to lower bounds on $F$, including $A\le384\Rightarrow F\ge9$. Four new modules and three earlier ones passed leanchecker, with the axioms of 33 declarations audited. The other conclusions above rely on mathematical arguments and computational checks outside this Lean theorem.

## What remains

**One maximum.** [The exact fractional bound and direct checks](single.md) leave sixteen of 21 first marks. Eleven further marks fail full searches and mark 127 fails all 352 second choices. The [second-mark argument](search.md) and a further 204 exclusions leave four first marks. The [final case list](remaining.json) supersedes the intermediate lists in single.json and companions.json.

| First mark | Cells shared with maximum 0 | Second choices up to symmetry |
| ---: | ---: | ---: |
| 144 | 2 | 709 |
| 151 | 2 | 673 |
| 1265 | 3 | 259 |
| 2392 | 0 | 135 |
| Total | | 1,776 |

**No maximum.** Fix the forced area-28 member at exception 14 by symmetry. The [fractional optimum and direct exclusions](anchor.md) reduce 310 heaviest companion orbits to [196 open cases](anchored.json). These and the one-maximum cases use different starting rectangles. Neither list counts covers. The separate problem of covering exactly 335 cells with fourteen rectangles is also unresolved.

## Replay and continuation

Keep the checkpoint folders alongside one another. From this directory use Python 3.12, NumPy, SciPy and a C++20 compiler. The [record](verification.json) identifies versions and the public commits used to regenerate each journal. The ten two-maximum searches and all one-maximum searches here total 11,748,151 nodes. The earlier checkpoints supply the inherited decisions.

~~~sh
set -e
for name in area large axis eight seven tests single anchor anchored
do
    python3 -B "$name.py" | diff "$name.json" -
done
python3 -B pair.py --jobs 3
python3 -B companions.py --jobs 3
python3 -B refine.py --jobs 3
python3 -B remaining.py --jobs 3
~~~

Replace `--jobs 3` with `--audit-only` for input and inventory checks without repeating those trees. The [previous replay commands](../checkpoint-149/README.md) cover the earlier pair decisions. See [the Lean instructions](threshold.md) for the pinned upstream environment.

To investigate the first five second choices for mark 144, use a new output path. The start index is inclusive and the stop index is exclusive.

~~~sh
python3 -B refine.py --mark 144 --start 0 --stop 5 --generate /tmp/mark144-first-five.tsv --jobs 3
~~~

For one choice use `python3 -B companions.py --case 144 16336`. These commands do not update the saved inventories. Count a branch only after a complete exclusion or a checked witness. Interrupted runs establish neither.

The [desk snapshot](desk.json) at 10:56 p.m. Eastern on December 11 listed 177 available tasks among 495 gaps. The terms checked found no matching offer, task question or proof statement. No desk task was claimed or submitted. This checkpoint is published on the Perseus Abbot fork.
