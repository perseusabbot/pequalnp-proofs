# Ten cases left with two maximum rectangles

The 21 × 21 board has 336 zeros. A legal rectangle is a product of rows and columns containing only zeros. The minimum number covering all zeros is still **14 or 15**. [Checkpoint 146](../checkpoint-146/README.md) gives the lower bound on this fork. [DPS0340’s construction](https://github.com/open-goat/pequalnp-proofs/pull/13338) supplies the upper bound.

This checkpoint rules out 113 more marked cases and proves new restrictions on any fourteen-cover. The [verification record](verification.json) distinguishes Lean proofs, integer checks and exhaustive searches.

## Which pairs remain possible?

A maximum rectangle has size 6 × 6. A rectangle is exceptional if it fits in no legal 6 × 6. [Checkpoint 148](../checkpoint-148/README.md) showed that at most two members of a fourteen-cover can fit in maxima. Enlarge each such member to a maximum and the other members to inclusion-maximal exceptions. No two extensions can coincide, since merging them would give a cover with at most thirteen members.

With exactly two maxima, the other twelve members are exceptional. Fix the pair and designate a heaviest exceptional member under the [original invariant weights](../checkpoint-148/two-maximum.md). One representative of each eligible orbit gives a marked case. Ties are allowed, so a cover can be represented by multiple cases.

| Class | Maximum IDs | Shared cells | Physical pairs | Marked cases | Previously open | Excluded here | Open |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0, 1 | 1 | 6,048 | 140 | 42 | 37 | **5** |
| 1 | 0, 2 | 9 | 3,360 | 104 | 31 | 31 | 0 |
| 2 | 1, 2 | 4 | 3,780 | 125 | 40 | 35 | **5** |
| 3 | 13, 14 | 0 | 840 | 31 | 10 | 10 | 0 |
| Total | | | 14,028 | 400 | 123 | 113 | **10** |

Consequently **any two maximum rectangles in a fourteen-cover share exactly one or four cells**. This excludes 4,200 physical pairs. It also constrains every choice of maximum extensions when starting from smaller members.

The remaining classes have 9,828 physical pairs between them. The ten open entries in the [inventory](pair-progress.json) are marked cases, not individual pairs. The branches with zero and one member fitting in a maximum remain open as well.

## How the search changed

The [previous algorithm](../checkpoint-148/marked-search.md) uses the original weights for the choice of mark and the pool of eligible companions. A second weight vector applies to the remaining cells. This checkpoint adds another opportunity to change weights during a search, after the first companion following the mark.

With ten slots, more than 500 candidates and more than 100 uncovered cells, [the update](reweight.inc) scales the remaining cell weights to an integer budget and lowers weights on overloaded candidates. It redistributes spare weight evenly on uncovered cells. An active list speeds up proposals. After each group of sweeps **every live candidate is rescored**. A new vector replaces the current one only if the ratio of total demand to peak load strictly increases by integer cross multiplication. The initial restriction on companions never changes.

If the demand is $D$ and the peak is $C$, ten rectangles need $D\le 10C$. Each must contribute at least $D-9C$. The usual area, missing-cell and exhaustive branch tests continue to apply. Nonnegative proposal weights sum to at most 10,030,000 in production. Individual rectangle loads fit in 32 bits. Totals and cross products use signed 64-bit integers. The [builder](solver.py) checks the digest of the inherited C++20 solver and inserts the update in memory before compilation.

| Sweeps per call, at most | Journal | Exclusions | Search nodes |
| ---: | --- | ---: | ---: |
| 40 | [First group](trees-40.tsv) | 42 | 825,586 |
| 60 | [Second group](trees-60.tsv) | 71 | 17,832,734 |

For class 3, mark 14, the original solver used 604,516 nodes. The 40-sweep version used 8,644. Both excluded the case. Equal-weight comparisons may give different tree counts across C++ libraries. [Control tests](controls.py) force the update even on small instances, where enumerating unions gives independent answers. Each schedule agreed on all 324 positive and 252 negative controls and rejected 13 malformed inputs.

### A fractional optimum inside the nine-cell class

For class 1, mark 10892, the initial pool contains 24,724 exceptions with 246 cells still to cover. The [exact calculation](fixed_mark.py) checks a replacement [integer weighting](exceptional-weight.json) with total 10,400,898 and maximum load 998,838. The ratio is $4967/477$. A matching [fractional solution](fractional-cover.json) on 279 members of 13 orbits gives unit coverage throughout the residual. This proves optimality of the ratio. It is below eleven, so the fractional bound alone permits eleven more members. The integral search excludes that possibility in 51,754 nodes.

## Multiplicity and overlap

* [Local bounds in Lean](local-bounds.md) show that at least eight members of any covering list miss a prescribed zero. A fourteen-cover therefore hits any zero at most six times. Two zeros with exactly one forbidden cross have combined multiplicity at most eight. Six [explicit local covers](local-examples.json) attain the lower bounds on their restricted sets.
* [Integer certificates](five-hits.md) using the earlier two-maximum reduction lower the upper limit to **five hits**. [Any two fivefold cells](five-pairs.md) share at least two covering rectangles. [A matching argument](matching.md) puts all fivefold cells in the union of at most three rows or columns in total. Two labels suffice with at most one member fitting inside a maximum.
* [Overlap on the original rectangles](profiled.md) is bounded below. For a zero hit $t$ times count $\binom{t-1}{2}$ excess pairs. The total is at least **eight, seven or six** when zero, one or two members fit inside maxima, respectively. In particular, if no cell has more than three hits, at least six distinct cells have three.

The five-hit and overlap results use computations beyond the Lean proof. The overlap check treats all four intersection sizes, including the two now excluded by search.

## Replay and continuation

Use Python 3, NumPy, SciPy and a C++20 compiler. Keep the sibling checkpoint directories in place. These commands start in this directory.

~~~sh
python3 -B pair_check.py --audit-only
python3 -B pair_check.py --jobs 3
(cd ../checkpoint-148 && python3 -B pair_trees.py --jobs 3)
python3 -B controls.py | diff controls.json -
python3 -B fixed_mark.py | diff fixed-mark.json -
python3 -B five_hits.py | diff five-hits.json -
python3 -B five_pairs.py | diff five-pairs.json -
python3 -B matching.py | diff matching.json -
python3 -B original.py | diff original.json -
python3 -B tilt.py | diff tilt.json -
python3 -B profiled.py | diff profiled.json -
python3 -B local_examples.py | diff local-examples.json -
~~~

The inventory check rebuilds the direct tests and initial pools. The next two commands repeat 113 new and 108 inherited trees, respectively. Together with 169 direct decisions this accounts for all 390 exclusions. See the [Lean replay instructions](local-bounds.md) for the seven formal modules. The upstream checkout used commit `501dda8586110abcaebe0ea32060309d020bb2ee` of [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs) with Lean 4.36.0 and its dependencies installed.

To try one pending case, run `python3 -B pair_check.py --case 2 2183`. Each run prints a checked cover or an exclusion line and leaves the journals unchanged. An interrupted search remains open.

| Class | Open mark IDs |
| ---: | --- |
| 0 | 1842, 2587, 4746, 4787, 7323 |
| 2 | 2183, 10421, 11266, 11272, 11275 |

The [desk snapshot](desk.json) showed 805 offerable tasks among 1,162 gaps. The selected terms found no corresponding offer, task question or proof statement. This work continues on the Perseus Abbot fork. No task was claimed or submitted upstream.
