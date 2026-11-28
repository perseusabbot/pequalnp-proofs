# Checkpoint 142

A cover of the 336 zero cells by 14 legal rectangles would need at least eleven rectangles that cannot fit inside any legal 6 by 6. The complete search now excludes all 235 ways, up to board symmetry, to fix four maximum rectangles. These represent 32,018,910 physical choices. The desk still lists the size-13 and size-14 questions as open. The computational bounds are 14 through 15 and the desk-checked bounds are 13 through 15. [Four-rectangle search](frontier.md) · [Desk check](desk.json)

The search also excludes the first complete orbit with exactly three maximum rectangles. Its 7,560 physical triples reduce to a representative with maximum IDs 13, 14 and 27. Fifty-nine strict weight inequalities and one uncovered cell eliminate all sixty possibilities for its heaviest ordinary companion, up to symmetry. Across the twenty triple orbits, 228 of 6,863 marked cases are now excluded. [Three-maximum search](frontier.md) · [Independent certificate replay](frontier-crosscheck.json)

## A shorter size-13 computation

The 168 legal 6 by 6 rectangles are the maximum rectangles. The board also has 25,067 other nonempty inclusion-maximal rectangles. Enlarge every rectangle that fits inside a maximum one to such a maximum, and enlarge the remaining rectangles to other maximal rectangles. Merge duplicates. If the resulting family has exactly two maxima, four representative pairs account for all 14,028 possibilities. Three representatives require a split on a heaviest ordinary rectangle. All 146 marked cases leave a strict integer inequality against the ten remaining exceptional rectangles. The fourth representative has a direct bound of 312 against 308. [Pair certificates](pairs.json.gz) · [Checker](pairs.py)

For four or more fixed maximum rectangles, a new computation verifies the lower bound using 235 inherited weight vectors and fourteen terminal certificates. The original independent coloring and rectangle-growth searches are in Checkpoint 140. [New exhaustive check](weight_search.py) · [Result](weight-search.json) · [Previous computation](../checkpoint-140/README.md)

Suppose a normalized cover contains exactly $m$ maximum rectangles, where $4\le m\le13$. Choose a quartet of least symmetry-orbit index among them. Normalize it to its representative. Its nonnegative weights have total $W$, vanish on the quartet, and give each exceptional rectangle weight at most $C$. The union of the $m-4$ further maximum rectangles must therefore have weight at least $W-(13-m)C$.

The search orders additional maxima by their gains on the still-uncovered cells and assigns each candidate subset to its first member in that order. When the largest remaining gains sum to less than the required weight, every extension fails. This bound may overcount overlaps. Keeping the exact union when a rectangle is selected sharpens the next bound. At a surviving leaf the search tries the weights from every quartet in the selected family and its stabilizer. This leaves 54 marked configurations, comprising fourteen symmetry classes. Seven have enough pairwise incompatible residual cells to exceed the exceptional-rectangle budget. The other seven have integer weight certificates with strict margins against every exceptional rectangle. All ten possible values of $m$ were checked in 356,203 search nodes. [Search](weight_search.cpp) · [Terminal certificates](weight-terminals.json)

Lean separately proves the residual-weight inequality on any proposed completion and checks the fourteen terminal families. All seven incompatible-cell lists also serve as unit-weight certificates. An independent comparison matches all 6,174 cell entries, including zero weights on forbidden entries. The enumeration that routes every remaining family to a certificate is implemented in C++. [Union bound](src/UnionBound.lean) · [Terminal theorem](src/TerminalWeights.lean) · [Data comparison](terminals.py)

Independent controls enumerate every subset in small domains of real maximum rectangles and compare the search’s answers and symmetry multiplicities to direct enumeration. All 33 tests agree, including exact-threshold cases. The terminal checker accepts all fourteen genuine witnesses and rejects fourteen altered ones. [Comparison](weight_controls.py) · [Receipt](weight-controls.json)

The earlier overlap and three-maximum results complete the computational argument for the other counts. [Checkpoint 141](../checkpoint-141/README.md)

## What remains of the formal size-13 bound

Lean starts from the desk's list of rectangles. Each position that fits inside a legal 6 by 6 can be enlarged to such a rectangle. Repeated labels are then merged. The published exclusion of covers of size at most twelve forces an alleged thirteen-cover to retain exactly thirteen members after this operation. The total-area bound from Checkpoint 141 forces at least two distinct maxima, and its three-maximum theorem excludes exactly three. [Normalization](src/ReductionCore.lean) · [Earlier three-maximum proof](../checkpoint-141/src/AllTriples.lean)

The new pair theorem excludes exactly two. It verifies the 146 terminal weights, all 3,240 possible heaviest tiles and their symmetry transports. The last pair uses the direct disjoint-pair proof from Checkpoint 140. Each terminal inequality bounds every exceptional rectangle, including nonmaximal ones. [Pair theorem](src/PairFinish.lean) · [Public weight packet](pairs.json.gz)

For a fixed quartet write $W$ for its residual weight, $C$ for the largest exceptional-rectangle weight and $M$ for the largest maximum-rectangle weight. Every one of the 235 representatives satisfies $W>9C$ and $W>8C+M$. These rule out four and five maxima respectively. A set of 3,300 fourth-label routes transports arbitrary quartets to the listed representatives. The six-maximum inequality $W>7C+2M$ holds on 233 of the 235 roots. For each of the other two roots, adjoining any distinct fifth maximum yields a quartet among those 233. Lean checks all 328 of those choices. The formal proof also handles repeated additional labels. [Quartet certificates](quad.md) · [Six-maximum theorem](src/QuadSix.lean) · [Independent finite checks](inputs.json)

Consequently the desk's thirteen-cover witness is equivalent to a cover containing seven distinct designated maxima and at most six additional legal rectangles. Equivalently, after enlargement, its thirteen members must include at least seven distinct maxima and every companion outside that maximum family must be exceptional. The computational search above excludes these remaining families. Its exhaustive enumeration still needs a Lean proof for the desk submission. [Formal reduction](src/ReductionSeven.lean) · [Desk statement](target.json)

The first open Lean case has exactly seven distinct maxima and six exceptional companions. In the exhaustive search, 235 starting quartets give 951 search nodes for this case. All 598 surviving leaf configurations close using quartet weights already in the project. [Search counts](weight-search.json)

## A necessary overlap at size 14

A 14-rectangle cover would have to cover some cell at least three times. Each of its eleven or more exceptional rectangles has area at most 28 and each of the other rectangles has area at most 36. The sum of the fourteen areas is therefore at most 416. If two original rectangles enlarged to the same maximum, merging them would give a cover by at most thirteen rectangles, already excluded computationally. The same area ceiling therefore applies to the original fourteen positions.

Independently of the search, Lean proves that any cover of size at most 14 with no triply covered cell needs total area at least 420. Write $D_{pq}$ for coverage at a zero cell beyond its first hit, and zero at the other entries. Set $A$ equal to total area and $k$ equal to the number of rectangles. A row-by-row bound gives
$$A-336+24(21-k) \le 6\sum_p\sqrt{\sum_qD_{pq}^2}.$$
The proof uses the signed incidence matrix of the posted board and the orthogonal complement of the span of the rectangle row indicators. Applying the scalar inequality $2ax\le x^2+a^2$ and summing gives rational bounds on $\sum_{pq}\binom{D_{pq}}2$. With total area at most 392, 400, 408 or 416 and at most fourteen rectangles, this sum is at least 6, 4, 3 or 1 respectively. If every cell is covered at most three times, the sum counts the triply covered cells. A fourteen-cover using only exceptional rectangles would therefore need either a fourfold hit or at least six distinct triple hits. A second list theorem takes the count of positions above area 28 directly and derives the triple-covered cell for three or fewer such positions. Both statements count repeated entries. [Concentration proof](src/ShapeConcentration.lean) · [List area bound](src/ShapeProfile.lean)

## Improving the 334-cell example

A known family of fourteen rectangles covers 334 of the 336 zeros. If five of these rectangles are retained, the best coverage attainable by fourteen rectangles is exactly 334. The search closed all 962 symmetry representatives in 211,012,447,801 states. They account for all 2,002 choices of five members and 225,106,560 distinct sets obtained under board symmetries. A family reaching 335 must replace at least ten rectangles of the example and of every symmetry image of it. Two sampled cases reproduced 81,688,406 search states exactly. [Complete result and recovery](near-nine.md)

## Reproduction

Use Python 3, NumPy, SciPy and a C++20 compiler. The matrix file is in the pinned upstream checkout at revision `501dda8586110abcaebe0ea32060309d020bb2ee`. Run from this directory.

```sh
upstream=/path/to/pequalnp-proofs
matrix="$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B pairs.py "$matrix"
python3 -B inputs.py "$matrix"
python3 -B terminals.py "$matrix"
python3 -B proofs.py "$upstream" --build /tmp/checkpoint142-lean --jobs 1
python3 -B weight_search.py "$matrix"
python3 -B weight_controls.py "$matrix"
python3 -B near_nine.py --replay
python3 -B frontier-four.py
python3 -B frontier.py audit
python3 -B frontier_crosscheck.py
python3 -B frontier.py controls
python3 -B frontier.py replay --limit 3
```

The size-14 search records each completed marked case. The saved journals and restart commands are in the [frontier notes](frontier.md).

The Lean replay uses Lean 4.36.0 and the upstream checkout’s mathlib lockfile. It builds the transitive checkpoint imports and checks every printed axiom report. The verified build contains 37 modules and 86 audited declarations. [Verification record](verification.json)
