# A fourteen-cover needs at least twelve exceptional rectangles

The 21 × 21 board has 336 zeros. A legal rectangle uses only zero entries. The minimum number of rectangles covering every zero remains **14 or 15**. This checkpoint excludes every possible fourteen-cover with three or more members that can be enlarged to a legal 6 × 6. It also narrows the search with exactly two such members. The exhaustive exclusions are computations. A separate [Lean proof](src/ShiftedTrace.lean) establishes overlap constraints.

[Lower bound on this fork](../checkpoint-146/README.md) · [Published construction using fifteen](https://github.com/open-goat/pequalnp-proofs/pull/13338) · [New proof and search checks](verification.json)

## Completing the case with three maxima

Call a rectangle *exceptional* when no legal 6 × 6 rectangle contains it. Enlarge every other member to a 6 × 6, and every exceptional member to a maximal legal rectangle. If two extensions coincided, merging them would give a cover by at most thirteen, already excluded. There are 168 maximum rectangles of area 36 and 25,067 other nonempty maximal rectangles, all of area at most 28.

[Checkpoint 141](../checkpoint-141/README.md) excluded five or more maxima. [Checkpoint 142](../checkpoint-142/frontier.md) excluded four. With exactly three, the 776,216 choices of three distinct maxima reduce to twenty symmetry classes. Marking one heaviest exceptional companion gives 6,863 cases. All **1,226 cases open at Checkpoint 147** are now excluded in 16,041,653 new search nodes.

The key change was to recompute cell weights after choosing the marked member. The original weighting determines which companions are allowed. A second weighting sharpens the search over that pool. All pruning uses integer arithmetic. The [complete calculation](marked-search.md) now has 155 direct filters, 5,185 integer weight certificates and 1,523 exhaustive searches. The last group includes new computations for the 297 previously decided cases that needed a search. A clean checkout regenerated the entire [journal](trees.tsv) from the weights. [Results by orbit](fourteen.json)

Hence **at most two** members of any fourteen-cover can fit inside a legal 6 × 6. The other twelve or more must be exceptional. Even before enlargement, the total area, counting multiplicities, is at most $2\cdot36+12\cdot28=408$.

## What remains

The calculation for two maxima splits 14,028 pairs into four symmetry classes. Exact fractional covers and matching weight bounds show that a single weighting on the residual cells cannot exclude any of the four classes. Choosing a heaviest exceptional member gives 400 cases. Seven fail a missing-cell test, 162 fail an integer weight test and 108 more are excluded by exhaustive searches. The **123 remaining marked cases** are listed in [pair-progress.json](pair-progress.json). The branches with one or zero maxima also remain open.

| Shared cells of the two maxima | Physical pairs | Marked cases | Open |
| ---: | ---: | ---: | ---: |
| 0 | 840 | 31 | 10 |
| 1 | 6,048 | 140 | 42 |
| 4 | 3,780 | 125 | 40 |
| 9 | 3,360 | 104 | 31 |

The smallest remaining class has disjoint maxima, with maximum labels 13 and 14. For example, `python3 -B pair_trees.py --case 3 14` starts the search for its first open mark. All remaining weights are supplied. [Fractional optima, integer tests and resumption](two-maximum.md)

## What the overlaps must look like

* **Lean result.** For any cover by at most fourteen rectangles, one cell is hit at least four times or at least two distinct cells are hit three times. No area hypothesis is needed. The [shifted trace inequality](shifted-trace.md) gives further bounds depending on total area.
* **Using the area ceiling of 408.** The [integer profile calculation](skew.md) forces at least five excess pairs. A cell hit $t$ times contributes $\binom{t-1}{2}$ excess pairs when $t\ge1$. Thus if no cell is covered four or more times, at least five distinct cells are covered three times. For a normalized cover with no maxima, the [rectangle indicator calculation](indicator.md) raises five to eight.
* **Upper bounds.** No cell can be hit more than six times. All cells hit at least five times fit in one legal rectangle, and all sixfold hits must share a row or a column. [Cell and pair bounds](multiplicity.md)

## Leaving one cell uncovered

Reaching at least **335** zeros in at most fourteen rectangles requires at least three exceptional members. [Checkpoint 147](../checkpoint-147/README.md) excluded zero and one. The [two-exception computation](two-exceptions.md) checked 715,389 representative placements of an omitted cell. The 68,675 surviving degree profiles were all excluded in 6,151,573 search states.

If there are exactly three exceptions, none can fit inside a maximal rectangle of area 16. The searches cover both [two or three small extensions](two-exceptions.md) and [exactly one small extension](one-small.md). The general question of reaching 335 zeros remains open. Fourteen rectangles can reach [334 zeros](../checkpoint-147/README.md).

## Desk check

On December 11, 2026, the [OpenGoat P NP desk](https://opengoat.com/desk?cause=pnp) was issuing work. Its board listed 1,110 available tasks at 8:08 p.m. Eastern and 971 at 8:33 p.m. The two earlier AG25 offers concerned a different 25 × 30 board. Neither was still available in the second scan. All 971 available titles were present. The refreshed board listed one more open task in its aggregate than in its returned rows. No matching assignment or proof was identified in the available titles, task descriptions and proof summaries. The former GitHub ledger still reflected December 6. No new task was claimed or submitted. [Initial check](desk.json) · [Refresh](desk-refresh.json)

## Reproduction

Use Python 3.12, NumPy, SciPy and a C++20 compiler. Run from this directory. The full search takes time. With `fourteen.py --audit-only` the checker still verifies the direct evidence and the entire input inventory. The default also repeats the searches.

```sh
python3 -B fourteen.py --jobs 3
python3 -B fourteen.py --reference --sample 64
python3 -B pair_trees.py --jobs 2
python3 -B two_maximum.py
python3 -B search_controls.py | diff search-controls.json -
python3 -B multiplicity.py | diff multiplicity.json -
python3 -B skew.py | diff skew.json -
python3 -B indicator.py | diff indicator.json -
python3 -B two_exceptions.py --replay
python3 -B small_pair.py
python3 -B one_small.py
python3 -B trace_proof.py "$upstream"
```

For the last command, set `upstream` to the root of an `open-goat/pequalnp-proofs` checkout at `501dda8586110abcaebe0ea32060309d020bb2ee` with its Lean dependencies installed. Put the Lean 4.36.0 toolchain binaries on the path. The driver builds the three source modules, inspects the printed theorem dependencies and replays the compiled objects with `leanchecker`.
