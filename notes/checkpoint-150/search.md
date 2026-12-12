# How the searches cover all required choices

All searches concern the 336 zeros of the 21 × 21 board. Rectangles are enlarged as in the [overview](README.md). Maxima and exceptions have separate lists of IDs, each ordered by the pair of row and column masks starting at zero. A mark is a distinguished heaviest companion under specified weights, up to the symmetries fixing the initial rectangles. Several marks can describe a single cover.

## The last ten cases with exactly two maxima

[Checkpoint 148](../checkpoint-148/two-maximum.md) gives the four orbits of pairs and 400 cases. The [Checkpoint 149 inventory](../checkpoint-149/pair-progress.json) leaves five cases each in classes 0 and 2. [The driver](pair.py) reconstructs this inventory and requires that the ten inputs exhaust the residual set exactly.

Use the [original invariant weights](../checkpoint-148/marked-search.md) to select a heaviest exception $e$ of load $L$ from twelve slots. Write $W$ for the demand outside the maxima. Each of the eleven other members has original load at most $L$ and must supply at least $W-11L$ outside $e$. These two tests give the initial pool. A replacement weighting applies only to residual cells and never changes the initial choice of heaviest member.

**Equal loads.** Suppose a case with representative $f$ and the same pair and original load as $e$ is already excluded. No member of the orbit of $f$ can occur in a completion for $e$. Otherwise it too is a heaviest member, and moving it to $f$ gives a cover in the excluded case. The [input file](pair-inputs.json) and [journal](pairs.tsv) follow proof order. The driver verifies the equalities, orbit membership, and that each dependency was closed earlier, including the inherited exclusions of class 0 mark 7330 and class 2 mark 1890. Computations can run in parallel because the conclusion is used only after all dependencies pass.

**Fixed cell.** For class 0 mark 7323 and class 2 mark 11275, the driver checks an involution of the board preserving the unordered pair, mark, residual cells and entire initial pool, and fixing a specified uncovered cell. At the first branching step consider members covering that cell. For each orbit of size two try the smaller ID, allowing its mate in the same branch. Remove both before the next branch. A fixed member is tried once.

To see completeness, take a hypothetical completion and its image under the involution. Every member of both completions survives all necessary preliminary filters, even if the replacement weighting is asymmetric. Of the trial orbits used by the completion choose the earliest. One of the two completions uses its representative, and neither uses any earlier trial orbit. Thus ordinary filtering before this split is harmless. No further symmetry assumption is imposed on recursive calls.

**Recursive search.** Class 0 mark 4787 uses the [previous 60-sweep engine](../checkpoint-149/solver.py). The [extended engine](search.cpp) also tries branching by weight at ten remaining slots. With demand $D$ and $k$ slots every solution uses a candidate of weight at least $D/k$ and a candidate covering a least-supported cell. Either list suffices, so use the shorter one where enabled. An ordinary child retires earlier trials, retaining all untried possibilities. The [integer reweighting](../checkpoint-149/reweight.inc) recomputes capacity on the live pool before accepting new weights. See the [previous algorithm](../checkpoint-149/README.md) for the capacity tests. The fixed-cell split takes place at eleven slots, before weight branching is enabled for this branch.

## One maximum

The [first-mark computation](single.md) leaves sixteen cases after five direct exclusions. The [driver](companions.py) reconstructs the initial pool after each mark $e$ with thirteen slots in place of twelve. The extended engine now allows twelve slots after fixing $e$, with reweighting and weight branching also available at eleven.

* Marks 6, 14, 29, 128, 140, 143, 431 and 1470 fail ordinary search.
* Marks 116, 124 and 1264 fail after a further split by symmetry.
* For 127, 144, 151, 1265 and 2392 the [same journal](companions.tsv) proves only a restricted exclusion. The full cases require the further analysis below.

For the symmetry split, fix maximum 0 and $e$. The remaining twelve members must cover cells with nonnegative secondary weights $v$ of total $D$. Their candidate pool is closed under the group fixing both chosen members. The driver checks the orbits and equal loads. Some member must supply at least $D/12$. Order eligible orbits by decreasing secondary load, breaking ties by increasing representative ID. In [each trial](orbits.cpp) choose the minimum ID of its orbit, remove all earlier orbits, keep the other members of this orbit and all later candidates, and search the eleven remaining slots. The same rule applies when replaying one trial in isolation. Moving a member of the earliest occupied orbit of a completion to its representative preserves the pool and cannot introduce an earlier orbit. This proves completeness.

### Increasing the threshold

In the five restricted cases, first suppose every remaining member has secondary weight strictly below $4D/45$. Remove the others, keep the same residual cells and use [new integer weights](restricted.json) to search this restricted pool by the orbit procedure. This proves that at least one remaining member must attain $4D/45$ under the original secondary weights. It reduces 7,808 possible trial orbits to [2,332](companions.json). Only the distinguished choice is subject to the higher threshold. Lighter members are still allowed elsewhere in a completion.

| First mark | At least $D/12$ | At least $4D/45$ | Further trials excluded | Remaining |
| ---: | ---: | ---: | ---: | ---: |
| 127 | 1,763 | 352 | 352 | 0 |
| 144 | 2,425 | 796 | 87 | 709 |
| 151 | 2,376 | 758 | 85 | 673 |
| 1265 | 872 | 282 | 23 | 259 |
| 2392 | 372 | 144 | 9 | 135 |
| Total | 7,808 | 2,332 | 556 | 1,776 |

[The full search for 127](refine.py) rejects all [352 representatives](mark-127.tsv). For the other four marks, [the threshold check](remaining.py) rejects all [204 trials](threshold.tsv) with $4D/45\le v(j)<5D/56$. Thus a heaviest remaining member in any completion must attain $5D/56$. The [final list](remaining.json) consists of prefixes of the ordered lists in the intermediate inventory. Every remaining first mark has shape 4 × 7 or its transpose.

## Evidence and limits

Each search record ends with the node count and three diagnostic counters. [The controls](tests.py) include six basic checks, 480 marked cases compared with direct union search and 24 grouped tests. The [results](tests.json) include examples with and without a cover. The [replay record](verification.json) reports fresh GitHub checkouts and hashes for all four regenerated journals. Matching counters verify reproducibility with the recorded compiler. Equal-load ordering in the C++ standard library can affect counters on other platforms. The search exclusions depend on the algorithms and their implementations. Only the separate [threshold theorem](threshold.md) is formalized in Lean here.
