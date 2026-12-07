# How closely fourteen rectangles can cover the board

The board has 336 zero cells in a 21 × 21 matrix. A legal rectangle is the product of a set of rows and a set of columns containing only zero cells. The unrestricted minimum number of rectangles needed to cover the board remains **14 or 15**. The fork's Lean proof gives the lower bound, and DPS0340's published construction gives the upper bound. [Lower bound](../checkpoint-146/README.md) · [Fifteen-rectangle construction](https://github.com/open-goat/pequalnp-proofs/pull/13338)

## A sharp bound for partial coverage

Call three distinct 6 × 6 rectangles a *covering triple* if all three pass through one row and together cover all sixteen zeros in that row. On this board each covering triple also covers a complete column. There are 96 triples through each row, or 2,016 in total. [Local geometry](../checkpoint-137/README.md)

**If fourteen rectangles contain two distinct covering triples, they can cover at most 334 of the 336 zeros.** The original example attains 334, and it contains six covering triples. The bound includes triples that share a rectangle and allows every other rectangle to have any legal shape. Reaching 335 cells under this condition takes at least fifteen rectangles. The published fifteen-cover reaches all 336. [One-hole decisions and attaining triples](one-hole-pairs.json) · [Fifteen-cover witness](src/Sharp15.lean)

Fix one covering triple by symmetry. The 120 symmetries that preserve it as a set partition the other 2,015 triples into 26 classes. Twenty-three classes have six distinct rectangles between the two triples. Three classes have five. Together they account for all 2,031,120 unordered pairs. For each class, reserve its five or six rectangles and color the uncovered cells with one color per remaining rectangle, allowing one cell to stay uncolored. Two cells conflict if a crossed entry is forbidden. Every set of pairwise compatible cells fits in the rectangle spanned by its rows and columns. The exact searches excluded all 26 classes in 7,917,662,286 states. A fresh public checkout reproduced every decision and count. The coloring algorithm also agreed with direct unions of rectangles in 2,048 tests on small boards. [Classification and replay](triple_pairs.py) · [Coloring search](../checkpoint-136/window.cpp) · [Small-board checks](window_controls.py)

This gives a test for a proposed 335-cell family. A row touched by exactly three rectangles, all 6 × 6, must be fully covered. Three such rectangles through a row cover either all sixteen cells or at most fourteen. Consequently at most one row of the proposed family can have this pattern. The same holds for columns. If both occur, they belong to the same triple.

At the full-coverage target, there are 26 classes of pairs when the triples can share a rectangle. All 26 were excluded in 215,726,576 states. A separate calculation used the two row labels to classify the same pairs, obtaining four same-row classes and 36 different-row classes. Both classifications allowed the remaining rectangles to have any legal shape. These computations independently confirm a consequence of the earlier result that a fourteen-cover has at most three distinct 6 × 6 rectangles. The new one-omission bound also tests families that leave one cell uncovered. [Full-cover decisions](triple-pairs.json) · [Second classification](triple-pair-crosscheck.json) · [Earlier maximum-count result](../checkpoint-142/frontier.md)

A full cover containing even one covering triple needs at least fifteen rectangles. The earlier computations exclude four or more 6 × 6 rectangles in a fourteen-cover. With exactly three, the 2,016 covering triples form a single previously excluded class. The checker reconstructs its 17 marked cases. The published fifteen-cover contains six such triples, as Lean verifies directly on the posted board, so fifteen is attainable under this condition. [Class checker](orbit19.py) · [Class record](orbit19.json) · [Lean verification of the fifteen-cover](src/Sharp15.lean)

## How many rectangles must be exceptional?

Every fourteen-rectangle family reaching **335 cells** must include **at least two rectangles that cannot fit inside any legal 6 × 6 rectangle**. Enlarge the other rectangles to 6 × 6. If there is one exception, enlarge it to an inclusion-maximal rectangle. The 25,067 possible maximal exceptions come in eight shapes up to symmetry. The search tested each shape on the full board and each shape together with one omitted zero. The latter gives 88 cases covering 7,785,120 physical choices of an exception and a cell outside it. Earlier work covers families in which every rectangle fits inside a 6 × 6. [Extension and padding argument](one-exception.md) · [Enumeration and search](one_exception.py) · [Case decisions](one-exception.json) · [Pure 6 × 6 bound](../checkpoint-138/README.md)

Thirteen 6 × 6 rectangles and a single exception can cover at least 330 cells. This example retains thirteen rectangles from the published fifteen-maximum family. For fourteen rectangles with at most one exception, the best possible coverage is therefore between 330 and 334. [Witnesses](one-exception-witnesses.json) · [Subset replay](restricted_witnesses.py)

## Three inequivalent examples covering 334 cells

| Number of 6 × 6 rectangles | Missing cells, with indices starting at zero |
| ---: | --- |
| 7 | (6, 18) and (13, 10) |
| 8 | (11, 13) and (14, 11) |
| 9 | (6, 18) and (13, 10) |

Each family contains fourteen distinct legal rectangles. An exchange of rows and columns also preserves the number of 6 × 6 members, so these counts distinguish all three families under every board symmetry. Lean verified the members, coverage and missing cells for every example. The example with seven 6 × 6 members comes from two replacements in the original family. The example with eight comes from six replacements. [Lean witnesses](src/NearSeeds.lean) · [Mask replay](near_seeds.py) · [Eight-maximum example](eight-maximum-seed.json)

The examples with seven, eight and nine maximum rectangles contain four, five and six covering triples respectively. All three therefore attain the 334 bound above. [Witness triples](witnesses.py)

The search also classified every family of inclusion-maximal rectangles that covers at least 334 cells and retains nine or more rectangles from the original example. There are exactly four such families. They form two symmetry classes. Changing either original hole at this level of coverage requires at least five replacements, and five suffice. [Classification and coordinates](neighborhood.md) · [Search receipts](neighborhood.json)

## Another symmetry class excluded at size fourteen

A hypothetical full 14-cover with exactly three maximum rectangles has a marked case determined by its three maxima and a heaviest exceptional companion. The class represented by maximum labels 1, 2 and 5 had 20 open marks. Excluding all twenty took 3,526,743 search nodes. This exhausts its 231 marks and accounts for 20,160 physical triples. Ten of twenty triple classes are now complete, representing 141,176 physical triples. Across all twenty, 5,637 of 6,863 marks have been excluded and 1,226 remain. This count concerns families with exactly three maxima. The search for an unrestricted 14-cover remains open. [New trees](new-trees.tsv) · [Running totals](fourteen.json) · [Replay](fourteen.py)

## Smaller formal reductions

Two standalone Lean files give equivalent formulations of the thirteen-rectangle question. The first assigns each row a subset of thirteen labels. For every zero, a label used in its row must be absent from the rows containing a one in that column. The proof converts covers to assignments and assignments back to covers. The second shows that every legal rectangle lies in a maximal rectangle obtained by taking common neighbors twice from at most six rows or five columns. It also proves completeness after cyclic shifts. An independent enumeration reconstructed all 25,235 nonempty maximal rectangles from 110,056 starting sets and matched the upstream catalog. These results provide ingredients for shortening the modular lower-bound proof. [Row signatures](src/PortableRows.lean) · [Maximal rectangles](src/PortableGeometry.lean) · [Comparison with the posted statement](src/MatchesCard.lean) · [Enumeration](catalog.py)

## Desk status

On December 6, the four earlier rectangle cards were absent from the desk's open, checked and withdrawn lists. The hub had paused assignment issuance because its pull-request feed was stale. All three earlier Heawood reductions were marked moot. The checked proofs still give the bounds 13 through 15 upstream. The six tracked proof paths had the same contents or absence as at Checkpoint 146. The work here continues on the Perseus Abbot fork. [Desk evidence](desk.json) · [Live hub](https://pequalnp.com/desk/status)

## Reproduction

Run these commands from this directory using Python 3, NumPy, a C++20 compiler and Lean 4.36.0. Set `upstream` to a checkout of `open-goat/pequalnp-proofs` at `501dda8586110abcaebe0ea32060309d020bb2ee` with its Lean dependencies installed. Put the pinned toolchain's binaries on your path.

```sh
python3 -B triple_pairs.py --one-hole
python3 -B window_controls.py
python3 -B one_exception.py --replay
python3 -B fourteen.py --jobs 2
python3 -B triple_pairs.py
python3 -B triple_pairs.py --cross-check
python3 -B orbit19.py
python3 -B near_seeds.py
python3 -B witnesses.py
python3 -B restricted_witnesses.py
python3 -B neighborhood.py --check neighborhood.json
python3 -B catalog.py "$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B proofs.py "$upstream"
```

All twenty new full-cover decisions were generated. Three were repeated from a clean solver build and their complete search counters matched. The five Lean modules were rebuilt from public sources and replayed by Lean’s object checker. The two exhaustive upper bounds at 335 use numerical searches. [Verification record](verification.json)
