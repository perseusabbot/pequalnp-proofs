# How closely fourteen rectangles can cover the board

The board has 336 zero cells in a 21 × 21 matrix. A legal rectangle is the product of a set of rows and a set of columns containing only zero cells. The unrestricted minimum number of rectangles needed to cover the board remains **14 or 15**. The fork's Lean proof gives the lower bound, and DPS0340's published construction gives the upper bound. [Lower bound](../checkpoint-146/README.md) · [Fifteen-rectangle construction](https://github.com/open-goat/pequalnp-proofs/pull/13338)

## A sharp bound for partial coverage

Call three distinct 6 × 6 rectangles a *covering triple* if all three pass through one row and together cover all sixteen zeros in that row. On this board each covering triple also covers a complete column. There are 96 triples through each row, or 2,016 in total. [Local geometry](../checkpoint-137/README.md)

With fourteen rectangles, a family containing two covering triples that have no rectangle in common can cover **at most 334 cells**. The original 334-cell example attains the bound and contains six covering triples. Disjointness here refers to the selected rectangles. The cells in different triples can overlap. All the other rectangles in the family can have any legal shape. [One-hole decisions and attaining triples](one-hole-disjoint.json)

To test for 335 cells, fix one triple by a symmetry. The board has 241,920 symmetries, of which 120 preserve the fixed triple as a set. The second triple can be chosen in 1,910 disjoint ways, falling into 23 classes under these 120 symmetries. These classes account for all 1,925,280 unordered disjoint pairs on the board. For each class we reserved its six rectangles and colored the residual cells with at most eight colors, allowing one cell to go uncolored. Two cells conflict if at least one of their crossed entries is forbidden. Every independent color class fits in the rectangle spanned by its rows and columns. The exhaustive searches rejected all 23 classes in 116,938,959 states. [Classification and replay](triple_pairs.py) · [Exact coloring algorithm](../checkpoint-136/window.cpp)

At the full-coverage target, there are 26 classes of pairs when the triples can share a rectangle. All 26 were excluded in 215,726,576 states. A separate calculation used the two row labels to classify the same pairs, obtaining four same-row classes and 36 different-row classes. Both classifications allowed the remaining rectangles to have any legal shape. These computations independently confirm a consequence of the earlier result that a fourteen-cover has at most three distinct 6 × 6 rectangles. The new one-omission bound also tests families that leave one cell uncovered. [Full-cover decisions](triple-pairs.json) · [Second classification](triple-pair-crosscheck.json) · [Earlier maximum-count result](../checkpoint-142/frontier.md)

A full cover containing even one covering triple needs at least fifteen rectangles. The earlier computations exclude four or more 6 × 6 rectangles in a fourteen-cover. With exactly three, the 2,016 covering triples form a single previously excluded class. The checker reconstructs its 17 marked cases. The published fifteen-cover contains six such triples, as Lean verifies directly on the posted board, so fifteen is attainable under this condition. [Class checker](orbit19.py) · [Class record](orbit19.json) · [Lean verification of the fifteen-cover](src/Sharp15.lean)

## Three inequivalent examples covering 334 cells

| Number of 6 × 6 rectangles | Missing cells, with indices starting at zero |
| ---: | --- |
| 7 | (6, 18) and (13, 10) |
| 8 | (11, 13) and (14, 11) |
| 9 | (6, 18) and (13, 10) |

Each family contains fourteen distinct legal rectangles. An exchange of rows and columns also preserves the number of 6 × 6 members, so these counts distinguish all three families under every board symmetry. Lean verified the members, coverage and missing cells for every example. The example with seven 6 × 6 members comes from two replacements in the original family. The example with eight comes from six replacements. [Lean witnesses](src/NearSeeds.lean) · [Mask replay](near_seeds.py) · [Eight-maximum example](eight-maximum-seed.json)

The search also classified every family of inclusion-maximal rectangles that covers at least 334 cells and retains nine or more rectangles from the original example. There are exactly four such families. They form two symmetry classes. Changing either original hole at this level of coverage requires at least five replacements, and five suffice. [Classification and coordinates](neighborhood.md) · [Search receipts](neighborhood.json)

## Smaller formal reductions

Two standalone Lean files give equivalent formulations of the thirteen-rectangle question. The first assigns each row a subset of thirteen labels. For every zero, a label used in its row must be absent from the rows containing a one in that column. The proof converts covers to assignments and assignments back to covers. The second shows that every legal rectangle lies in a maximal rectangle obtained by taking common neighbors twice from at most six rows or five columns. It also proves completeness after cyclic shifts. An independent enumeration reconstructed all 25,235 nonempty maximal rectangles from 110,056 starting sets and matched the upstream catalog. These results provide ingredients for shortening the modular lower-bound proof. [Row signatures](src/PortableRows.lean) · [Maximal rectangles](src/PortableGeometry.lean) · [Comparison with the posted statement](src/MatchesCard.lean) · [Enumeration](catalog.py)

## Desk status

On December 6, the four earlier rectangle cards were absent from the desk's open, checked and withdrawn lists. The hub had paused assignment issuance because its pull-request feed was stale. All three earlier Heawood reductions were marked moot. The checked proofs still give the bounds 13 through 15 upstream. The six tracked proof paths had the same contents or absence as at Checkpoint 146. The work here continues on the Perseus Abbot fork. [Desk evidence](desk.json) · [Live hub](https://pequalnp.com/desk/status)

## Reproduction

Run these commands from this directory using Python 3, NumPy, a C++20 compiler and Lean 4.36.0. Set `upstream` to a checkout of `open-goat/pequalnp-proofs` at `501dda8586110abcaebe0ea32060309d020bb2ee` with its Lean dependencies installed. Put the pinned toolchain's binaries on your path.

```sh
python3 -B triple_pairs.py --one-hole --disjoint-only
python3 -B triple_pairs.py
python3 -B triple_pairs.py --cross-check
python3 -B orbit19.py
python3 -B near_seeds.py
python3 -B neighborhood.py --check neighborhood.json
python3 -B catalog.py "$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B proofs.py "$upstream"
```
