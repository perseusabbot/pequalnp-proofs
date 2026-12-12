# Local restrictions on a cover

For any legal cover of the 21 × 21 board, **at least eight rectangles miss a prescribed zero**. A fourteen-cover therefore cannot hit a cell more than six times. This proof works directly on the original list of rectangles, including repetitions. It has no hypotheses about maximality, shapes, or the number of 6 × 6 members.

For two distinct zeros $x=(r,c)$ and $y=(s,d)$, the crossed entries are $(r,d)$ and $(s,c)$. A forbidden entry is a one in the original matrix. Count each rectangle that hits either zero once, even if it hits both.

| Pair type | Positions missing both, at least | Positions hitting either in a fourteen-cover, at most |
| --- | ---: | ---: |
| Same row or same column | 5 | 9 |
| Different axes, both crosses legal | 6 | 8 |
| Exactly one forbidden cross | 6 | 8 |
| Both crosses forbidden | 4 | 10 |

When a cross is forbidden, the two sets of positions are disjoint. **With exactly one forbidden cross the two multiplicities sum to at most eight.** In particular, if one cell is hit six times, the other is hit at most twice. This improves the earlier upper bound of nine in that case. With both crosses forbidden, [Checkpoint 148's numerical result](../checkpoint-148/multiplicity.md) still gives the stronger bound of nine using the reduction to at most two maxima.

## The local problem

Two zeros can lie in a common legal rectangle exactly when both crosses are legal. Call them incompatible otherwise. For prescribed cells $x,y$, take all zeros incompatible with both. Every rectangle covering any such zero must miss both $x$ and $y$. The same construction with $x=y$ gives the single-cell bound.

A proper coloring of the incompatibility graph of these zeros gives a cover of this restricted set. For each color use the product of all rows and columns appearing in that color. Each crossed entry is legal by pairwise compatibility, so the whole product is legal. Conversely, any covering family gives a coloring by assigning each zero a rectangle containing it.

The table lists representatives with $x=(0,1)$, using zero-based coordinates. The Lean lower bounds need only the listed subsets. The independent [Python check](local_examples.py) colors the full restricted sets and checks explicit covers of them with the stated numbers of rectangles. These are exact minima for the restricted problems. They do not assert that the corresponding multiplicities can be attained in a cover of the full board.

| Second cell | Common conflicts | Used in Lean | Minimum on common conflicts |
| --- | ---: | ---: | ---: |
| (0, 1) | 140 | 120 | 8 |
| (0, 2) | 92 | 14 | 5 |
| (1, 2) | 53 | 33 | 6 |
| (17, 0) | 49 | 6 | 4 |
| (3, 4) | 57 | 31 | 6 |
| (8, 2) | 56 | 35 | 6 |

## How Lean checks the proof

* [Pivot.lean](src/Pivot.lean) associates each available rectangle with a bit mask of sites it might cover. A certificate chooses a site, then considers every distinct mask containing it. If that rectangle covers the site, intersect its mask with the sites compatible with the chosen one. Equal masks can be exchanged by permuting the supporting rectangles. A terminal node succeeds only when no mask contains the selected site. The theorem `lower` proves soundness for any nonempty collection of sites. It also handles covers shorter than the given number by padding with repeated members.
* [Board.lean](src/Board.lean) defines the original 21 incidence masks and proves how a certificate on common conflicts bounds the number of positions missing the distinguished cells. [PairData.lean](src/PairData.lean) and [PeakData.lean](src/PeakData.lean) supply the finite site sets, compatibility masks and pivot trees. The kernel checks legality, conflicts with the distinguished cells, inclusion of every compatible pair in the masks and every branch of each refutation.
* [Motions.lean](src/Motions.lean) gives two pairs of forward and reverse maps for each of the two reduction stages. Lean checks preservation of the matrix and the inverse identities. Each stage uses a table of decreasing integer distances, stored in four-bit fields. The first stage takes a zero to (0, 1). The second fixes that zero while taking the other one to one of the five distinct representatives. The induction proofs transport the checked certificates back to the requested cells.
* [PairBounds.lean](src/PairBounds.lean) proves `pairBound` and `oneForbidden`. [PeakBound.lean](src/PeakBound.lean) proves `singleBound`, `fourteenAtMostSix` and `sixLimitsNeighbor`. The Lean proof uses only these seven source files and mathlib. The separate numerical search for a fourteen-cover is unnecessary for these statements.

With the pinned Lean 4.36.0 toolchain on the path and the upstream repository root in `upstream`, run the following from this directory. The Lean driver compiles in a temporary directory, checks the printed axioms and runs `leanchecker` on each module.

```sh
python3 -B local_proof.py "$upstream" | diff local-proof.json -
python3 -B local_examples.py | diff local-examples.json -
```

[Lean verification record](local-proof.json) · [Restricted cover checks](local-examples.json)
