# Ten maximum rectangles in a hypothetical thirteen-cover

For the 21 × 21 matrix on desk card L-meta-9345, any cover of its 336 zero cells by at most thirteen legal rectangles can be normalized to contain ten distinct 6 × 6 rectangles and at most three other legal rectangles. This raises the previous minimum of nine. The remaining cases for the formal lower bound have ten through thirteen maximum rectangles. [Lean statement](src/ReductionTen.lean) · [Previous reduction](../checkpoint-144/src/ReductionNine.lean)

The desk lists the construction and lower-bound cards at sizes thirteen and fourteen as open. Its merged proofs give a minimum between thirteen and fifteen. The earlier exhaustive computations put the minimum between fourteen and fifteen. [Live desk](https://data.pequalnp.com/data/desk/gaps.json) · [Recorded check](desk.json) · [Computational lower bound](../checkpoint-142/weight-search.json)

Across 246 upstream commits since the previous checkpoint’s desk check, the six rectangle files kept their previous status and contents. The thirteen-rectangle construction card showed zero holders at the first check and one at the final check. All four cards remained open. [Desk comparison](desk.json)

## Choosing the starting quartet

A hypothetical cover with nine maxima and at most four exceptional rectangles contains a quartet of maxima. The established board symmetries take it to one of 235 representatives. Choose the least representative index among all ways such a cover could occur. If another maximum label in that cover gives a quartet with a lower index, the symmetry transports the whole cover to that index. The lower index contradicts minimality. An exceptional rectangle is one contained in no legal 6 × 6 rectangle. [Descent proof](src/QuartetDescent.lean)

The packet supplies 21,210 explicit symmetry words. For each word the checker moves the four starting labels and one proposed label, verifies that the image contains the four labels of the destination and checks the strict decrease. This removes those choices whenever a cover is considered at its least index. [Symmetry packet](quartet-moves.json.gz) · [Lean checks](src/MoveBase.lean.in)

## Weights on the five remaining maxima

Put nonnegative integer weights on zero cells outside the quartet. Write $W$ for total weight, $C$ for the greatest weight of a maximal exceptional rectangle, and $L(h)$ for the load on maximum rectangle $h$. If a cover exists and $h$ is heaviest among its at most five remaining maxima, then $W\le4C+5L(h)$. Each other maximum $x$ in the cover satisfies

$$\max(0,W-4C-4L(h))\le L(x)\le L(h).$$

Of the 39,480 quartet and label choices, the symmetry words remove 21,210. The first weight inequality excludes another 17,718. The remaining 552 choices occur in 28 of the 235 quartets. A second weight supported outside the same quartet bounds each eligible partner by $U$. Its mass is strictly greater than $4C'+L'(h)+4U$. The 157 second weights exclude all 552 choices, including ties for heaviest. [Weight argument](src/FivePartners.lean) · [Finite cases](src/NineWeights.lean.in)

The checker reconstructs the 168 maximum rectangles and 25,067 maximal exceptional rectangles from the pinned matrix. It computes each weight and capacity directly. It also rejects an invalid symmetry word, a move that fails to decrease the index, and equality at each weight threshold. [Weight packet](nine-weights.json.gz) · [Integer checker](nine.py) · [Counts and source hashes](nine.json)

## The four remaining maximum counts

The same 392 weights also bound the sum of the loads on distinct eligible maxima. For a threshold $d$ and at most $q$ additional labels, their total load is at most

$$qd+\sum_{h\text{ eligible}}\max(0,L(h)-d).$$

Taking $d$ to be the $q$-th largest eligible load gives the sum of the largest $q$ loads. A quartet index is ruled out as the least index whenever this sum plus the exceptional capacity budget falls short of the total weight. With 235 starting indices at each count, the surviving indices are as follows. [Distinct-load bound](src/DistinctLoads.lean) · [Kernel checks](src/HigherQuartets.lean.in) · [Lists of surviving indices](higher.json)

| Maximum rectangles | Exceptional budget | Least quartet indices remaining |
| ---: | ---: | ---: |
| 10 | 3 | 81 |
| 11 | 2 | 90 |
| 12 | 1 | 92 |
| 13 | 0 | 94 |

A cover could have many starting quartets. The counts describe its least possible representative under the verified symmetries. An index that survives still needs a proof of exclusion or a cover.

## Fourteen rectangles

For a cover with exactly three maxima, their symmetry class and the heaviest exceptional rectangle determine a marked case. All 24 previously outstanding marks in the class represented by maximum labels 0, 1 and 3 have been excluded across 817,210 search nodes. This completes all 287 marks in a class representing 30,240 physical triples. Nine of the twenty triple classes are now complete, representing 121,016 triples. In all, 5,617 of the 6,863 marked cases have been excluded and 1,246 remain. The replay reconstructs the class, runs three controls and compares every search counter. [New trees](new-trees.tsv) · [Replay](fourteen.py) · [Per-class counts](fourteen.json)

Clean public checkouts produced fifteen new Lean modules. All 21 printed declarations passed the standard axiom audit. The 56 inherited source files, compiled objects and declaration logs matched the previous checkpoints. Public numerical replays regenerated the integer and quartet certificates and reproduced every new size-fourteen tree, including its node counts. [Verification record](verification.json)

## Reproduction

Use upstream commit `501dda8586110abcaebe0ea32060309d020bb2ee`, Lean 4.36.0 a C++20 compiler and Python with NumPy. From this directory, run

```sh
upstream=/path/to/pequalnp-proofs
matrix="$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B nine.py "$matrix" --generate /tmp/checkpoint145-tables
python3 -B higher.py "$matrix" --generate /tmp/checkpoint145-tables
python3 -B fourteen.py --jobs 2
python3 -B proofs.py "$upstream" --build /tmp/checkpoint145-lean --jobs 2
```

The full build checks the 56 inherited modules and fifteen new modules. [Build driver](proofs.py)
