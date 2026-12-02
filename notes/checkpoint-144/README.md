# Nine maximum rectangles in a hypothetical thirteen-cover

Checkpoint 144 advances the Lean reduction for the 21 × 21 matrix on desk card L-meta-9345. If thirteen all-zero rectangles cover its 336 zero entries, the cover can be enlarged and normalized to use nine distinct 6 × 6 rectangles and at most four further legal rectangles. Checkpoint 143 supplied eight distinct maximum rectangles. The remaining lower-bound cases have nine through thirteen maximum rectangles after normalization. [Lean statement](src/ReductionNine.lean) · [Previous reduction](../checkpoint-143/src/ReductionEight.lean)

The desk lists the construction and lower-bound cards at sizes thirteen and fourteen as open. Its posted proofs establish a minimum between thirteen and fifteen. The earlier exhaustive computations place it between fourteen and fifteen. [Desk check](desk.json) · [Upstream comparison at the start of this checkpoint](desk-changes.json) · [Thirteen-rectangle computation](../checkpoint-142/weight-search.json)

## Ruling out eight maximum rectangles

Fix four of the eight maxima. Board symmetries give 235 distinct starting configurations. Put nonnegative integer weights on zero cells outside these four rectangles. Let $W$ be the total weight, $C$ the greatest load on an exceptional rectangle, and $L(h)$ the load on a maximum rectangle $h$. A rectangle is exceptional if it is contained in no legal 6 × 6 rectangle.

If four more maxima and five exceptional rectangles complete the cover, the heaviest of the four new maxima, $h$, must satisfy $W\le 5C+4L(h)$. For each of its three partners $x$, the same supply bound gives

$$\max(0,W-5C-3L(h))\le L(x)\le L(h).$$

The first inequality on $h$ rules out all 168 choices for each of 124 starting configurations. Across the other 111 configurations it leaves 2,221 possible choices of $h$. For each of these, take a second weighting on the same uncovered board. If $U$ bounds the second weight of every maximum in the partner interval, a cover requires $W'\le 5C'+L'(h)+3U$. The 748 second weightings supply a strict reverse inequality for every surviving choice. In 1,828 of these choices, the largest second weight among all 168 maxima would be too large to prove the inequality. [Cover argument](src/EightRule.lean) · [Symmetry reduction](src/EightFinish.lean)

The integer checker reconstructs the 168 maximum rectangles and 25,067 maximal exceptional rectangles from the pinned matrix. It checks 24,640,861 exceptional capacities across the 983 weightings and all 39,480 choices of starting configuration and heaviest label. The smallest strict margin is one in both stages. Separate controls introduce a boundary equality in each stage and remove a required mark. All three inputs are rejected. [Weight vectors](eight-weights.json.gz) · [Checker and source generator](eight.py) · [Counts and generated-source hashes](eight.json)

For the Lean calculation, each maximum load occupies the low 31 bits of a 32-bit digit. The spare bit allows one comparison per digit without carry. The interval lemma proves that the finite check bounds each eligible partner, including both endpoints. The proof also checks the packed rows against the loads calculated on the board. [Interval proof](src/PackedBounds.lean) · [Row checks](src/LoadRow.lean.in) · [Case checks](src/EightRoutes.lean.in)

## Fourteen rectangles

After fixing three maximum rectangles, mark a heaviest exceptional rectangle and test the remaining ten slots. This checkpoint adds 161 exhaustively searched marks and 1,405,871 search nodes. Each new mark was unresolved in Checkpoint 143. The new decisions complete triple orbits 14, 17. Across all twenty orbits, 5,593 of 6,863 marked cases are excluded and 1,270 remain. The 8 completely excluded orbits account for 90,776 physical triples. [New tree decisions](new-trees.tsv) · [Per-orbit counts](fourteen.json) · [Previous search and definitions](../checkpoint-142/frontier.md)

Run `python3 -B fourteen.py --jobs 2` with NumPy, SciPy and a C++20 compiler. The replay reconstructs all twenty triple orbits and the earlier marked-case inventory, rebuilds the search program, runs its three controls and compares each new search result and node count with the saved row. [Replay driver](fourteen.py)

Clean public checkouts rebuilt all thirteen new Lean modules and audited 23 declarations. Nine modules had identical sources across the two proof revisions. Each compiled object is recorded against the public revision that produced it. The 43 inherited proof objects, source files and audit logs matched the previous receipts. A separate clean checkout regenerated the tables and replayed every new size-fourteen tree. [Verification record](verification.json)

## Reproduction

Use the upstream checkout at `501dda8586110abcaebe0ea32060309d020bb2ee`, Lean 4.36.0 and Python with NumPy. Run from this chapter directory.

```sh
upstream=/path/to/pequalnp-proofs
matrix="$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B eight.py "$matrix" --generate /tmp/checkpoint144-tables
python3 -B proofs.py "$upstream" --build /tmp/checkpoint144-lean --jobs 2
```

The full build generates nine table modules, adds four handwritten proof modules and rebuilds the 43 inherited modules. [Build driver](proofs.py)
