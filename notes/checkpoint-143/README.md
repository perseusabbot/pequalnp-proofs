# Checkpoint 143

A cover of the 336 zero cells by at most thirteen legal rectangles exists exactly when eight distinct legal 6×6 rectangles and at most five other legal rectangles cover the board. Lean proves this for the desk's list representation, including repeated and nonmaximal rectangles in the original list. Checkpoint 142 had reduced the question to seven distinct maxima and six companions. The new theorem eliminates that seven-maximum case. [Desk reduction](src/ReductionEight.lean) · [Seven-maximum theorem](src/SevenFinish.lean)

The computational bounds for the minimum cover remain 14–15. The desk's checked bounds remain 13–15. The size-13 lower-bound card L-meta-9345 is open. The formal work left on that card concerns normalized families with eight through thirteen maxima. At exactly eight, the earlier numerical search visited 9,789 nodes and used seven additional terminal families. [Desk record](desk.json) · [Earlier search counts](../checkpoint-142/weight-search.json)

## How the seven-maximum proof works

Fix four maxima and use the previously verified board symmetries to put them in one of 235 positions. Give each zero cell a nonnegative integer weight and put zero weight on the four fixed rectangles. Write $W$ for the total weight, $C$ for the greatest weight of any exceptional rectangle, and $L(h)$ for the weight on maximum rectangle $h$. An exceptional rectangle is a legal rectangle contained in no legal 6×6 rectangle.

Suppose maxima $x,y,z$ and six exceptional rectangles complete the cover. If $h$ is the heaviest of $x,y,z$, they must satisfy $W\leq 6C+3L(h)$. A strict reverse inequality for every choice of $h$ settles 211 of the 235 quartets immediately. For the other 24 quartets, 686 choices of $h$ survive. [General weight bound](src/SevenRule.lean) · [First weights](src/SevenParent.lean)

For each surviving choice, take a second weighting supported outside the same quartet. Let $M'$ bound the weight of any maximum for the second weighting. A cover would require $W'\leq 6C'+L'(h)+2M'$. The 242 second weightings give strict reverse inequalities for all 686 choices. Several marked rectangles can share a weighting. The proof checks all 39,480 quartet–label combinations, including boundary equalities. No enumeration of seven-element subsets is needed in this step. [Second weights](src/SevenChild.lean) · [Case check](src/SevenRoutes.lean)

The numerical certificates come from linear programs on the uncovered cells. To find a second weighting for a group of marks, give each exceptional rectangle capacity one and bound the largest maximum load and the largest load among those marks separately. Maximize the total weight less twice the first bound and once the second. Split a group when necessary. Round successful weights to integers and verify their actual capacities on the board. The independent checker reconstructs all 25,067 maximal exceptional rectangles, compares all 168 maximum loads, and regenerates the Lean data. It also tests the strict inequalities against inputs set exactly at equality. [Integer packet](seven-weights.json.gz) · [Checker](seven.py) · [Counts](seven.json)

## Three maximum rectangles at size fourteen

The recovered search journals exclude 5,432 of the 6,863 marked cases, up from 228. Six complete triple orbits are excluded, representing 30,296 choices of three distinct maxima. Their indices are 2, 4, 11, 15, 18 and 19. The other fourteen triple orbits have 1,431 marked cases left among them. The earlier computational exclusion of any fourteen-cover with four or more maxima still applies. [Orbit counts](three.json) · [Previous size-14 result](../checkpoint-142/frontier.md)

Two implementations check all 5,185 integer weight certificates and 155 cell or area obstructions. Those certificates settle orbits 2 and 18 in full. There are 522 saved tree decisions, of which 92 contribute cases outside that certificate set. The fresh tree replay checks 8 of these decisions across 22,024 nodes. It covers all the necessary trees in orbits 4 and 15 and one additional case in each of orbits 6, 11 and 19. [C++ cross-check](three-check.json) · [Tree replay](tree-replay.json) · [Resumable decisions](three.tsv)

A fresh public checkout rebuilt all six new Lean modules and audited ten declarations. The build matched the 37 inherited proof objects to Checkpoint 142’s public-source receipts and the pinned compiler. The complete replay command rebuilds all 43 modules. [Verification record](verification.json)

## Reproduction

Run from this directory with Python, NumPy, SciPy, a C++20 compiler and the upstream Lean 4.36.0 checkout at `501dda8586110abcaebe0ea32060309d020bb2ee`.

```sh
upstream=/path/to/pequalnp-proofs
matrix="$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B seven.py "$matrix"
python3 -B proofs.py "$upstream" --build /tmp/checkpoint143-lean --jobs 2
python3 -B ../checkpoint-142/frontier.py audit --journal three.tsv --dual three-dual.json.gz --output /tmp/checkpoint143-three.json
cmp three.json /tmp/checkpoint143-three.json
python3 -B triples.py
python3 -B trees.py
```

To replay every saved search tree, run `python3 -B ../checkpoint-142/frontier.py replay --journal three.tsv`. For new decisions, copy the journal and supply the writable copy to the previous chapter's search driver. [Search driver and options](../checkpoint-142/frontier.md)
