# At least fourteen rectangles are needed

The 336 zero cells of the desk's 21 × 21 matrix require at least fourteen all-zero rectangles. This chapter supplies a modular Lean proof of the exact statement of L-meta-9345. Lean combines this result with the existing cover of size fifteen and proves that an optimal cover has size fourteen or fifteen. [Final theorem](src/RectangleLowerBound.lean) · [Posted statement](card.json) · [Optimal cover theorem](src/RectangleMinimum.lean) · [Fifteen-rectangle cover](https://github.com/open-goat/pequalnp-proofs/pull/13338)

## Closing the last four maximum counts

A hypothetical cover by thirteen rectangles can be normalized to have at least ten distinct maximum 6 × 6 rectangles. Choose four maxima and put them into one of the board's 235 symmetry classes. Among all possible starting quartets, choose one with the least index. The previous checkpoint used board symmetries and integer weights to restrict that index at each maximum count. [Previous reduction](../checkpoint-145/README.md)

| Maximum rectangles | Exceptional rectangles available | Starting quartets left by Checkpoint 145 | Choices requiring a second weight | Second weights |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 3 | 81 | 643 | 218 |
| 11 | 2 | 90 | 592 | 205 |
| 12 | 1 | 92 | 430 | 140 |
| 13 | 0 | 94 | 185 | 56 |

For each surviving quartet, put nonnegative integer weights on zero cells outside its four rectangles. Let $W$ be their total mass, $C$ the greatest load of an exceptional rectangle, and $L(h)$ the load of maximum rectangle $h$. With $q$ additional maxima and an exceptional budget $b$, even the heaviest additional maximum must satisfy $W\le bC+qL(h)$. Every other additional maximum $x$ must satisfy

$$\max(0,W-bC-(q-1)L(h))\le L(x)\le L(h).$$

A second weighting can focus on the maxima inside this interval that are allowed by the verified symmetries. If each such partner has load at most $U$, a cover would require $W'\le bC'+L'(h)+(q-1)U$. For all 1,850 surviving choices of $h$, the certified total strictly exceeds that bound. The argument covers ties and an empty set of additional maxima. [General proof](src/PartnerBudget.lean) · [Integer checks](partners.py) · [Per-budget counts and margins](partners.json)

The four packets contain 357 first weights and 619 second weights. Across 59,976 quartet–label pairs, the inherited symmetries exclude 15,184 choices. The first weights exclude 42,942 more. The independent replay tested 24,465,392 exceptional capacities and rejected a missing child and an equality at the strict boundary for each budget.

Clean public sources produced fourteen new Lean modules. Their 24 audited declarations use only standard axioms. The 71 inherited source files, compiled objects and earlier audits matched their recorded hashes. A second elaboration used the statement copied from the live desk. Lean’s object checker replayed the two final theorem modules. [Verification record](verification.json)

## Reproduction

Use Python with NumPy, Lean 4.36.0 and the upstream proof repository at commit `501dda8586110abcaebe0ea32060309d020bb2ee`. Run these commands from this directory, setting `upstream` to the upstream checkout with its Lean dependencies installed.

```sh
upstream=/path/to/pequalnp-proofs
python3 -B partners.py "$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B proofs.py "$upstream" --build /tmp/checkpoint146-lean --jobs 3
```

The arithmetic checker reconstructs all 168 maximum and 25,067 maximal exceptional rectangles. The build driver generates eleven Lean modules from the four compressed weight files, includes the three handwritten modules, and checks the inherited proof chain. It compares the final theorem text with the desk's published statement and audits its axioms. [Build driver](proofs.py)

The fork contains a research proof in multiple modules. Upstream submission uses a single file of at most 512 KiB and the imports permitted for this card. The remaining submission work is to fit the proof into that format. [Upstream contribution rules](https://github.com/open-goat/pequalnp-proofs/blob/c8db9da7a4df5ccf8f1787db143e198b90027e0d/CONTRIBUTING.md)

At the final desk check all four rectangle cards were open. The six rectangle files had the same contents and presence as at Checkpoint 145. [Desk snapshot](desk.json)
