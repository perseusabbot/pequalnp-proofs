# Checkpoint 141

The minimum number of all-zero rectangles covering the 336 zeros of the desk’s 21 by 21 board is **14 or 15 by exhaustive computation**. The desk’s checked results give 13 through 15. This checkpoint gives a general overlap inequality, proves the three-maximum case at size 13 in Lean, and finishes the size-14 computation with five fixed maximum rectangles. [Desk ledger](https://data.pequalnp.com/data/desk/gaps.json) · [Checkpoint 140](../checkpoint-140/README.md)

## A lower bound on overlap

If a legal cover uses $k$ rectangles and their areas sum to $A$, then $5A+24k\ge2184$. Each repeated covering of a cell counts once toward $A-336$. For $k=13$, the cover must supply at least 375 cells in total, including at least 39 repeat coverings. For $k=14$, it must supply at least 370, including at least 34 repeats. The single-file proof works directly with the board and the desk’s list of rectangles, including lists with repeated entries. It imports only mathlib. [RankBound.lean](src/RankBound.lean)

Let $M$ be the 0/1 indicator of the 336 cells to be covered, $J$ the all-ones matrix, and $U=3M-2J$. The board gives $MU^T=12I+4J$ and $U^TU=36I$. Write $X$ for the matrix of cover multiplicities and $D=X-M$. Then $D$ is nonnegative, has support on legal cells and has total mass $A-336$.

Take an orthonormal basis $x_1,\ldots,x_d$ of the orthogonal complement of the span of the row indicators of the rectangles. Since $d\ge21-k$ and $x_l^T X=0$, each basis vector contributes
$$x_l^T D U^T x_l=-12-4(\textstyle\sum_p x_{lp})^2\le-12.$$
For a legal cell $(p,q)$ put $a_l=x_{lp}$ and $b_l=\langle x_l,U_{\cdot q}\rangle$. The vector $6e_p-U_{\cdot q}$ has squared norm 60. Bessel’s inequality and $(6a_l+b_l)^2\ge0$ give
$$-24\sum_l a_l b_l\le\sum_l(6a_l-b_l)^2\le60.$$
Multiplying by $D_{pq}$ and summing shows $12d\le(5/2)(A-336)$, which yields the claimed inequality.

A legal rectangle of area $rc$ also satisfies $rc\le36$. Summing the columns of $U$ indexed by its $c$ columns gives a vector of squared norm $36c$, with value $c$ on every one of its $r$ rows. Hence $rc^2\le36c$. At most one area above 28 in a 13-member cover would supply at most $36+12\cdot28=372$. Lean checks that at least two positions exceed area 28. The upstream classification puts every such rectangle inside a legal 6 by 6. This replaces the 9,662 weight certificates previously used for the cases with zero or one maximum rectangle. If two positions are designated and the other eleven cannot fit in a legal 6 by 6, their total deficit from area 28 is at most five. At least six of those eleven must attain area 28. [OvalCount.lean](src/OvalCount.lean)

## Three maximum rectangles at size 13

There are 776,216 choices of three distinct legal 6 by 6 rectangles. All 20 symmetry representatives exclude ten additional exceptional rectangles. An exceptional rectangle is a legal rectangle that cannot fit inside any legal 6 by 6. For each of 18 representatives one integer weight assignment gives an immediate contradiction. If $W$ is the weight needing coverage and $C$ is the greatest weight of a legal exceptional rectangle, those 18 cases have $W>10C$.

The other two representatives use one marked uncovered cell each. Every possible covering rectangle through that cell would have to supply at least $W-9C$. There are 25 eligible maximal rectangles through the first marked cell and 68 through the second. Each choice leaves a new weight assignment with total greater than nine times the maximum over **all** exceptional rectangles. The resulting proof contains 113 weight assignments, including the two branch roots. A Python checker also reconstructs all 25,235 maximal rectangles from the pinned matrix and verifies every choice through the two marked cells. [Integer packet](completed/triples.json.gz) · [Checker](triples.py) · [Decision counts](triples.json)

The Lean proof checks the weight of every ordinary maximal tile and validates the complete lists of eligible pivot rectangles. Nineteen-bit digits pack the 113 weights per cell. The sums are proved small enough to prevent carries. The symmetry proof transports arbitrary triples by checked board transformations. This includes the polarity $(p,q)\mapsto(-q,-p)$, where labels are taken modulo 21. The certificate proves the entire three-maximum case. The complete size-13 exclusion in Checkpoint 140 still needs a desk-format proof for the remaining cases. [Theorem](src/AllTriples.lean) · [Finite weight checks](src/TripleWeights.lean) · [Branches](src/TripleCover.lean) · [Symmetry](src/TripleSymmetry.lean)

## Size 14

There are 168 legal 6 by 6 rectangles. The search fixed each five-subset up to symmetry and allowed the nine remaining rectangles to have any legal shape. It excluded all **4,911 orbits**, representing **1,050,220,248 five-subsets**, in 10,107,045,053 search states. Thus a size-14 cover can have at most four distinct maximum rectangles after enlargement. At least ten members must be exceptional. Any repetitions produced by enlargement would give a cover with at most thirteen members, already excluded computationally. The first, middle and last blocks, covering 47 orbits, were recomputed with both the coloring and rectangle-growth solvers. [Complete journal](completed/five.json) · [Replay comparisons](five-samples.json)

The independent rectangle-growth solver also completed every one of the **121,572 six-rectangle orbits**. It agreed with the coloring solver on all decisions and residual sizes across all 28,530,983,404 physical six-subsets. The two programs visited 2,243,308,494 and 2,328,082,438 states respectively. [Combined receipts](inherited.json)

With four fixed maximum rectangles, the remaining ten must be exceptional. The saved search excludes 222 of 235 orbits, representing 30,501,870 of the 32,018,910 four-subsets. The remaining 13 orbits are open in this snapshot. The independent unrestricted coloring search also ruled out all ten legal companions on 9 of those orbits. [Four-rectangle decisions](four.json) · [Raw journal](completed/four.tsv)

The new solver enumerates every inclusion-maximal rectangle from the 21 original row masks. For each uncovered cell it tracks the surviving rectangles containing it. An integer weight assignment with remaining total $W$ and greatest rectangle weight $C$ drops any rectangle of weight $w$ with $w+(s-1)C<W$ when $s$ slots remain. The solver branches exhaustively on the members covering a chosen cell. Its optional second search order can branch on a heaviest remaining member and tries further integer weight bounds. Both modes verify every positive witness and pass positive and negative controls. Both search orders reproduced the exclusions for eight published four-rectangle orbits. The 235 fixed sets and all initial weights are included. [Solver](cover.cpp) · [Replay driver](four.py) · [Sample receipts](four-sample.json)

## Reproduction

Run from this directory with Python 3, NumPy and a C++20 compiler. The Lean build uses the project checkout pinned in verification.json, including its mathlib dependencies. Replace the two paths below with that checkout and a writable build directory.

```sh
upstream=/path/to/pequalnp-proofs
matrix="$upstream/lean/PEqualNP/Outside/L_meta_9338.lean"
python3 -B inputs.py "$matrix"
python3 -B proofs.py "$upstream" --build /tmp/checkpoint141-lean --jobs 1
python3 -B triples.py "$matrix"
python3 -B inherited.py
python3 -B samples.py
python3 -B four.py controls
python3 -B four.py audit
python3 -B four_sample.py
```

To reproduce the original five-rectangle search in full, run `python3 -B ../checkpoint-140/five_at_fourteen.py /tmp/five-at-fourteen` in a fresh directory. To resume the four-rectangle search from the published decisions, copy `completed/four.tsv` to a writable journal and run `python3 -B four.py run --journal /path/to/four-live.tsv --mode tight --jobs 3`. Each finished orbit is saved immediately. To recompute from scratch, use a fresh journal path. [Desk check](desk.json) · [Posted size-13 question](target.json) · [Verification](verification.json)
