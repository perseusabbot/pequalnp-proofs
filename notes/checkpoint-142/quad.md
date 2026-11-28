# Four, five and six maximum rectangles at size thirteen

Four distinct maximum rectangles leave cells that nine exceptional rectangles cannot cover. Adding any fifth maximum still leaves too much for eight exceptional rectangles. With two additional maxima the exceptional budget drops to seven. Here an exceptional rectangle is legal and fits inside none of the 168 legal six-by-six rectangles.

For each of the 235 orbits of four distinct maxima, the source packet supplies nonnegative integer cell weights. Their sum is $W$. Each exceptional tile has weight at most $C$, and every maximum rectangle has weight at most $M$. The weight vanishes on the four marked maxima and on every forbidden cell. The measured margins are

| Additional maxima | Exceptional budget | Certificate margin | Number of quartet types |
| --- | --- | --- | --- |
| 0 | 9 | $W-9C$ ranges from 17 to 387 | 235 |
| 1 | 8 | $W-8C-M$ ranges from 1 to 194 | 235 |
| 2 | 7 | $W-7C-2M$ ranges from 1 to 22 | 233 |

For example, the quartet with labels 0, 1, 2 and 3 leaves weight 635. Its exceptional cap is 66 and its maximum cap is 83. Seven exceptional rectangles and two more maxima can cover weight at most $7·66+2·83=628$, leaving seven units uncovered.

An exceptional rectangle extends to a maximal exceptional tile, so its weight obeys the same bound. Covering all the cells would require at least $W$ weight in the remaining rectangles. Their summed capacities in each row of the table are strictly smaller. Overlaps can only reduce the weight they cover. [Integer weights](quad-six-weights.json.gz) · [Lean weight bounds](src/QuadWeights.lean) · [Two additional maxima](src/QuadSixWeights.lean)

The 235 integer measures share fourteen-bit digits. Their largest single-cell weight is 100 and their largest board sum is 6,984. The kernel checks the 21 packed row sums, all exceptional capacities using 1,205 tile orbit representatives and their 21 translations, every maximum capacity, and the strict inequalities. The weights come from rescaling inherited checkpoint-141 measures and optimizing the cases where they failed the stronger bound.

A board symmetry takes each distinct triple to one of 20 representatives. The kernel checks all 3,300 ways to add a fresh fourth label. The longest word for this step uses seven symmetry generators. This carries the quartet result to all 32,018,910 unordered quadruples and the five-rectangle result to all 1,050,220,248 distinct unordered quintuples. The fifth maximum may also repeat one of the first four. [Symmetry proof](src/QuadSymmetry.lean) · [Four- and five-maximum theorems](src/QuadCover.lean)

The six-maximum argument first uses the same normalization. For quartet types 159 and 229, the fifth maximum supplies a quartet of a different type for which the two-maximum inequality holds. The 328 fresh-label checks establish this change of quartet. A repeated maximum is covered by the five-maximum result. [Change-of-quartet proof](src/QuadSix.lean)

Run `python proofs.py /path/to/pinned/project --build /tmp/checkpoint-142-lean` from this directory to rebuild the proofs and audit their dependencies.
