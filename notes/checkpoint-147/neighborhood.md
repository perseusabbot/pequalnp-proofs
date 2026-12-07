# Four maximal families in the five-replacement search

Fourteen legal rectangles can cover 334 of the 336 zeros of the 21 by 21 matrix. Starting from the Checkpoint 133 example and keeping at least nine of its rectangles, there are exactly **four maximal families** that cover at least 334 zeros. A maximal rectangle can be enlarged in neither dimension while retaining legality. A family here is an unordered set of such rectangles.

| Rectangles retained | Removed indices, starting at zero | Missing cells (row, column), starting at zero | Number of 6 by 6 rectangles |
| --- | --- | --- | --- |
| 14 | none | (6,18), (13,10) | 9 |
| 12 | 2, 11 | (6,18), (13,10) | 7 |
| 9 | 3, 5, 6, 9, 10 | (14,4), (20,1) | 9 |
| 9 | 3, 5, 6, 9, 10 | (2,15), (16,11) | 9 |

The second family replaces rectangles 2 and 11 with masks (131121, 835908) and (1095200, 141). These are maximal rectangles of dimensions 4 by 7 and 7 by 4, in some order. They preserve the same two holes. The number of 6 by 6 rectangles is invariant under every board symmetry, including interchanging rows and columns. This gives a second, inequivalent 334-cell construction. Explicit board permutations carry the original family to each of the two families in the last two rows.

Exactly five replacements are necessary and sufficient to move either hole while maintaining coverage of at least 334 cells. Every family can be extended to maximal rectangles while keeping the retained rectangles, which are already maximal. Within this neighborhood every such maximal extension misses exactly two cells. Consequently a nonmaximal family covering at least 334 cells must have the same holes as its maximal extension.

## Exhaustion and verification

For each of the 2,002 choices of nine retained rectangles, form the graph on the remaining required cells. Two cells conflict if one of the two crossed entries lies outside the board's zero set. All cells of a color can share one legal rectangle precisely when no two conflict. An entire color class then fits in the product of its row labels and column labels, called its hull. Every permissible completion gives a coloring using at most five colors, with at most two cells uncolored. Conversely the hulls of a coloring give a valid completion.

The enumerator chooses the unassigned vertex with most forbidden colors and breaks ties by degree. It tries each previously used permissible color and one new color if a slot remains. Unused color names are interchangeable. It also tries leaving the vertex uncolored whenever the omission budget permits. This exhausts the colorings up to color relabeling. The run visits 20,288,943 states, with 527,900 in the largest window. Sorting the five hulls removes repetitions from different colorings of one window and leaves 8,719 distinct window-and-hull records.

The Python checker recomputes the holes of every record from the original row masks. For each hull it starts with the common columns of its rows and takes every intersection obtainable by adding rows that contain its required columns. Closing each resulting column set under all containing rows gives exactly the possible maximal extensions. Each of the five hulls in every record has a unique maximal extension. Deduplication across windows gives the four families in the table.

Build and replay from this directory with `python3 -B neighborhood.py --check neighborhood.json`. The script reads the original masks from Checkpoints 133 and 134 and verifies the cell maps for the two symmetry-related examples. This is a finite computational classification. The unrestricted minimum remains fourteen or fifteen.
