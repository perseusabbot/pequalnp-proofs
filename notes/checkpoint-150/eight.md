# Necessary shapes at the eight-member limit

Suppose a row occurs in eight members of a fourteen-cover. Enlarge to maximal rectangles as in [the axis bound](axis.md). The same row must still occur in exactly eight members. **At least two of the six remaining rectangles have shape 12 × 2 or 8 × 3, with all their columns forbidden at that row.** If the designated label is a column, transpose the shapes. The shape conclusion concerns the enlarged cover.

Use the five forbidden columns $F$ and antichain of position sets from the axis proof. Each of the six positions missing the row uses between one and four of these columns. Zero would contradict maximality, since the designated row could be added. Five would leave no possible row. A singleton difference between two of the five sets forces the corresponding position to have all its columns in $F$.

If at most two positions were free, the residual 20 × 16 board would have at most ten nonempty projections. The same trace argument leaves only area 252 with both maxima and all eight ordinary caps attained. At least six ordinary positions pass through the designated row. Their widths are at most four, and all other projected widths at most six. Hence the total width is at most $6\cdot4+4\cdot6=48$. Each column still needs three positions, so every column has exactly three. Thus every hit count on this residual board is at most three. With only twelve excess hits, at most six cells can be hit three times. Substituting $L\le6$ in the trace inequality gives a contradiction with margin 108,768.

A direct [enumeration](eight.py) of all unordered antichains of five subsets of six labeled positions now leaves only the following lists of numbers of columns used by the forced positions.

| Column counts | Antichains |
| --- | ---: |
| 2, 2 | 135 |
| 2, 3 | 540 |
| 3, 3 | 135 |
| 2, 2, 3 | 10,500 |
| 2, 3, 3 | 10,500 |

Maximality forces a member using $q$ columns exclusively in $F$ to have all $4(5-q)$ rows allowed there. This proves the stated shape restriction. Other positions can also have all columns in $F$, so these counts are lower bounds on the number of such shapes.

Run `python3 -B eight.py | diff eight.json -` alongside the axis checker. [Enumeration results](eight.json)
