# Any two fivefold hits have at least two rectangles in common

In any fourteen-cover, let $S$ be the set of cells covered five times. For any two distinct members of $S$, at least two rectangles cover both. If they are in different rows and different columns, at most four rectangles cover both. In particular, **every cell in the product of the rows and columns used by $S$ must be covered at least twice**. To see this, pick a fivefold cell in the chosen row and another in the chosen column. A rectangle covering both also covers their cross.

Enlarge to maximal rectangles as in [the five-hit bound](five-hits.md). The upper bound of five applies to the enlarged family. Thus each originally fivefold cell belongs to exactly the same five positions after enlargement. Any bound on the number of common positions for two such cells transfers unchanged to the original family.

## Possible pairs

The [earlier pair bound](../checkpoint-148/multiplicity.md) implies that two fivefold cells have legal crosses. Fix the first cell at $(0,1)$. The symmetries preserving it partition the other compatible cells into three classes. For a pair let $t$ denote the number of selected rectangles containing both. The fourteen rectangles split into $4+t$ containing neither cell, $10-2t$ containing exactly one, and $t$ containing both.

| Second cell | Orbit size | Excluded values of $t$ | Certificates |
| --- | ---: | --- | ---: |
| (0, 2) | 30 | 0, 1 | 13 |
| (3, 4) | 120 | 0, 1, 5 | 3 |
| (8, 2) | 45 | 0, 1, 5 | 27 |

## A weight bound with a price for each additional maximum

The [checker](five_pairs.py) enumerates every subset of at most two of the 168 maximum rectangles whose counts do not already exceed the indicated split. Each certificate designates some fixed maxima and permits up to $k$ further maxima. It applies to every enumerated subset containing the designated maxima with at most $k$ additional maxima. This also works after applying a symmetry preserving the pair of cells as an unordered set.

Each certificate supplies nonnegative cell weights zero on the designated rectangles and a nonnegative integer price $p$. Let $n_0,n_1,n_2$ be the counts still needed after fixing the designated rectangles. For each group $j$, compute a nonnegative upper bound $C_j$ on the rectangle load, subtracting $p$ from the load of each maximum before taking the bound. If $k=0$, omit maxima entirely. The total weight the remaining rectangles can cover is at most

$$n_0C_0+n_1C_1+n_2C_2+kp.$$

Each of the 43 certificates gives a total cell weight strictly exceeding this expression. The smallest positive margin is 15,221 in the stored integer units. The checker confirms that the resulting exclusions exhaust every enumerated subset for each case.

The [weight file](five-pair-weights.json.gz) stores, for each second cell and $t$, a list of records giving designated maximum IDs, $k$, $p$ and the 336 weights in row-major order on the zeros. Linear programming suggested these values. All comparisons use exact integers. Run `python3 -B five_pairs.py | diff five-pairs.json -` to compare with the [recorded checks](five-pairs.json).
