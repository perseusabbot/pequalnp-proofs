# When every member is exceptional

[The shape argument](large.md) supplies at least one area-28 member after maximal enlargement. The 5,040 such rectangles form one orbit under the full board group, including symmetries that interchange the axes. Take any one of these members as the anchor and move it to exceptional rectangle 14, of shape 4 × 7. The stabilizer has order 48. Its orbits partition the 308 uncovered cells into 15 classes and the 25,067 maximal exceptions into 779 classes.

## What fractional covering can prove

The [certificate](anchor-weights.json) assigns positive integer weights to the 15 uncovered cell orbits, ordered by their least row-major zero ID. All covered cells have weight zero. The sum of weights is 30,330,592. The largest load of any exception is 2,678,924. Thus any fractional cover of the residual cells by exceptions has cost at least

$$
\frac{30\,330\,592}{2\,678\,924}=\frac{7\,582\,648}{669\,731}.
$$

This bound is exact. For each pair $[e,n]$ in the certificate's cover list, distribute a total coefficient of $n/1{,}339{,}462$ uniformly over the orbit of exception $e$. [The checker](anchor.py) expands all 15 listed orbits, verifies unit coverage on every residual cell using rational arithmetic, and checks equality of the two costs. This requires at least twelve more integral rectangles but leaves room for thirteen.

## Choosing one of the thirteen companions

Some heaviest companion has load $L$ with $13L\ge30{,}330{,}592$. The [inventory](anchor.json) gives all 310 eligible orbit representatives, accounting for 10,696 physical choices with the anchor fixed. Ties are allowed. For each representative remove the cells it covers. All twelve remaining members must have original load at most $L$. If residual demand is $D$ and peak available residual load is $C$, each must now contribute at least $D-11C$. Apply the same test by area, discarding rectangles with no fresh cells. Repeat until stable. A member with no fresh cells would be redundant and violate the lower bound of fourteen.

* For 296 and 4436, the filtered pools leave zero IDs 67 and 0 respectively uncovered.
* In 112 more cases a [new weight vector](anchor-prune.json.gz) supported on the residual cells has demand strictly larger than twelve times the largest load in the filtered pool. The smallest positive difference is 1,458. Linear programming proposed these vectors. The [integer checker](anchored.py) recomputes all the inequalities without an optimizer.

The [remaining list](anchored.json) contains 196 representatives accounting for 6,169 choices with the anchor fixed. These are necessary cases for further search. None certifies a cover. The case identifiers index the exceptions in lexicographic order of row and column masks, starting at zero. The weight file stores triples of anchor ID, marked ID and 336 nonnegative integers.

~~~sh
python3 -B anchor.py | diff anchor.json -
python3 -B anchored.py | diff anchored.json -
~~~
