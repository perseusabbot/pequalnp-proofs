# Why a 335-cell family needs at least three exceptions

Call a rectangle exceptional if no legal 6 × 6 rectangle contains it. Any family of at most fourteen legal rectangles reaching 335 of the 336 zeros has at least **three exceptional members**. The computation uses the covering-triple bound proved at [Checkpoint 147](../checkpoint-147/README.md).

## Enlarging and fixing the two exceptions

The previous checkpoint handles families with at most one exception. If there are exactly two, enlarge them to inclusion-maximal rectangles, and enlarge every other member to a 6 × 6 rectangle. An exceptional rectangle stays exceptional under enlargement. Coincident exceptional extensions would reduce to the one-exception case. If enlargement fills the whole board, the [full-cover computation](../checkpoint-138/pairs.json) excludes this case. Thus a remaining candidate has exactly one hole, a zero outside the two extensions. There are 168 legal 6 × 6 rectangles, of which 150 avoid this hole. After discarding duplicate maxima, one may therefore pad to exactly twelve distinct 6 × 6 members while preserving the hole.

The original [pair enumeration](../checkpoint-137/pairs.py) supplies 2,487 representatives for the 314,164,711 unordered pairs of distinct maximal exceptions. It keeps both orderings for some pairs of equal shape. For each representative the solver tests every outside zero, giving 715,389 tests before degree filtering. Each of the board's 336 zeros lies outside 23,170 of the 25,067 maximal exceptions. The total number of physical unordered pairs with a marked outside zero is consequently $336\binom{23170}{2}=90,186,722,640$. These counts use all pairs, independently of the ordering convention.

## Restricting the degrees

Prefill the two exceptional extensions and the hole. Compute the minimum number of 6 × 6 members needed for the remaining zeros at each row and column separately. The local minimum is found by a subset recurrence on the sixteen zeros. The solver temporarily allows rectangles through the hole when computing these lower bounds.

A row with at least fifteen zeros still to be covered needs at least three maxima. If exactly three are used, they cover the whole row, since no triple through a row covers exactly fifteen zeros. Two such rows would give two **distinct** covering triples. A direct check shows that each of the 2,016 covering triples completes exactly one row and one column. The previous checkpoint excludes two distinct covering triples at coverage 335. Hence at most one row in this group can have degree three. All others need at least four. The same argument applies separately to columns.

Let $d_p$ count selected maxima using row $p$ and $d_\ell$ those using column $\ell$. For each column, $2d_\ell+\sum_{p\in\ell}d_p=24$, where incidence means a one in the original matrix. Each maximum rectangle contributes two to this identity. Each side has total degree 72. [Degree identities](../checkpoint-138/src/Degrees.lean)

The row parities must sum evenly on every line. For each of the 2,048 parity vectors, start at the local lower bounds, replacing three by four on the rows with at least fifteen residual zeros. Round each bound up to the required parity. Also try one eligible odd row at degree three, replacing its rounded value of five. These starting vectors cover every allowed row sequence by adding units of two. Each addition decreases the five incident column degrees by one, so a column that already falls below its required bound cannot recover. The solver also rejects a second required degree-three column and removes duplicate profiles.

## Replay

Of the 2,487 representatives, 249 admit at least one profile. The 33,876 surviving choices of representative and hole yield 68,675 distinct profiles counted across these choices, with at most 43 per choice. The exact search excludes them all in 6,151,573 states.

For surviving profiles the [degree search](../checkpoint-138/degree_search.cpp) forbids every maximum through the hole and branches on the remaining cells or a constrained triple. The code compares a sample of the new profile sets with a slower computation that first generates the original unrestricted profiles and only then enforces the two triple-count bounds. All 120 compared profile sets matched exactly, including 69 nonempty ones.

From this directory run `python3 -B two_exceptions.py` to regenerate the pair and hole inventory and all allowed profiles. The default uses the recorded search counters. Add `--replay` to repeat every residual search. [Solver](two_exceptions.cpp) · [Receipt](two-exceptions.json)

## Additional restriction with three exceptions

Suppose a family of at most fourteen rectangles reaches 335 cells and has exactly three exceptional members. **At most one of the three can fit inside a maximal rectangle of area sixteen.** There are 147 such small maximal rectangles, in shapes 1 × 16, 16 × 1 and 4 × 4.

If two small extensions are possible, choose them and any maximal extension of the third exception. Merging identical extensions would reduce to the excluded two-exception case. Enlarge and pad the remaining members to eleven distinct 6 × 6 rectangles. In the full-board case any zero outside all three extensions can be designated as the omitted cell when computing lower bounds. In the one-hole case designate the actual hole. Profile generation relaxes coverage at that cell without excluding maxima that use it. This handles either outcome of enlargement.

Apply the same degree test with each side supplying 66 memberships and the incidence identity having right side 22. The [three-exception inventory](../checkpoint-138/triples.py) has 3,394 representatives covering 267,935,185 unordered triples with at least two small members. Over all physical triples there are 75,441,905,280 choices of a triple and an outside cell. All 958,234 representative–hole tests give **zero surviving profiles**. The broader profile generation independently confirmed the empty set in 72 sampled tests. The command `python3 -B small_pair.py` reproduces the complete calculation. [Driver](small_pair.py) · [Receipt](small-pair.json)
