# Three exceptional rectangles must all avoid the smallest maximal shapes

A family of at most fourteen rectangles that covers at least 335 zeros needs at least three members that cannot fit inside a legal 6 × 6 rectangle. If exactly three members are exceptional in this sense, **none can fit inside a maximal rectangle of area sixteen**. Thus each of the three has a maximal extension of area 24, 25, 27 or 28. This area statement concerns their extensions. [Earlier cases with two exceptions or two small members](two-exceptions.md)

## Marking one small extension

If one exceptional member fits inside a maximal rectangle of area sixteen, choose such an extension and extend the two others to maximal rectangles as well. Coincident extensions reduce to the two-exception exclusion. Two small extensions are already excluded. It remains to consider one small member and two distinct larger ones. Enlarge and pad the other members to eleven distinct legal 6 × 6 rectangles. If a hole remains, use padding that avoids it.

There are 147 small maximal exceptions and 24,920 larger ones. Fix a small and a larger exception using the previous pair enumeration. Order the two larger shapes by area and then by smaller side length. Using the symmetries that fix the first two rectangles individually, select one representative for each orbit of the third. For equal larger shapes both orders remain. Accounting for this multiplicity gives 264,340 representatives for $147\binom{24920}{2}=45,642,138,780$ physical triples. Each zero lies in seven small and 1,890 larger exceptional maximal rectangles. This gives $336\cdot140\binom{23030}{2}=12,474,017,102,400$ physical triples with a designated outside zero.

## Degree bounds and exact completion

For each label take the minimum number of maxima needed for its residual zeros. Raise the baseline to four when at least fifteen zeros remain. Under the [covering-triple bound](../checkpoint-147/README.md), the row sum and column sum can each exceed the available 66 memberships by at most one after marking a hole. Each side has at most one label where three members can complete fifteen or more zeros.

Before marking the hole, each sum can exceed 66 by at most two. Removing one required cell reduces the local minimum by at most one, since the cell can always be covered by one further maximum for this local test. The baseline adjustment preserves this bound. The transition from 16 to 15 leaves the adjusted bound at four, and a set of 14 cells needs at least three maxima.

These two sum tests leave 20,759 representatives and 2,732,473 possible hole placements. The parity and degree identities leave only 2,829 profiles across 31 representatives. All are excluded in 168,844 search states, with 211 additional comparisons to the broader profile method. A full cover can designate any outside zero for the relaxed degree tests. The solver separately checks the 31 representatives with surviving profiles for full coverage, allowing maxima through every zero. All 31 are excluded in 94,812 states.

Run `python3 -B one_small.py` from the checkpoint directory. It reconstructs the entire inventory, checks multiplicities, and compiles the prior degree solver with the new entry point for this search. [Driver](one_small.py) · [New search code](one_small.cpp) · [Verification record](one-small.json)
