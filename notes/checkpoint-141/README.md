# Checkpoint 141

A legal cover of the desk’s 336 zeros by $k$ rectangles with total area $A$ satisfies $5A+24k\ge2184$. At size 13 this forces 39 repeat coverings. The Lean kernel verifies the inequality directly on the posted board. [Proof](src/RankBound.lean)

The completed five-rectangle search excludes all 4,911 orbits at size 14. The independent six-rectangle search agrees with the original solver on all 121,572 orbits. The short three-rectangle packet excludes all 776,216 fixed triples at size 13 by integer arithmetic. [Search receipts](inherited.json) · [Integer certificates](triples.json)
