# Size 14 on the 21 by 21 board

Every size-14 cover can be enlarged to use inclusion-maximal all-zero rectangles. The 168 maximum rectangles have area 36. The other 25,067 maximal rectangles have area at most 28. By the computational size-13 lower bound, the enlarged family still has fourteen distinct members. Checkpoint 141 excluded families with five or more maximum rectangles. [Size-13 lower bound](../checkpoint-140/README.md) · [Five-maximum exclusion](../checkpoint-141/README.md)

The completed search now excludes all 235 orbits of four maximum rectangles with ten ordinary companions. Those orbits exhaust all 32,018,910 four-subsets. Its trees visited 15,856,432 states. The independent coloring search also excluded unrestricted companions for ten of the orbits, representing 1,572,480 four-subsets. A separate board enumeration reproduced the 235 initial pools of ordinary rectangles from the published integer weights. A size-14 cover must therefore contain at most three maximum rectangles after enlargement. [Full decisions](completed14/four.tsv) · [Unrestricted coloring decisions](completed14/four-unrestricted.tsv) · [Audit](frontier-four.json)

## Three maximum rectangles

The 776,216 unordered triples of maximum rectangles fall into twenty symmetry orbits. For each representative, the search assigns nonnegative integer weights to the uncovered cells. It averages within cell orbits of the setwise stabilizer of the three maxima and rounds down. The search evaluates the resulting integer vector directly. Its symmetry permits a second orbit reduction on the choice of a heaviest ordinary rectangle. [Initial weights](completed14/three-weights.json.gz) · [Orbit enumeration and replay](frontier.py)

**Orbit 18 is excluded.** Its representative has maximum-rectangle IDs 13, 14 and 27. Its 7,560 physical maximum triples each admit 1,460 eligible choices of a heaviest ordinary rectangle. Symmetry reduces these choices to 60. For 59 representatives, a residual integer weight exceeds the total that ten companions can supply. For mark 10, no surviving companion covers residual cell 5. These 60 certificates rule out every completion of that maximum triple. A second checker reconstructs the maximal rectangles by intersecting the original row masks and verifies all 60 obstructions in C++. [Weight vectors](completed14/three-dual.json.gz) · [Filter decisions](completed14/three-filter.tsv) · [Independent check](frontier-crosscheck.json)

The snapshot excludes 228 of the 6,863 marked representatives across all twenty triple orbits. It records 155 direct filter obstructions, 64 integer weight certificates and eleven tree decisions. Two marks have both a weight certificate and a tree decision. All eleven tree decisions belong to orbit 19, where they account for 1,140 of its 1,860 eligible physical marks and 52,331 search states. Six of its seventeen representatives remain open in this snapshot. [Full marked-case receipt](frontier-three.json) · [Tree decisions](completed14/three.tsv)

Let the residual weight be $W$. Eleven ordinary rectangles can cover it only if some member has weight at least $W/11$. Fix a heaviest member $E$ of weight $c$. Every companion has original weight at most $c$. It must cover at least $W-c-9c$ weight outside $E$, since nine other companions have total weight at most $9c$. The search keeps all companions meeting these necessary conditions, including ties. A solution with several heaviest members can appear in several marked cases.

One checker discards companions that contribute too little residual weight or area and tests whether the survivors still cover each required cell. A second checker accepts an integer weight vector on the residual cells when its total exceeds ten times the largest weight of any surviving companion. Linear programming suggests these vectors, and the checker verifies the inequalities using integers. The tree search branches exhaustively with the checkpoint-141 cover solver on the ten remaining slots. Positive witnesses are checked against the complete board. The saved receipt takes the union of the marked cases excluded by these methods. Its counts of physical marks refer to one representative of each fixed triple. [Integer filter](frontier_filter.py) · [Residual weight certificates](frontier_dual.py) · [Branching solver](frontier.cpp) · [Three-maximum progress](frontier-three.json)

Run the following commands from this directory with Python 3, NumPy, SciPy and a C++20 compiler.

```sh
python3 -B frontier-four.py
python3 -B frontier.py audit
python3 -B frontier_crosscheck.py
python3 -B frontier.py controls
python3 -B frontier.py replay --limit 3
```

Omit `--limit 3` to replay every saved tree. The certificate cross-check always replays all 64 weight inequalities and 155 filter obstructions.

To resume exhaustive search, copy `completed14/three.tsv` to a writable journal and pass it to `python3 -B frontier.py run --journal /path/to/live.tsv`. The driver locks its journal and flushes each completed marked case to disk. A fresh journal reruns the search from the beginning. Use `--orbits` to choose triple representatives and `--limit` to bound the number of new decisions. The independent one-step filter can be regenerated with `python3 -B frontier_filter.py run --journal /path/to/filter.tsv`.

To seek further residual weight certificates, run `python3 -B frontier_dual.py /path/to/attempts.jsonl`. Each attempted mark gets a record. Successful attempts store the integer vector and `null` records a mark left open by this method and effort limit.
