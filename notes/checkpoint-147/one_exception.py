"""Check the 335-cell upper bound for 13 maximum rectangles and one arbitrary rectangle."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory


def digest(data):
    return sha256(data).hexdigest()


def setup(notes):
    sys.path.insert(0, str(notes / "checkpoint-138"))
    import replay
    from rectangles import maximal_rectangles
    return replay, maximal_rectangles


def inputs(notes):
    replay, maximal_rectangles = setup(notes)
    boxes = replay.six_rectangles()
    elements = replay.group()
    previous = json.loads((notes / "checkpoint-137/results.json").read_bytes())
    shapes = [row for row in previous["geometry"]["shape_orbits"] if "roots" in row]
    maximum = set(boxes)
    all_shapes = Counter(tuple(sorted((a.bit_count(), b.bit_count())))
                         for a, b in maximal_rectangles() if (a, b) not in maximum)
    declared = {tuple(sorted(s["shape"])): s["multiplicity"] for s in shapes}
    assert len(shapes) == 8 and all_shapes == declared and sum(declared.values()) == 25067
    cells = {(i, j) for i, row in enumerate(replay.ROWS) for j in replay.bits(row)}
    board = replay.prefix(boxes)
    jobs, descriptions = [], []
    for shape in shapes:
        rows, columns = shape["rows"], shape["cols"]
        vertices = rows | (columns << 21)
        labels = list(replay.bits(vertices))
        stab = [g for g in elements if all(vertices >> g[i] & 1 for i in labels)]
        assert len(stab) == shape["stabilizer"]
        assert len(stab) * shape["multiplicity"] == len(elements) == 241920
        prefill = [columns if rows >> r & 1 else 0 for r in range(21)]
        first = len(jobs)
        jobs.append(replay.case(13, 0, -1, -1, [], -1, prefill))
        full_index = first
        left = {(r,c) for r,c in cells if not (rows >> r & columns >> c & 1)}
        distinct_holes = len(left)
        holes = []
        while left:
            r, c = min(left)
            images = {tuple(sorted((g[r], g[21+c]))) for g in stab}
            orbit = {(a, b-21) for a, b in images}
            assert (r, c) in orbit and orbit <= left
            left -= orbit
            fill = prefill.copy()
            fill[r] |= 1 << c
            holes.append({"cell": [r, c], "multiplicity": len(orbit), "index": len(jobs)})
            jobs.append(replay.case(13, 0, 21*r+c, -1, [], -1, fill))
        assert sum(h["multiplicity"] for h in holes) == distinct_holes
        assert distinct_holes == 336 - rows.bit_count() * columns.bit_count()
        descriptions.append({"shape": shape["shape"], "rows": rows, "columns": columns,
                             "rectangles": shape["multiplicity"], "full_index": full_index,
                             "holes": holes})
    assert [len(s["holes"]) for s in descriptions] == [2, 6, 10, 15, 6, 22, 24, 3]
    assert len(jobs) == 8 + 88
    pure = {"full": "checkpoint-137/results.json", "one_hole": "checkpoint-138/near.json"}
    for key, filename in list(pure.items()):
        pure[key] = {"file": filename, "sha256": digest((notes/filename).read_bytes())}
    return replay, boxes, board, jobs, {
        "engine_sha256": digest((notes/"checkpoint-138/degree_search.cpp").read_bytes()),
        "input_sha256": digest((board+"".join(jobs)).encode()),
        "pure_maximum_sources": pure, "shape_cases": descriptions,
        "extension_hole_pairs": sum(s["rectangles"] * sum(h["multiplicity"] for h in s["holes"])
                                    for s in descriptions),
    }


def check(receipt, notes, run_solver):
    replay, boxes, board, jobs, metadata = inputs(notes)
    for k, v in metadata.items():
        assert receipt[k] == v, k
    states_profiles = receipt["excluded_states_and_profiles"]
    assert len(states_profiles) == 96
    assert all(len(row) == 2 and all(type(k) is int and k >= 0 for k in row)
               for row in states_profiles)
    assert sum(x[0] for x in states_profiles) == receipt["total_states"]
    assert sum(x[1] for x in states_profiles) == receipt["total_root_profiles"]
    near = json.loads((notes/"checkpoint-138/near.json").read_bytes())
    full = json.loads((notes/"checkpoint-137/results.json").read_bytes())["searches"]
    assert near["hole"] == [0, 1] and len(near["tight"]) == 8 and len(near["surplus"]) == 3
    assert [full[k]["cases"] for k in ("pure_triple_15","pure_quadruples_15")] == [1,6]
    assert receipt["positive_controls"] == near["positive_controls"]
    if run_solver:
        with TemporaryDirectory() as td:
            binary = replay.build(notes/"checkpoint-138/degree_search.cpp", Path(td))
            assert replay.controls(binary, boxes) == receipt["positive_controls"]
            out = replay.execute(binary, board, jobs, 1)
            assert replay.excluded(out, 2) == states_profiles
    print(f"8 shapes, 88 hole orbits, 96 exclusions, {receipt['total_states']:,} states")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--notes", type=Path, default=here.parent)
    parser.add_argument("--receipt", type=Path, default=here / "one-exception.json")
    parser.add_argument("--replay", action="store_true", help="rerun the unchanged C++20 engine")
    args = parser.parse_args()
    check(json.loads(args.receipt.read_bytes()), args.notes.resolve(), args.replay)
