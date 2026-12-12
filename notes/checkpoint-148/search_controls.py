"""Test both search implementations against direct unions on small residuals."""
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from fourteen import Board, compile_search, covered_rows, query, require, sparse


def direct(mask, candidates, slots):
    available = set(candidates)
    reached = {0}
    for _ in range(slots):
        if mask in reached:
            break
        reached |= {a | b for a in reached for b in available}
    return mask in reached


def reject(binary, board):
    masks = [2] + [0]*20
    w = [1] + [0]*335
    e = next(j for j, (r, c) in enumerate(board.other) if r & 1 and c & 2)
    header = [1, *masks, *w]
    valid = [*header, *([0]*336), e]
    mutated = [valid[:-1], [*valid, 'junk']]
    for pos, value in [(0, 0), (0, 13), (1, 3), (22, -1), (22, 1000001), (23, 1),
                       (358, '0.5'), (358, -1), (358, 1000001), (358, 1), (-1, 25067)]:
        data = valid.copy()
        data[pos] = value
        mutated.append(data)
    for data in mutated:
        result = subprocess.run([binary, board.path], input=' '.join(map(str, data))+'\n',
                                text=True, capture_output=True)
        require(result.returncode == 1 and result.stderr, 'Accepted malformed input')
    return len(mutated)


def tests(tmp):
    board = Board(tmp)
    binaries = [compile_search(tmp, False)]
    binaries[0] = binaries[0].rename(tmp/'production')
    binaries.append(compile_search(tmp, True))
    invalid = [reject(binary, board) for binary in binaries]
    rng = Random(148)
    mat = sparse(board).tocsc()
    yes = no = 0
    for k in range(48):
        slots = [2, 3, 4, 5, 11, 12][k % 6]
        sample = rng.sample(range(336), 7 + k % 4)
        masks = [0]*21
        w = [0]*336
        for j, u in enumerate(sample):
            r, c = board.cells[u]
            masks[r] |= 1 << c
            w[u] = 100 if j == 0 else rng.randrange(1, 11)
        # Each possible companion's trace on the small residual is a bit mask.
        traces = mat[:, sample].toarray().astype(np.int64)
        packed = traces @ (1 << np.arange(len(sample)))
        loads = traces @ np.array([w[u] for u in sample])
        eligible = np.flatnonzero(loads * slots >= sum(w)).tolist()
        jobs, expected = [], []
        for e in rng.sample(eligible, min(6, len(eligible))):
            target = ((1 << len(sample)) - 1) ^ int(packed[e])
            others = (loads <= loads[e])
            others[e] = False
            # Brute force has no residual weight, area or companion floor tests.
            covered = direct(target, (packed[others] & target).tolist(), slots-1)
            alt = [0]*336
            for j, u in enumerate(sample):
                if target >> j & 1:
                    alt[u] = rng.randrange(1_000_001)
            for weights in (alt, [0]*336):
                jobs.append((e, weights))
                expected.append(covered)
        for binary in binaries:
            result = query(binary, board, slots, masks, w, jobs)
            for (e, _), answer, row in zip(jobs, expected, result, strict=True):
                require(int(row[1]) == e and int(row[2]) == loads[e] and
                        row[0] == ('COVER' if answer else 'EXCLUDED'), 'Direct union disagrees')
                if answer:
                    axes = list(map(int, row[8:]))
                    boxes = [board.other[e], *zip(axes[::2], axes[1::2], strict=True)]
                    hit = covered_rows(boxes)
                    require(len(boxes) <= slots and all(not (m & ~h) for m, h in zip(masks, hit)),
                            'Returned an invalid cover')
        yes += sum(expected)
        no += len(expected) - sum(expected)
    require(min(yes, no) > 0, 'Need both positive and negative controls')
    return dict(engines=['production', 'reference'], invalid_inputs_rejected=invalid,
                controls_per_engine=yes+no, positive=yes, negative=no)


if __name__ == '__main__':
    with TemporaryDirectory() as folder:
        print(json.dumps(tests(Path(folder)), indent=2))
