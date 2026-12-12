"""Small independent coverage checks for the two search entry points."""
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

import numpy as np

from companions import group_input, grouped_binary
from pair import Board, HERE, bits, build, controls, covered_rows, require, sparse, word
from fourteen import query
from search_controls import direct


def marked(board, binary, mat, rng):
    positive = negative = 0
    for k in range(48):
        slots = [2, 3, 4, 5, 11, 12, 13, 13][k % 8]
        sample = rng.sample(range(336), 7+k%4)
        masks, weights = [0]*21, [0]*336
        for j, u in enumerate(sample):
            r, c = board.cells[u]
            masks[r] |= 1 << c
            weights[u] = 100 if not j else rng.randrange(1, 11)
        traces = mat[:, sample].toarray().astype(np.int64)
        packed = traces @ (1 << np.arange(len(sample)))
        loads = traces @ np.array([weights[u] for u in sample])
        possible = np.flatnonzero(loads*slots >= sum(weights)).tolist()
        jobs, expected = [], []
        for e in rng.sample(possible, min(5, len(possible))):
            rest = ((1 << len(sample))-1) ^ int(packed[e])
            keep = loads <= loads[e]
            keep[e] = False
            yes = direct(rest, (packed[keep] & rest).tolist(), slots-1)
            alt = [0]*336
            for j, u in enumerate(sample):
                if rest >> j & 1:
                    alt[u] = rng.randrange(1000001)
            for v in [alt, [0]*336]:
                jobs.append((e, v))
                expected.append(yes)
        answers = query(binary, board, slots, masks, weights, jobs)
        for row, (e, _), yes in zip(answers, jobs, expected, strict=True):
            require(row[0] == ('COVER' if yes else 'EXCLUDED'), 'Direct union comparison failed')
            if yes:
                axes = list(map(int, row[8:]))
                family = [board.other[e], *zip(axes[::2], axes[1::2], strict=True)]
                require(len(family) <= slots and
                        all(not (x & ~y) for x, y in zip(masks, covered_rows(family))),
                        'Invalid witness')
        positive += sum(expected)
        negative += len(expected)-sum(expected)
    require(min(positive, negative) > 0, 'Missing control type')
    return dict(positive=positive, negative=negative)


def folded(board, binary, mat, rng):
    # Use one real involution of the 7323 case. Each symmetric set of up
    # to ten test cells is coverable iff the chosen pool reaches every cell.
    g, = [row['action'] for row in json.loads((HERE/'pair-inputs.json').read_bytes())
          if row['mark'] == 7323]
    mirror = [board.index[sum(1 << g[t] for t in bits(word(box)))] for box in board.other]
    positive = negative = 0
    for _ in range(12):
        active = np.zeros(336, dtype=bool)
        weight = np.zeros(336, dtype=np.int64)
        for u in rng.sample(range(336), 5):
            r, c = board.cells[u]
            i, j = sorted((g[r], g[21+c]))
            v = board.cell_ids[i, j-21]
            active[[u, v]] = True
            weight[[u, v]] = rng.randrange(1, 1000001)
        ids = np.flatnonzero(active)
        for yes in [True, False]:
            labels = np.full(25067, -1, dtype=np.int32)
            for u in ids:
                j = int(rng.choice(mat[:, u].nonzero()[0]))
                labels[[j, mirror[j]]] = min(j, mirror[j])
            if not yes:
                for j in mat[:, ids[0]].nonzero()[0]:
                    labels[[j, mirror[j]]] = -1
            traces = mat[labels >= 0, :][:, ids].toarray().astype(np.int64)
            packed = traces @ (1 << np.arange(len(ids)))
            require(direct((1 << len(ids))-1, packed.tolist(), 12) == yes, 'Wrong example')
            out = subprocess.check_output([binary, board.path], text=True,
                                          input=group_input(active, weight, labels)).split()
            require(out[0] == ('COVER' if yes else 'EXCLUDED'), 'Orbit control failed')
            if yes:
                axes = list(map(int, out[2:]))
                family = [board.other[int(out[1])], *zip(axes[::2], axes[1::2], strict=True)]
                hit = covered_rows(family)
                require(len(family) <= 12 and all(hit[r] >> c & 1 for r, c in
                                                  (board.cells[u] for u in ids)), 'Bad orbit cover')
                positive += 1
            else:
                negative += 1
    return dict(positive=positive, negative=negative)


def run():
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        b = Board(tmp)
        mat = sparse(b).tocsc()
        first, second = build(tmp), grouped_binary(tmp)
        rng = Random(150)
        return dict(basic=controls(first, b), marked=marked(b, first, mat, rng),
                    grouped=folded(b, second, mat, rng))


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
