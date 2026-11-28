"""Check all fourteen formal terminal measures against the search witnesses and posted matrix."""
import argparse
import json
from pathlib import Path

import numpy as np

from inputs import Checker, HERE, array, flags, packed, require


def check(matrix):
    checker = Checker(matrix)
    source = (HERE/'src/TerminalWeights.lean').read_text()
    cases = json.loads((HERE/'weight-terminals.json').read_bytes())
    require(len(cases) == 14 and array(source, 'markedIds') == [r['maximum'] for r in cases],
            'Formal and search terminal families differ')
    data = packed(array(source, 'diagonals'), 8, len(cases), checker)
    caps = array(source, 'tLim')
    flags(source, 8, caps)
    margins = []
    for r, column, cap in zip(cases, data, caps, strict=True):
        ids = r['maximum']
        require(ids == sorted(set(ids)) and all(0 <= h < 168 for h in ids), 'Invalid terminal labels')
        weights = np.zeros(336, dtype=np.int64)
        entries = [(p, q, 1) for p, q in r['clique']] if 'clique' in r else r['positive_weights']
        for p, q, value in entries:
            i = checker.coords[p, q]
            require(weights[i] == 0 and type(value) is int and 0 < value < 128, 'Invalid terminal entry')
            weights[i] = value
        require(np.array_equal(weights, column), 'Lean and search terminal weights differ')
        require(all(not weights[checker.box_cells(checker.maximum[h])].any() for h in ids),
                'Terminal weight overlaps a marked rectangle')
        require(checker.loads(weights).max() == cap, 'Terminal cap differs from the ordinary inventory')
        margin = int(weights.sum()) - (13 - len(ids)) * cap
        require(margin > 0, 'A terminal inequality fails')
        margins.append(margin)
    return margins


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    margins = check(parser.parse_args().matrix)
    print(len(margins), 'terminal families verified across', 441 * len(margins),
          'formal cell entries; smallest integer margin', min(margins))
