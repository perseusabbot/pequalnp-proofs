"""Find integer weight bounds for the least quartet at each of the four remaining budgets."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import nine

HERE = Path(__file__).resolve().parent


def computed(matrix):
    board, quartets, parents, children = nine.load_data(matrix)
    moves = json.loads(gzip.decompress((HERE / 'quartet-moves.json.gz').read_bytes()))
    routes = nine.transport(moves, nine.symmetries(board, matrix), quartets)
    bank = {key: parents[key]+children[key] for key in ('records','masses','caps','maximum')}
    entries = []
    limits = []
    for count in range(10, 14):
        q, budget = count-4, 13-count
        excluded = {}
        for i, record in enumerate(bank['records']):
            k = record['quartet']
            if k in excluded:
                continue
            loads = sorted((int(load) for h, load in enumerate(bank['maximum'][i]) if not routes[k][h]),
                           reverse=True)
            d = loads[q-1] if len(loads) >= q else 0
            bound = q*d + sum(max(0, load-d) for load in loads)
            nine.require(bound == sum(loads[:q]), 'Threshold fails to reproduce the distinct-load bound')
            if budget*bank['caps'][i]+bound < bank['masses'][i]:
                excluded[k] = (i+1)+1024*d
        survivors = [k for k in range(len(quartets)) if k not in excluded]
        limits.append(dict(maximum_count=count, exceptional_budget=budget, excluded_least_quartets=len(excluded),
                           remaining_least_quartets=len(survivors), surviving_indices=survivors))
        entries.extend(excluded.get(k, 0) for k in range(len(quartets)))
    name = 'HigherQuartets.lean'
    width = max(entries).bit_length()
    blocks = [entries[j:j+235] for j in range(0, len(entries), 235)]
    masks = [sum(1 << k for k, value in enumerate(row) if value) for row in blocks]
    source = (HERE / 'src' / (name+'.in')).read_text()
    source = source.replace('__WIDTH__', str(width)).replace('__ENTRIES__', nine.seven.array(
        hex(nine.seven.pack(row, width)) for row in blocks))
    source = source.replace('__MASKS__', nine.seven.array(map(hex, masks))).replace(
        '__CHECK_SLICES__', nine.seven.slices('allHigher','check',235,3))
    return {name: source}, dict(cases=limits, generated_source_sha256={name: sha256(source.encode()).hexdigest()})


def generate(matrix, destination=None):
    files, stats = computed(matrix)
    nine.require(stats == json.loads((HERE / 'higher.json').read_bytes()), 'Higher-count quartet receipt differs')
    if destination is not None:
        destination.mkdir(parents=True, exist_ok=True)
        for name, source in files.items():
            (destination / name).write_text(source)
    return stats


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('--generate', type=Path)
    args = parser.parse_args()
    for row in generate(args.matrix, args.generate)['cases']:
        print(f"{row['maximum_count']} maximum rectangles: {row['remaining_least_quartets']} surviving quartet indices")
