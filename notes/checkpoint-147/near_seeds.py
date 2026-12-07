"""Check the three Lean witnesses directly against the posted row masks and the saved rectangle data."""
from pathlib import Path
from argparse import ArgumentParser
import json
import re

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_text())


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--notes', type=Path, default=HERE.parent)
    p.add_argument('--lean', type=Path, default=HERE/'src/NearSeeds.lean')
    args = p.parse_args()
    rows = read(args.notes/'checkpoint-134/board.json')['forbidden_row_masks']
    old = list(map(tuple,read(args.notes/'checkpoint-133/plane-examples.json')['unrestricted']['rectangles']))
    record = read(HERE/'eight-maximum-seed.json')
    seven = old.copy()
    seven[2], seven[11] = (131121,835908), (1095200,141)
    eight = list(map(tuple,record['rectangles']))
    kept = {r for i,r in enumerate(old) if i not in record['removed_indices']}
    check(set(eight) == kept | set(map(tuple,record['added_rectangles'])), 'Eight-maximum replacement differs')
    lean = args.lean.read_text()
    posted = re.search(r'def forbiddenRows : List ℕ := (\[[^\]]+\])', lean)
    check(posted and json.loads(posted[1]) == rows, 'Lean and posted row masks differ')
    for count,family,holes in [(7,seven,[(6,18),(13,10)]), (8,eight,[(11,13),(14,11)]), (9,old,[(6,18),(13,10)])]:
        declaration = re.search(rf'def family{count} : List BoxMask := \[(.*?)\]', lean, re.S)
        check(declaration is not None, 'Missing Lean family')
        source = [tuple(map(int,x)) for x in re.findall(r'\((\d+), (\d+)\)', declaration[1])]
        check(source==family and len(set(family))==len(family)==14, 'Incorrect family')
        missing = []
        for i,mask in enumerate(rows):
            used = 0
            for a,b in family:
                if a >> i & 1:
                    used |= b
            check(not used & mask, 'A rectangle meets a forbidden cell')
            missing.extend((i,j) for j in range(21) if not (mask|used) >> j & 1)
        check(sum(21-r.bit_count() for r in rows)-len(missing)==334 and missing==holes,'Coverage or holes differ')
        check(sum(a.bit_count()==b.bit_count()==6 for a,b in family)==count, 'Six-by-six count differs')
        if count == 8:
            check([list(q) for q in missing]==record['holes'] and record['maximum_rectangles']==8 and record['covered']==334,
                  'Eight-maximum record differs')
        print(f'{count} six-by-six rectangles, 334 covered, holes {missing}')


if __name__ == '__main__':
    main()
