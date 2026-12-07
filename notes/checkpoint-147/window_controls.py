"""Compare the one-omission coloring search to direct unions on every 3 by 3 board."""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/'checkpoint-136/window.cpp'


def cells(rows, cols):
    return sum(cols << (3*r) for r in range(3) if rows >> r & 1)


def test(binary):
    boxes = {cells(r, c) for r, c in product(range(8), repeat=2)}
    counts = Counter()
    for board in range(512):
        rows = [(board >> (3*r)) & 7 for r in range(3)] + [0]*18
        legal = {b for b in boxes if b & ~board == 0}
        attainable = {0}
        for slots in (1, 2):
            attainable = {s | b for s in attainable for b in legal}
            best = max(s.bit_count() for s in attainable)
            keep = (1 << (14-slots))-1
            for omissions in (0, 1):
                data = [f'21 14 {slots}', ' '.join(map(str, rows)), *(['0 0']*14), f'{keep} {omissions}']
                result = subprocess.check_output([binary], input='\n'.join(data)+'\n', text=True).splitlines()
                verdict, mask, _ = result[0].split()
                expected = board.bit_count()-best <= omissions
                if int(mask) != keep or verdict != ('COVER' if expected else 'EXCLUDED'):
                    raise ValueError((board, slots, omissions, verdict))
                if expected:
                    recovered = 0
                    for line in result[1:]:
                        r, c = map(int, line.split())
                        if r > 7 or c > 7 or (cells(r, c) & ~board):
                            raise ValueError('Illegal returned rectangle')
                        recovered |= cells(r, c)
                    if len(result) != 15 or (board & ~recovered).bit_count() > omissions:
                        raise ValueError('Returned rectangles miss too many cells')
                counts[slots, omissions, verdict] += 1
    return counts


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/'window'
        subprocess.run(['c++', '-O3', '-std=c++20', str(SOURCE), '-o', str(binary)], check=True)
        result = test(binary)
    for (slots, holes, verdict), count in sorted(result.items()):
        print(slots, 'slots,', holes, 'omissions,', verdict, count)
    assert sum(result.values()) == 2048
