"""Audit the completed size-14 journals against the reconstructed geometry."""
import argparse
import gzip
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'checkpoint-140'
sys.path.insert(0, str(PREVIOUS))
from replay import anchors, program
from input_data import ROWS, geometry, require
from five_at_fourteen import validate
from rectangles import covered_rows, six_rectangles


def audit(five, hulls, directory):
    board = directory/'board'
    board.write_text(geometry())
    raw_seeds = directory/'seeds'
    seeds = anchors(program('anchors',directory),board,5,raw_seeds)
    data = json.loads(five.read_bytes())
    sig = data['signature']
    require(sha256(board.read_bytes()).hexdigest() == sig['board_sha256']
            and sha256(raw_seeds.read_bytes()).hexdigest() == sig['anchors_sha256'], 'Changed inputs')
    require(all(sha256((PREVIOUS/n).read_bytes()).hexdigest() == value
                for n,value in sig['source_sha256'].items()), 'Changed five-rectangle solver')
    tested,states,mass = validate(data['blocks'],seeds)
    require(data['status'] == 'complete' and not any(b['covers'] for b in data['blocks'])
            and tested == data['tested'] == len(seeds) == 4911 and mass == data['physical_fixed_subsets']
            == comb(168,5) and states == data['search_states'], 'Incomplete five-rectangle journal')
    five_result = dict(orbit_count=tested, physical_subsets=mass, search_states=states,
                       completed_blocks=len(data['blocks']), journal_sha256=sha256(five.read_bytes()).hexdigest())
    six = PREVIOUS/'resume/six-at-14'
    seeds = [list(map(int,line.split())) for line in (six/'anchors.txt').read_text().splitlines()]
    color = gzip.decompress((six/'blocks.tsv.gz').read_bytes())
    independent = hulls.read_bytes()
    if hulls.suffix == '.gz':
        independent = gzip.decompress(independent)
    maxima = six_rectangles()
    total = cstates = hstates = count = 0
    for i,(line,previous,root) in enumerate(zip(independent.splitlines(),color.splitlines(),seeds,strict=True)):
        kind,j,holes,n = line.split()
        earlier,k,weight,count_holes,m = previous.split()
        covered = covered_rows([maxima[v] for v in root[:-1]])
        actual = sum((r & ~u).bit_count() for r,u in zip(ROWS,covered))
        require(kind == earlier == b'EXCLUDED' and int(j) == int(k) == i and actual == int(holes)
                == int(count_holes) and root[-1] == int(weight) and int(n) > 0 and int(m) > 0,'Six-rectangle decisions differ')
        total += int(weight); cstates += int(m); hstates += int(n); count += 1
    old = json.loads((PREVIOUS/'size14-six.json').read_bytes())
    require(total == comb(168,6) and count == 121572 and cstates == old['search_states']
            and sha256(color).hexdigest()==old['all_decisions_sha256'], 'Incomplete six-rectangle replay')
    return dict(five=five_result,six=dict(orbit_count=count,physical_subsets=total,
                hull_search_states=hstates,color_search_states=cstates,hull_decisions_sha256=sha256(independent).hexdigest()))


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--five',type=Path,default=HERE/'completed/five.json')
    ap.add_argument('--hulls',type=Path,default=HERE/'completed/six-hulls.tsv.gz')
    ap.add_argument('--output',type=Path)
    a=ap.parse_args()
    with TemporaryDirectory() as d:
        r=audit(a.five,a.hulls,Path(d))
    if a.output:a.output.write_text(json.dumps(r,indent=2)+'\n')
    else:require(r==json.loads((HERE/'inherited.json').read_bytes()),'Published journal receipt differs')
    print(r['five']['orbit_count'],'five-rectangle and',r['six']['orbit_count'],'six-rectangle cases audited')
