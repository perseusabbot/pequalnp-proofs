"""Recompute separated blocks of the completed five-rectangle search and cross-check both solvers."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'checkpoint-140'))
from at_fourteen import check
from replay import anchors, program
from input_data import geometry, require


def run(folder):
    board=folder/'board'
    board.write_text(geometry())
    orbits=folder/'orbits'
    seeds=anchors(program('anchors',folder),board,5,orbits)
    solvers=[program(name,folder) for name in ('search','hulls')]
    frozen=json.loads((HERE/'completed/five.json').read_bytes())['blocks']
    result=[]
    for b in (0,153,306):
        source=frozen[b]
        start,stop=source['start'],source['stop']
        a,h=(check(board,seeds,orbits,s,5,start,stop,1) for s in solvers)
        require(a==source,'Recomputed decisions differ from the saved five-rectangle journal')
        require(all(h[k]==a[k] for k in ('tested','physical_fixed_subsets','covers')) and not h['covers'],
                'Independent hull result differs')
        result.append(dict(block=b,color=a,hulls=h))
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path);a=ap.parse_args()
    with TemporaryDirectory() as folder:r=run(Path(folder))
    if a.output:a.output.write_text(json.dumps(r,indent=2)+'\n')
    else:require(r==json.loads((HERE/'five-samples.json').read_bytes()),'Sample receipt differs')
    print(sum(b['color']['tested'] for b in r),'five-rectangle orbits independently recomputed with two solvers')
