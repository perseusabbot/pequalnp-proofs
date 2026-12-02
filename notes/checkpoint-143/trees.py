"""Rebuild the independent search decisions needed for two complete orbits and sample the other roots."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent/'checkpoint-142'
sys.path.insert(0,str(PRIOR))
from frontier import parsed, receipts, require
from frontier_filter import rows


def sample():
    filters = rows(PRIOR/'completed14/three-filter.tsv')
    weights = json.loads(gzip.decompress((HERE/'three-dual.json.gz').read_bytes()))
    covered = set(filters) | {(i,e) for i,e,_ in weights}
    trees = receipts(HERE/'three.tsv')
    remaining = set(trees) - covered
    selected = []
    for i in sorted({i for i,_ in remaining}):
        options = sorted((parsed(trees[k])[-1], k) for k in remaining if k[0] == i)
        selected.extend(k for _,k in (options if i in (4,15) else options[:1]))
    with TemporaryDirectory() as temp:
        path = Path(temp)/'selected.tsv'
        path.write_text(''.join(trees[k]+'\n' for k in selected))
        args = [sys.executable,'-B',str(PRIOR/'frontier.py'),'replay','--journal',str(path),'--orbits',
                *map(str, sorted({k[0] for k in selected}))]
        output = subprocess.check_output(args,text=True)
    require(f'{len(selected)} marked searches reproduced' in output,'Replay count differs')
    return dict(cases=[list(k) for k in selected], nodes=sum(parsed(trees[k])[-1] for k in selected))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    result=sample()
    path=HERE/'tree-replay.json'
    if args.write:
        path.write_text(json.dumps(result,indent=2)+'\n')
    else:
        require(result==json.loads(path.read_text()),'Sample selection differs')
    print(len(result['cases']),'searches reproduced exactly across',result['nodes'],'nodes')
