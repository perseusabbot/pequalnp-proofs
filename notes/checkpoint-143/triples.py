"""Replay the size-fourteen three-maximum frontier on the independently enumerated C++ board."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'checkpoint-142'
sys.path.insert(0, str(PREVIOUS))
from frontier import Board, parsed, receipts, require
from frontier_dual import certificates
from frontier_filter import rows


def run(folder):
    board = Board(folder)
    dual = certificates(HERE/'three-dual.json.gz')
    filters = rows(PREVIOUS/'completed14/three-filter.tsv')
    trees = receipts(HERE/'three.tsv')
    solver = folder/'certificate-check'
    subprocess.run(['c++','-std=c++20','-O3','-Wno-return-type',str(PREVIOUS/'frontier_certificates.cpp'),
                    '-o',str(solver)],check=True)
    proof_keys = set(dual) | set(filters)
    needed = set(trees) - proof_keys
    complete = []
    independent = []
    totals = Counter()
    digest = sha256()
    for i, seed in enumerate(board.seeds):
        _, w, marks = board.root(i)
        requests = []
        expected = []
        for e in sorted(marks):
            key = i,e
            head = [i,e,*seed[:3]]
            if key in dual:
                requests.append([*head,'dual',0,*w,*dual[key]])
                expected.append((*key,'dual'))
            if key in filters:
                mult, kind, value = filters[key]
                require(mult == marks[e][0], 'Filter multiplicity differs')
                requests.append([*head,kind,value,*w])
                expected.append((*key,kind))
            if key in trees:
                require(parsed(trees[key])[2:4] == marks[e], 'Tree mark differs from board')
                totals['trees'] += 1
        data = ''.join(' '.join(map(str,r))+'\n' for r in requests)
        transcript = subprocess.check_output([solver,board.path],input=data,text=True)
        digest.update(transcript.encode())
        replies = transcript.splitlines()
        require(len(replies) == len(expected), 'Omitted C++ verdict')
        for line,(orbit,mark,kind) in zip(replies,expected,strict=True):
            fields = line.split()
            require(fields[:3] == [str(orbit),str(mark),kind], 'Unexpected C++ verdict')
            totals['duals' if kind=='dual' else 'filters'] += 1
        keys = {(i,e) for e in marks}
        if keys <= proof_keys:
            independent.append(i)
        if keys <= proof_keys | set(trees):
            complete.append(i)
    require(totals['duals']==len(dual) and totals['filters']==len(filters) and totals['trees']==len(trees),
            'Certificate for unknown case')
    report = json.loads((HERE/'three.json').read_text())
    require(complete==report['excluded_triple_orbits'] and
            len(proof_keys|set(trees))==report['excluded_marked_representatives'], 'Frontier totals differ')
    return dict(cpp_duals=totals['duals'],cpp_filters=totals['filters'],tree_decisions=len(trees),
                required_tree_decisions=len(needed),tree_states=sum(parsed(trees[k])[-1] for k in needed),
                complete_from_weights_and_filters=independent,complete_orbits=complete,
                physical_triples_excluded=sum(board.seeds[i][3] for i in complete),
                transcript_sha256=digest.hexdigest())


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    with TemporaryDirectory() as temp:
        record=run(Path(temp))
    dest=HERE/'three-check.json'
    if args.write:
        dest.write_text(json.dumps(record,indent=2)+'\n')
    else:
        require(record==json.loads(dest.read_text()),'C++ replay differs from the published receipt')
    print(record['cpp_duals'],'integer weights and',record['cpp_filters'],'cell/area obstructions verified')
