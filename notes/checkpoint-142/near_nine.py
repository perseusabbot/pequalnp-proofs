"""Audit the complete single-omission search with five retained members of the 334-cell family."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'checkpoint-136'))
from windows import controls,instance
from repairs import SEED,ROWS,anchors,formula,group,maps_on_seed,require,residual,sat_case

OLD=HERE.parent/'checkpoint-136'
JOURNAL=HERE/'completed14/near-nine.json'
SAMPLES=(5672,1636)


def audit():
    raw=JOURNAL.read_bytes()
    journal=json.loads(raw)
    data=instance(9)
    signature=dict(mode='near-nine',source_sha256=sha256((OLD/'window.cpp').read_bytes()).hexdigest(),
                   input_sha256=sha256(data).hexdigest())
    require(journal['signature']==signature and journal['candidate'] is None,'Wrong source, input or verdict')
    occupied=[0]*21
    for a,b in SEED:
        for r in range(21):
            if a>>r&1:occupied[r]|=b
    require(len(SEED)==14 and len({tuple(b) for b in SEED})==14 and
            all(not(m & ~r) for m,r in zip(occupied,ROWS)) and sum(x.bit_count() for x in occupied)==334,
            'Expected fourteen distinct legal rectangles covering 334 zeros')
    elements=group()
    reps,counts=anchors(elements,maps_on_seed(elements),5)
    decisions=journal['excluded']
    require(set(decisions)=={str(m) for m in reps} and all(type(n) is int and n>0 for n in decisions.values()),
            'The journal must exclude exactly one representative from every orbit')
    old=json.loads((HERE.parent/'checkpoint-140/resume/near-nine/decisions.json').read_bytes())
    require(old['signature']==signature and old['candidate'] is None and
            all(decisions.get(m)==n for m,n in old['excluded'].items()),'Earlier decisions changed')
    sigma={str(k):v for k,v in counts['by_stabilizer'].items()}
    require(sum(len(elements)*n//int(k) for k,n in sigma.items())==counts['distinct_images'],
            'Physical count mismatch')
    largest_mask=max(reps,key=lambda m:decisions[str(m)])
    result=dict(retained=5,remaining_rectangles=9,allowed_omissions=1,required_cells=335,
                group_order=len(elements),original_subsets=counts['seed_subsets'],excluded_orbits=len(reps),
                orbits_by_stabilizer_order=sigma,distinct_retained_five_sets=counts['distinct_images'],
                search_states=sum(decisions.values()),prior_decisions_matched=len(old['excluded']),
                largest_case=dict(mask=largest_mask,states=decisions[str(largest_mask)]),
                window_samples=[dict(mask=m,residual_cells=len(residual(m)[0]),states=decisions[str(m)]) for m in SAMPLES],
                raw_journal_sha256=sha256(raw).hexdigest(),**signature)
    return result,decisions


def replay(decisions):
    data=instance(9)
    with TemporaryDirectory() as folder:
        binary=Path(folder)/'window'
        subprocess.run(['c++','-std=c++20','-O3',str(OLD/'window.cpp'),'-o',str(binary)],check=True)
        controls(binary)
        for m in SAMPLES:
            line=subprocess.check_output([binary],input=data+f'{m} 1\n'.encode()).decode().strip()
            require(line==f'EXCLUDED {m} {decisions[str(m)]}','Replayed search tree differs')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--replay',action='store_true',help='Recompute the two smallest recorded trees')
    ap.add_argument('--sat',metavar='CADICAL',help='Independently check a residual with nine colors and one omitted cell')
    a=ap.parse_args()
    result,decisions=audit()
    if a.replay:replay(decisions)
    if a.sat:
        m=SAMPLES[0]
        require(sat_case(m,True,a.sat) is None,'Independent SAT encoding found a repair')
    if a.output:a.output.write_text(json.dumps(result,indent=2)+'\n')
    else:require(result==json.loads((HERE/'near-nine.json').read_bytes()),'Saved neighborhood evidence differs')
    print(result['excluded_orbits'],'orbits;',result['distinct_retained_five_sets'],'distinct retained sets;',
          result['search_states'],'states')
