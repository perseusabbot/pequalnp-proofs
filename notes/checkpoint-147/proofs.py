"""Build the Checkpoint 147 Lean modules and independently check their compiled proofs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(proj, env, argv):
    p = subprocess.run(argv, cwd=proj, env=env, text=True, capture_output=True)
    if p.returncode:
        raise RuntimeError(p.stdout+p.stderr)
    return p.stdout+p.stderr


def audit(upstream, build):
    project = upstream.resolve()/'lean'
    sources = HERE/'src'
    toolchain = (project/'lean-toolchain').read_text().strip()
    require(toolchain.endswith('v4.36.0'), 'Expected the pinned Lean 4.36.0 project')
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    paths = run(project, env, ['lake', 'env', 'printenv', 'LEAN_PATH']).strip().split(os.pathsep)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *((project/x).resolve() for x in paths)]))
    lean = run(project, env, ['lake', 'env', 'which', 'lean']).strip()
    checker = str(Path(lean).with_name('leanchecker'))
    card = json.loads((HERE.parent/'checkpoint-146/card.json').read_bytes())['statement']
    require((sources/'MatchesCard.lean').read_text().count('('+card+')') == 2,
            'Archived statement differs')
    upper = project/'PEqualNP/Outside/L_meta_9351.lean'
    require(sha256(upper.read_bytes()).hexdigest() == '44969209a8127ad236e3afd380c9c6a5ea432999a83c627a65b93f29584e1a61',
            'Expected the published construction')
    upper_witness = upper.read_text().split('def cover :', 1)[1].split(']', 1)[0]
    require(upper_witness in (sources/'Sharp15.lean').read_text(), 'Construction literal differs')
    modules = sorted(p.stem for p in sources.glob('*.lean') if p.stem != 'MatchesCard') + ['MatchesCard']
    rec = {}
    for name in modules:
        source = sources/(name+'.lean')
        out = run(project, env, [lean, '-j1', '-R', str(sources), '-o', str(build/(name+'.olean')), str(source)])
        require('warning:' not in out and 'error:' not in out, f'Lean diagnostics for {name}: {out}')
        expected = re.findall(r'^#print axioms (\S+)', source.read_text(), re.M)
        printed = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", out)
        require(len(printed)==len(expected) and all(n.endswith(e) for e,(n,_) in zip(expected,printed)),
                f'Unexpected axiom audit for {name}')
        for n, axioms in printed:
            require(not axioms or set(axioms.split(', ')) <= AXIOMS, f'Unexpected axioms in {n}')
        replay = run(project, env, [checker, '-v', name])
        require('replaying '+name in replay, 'Object checker did not replay '+name)
        rec[name] = dict(bytes=source.stat().st_size, sha256=sha256(source.read_bytes()).hexdigest(),
                         axioms=out.splitlines(), object_replayed=True)
    print(json.dumps(rec, indent=2))


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('upstream', type=Path, help='upstream checkout with mathlib installed')
    args = p.parse_args()
    with TemporaryDirectory() as folder:
        audit(args.upstream, Path(folder))
