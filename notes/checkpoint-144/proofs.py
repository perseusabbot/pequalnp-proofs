"""Generate the finite tables, rebuild the pinned Lean project and audit the checkpoint theorems."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from shutil import copyfile
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from eight import generate


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(upstream, generated):
    prior = load('prior_proofs', HERE.parent / 'checkpoint-143/proofs.py').sources()
    stats = generate(upstream / 'lean/PEqualNP/Outside/L_meta_9338.lean', generated)
    current = {p.stem: p for p in (HERE / 'src').glob('*.lean')}
    for name in stats['generated_sha256']:
        path = generated / name
        if path.stem in current:
            raise ValueError('Generated table shadows another module')
        current[path.stem] = path
    if current.keys() & prior.keys():
        raise ValueError('A proof module shadows the inherited sources')
    return {**prior, **current}


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream', type=Path)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    audit = load('proof_audit', HERE.parent / 'checkpoint-135/replay.py')
    with TemporaryDirectory() as temp:
        audit.HERE = Path(temp)
        src = audit.HERE / 'src'
        src.mkdir()
        for name, path in sources(args.upstream.resolve(), audit.HERE / 'tables').items():
            copyfile(path, src / (name+'.lean'))
        audit.main()
