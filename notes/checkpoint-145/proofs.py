"""Rebuild the quartet descent certificate and its inherited Lean proofs."""
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
import argparse
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import higher
import nine
from importlib.util import module_from_spec, spec_from_file_location


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(upstream, generated):
    ancestor = load('checkpoint144_proofs', HERE.parent/'checkpoint-144/proofs.py')
    inherited = ancestor.sources(upstream, generated/'previous')
    matrix = upstream/'lean/PEqualNP/Outside/L_meta_9338.lean'
    base = nine.generate(matrix, generated)
    extra = higher.generate(matrix, generated)
    current = {f.stem:f for f in (HERE/'src').glob('*.lean')}
    for filename in base['generated_source_sha256'] | extra['generated_source_sha256']:
        path = generated/filename
        if path.stem in current:
            raise ValueError('Generated source shadows a handwritten module')
        current[path.stem] = path
    if current.keys() & inherited.keys():
        raise ValueError('A proof module shadows a previous checkpoint')
    return {**inherited,**current}


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('upstream',type=Path)
    parser.add_argument('--build',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=1)
    args = parser.parse_args()
    audit = load('lean_audit', HERE.parent/'checkpoint-135/replay.py')
    with TemporaryDirectory() as folder:
        audit.HERE = Path(folder)
        src = audit.HERE/'src'
        src.mkdir()
        for name,path in sources(args.upstream.resolve(),audit.HERE/'generated').items():
            copyfile(path,src/(name+'.lean'))
        audit.main()
