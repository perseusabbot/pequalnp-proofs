"""Rebuild Checkpoints 142 and 143 together and audit their printed axioms."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources():
    previous = load('previous_proof_sources', HERE.parent/'checkpoint-142/proofs.py').sources()
    current = {path.stem:path for path in (HERE/'src').glob('*.lean')}
    if previous.keys() & current.keys():
        raise ValueError('A new module shadows a previous checkpoint module')
    return {**previous, **current}


if __name__=='__main__':
    audit = load('proof_audit', HERE.parent/'checkpoint-135/replay.py')
    with TemporaryDirectory() as temp:
        audit.HERE = Path(temp)
        src = audit.HERE/'src'
        src.mkdir()
        for name, file in sources().items():
            copyfile(file, src/(name+'.lean'))
        audit.main()
