"""Force the rebalancing step on small boards and compare against direct unions."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from solver import compile_engine
import search_controls


def test():
    # The test harness names its two binaries after the two historical engines.
    # Here they stand for our 40-step and 60-step schedules.
    search_controls.compile_search = lambda folder, ref: compile_engine(folder, not ref, exercise=True)
    with TemporaryDirectory() as folder:
        result = search_controls.tests(Path(folder))
    result['engines'] = ['40 steps', '60 steps']
    return result


if __name__ == '__main__':
    print(json.dumps(test(), indent=2))
