"""Replay the published statistics without requiring remote access."""
from pathlib import Path
import csv
import json
import math
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import report, stability, exact_small, finalize

def compare(file):
    with file.open(newline='') as a, (report.OUT/file.name).open(newline='') as b:
        reference, result = list(csv.reader(a)), list(csv.reader(b))
    assert len(reference) == len(result) and reference[0] == result[0], file
    for index, (x,y) in enumerate(zip(reference,result),1):
        assert len(x) == len(y)
        for label, original, generated in zip(reference[0],x,y):
            if original != generated:
                assert math.isclose(float(original),float(generated),abs_tol=1e-14,rel_tol=2e-12), (
                    file.name,index,label,original,generated)
    print('verified',file.name,len(reference)-1)

def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable consistency checks.')
    report.latest()
    stability.compute(48)
    stability.compute(96)
    exact_small.main()
    finalize.main()
    latest=report.ROOT/'latest'
    tables=sorted(latest.glob('*.csv'))
    assert len(tables) == 8
    for file in tables:
        compare(file)
    checks=json.loads((latest/'checks.json').read_bytes())
    metrics=json.loads((report.OUT/'metrics.json').read_bytes())
    for scope in ('main','full_grid'):
        for k,v in checks[scope].items():
            assert math.isclose(metrics[scope][k], v, rel_tol=2e-12, abs_tol=1e-14), (scope,k)
    print('All tables and diagnostic metrics verified.')

if __name__=='__main__':
    main()
