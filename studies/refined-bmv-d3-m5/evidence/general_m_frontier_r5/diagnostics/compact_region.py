"""Certify one specified closed log-gap rectangle across the full order range from 18."""
from fractions import Fraction
from pathlib import Path
import subprocess
import json


def band_rows(binary):
    n = 18
    while True:
        last = n + max(1,n*n//700)-1 if n < 700 else 0
        result = subprocess.check_output([str(binary), '3', '4', '5', '6', str(n), str(last), '20'], text=True)
        row = json.loads(result)
        if row['n_first'] != n or row['n_last'] != last or row['unresolved'] or sum(Fraction(v,2**k) for k,v in enumerate(row['count'])) != 1:
            raise ArithmeticError(row)
        yield row
        if last == 0:
            return
        n = last+1


if __name__ == '__main__':
    for row in band_rows(Path(__file__).resolve().with_name('compact')):
        print(json.dumps(row),flush=True)
