"""Replay R6 using the Python standard library and the consolidated certificate."""
from pathlib import Path
import json
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
CHECKS=('quartic','quintic','obstruction','grid','pivot_witness','affine')

if __name__=='__main__':
    if not (HERE/'FINDINGS_R6.json').is_file():
        raise FileNotFoundError('FINDINGS_R6.json')
    env={**os.environ,'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','PYTHONDONTWRITEBYTECODE':'1'}
    for check in CHECKS:
        name=f'check_{check}'
        run=subprocess.run([sys.executable,'-B',str(HERE/(name+'.py'))],env=env,cwd=HERE,check=True,stdout=subprocess.PIPE)
        expected=(HERE/(name+'.log')).read_bytes()
        if run.stdout!=expected:
            raise ArithmeticError(f'{name} disagrees with the retained exact output')
        print(json.dumps(dict(check=name,exit_code=run.returncode,exact_log_match=True)),flush=True)
