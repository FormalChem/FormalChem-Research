"""Replay the R7 independent exact checks and validate the consolidated payload."""
import json
import os
from pathlib import Path
import subprocess
import sys
from verify import GRID5_LDL, read
HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    if not __debug__:raise RuntimeError('ordinary Python assertions required')
    master = HERE/'FINDINGS_R7.json'
    if master.exists():
        result = json.loads(master.read_text())
    else:
        from assemble import render
        result = json.loads(render())
    payload=result['exact_payloads']
    actual={p.name for p in HERE.glob('*.json') if p != master} | {GRID5_LDL}
    assert len(payload)==27 and actual==set(payload)
    for name,v in payload.items():assert read(name)==v,name
    print(json.dumps(dict(check='consolidated_payloads',count=len(payload),residual=0)),flush=True)
    env={**os.environ,'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1','PYTHONDONTWRITEBYTECODE':'1'}
    for script,args in [('verify.py',['grid','dual','pooled','band','variance']),('verify_grid_boxes.py',[]),('verify_examples.py',[]),('verify_cone.py',['witnesses','all_n'])]:
        cmd=[sys.executable,'-B',script,*args]
        print(json.dumps(dict(run=cmd[1:])),flush=True)
        if script == 'verify_grid_boxes.py':
            boxes = subprocess.check_output(cmd, cwd=HERE, env=env)
            assert boxes == (HERE/'grids_box.log').read_bytes()
            assert [json.loads(s) for s in boxes.splitlines()] == result['track_A']['finite_spectrum']['neighborhoods']
            sys.stdout.buffer.write(boxes)
            sys.stdout.buffer.flush()
        else:
            subprocess.run(cmd,cwd=HERE,env=env,check=True)
    print(json.dumps(dict(result='all_exact_checks_passed',lean='not_run')),flush=True)
