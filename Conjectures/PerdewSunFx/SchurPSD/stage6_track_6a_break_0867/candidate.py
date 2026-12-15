"""Offline only. Quantize the best saved continuation step, then export.

Run after price.py. The probe's fit command removes whole rays above omega 30,
rebuilds c0, refits the hats, adds dyadic slack and checks offset holdouts.
Use an explicit step to compare other snapshots, including 354 and 340.
"""
from fractions import Fraction as F
import os
from pathlib import Path
import shutil
import subprocess
import sys

from price import PROBE, SEED, WORK
from audit_0867 import canonical, protocol, require, strict, write_json


def main():
    trajectory = strict(WORK / 'trajectory.json')
    rows = trajectory['continuation']
    snapshots = [r for r in rows if (WORK / f"round{r['step']}.npz").is_file()
                 or r == rows[-1]]
    step = int(sys.argv[1]) if len(sys.argv)>1 else min(snapshots,key=lambda x:x['C'])['step']
    folder = Path('.work') / f'q{step}'
    source = SEED if step in (354,340) else WORK
    if not folder.exists():
        # The search executable resolves inputs relative to .work, never to
        # its own probe directory. Its only writes are under the new q folder.
        subprocess.run([sys.executable,'-B',PROBE/'candidate.py','fit',folder.name,
                        os.path.relpath(source,'.work'),str(step)],check=True)
    trial = strict(folder / 'comparison.json')
    details = strict(folder / 'quantized.search.json')
    spec = strict(folder / 'quantized.json')
    _, q, tail = protocol(spec)
    rates = strict('../stage3_track_b2_lean_cert/fine_12_13_trim.json')
    require(spec['p']==rates['p'] and spec['y']==['1/256']+rates['y'], 'fixed rates')
    require(trial['step']==step and trial['upper_exact']==details['upper_exact']==canonical(q)
            and tail==F(-1,262144) and all(F(b['parameter'])<=30 for b in spec['blocks']),
            'fit mismatch')
    require(q**3*1000**3 < 2*867**3 and trial['holdout_max_deficit']==0, 'candidate screen')
    summary = dict(diagnostic_only=True, solver='Nesterov-Todd', mode='lazy',
                   real_psd_block_size=3, dimensions=dict(E2=26,E4=31,Y=14,E6=36),
                   omega_grid=dict(first=0,last=48,step='1/8',export_max=30),
                   rates_p=spec['p'],rates_y=spec['y'],slowest_contact=canonical(tail),
                   steps=len(rows), seed=trajectory['seed'], trajectory=rows,
                   continuation_wall_seconds=trajectory['wall_seconds'],
                   continuation_cpu_seconds=trajectory['cpu_seconds'],
                   best_training_step=min(rows,key=lambda r:r['C'])['step'],
                   candidate=trial, fit=details,
                   holdout_points=sum(a*b for a,b in (r['shape'] for r in details['offset_holdouts'])))
    write_json(folder/'search.json',summary)
    print('selected step',step,'upper',trial['upper_decimal'],flush=True)
    for src, dst in [('quantized.json','record_cert_0867.json'),('search.json','search.json')]:
        # Retain every quantization under .work until the covers are checked.
        shutil.copyfile(folder/src,dst)


if __name__ == '__main__':
    main()
