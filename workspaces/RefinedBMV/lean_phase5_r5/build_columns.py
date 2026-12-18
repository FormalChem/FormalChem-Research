#!/usr/bin/env python3
"""Compile independent kernel checks, one queued process per file."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
OBJ = HERE / '.olean_r5'


def module(name):
    path = OBJ / (name+'.olean')
    source = HERE / (name+'.lean')
    tag = name.split('Check',1)[1].rsplit('_',1)[0]
    inputs = [source, OBJ / 'WordKernel.olean', OBJ / ('AffineRow'+tag+'.olean')]
    if args.resume and path.exists() and all(path.stat().st_mtime_ns >= p.stat().st_mtime_ns for p in inputs):
        print('reuse',name,flush=True)
        return 0
    if time.time() >= args.deadline:
        return 124
    p = subprocess.run(['./run_lean.sh',name],cwd=HERE,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,flush=True,end='')
    return p.returncode


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--resume',action='store_true')
    parser.add_argument('--deadline',type=float,default=time.time()+12*3600)
    parser.add_argument('--jobs',type=int,choices=(1,2,3),default=3)
    parser.add_argument('rows',nargs='+')
    args=parser.parse_args()
    os.chdir(HERE)
    for tag in args.rows:
        columns=sorted((p.stem for p in HERE.glob(f'AffineCheck{tag}_*.lean')),
                       key=lambda name:int(name.rsplit('_',1)[1]))
        if not columns:
            sys.exit(f'No modules for {tag}')
        print(f'[row] {tag} modules={len(columns)}',flush=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results=list(pool.map(module,columns))
        if any(results):
            print('nonzero exits',[(n,r) for n,r in zip(columns,results) if r],flush=True)
            sys.exit(1)
        if time.time()>=args.deadline:
            sys.exit(124)
        subprocess.run(['./run_lean.sh',f'AffineCertified{tag}'],check=True)
