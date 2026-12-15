#!/usr/bin/env python3
"""Independent exact arithmetic replay of the actual Lean literals, outside Lean."""
from pathlib import Path
from time import monotonic
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "phase5_design" / "probes_5b"))
from uniform import r5, signed_backend


def raw_table(name, chart):
    tag = ''.join(c if c.isdigit() else '_' for c in name)
    src = (HERE / ('AffineRow'+tag+'.lean')).read_text()
    width = int(re.search(r'width := (\d+)',src)[1])
    xs = [tuple(map(int, p)) for p in re.findall(r'⟨(\d+),(-?\d+)⟩',src)]
    ys = []
    table = {}
    base = 2**width
    for aj,bj,word in re.findall(r'⟨(\d+),(-?\d+),digits "([0-9a-f]+)"⟩',src):
        ys.append((int(aj),int(bj)))
        w = int(word,16)
        for i in range(len(xs)):
            p = []
            for _ in range(13):
                w,z = divmod(w,base)
                p.append(z-base//2)
            if any(p):
                table[i,len(ys)-1]=p
        if w:
            raise ArithmeticError('extra lanes')
    base = 2**256
    if base <= 2*r5.source_bound(1,chart):
        raise ArithmeticError('source bound')
    ref,den,removed = r5.expansion(1+base,chart,4)
    if [xs,ys] != r5.axes_of(ref) or len(table)!=len(ref):
        raise ArithmeticError('shape')
    for (i,j),p in table.items():
        a,b = xs[i]
        c,d = ys[j]
        if p!=r5.coefficients(ref[a,c,b,d],base,12):
            raise ArithmeticError('source coefficient')
    return xs,ys,table


def run(exe, name, chart):
    start=monotonic()
    xs,ys,table = raw_table(name, chart)
    height = sum(sum(abs(z) for z in cs) for cs in table.values())
    for axis in [xs,ys]:
        step = max(abs(i-j)+abs(i+a-j-b) for i,a in axis for j,b in axis)
        height *= max(step,1)**(len(axis)-1)
    bits = ((height.bit_length()+64)//64)*64
    data=[f'{len(xs)} {len(ys)} {len(table)} 1 {bits}']
    data.extend(f'{a} {b}' for a,b in xs+ys)
    data.extend(' '.join(map(str,(i,j,*reversed(v)))) for (i,j),v in sorted(table.items()))
    report = subprocess.run([exe],input='\n'.join(data)+'\n',capture_output=True,
                            text=True,check=True)
    status,p,z,nz,degree=report.stdout.split()
    if status!='passed' or int(p)+int(z)!=len(xs)*len(ys)*(24+len(xs)+len(ys))//2:
        raise ArithmeticError(report.stdout)
    print(f'{name} shape={len(xs)}x{len(ys)} terms={len(table)} bits={bits} '
          f'positive={p} zero={z} nonzero_pivots={nz} max_degree={degree} '
          f'wall_s={monotonic()-start:.2f}',flush=True)
    return len(table),int(p),int(z)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=HERE/'.olean_r5') as work:
        exe = Path(work)/'signed'
        subprocess.run(['g++','-std=c++17','-O2','-x','c++','-','-l:libgmp.so.10','-o',exe],
                       input=signed_backend(),env={**os.environ,'TMPDIR':work},text=True,check=True)
        results = [run(exe,name,chart) for name,chart in r5.certificate_rows()]
        print('C++/GMP sums (terms, positive, zero)', *map(sum,zip(*results)))
