"""Bound, encode and independently check complete affine-knot rectangles with GMP."""
import json
import os
from math import comb
from pathlib import Path
import subprocess
from affine import coefficients, expansion, source_bound
from mixed import axes_of


def start_order(chart, floor=64, gain_step=4):
    height=source_bound(floor,chart)
    bits=((height.bit_length()+64)//64)*64
    co,_,_=expansion(floor+(1<<bits),chart,gain_step)
    minimum=max([1]+[1+(p-q)//(b-a) for axis in axes_of(co)
                      for (a,p),(b,q) in zip(axis,axis[1:]) if b>a])
    return minimum,max(floor,minimum)


def run(binary, chart, N, gain_step=1):
    source_height = source_bound(N,chart)
    source_bits = ((source_height.bit_length()+64)//64)*64
    base = 1<<source_bits
    co,den,removed = expansion(N+base,chart,gain_step)
    axes=axes_of(co)
    for ax in axes:
        if any((b[0]-a[0])*N+b[1]-a[1]<=0 for a,b in zip(ax,ax[1:])):
            raise ValueError(('crossing at chosen threshold',N))
    poly={k:coefficients(z,base,12) for k,z in co.items()}
    bound=sum(sum(map(abs,p)) for p in poly.values())
    for ax in axes:
        r=[(N+1)*i+p for i,p in ax]
        bound*=max(1,r[-1]-r[0])**(len(r)-1)
    bits=((bound.bit_length()+64)//64)*64
    idx=[{r:i for i,r in enumerate(ax)} for ax in axes]
    proc=subprocess.Popen([str(binary)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        print(*(len(ax) for ax in axes),len(poly),N,bits,file=proc.stdin)
        for ax in axes:
            for pair in ax:print(*pair,file=proc.stdin)
        for (i,j,p,q),z in poly.items():
            print(idx[0][i,p],idx[1][j,q],*reversed(z),file=proc.stdin)
        proc.stdin.close()
        fields=proc.stdout.read().split()
        rc=proc.wait()
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    info=dict(N=N,gain_step=gain_step,shape=list(map(len,axes)),terms=len(poly),denominators=den,removed_gains=removed,radix_bits=bits)
    if rc==2 and len(fields)==4 and fields[0]=='negative':
        return dict(**info,passed=False,negative_location=list(map(int,fields[1:])))
    if rc or len(fields)!=5 or fields[0]!='passed':
        raise ArithmeticError(('incomplete GMP transform',rc,fields))
    positive,zero,nz,degree=map(int,fields[1:])
    a,b=info['shape']
    if positive+zero!=a*b*(24+a+b)//2 or not (0<nz<=a*b):
        raise ArithmeticError('inconsistent polynomial count')
    return dict(**info,passed=True,positive_coefficients=positive,zero_coefficients=zero,nonzero_pivots=nz,max_degree=degree)


if __name__=='__main__':
    import sys
    for name in sys.argv[1:]:
        p=tuple(map(int,name))
        print(json.dumps(dict(p=p,**run(Path(__file__).resolve().with_name('uniform'),((p,1),),64))),flush=True)
