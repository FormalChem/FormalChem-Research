"""Unordered affine annihilators. Verify every polynomial coefficient exactly.

No sortedness is required to integrate (exp(-lambda*x)*f)' backwards.
Allow negative intercept differences, use an absolute majorant, and keep
the slopes lexicographically nondecreasing. Use R5's generator read-only.
"""
import json
from pathlib import Path
from time import monotonic
import tempfile
import os
import subprocess
import sys
import resource
from finite import r5

HERE = Path(__file__).resolve().parent
def signed_backend():
    s = r5.CPP_SOURCE
    s = s.replace('void __gmpz_mul_ui(', 'void __gmpz_submul_ui(Z*,const Z*,unsigned long); void __gmpz_mul_ui(')
    s = s.replace('high.slope<low.slope || offset<=0','high.slope<low.slope || (!slope && offset<=0)')
    s = s.replace('__gmpz_addmul_ui(&temp,&val,offset);',
                  'if(offset<0)__gmpz_submul_ui(&temp,&val,-offset);else __gmpz_addmul_ui(&temp,&val,offset);')
    if 'if(offset<0)' not in s or '|| offset<=0' in s:
        raise ValueError('unexpected upstream template')
    return s

def tail(exe, name, chart, start):
    tic = monotonic()
    base=1<<256
    if 2*r5.source_bound(start, chart)>=base:
        raise OverflowError('amplitudes')
    co,den,gmin=r5.expansion(start+base,chart,4)
    axes=r5.axes_of(co)
    pol={k:r5.coefficients(z,base,12) for k,z in co.items()}
    height=sum(sum(map(abs,v)) for v in pol.values())
    widths=[]
    for ax in axes:
        # Each surviving amplitude is multiplied by a prefix of the differences.
        # Its l1 norm is bounded even if the rows cross at integer or real M.
        sizes=[abs((i-k)*start+p-q)+abs(i-k)
               for h,(i,p) in enumerate(ax) for k,q in ax[:h]]
        width=max([1]+sizes)
        height*=width**(len(ax)-1)
        widths.append(width)
    bits=((height.bit_length()+64)//64)*64
    idx=[{v:i for i,v in enumerate(ax)} for ax in axes]
    lines=[' '.join(map(str,(*map(len,axes),len(pol),start,bits)))]
    lines.extend(f'{a} {b}' for ax in axes for a,b in ax)
    for (i,j,p,q),v in pol.items():
        lines.append(' '.join(map(str,(idx[0][i,p],idx[1][j,q],*reversed(v)))))
    job=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',text=True,capture_output=True)
    status,*counts=job.stdout.split()
    data=dict(name=name,start=start,terms=len(co),shape=list(map(len,axes)),den=den,removed=gmin,
              bits=bits,widths=widths,status=status,wall_s=round(monotonic()-tic,3),
              cumulative_max_child_rss_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if status=='negative' and job.returncode==2:
        return dict(data,first_negative=list(map(int,counts)))
    job.check_returncode()
    pos,zero,nz,degree=map(int,counts)
    a,b=data['shape']
    if status!='passed' or pos+zero!=a*b*(24+a+b)//2 or not nz:
        raise ArithmeticError(job.stdout)
    return dict(data,positive=pos,zero=zero,nonzero_pivots=nz,max_degree=degree)

def main(start):
    out=[]
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        exe=Path(tmp)/'signed'
        subprocess.run(['g++','-std=c++17','-O2','-x','c++','-','-l:libgmp.so.10','-o',str(exe)],
                       input=signed_backend(),text=True,env={**os.environ,'TMPDIR':tmp},check=True)
        for name,row in r5.certificate_rows():
            data=tail(exe,name,row,start)
            print(json.dumps(data),flush=True)
            out.append(data)
    (HERE/f'uniform_{start}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1)
