"""All orders, using a single GMP bit-mask test per up-to-eight consecutive pivots.
No scalar digit iteration in this backend. The pointwise coefficient count
is still the full tensor size. Use the same source generator as uniform.py.
"""
from pathlib import Path
import os
import subprocess
import tempfile
from time import monotonic
import json
import resource
from uniform import signed_backend, HERE, r5

def backend():
    s=signed_backend()
    s=s.replace('void __gmpz_init(Z*);', '''
void __gmpz_and(Z*,const Z*,const Z*);
void __gmpz_setbit(Z*,unsigned long);
void __gmpz_init(Z*);''')
    s=s.replace('int degree=-1, stride=bits/64;', '''
    int stride=bits/64, tile=8, slots=11+nx+ny;
    Int mask, batch, errors;
    for(int i=0;i<tile*slots;i++) __gmpz_setbit(&mask,(i+1)*bits-1);
    unsigned long tests=0;''')
    i=s.index('            if(sum.sz<0)')
    j=s.index('            for(int i=k+1;i<nx;++i)advance',i)
    s=s[:i]+'''            // The absolute coefficient bound is strictly below the sign bit.
            // Use fixed-degree zero padding. The minimum negative digit triggers the mask.
            if(sum.sz<0 || sum.sz>slots*stride)return 2;
            __gmpz_mul_2exp(&batch,&batch,slots*bits);
            __gmpz_add(&batch,&batch,&sum);
            if((k+1)%tile==0 || k+1==nx){
                __gmpz_and(&errors,&batch,&mask);
                if(errors.sz)return 2;
                __gmpz_set_ui(&batch,0);
                tests++;
            }
''' +s[j:]
    return s[:s.index('    cout<<"passed')] + '    cout<<"passed "<<tests<<" "<<slots<<"\\n";\n}\n'

def grouped_row(exe,name,row,ref):
    tic=monotonic()
    base=1<<256
    if 2*r5.source_bound(1,row)>=base:
        raise OverflowError('invalid amplitude base')
    co,den,gmin=r5.expansion(base+1,row,4)
    axes=r5.axes_of(co)
    pol={k:r5.coefficients(z,base,12) for k,z in co.items()}
    mass=sum(sum(map(abs,v)) for v in pol.values())
    height=mass
    # Product of rowwise maxima bounds every partial differential transform.
    for ax in axes:
        height*=max([1]+[abs(i+p-k-q)+i-k for h,(i,p) in enumerate(ax) for k,q in ax[:h]])**(len(ax)-1)
    bits=((height.bit_length()+64)//64)*64
    idx=[{v:i for i,v in enumerate(ax)} for ax in axes]
    lines=[' '.join(map(str,(*map(len,axes),len(pol),1,bits)))]
    lines.extend(f'{a} {b}' for ax in axes for a,b in ax)
    for (i,j,p,q),v in pol.items():
        lines.append(' '.join(map(str,(idx[0][i,p],idx[1][j,q],*reversed(v)))))
    source='\n'.join(lines)+'\n'
    run=subprocess.run([str(exe)],input=source,text=True,capture_output=True,check=True)
    passed,tests,slots=run.stdout.split()
    nx,ny=map(len,axes)
    if (passed!='passed' or ref['shape']!=[nx,ny] or ref['bits']!=bits or ref['name']!=name
        or ref['status']!='passed' or int(tests)!=((nx+7)//8)*ny):
        raise ArithmeticError('mismatch with baseline')
    return dict(name=name,status=passed,bits=bits,slots=int(slots),mask_checks=int(tests),
                max_mask_bytes=bits*int(slots),nx=nx,ny=ny,
                inputs=len(pol),text_bytes=len(source),
                amplitude_nonzero=sum(bool(c) for v in pol.values() for c in v),
                amplitude_bits=max(abs(c).bit_length() for v in pol.values() for c in v),
                raw_mass_bits=mass.bit_length(),x_updates=ny*(nx*(nx-1)//2),
                y_updates=sum(idx[1][j,q] for (i,j,p,q) in co),
                wall_s=round(monotonic()-tic,3),
                cumulative_max_child_rss_KiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)

if __name__=='__main__':
    out=[]
    ref=json.loads((HERE/'uniform_1.json').read_text())
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        exe=Path(tmp)/'grouped'
        subprocess.run(['g++','-std=c++17','-O2','-x','c++','-','-l:libgmp.so.10','-o',str(exe)],
                       input=backend(),text=True,env={**os.environ,'TMPDIR':tmp},check=True)
        for (name,row),r in zip(r5.certificate_rows(),ref,strict=True):
            data=grouped_row(exe,name,row,r)
            print(json.dumps(data),flush=True)
            out.append(data)
    total={k:sum(o[k] for o in out) for k in ('inputs','mask_checks','text_bytes','wall_s',
            'amplitude_nonzero','x_updates','y_updates')}
    (HERE/'grouped.json').write_text(json.dumps(dict(total=total,rows=out),indent=2)+'\n')
