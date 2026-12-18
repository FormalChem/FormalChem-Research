"""Compare all pole rows to the complete-homogeneous recurrence as *polynomials*."""
from collections import defaultdict
from math import prod
import json
from time import monotonic
from finite import r5,build,ctx,u,v
from lean_probe import HERE

def run():
    tic=monotonic()
    orders=(1,2,3,4,8,16)
    direct={n:dict(build(n,u,v)) for n in orders}
    out=[]
    for name,row in r5.certificate_rows():
        base=1<<256
        if 2*r5.source_bound(1,row)>=base:raise ArithmeticError('amplitude base')
        co,den,removed=r5.expansion(base+1,row,4)
        amps={k:r5.coefficients(z,base,12) for k,z in co.items()}
        denom=prod(g**d for g,d in zip((u**4-1,(u*v)**4-1,v**4-1),den))
        rec=[]
        for n in orders:
            accum=defaultdict(int)
            for (i,j,r,s),c in amps.items():
                val=0
                for a in reversed(c):val=(n-1)*val+a
                accum[i*n+r,j*n+s]+=val
            shifts=[]
            for p,_ in row:
                a,b,c=(4-t-h for t,h in zip(p,removed))
                shifts.append(((2*n-4)*(a+b+c)+4*c,(2*n-4)*(b+c)))
            dx,dy=map(min,zip(*shifts))
            # Clear any negative Laurent exponents on BOTH sides.
            lx=min(dx,min(i for i,j in accum))
            ly=min(dy,min(j for i,j in accum))
            pole=ctx.from_dict({(i-lx,j-ly):z for (i,j),z in accum.items() if z})
            rhs=6**4*direct[n][name]*denom*u**(dx-lx)*v**(dy-ly)
            diff=pole-rhs
            rec.append(dict(n=n,terms=len(pole),residual_terms=len(diff)))
            if diff:raise ArithmeticError((name,n,'nonzero residual'))
        out.append(dict(name=name,orders=rec))
    summary=dict(rows=out,identities=len(orders)*len(out),elapsed_s=round(monotonic()-tic,3))
    (HERE/'crosscheck.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary['identities'],summary['elapsed_s'])
if __name__=='__main__':
    run()
