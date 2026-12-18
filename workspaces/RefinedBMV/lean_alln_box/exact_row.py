"""Zero-error F1 rectangle, with complete integer epsilon polynomials in each q lane."""
from collections import defaultdict
from math import factorial
from pathlib import Path
import argparse
from merged_enclosure import factors
from generate_series import axis, as_int
from taylor_certificate import bernstein_bounds,power_bounds


def exact_row(kmax,lmax,emit=None,sharp=False,columns=None):
    d=max(kmax,lmax)
    parts=factors()
    maxeps=max(e[-1] for p,*_ in parts.values() for e in p)
    end=(kmax+lmax+3*maxeps) if sharp else 3*(2*d+maxeps)
    stride=end+1
    data={}
    masses={}
    for name,(part,sb,sq,den) in parts.items():
        terms=[((m,u,h),(r,v,j),e,int(c*den)) for (m,r,u,v,_,h,j,e),c in part.items()]
        kernels=[{label: [dict(enumerate(map(int,row.coeffs()))) for row in axis(label,s,c,d)]
                   for label in {t[dim] for t in terms}} for dim,s,c in ((0,sb,kmax),(1,sq,lmax))]
        norm=[{label:sum(abs(v) for row in rows for v in row.values()) for label,rows in ker.items()}
              for ker in kernels]
        masses[name]=sum(abs(w)*norm[0][b]*norm[1][q] for b,q,e,w in terms)
        data[name]=terms,kernels
    bound=masses["G"]**2*masses["H"]+masses["P"]**2*masses["Q"]
    width=(((kmax+1)**2*bound).bit_length()+8)//8*8
    rows={}
    for name,(terms,(bk,qk)) in data.items():
        bpack={key:[as_int(row,width) for row in rr] for key,rr in bk.items()}
        qpack={key:as_int({l*stride+j:v for l,row in enumerate(rr) for j,v in row.items()},width)
               for key,rr in qk.items()}
        output=[]
        for k in range(kmax+1):
            groups=defaultdict(int)
            for b,q,e,w in terms:
                groups[q] += w*(bpack[b][k]<<(width*e))
            output.append(sum(v*qpack[q] for q,v in groups.items()))
        rows[name]=output
    slots=stride*(lmax+1)
    modulus=1<<(width*slots)
    def prod(left,right):
        a,h=rows[left], rows[right]
        def sq(t):
            return sum(a[i]*a[t-i] for i in range(t+1))%modulus
        return sum(sq(kmax-i)*v for i,v in enumerate(h) if v)%modulus
    result=(prod("G","H")-prod("P","Q"))%modulus
    base=1<<width
    biased=result+(base//2)*((modulus-1)//(base-1))
    if columns is not None:
        ls, consumer = columns
        if kmax == 18:
            first = {"G":7,"H":4,"P":9,"Q":0}
            for name,lead in first.items():
                assert all(x == 0 for x in rows[name][:lead])
            leading=rows["G"][7]**2*rows["H"][4]-rows["P"][9]**2*rows["Q"][0]
            assert (leading-result)%modulus==0
        for l in ls:
            coeff=[int((biased>>(width*(l*stride+j)))%base)-base//2 for j in range(end+1)]
            scaled=[v*22**(end-j) for j,v in enumerate(coeff)]
            lo=power_bounds(scaled)[0]
            if lo<=0: lo=bernstein_bounds(scaled)[0]
            consumer(kmax,l,width,stride,coeff,lo>0)
    cs=[int((biased>>(width*(lmax*stride+j)))%(base))-base//2 for j in range(end+1)]
    if emit is not None:
        emit(width,stride,rows,masses,cs)
    cs=[v*22**(end-j) for j,v in enumerate(cs)]
    lo=power_bounds(cs)[0]
    if lo<=0: lo=bernstein_bounds(cs)[0]
    print(f"K={kmax} L={lmax} axis_degree={d} lanes={stride} radix_bits={width} "
          f"output_degree={max(i for i,x in enumerate(cs) if x)} positive={lo>0}",flush=True)
    return width,stride,cs


if __name__=="__main__":
    p=argparse.ArgumentParser(); p.add_argument("K",type=int);p.add_argument("L",type=int)
    p.add_argument("--sharp",action="store_true")
    args=p.parse_args()
    exact_row(args.K,args.L,sharp=args.sharp)
