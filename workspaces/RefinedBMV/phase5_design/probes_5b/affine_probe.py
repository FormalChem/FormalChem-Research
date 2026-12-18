"""Binary determinant and a genuine R5 projected mixed column in Lean's kernel.
The Lean input is an exact projected amplitude table, not a proof of its origin.
"""
from collections import defaultdict
from math import comb
from time import monotonic
import json
import sys
from flint import fmpz_poly as P
from finite import r5
from lean_probe import HERE,run

def edge(j):
    slot=(0,)*(4-j)+(1,)*j
    terms,den=r5.local(slot)
    out=defaultdict(P)
    for rate,ds,c,d in terms:
        for k,z in r5.gaps(tuple(a-b for a,b in zip(den,ds)),4).items():
            i,_,p,_=r5.unpack(k+r5.key(*rate))
            a=P([c*z*6])
            for t in range(d):
                a*=P([4-t,1])
            out[i,p]+=a//math_factorial(d)
    return {k:v for k,v in out.items() if v}

from math import factorial as math_factorial
def determinant():
    out=defaultdict(P)
    for l,r,c in ((1,3,4),(2,2,-1)):
        for (i,p),a in edge(l).items():
            for (j,q),b in edge(r).items():
                out[i+j,p+q]+=c*a*b
    return {k:v for k,v in out.items() if v}

def column(label,l):
    row=dict(r5.certificate_rows())[label]
    if 2*r5.source_bound(1,row)>=1<<256:
        raise OverflowError('amplitudes')
    co,_,_=r5.expansion(1+(1<<256),row,4)
    x,y=r5.axes_of(co)
    out={k:P([]) for k in x}
    factors={}
    for j,q in y[l:]:
        p=P([1])
        for a,b in y[:l]:
            p*=P([j+q-a-b,j-a])
        factors[j,q]=p
    for (i,j,p,q),v in co.items():
        if (j,q) in factors:
            out[i,p]+=P(r5.coefficients(v,1<<256,12))*factors[j,q]
    return out

def exact(table):
    work=dict(table)
    first=None
    count=0
    for k,(i,p) in enumerate(sorted(table)):
        z=sum(work.values(),P([]))
        if z:
            if first is None:first=k
            count+=sum(v>0 for v in z.coeffs())
            if min(z.coeffs())<0:raise ArithmeticError('negative')
        del work[i,p]
        for j,q in work:
            work[j,q]*=P([j+q-i-p,j-i])
    return dict(rates=len(table),first_positive=first,positive=count)

def generate(table,bits):
    slots=max(map(len,table.values()))+len(table)-1
    height=sum(sum(abs(int(z)) for z in a.coeffs()) for a in table.values())
    ax=sorted(table)
    height*=max(abs(i-k)+abs(i+p-k-q) for i,p in ax for k,q in ax)**(len(ax)-1)
    if height>=1<<(bits-1):raise OverflowError(height.bit_length())
    txt="""import Std
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Newton
structure Cell where
  a : Int
  b : Int
  v : Int
def step (r : Int) (x : Cell) (y : Cell) : Cell :=
  ⟨y.a,y.b,y.v * ((y.a-x.a)*(1+r)+(y.b-x.b))⟩
def sweep (r : Int) (mask : Nat) : Nat → List Cell → Bool
  | _, [] => true
  | 0, _::_ => false
  | k+1, x::xs =>
    let z := xs.foldl (fun s y => s+y.v) x.v
    z >= 0 && (z.toNat &&& mask == 0) && sweep r mask k (xs.map (step r x))
def amplitude (r : Int) (v : List Int) := v.foldr (fun t s => t+r*s) 0
"""
    def written(c):
        return ','.join(str(z) for z in c)
    for h,ix in enumerate(range(0,len(ax),12)):
        txt+=f'def data{h} (r : Int) : List Cell := [\n  '
        txt+=',\n  '.join(f'⟨{i},{p},amplitude r [{written(table[i,p].coeffs())}]⟩'
                          for i,p in ax[ix:ix+12])+']\n'
    txt+=f'''def checkColumn : Bool :=
  let r : Nat := 1 <<< {bits}
  let mask := (((1 <<< {slots*bits} : Nat)-1)/(r-1)) <<< {bits-1}
  sweep r mask {len(table)} ({' ++ '.join(f'data{h} r' for h in range((len(ax)+11)//12))})
theorem column_ok : checkColumn = true := by decide +kernel
#print axioms column_ok
end Newton
'''
    return txt,slots

def main(cases):
    for mode in cases:
        if mode=='edge':
            table=determinant()
            bits=384
            add=dict(W1=exact(edge(1)),W3=exact(edge(3)))
        else:
            l=int(mode)
            table=column('311',l)
            bits=1216
            add=dict(label='311',l=l)
        rec=exact(table)
        if rec['first_positive'] is None:raise ArithmeticError('empty column')
        src,slots=generate(table,bits)
        report=run([('Affine'+mode,src)],frozen=False)
        if report['modules'][0]['exit']:
            raise SystemExit(1)
        report.update(**rec,**add,bits=bits,slots=slots,
                      source_utf8_bytes=len(src.encode()),updates=len(table)*(len(table)-1)//2)
        print({k:v for k,v in report.items() if k!='modules'},flush=True)
        (HERE/f'affine_{mode}.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')

if __name__=='__main__':
    main(sys.argv[1:] or ['edge','12'])
