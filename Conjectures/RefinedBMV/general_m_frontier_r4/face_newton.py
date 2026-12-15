"""Check ordered exponential remainders on the rank-two spectral face."""
from itertools import permutations
from fractions import Fraction as Q
from math import comb
from functools import cache
from collections import defaultdict

from finite_prefix import border_terms, emission

def add(a,b):
    a=a.copy()
    for key,v in b.items():
        z=a.get(key,0)+v
        if z:a[key]=z
        elif key in a:del a[key]
    return a

def mul(a,b):
    c=defaultdict(int)
    for i,x in a.items():
        for j,y in b.items():c[i+j]+=x*y
    return {k:t for k,t in c.items() if t}

def scale(a,s,i=0):
    return {k+i:v*s for k,v in a.items() if v*s}

def face(n,formal=False):
    # Roots (0,1,R). Use a formal rate pair (i,j) encoded as 256*i+j.
    # R^j * (R^n)^i, with fixed integer factors from n here.
    N=256
    def d(k):
        return {4*j:(-1)**(k-j)*comb(k,j) for j in range(k+1)}
    @cache
    def w(ids):
        k,l=ids.count(1),ids.count(2)
        if not k: val=scale(d(3),comb(n+l-1,l-1),4*N)
        elif not l: val=scale(d(3),comb(n+k-1,k-1))
        else:
            val={}
            for j in range(k):
                mult=(-1)**l*comb(l+j-1,j)*comb(n+k-1-j,k-1-j)
                val=add(val,scale(d(3-l-j),mult,4*j))
            for j in range(l):
                mult=(-1)**j*comb(k+j-1,j)*comb(n+l-1-j,l-1-j)
                val=add(val,scale(d(3-k-j),mult,4*N+4*k))
        if not ids.count(0):val=add(val,scale(d(3),-comb(n+3,3),N*l))
        return val
    # Multiply all g^4/g^k. The third g is (R-1)*R^(2n-1).
    @cache
    def multw(slots):
        if not slots:return {0:1}
        return mul(w(slots[0]),multw(slots[1:]))
    pol={}
    for (p,slots),f in border_terms().items():
        pol[p]=add(pol.get(p,{}), scale(multw(slots),f))
    for p in pol:
        a,b=4-p[1],4-p[2]
        pol[p]=mul(pol[p],{j+(a+b)*2*N+4-b:(-1)**(b-j)*comb(b,j) for j in range(b+1)})
    for pi in permutations(range(3)):
        rows={}
        for p,v in pol.items():
            for key,f in emission(p,pi).items():rows[key]=add(rows.get(key,{}),scale(v,f))
        for k,v in rows.items():
            if formal:
                yield pi,k,v
                continue
            coeff=defaultdict(int)
            for rate,c in v.items():
                i,j=divmod(rate,N)
                coeff[n*i+j]+=c
            yield pi,k,coeff

def newton(v):
    rates=sorted(k for k,t in v.items() if t)
    entries=[v[k] for k in rates]
    signs=[]
    for j,r in enumerate(rates):
        s=sum(entries[j:]);signs.append((s>0)-(s<0))
        for k in range(j+1,len(entries)):entries[k]*=rates[k]-r
    return signs

if __name__=='__main__':
    import sys,json
    for n in map(int,sys.argv[1:]):
        failed=total=0
        for pi,k,v in face(n):
            s=newton(v)
            total+=len(s);failed+=s.count(-1)
        print(json.dumps(dict(n=n,pivot_signs=total,negative=failed)),flush=True)

def packed_rows():
    # At n=64+M every 6*binomial appearing in a W is integral in M.
    # No signed spectral coefficient has l1 norm above 2^138 in M.
    radix=1<<160
    max_bin=6*comb(68,3)
    w_bound=8*max_bin*(1+2*3*6)
    border_bound=sum(abs(f) for f in border_terms().values())
    assert w_bound**4*border_bound*16*3**5<1<<138
    seen=set()
    for pi,key,v in face(64+radix,formal=True):
        vec=tuple(emission(p,pi).get(key,0) for p in sorted(set(p for p,s in border_terms())))
        if vec in seen:continue
        seen.add(vec)
        lines=[]
        for rate,c in sorted(v.items()):
            i,j=divmod(rate,256)
            assert i<=30 and j<=52
            z=6**4*c
            poly=[]
            for _ in range(13):
                d=(z+radix//2)%radix-radix//2
                z=(z-d)//radix
                poly.append(d)
            assert z==0 and sum(map(abs,poly))<1<<138
            lines.append(' '.join(map(str,(i,64*i+j,*poly[::-1]))))
        yield pi,key,str(len(lines))+'\n'+'\n'.join(lines)+'\n'

def uniform(executable):
    import subprocess
    proc=subprocess.Popen([str(executable)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    try:
        for pi,key,data in packed_rows():
            proc.stdin.write(data);proc.stdin.flush()
            out=proc.stdout.readline().split()
            if len(out)!=2:raise ArithmeticError(('Newton certificate rejected',pi,key))
            yield {'sector':pi,'monomial':key,'positive':int(out[0]),'identically_zero':int(out[1])}
    finally:
        proc.stdin.close()
        if proc.wait()!=0:raise ArithmeticError('incomplete Newton verifier')
