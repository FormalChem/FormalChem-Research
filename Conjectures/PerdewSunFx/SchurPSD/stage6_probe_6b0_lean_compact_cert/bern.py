"""Re-enclose accepted DCT panels by integer Bernstein subdivision with a tail charge."""
import sys, json, math, bisect, re
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from flint import fmpz_mat
from math import comb
ROOT=Path(__file__).resolve().parent
W=ROOT/'.work'
R=1<<160
S=1<<96

def up(a,b): return -(-a//b)
def fixed(s):
    a,b=float.fromhex(s).as_integer_ratio()
    if R%b: raise ValueError(s)
    return a*(R//b)
def ceilFloat(s,k):
    a,b=float.fromhex(s).as_integer_ratio()
    return up(a*k,b)

@lru_cache(None)
def tensors(d):
    # (1+z)^d T_i((z-1)/(z+1)); divide by C(d,k) for ordinary controls.
    m=math.lcm(*(comb(d,i) for i in range(d+1)))
    T=fmpz_mat([[sum((-1)**(i-j)*comb(2*i,2*j)*comb(d-i,k-j)
                     for j in range(min(i,k)+1))*(m//comb(d,k))
                     for i in range(d+1)] for k in range(d+1)])
    left=[[comb(i,j)<<(d-i) for j in range(d+1)] for i in range(d+1)]
    right=[row[::-1] for row in left[::-1]]
    A=fmpz_mat(left)
    B=fmpz_mat(right)
    return m*m,T,T.transpose(),A,B,A.transpose(),B.transpose()

def read(name):
    with (W/(name+'.panels')).open() as f:
        for line in f:
            if not line.startswith('panel '):continue
            v=line.split()
            if len(v)!=594:raise ValueError(len(v))
            visits=int(v[1])
            a,b,c,h,rt,ru=map(fixed,v[2:8])
            M=ceilFloat(v[8],R)
            err=ceilFloat(v[9],S*S)
            uncert=math.isqrt(err)
            uncert+=int(uncert*uncert<err)
            direct=tuple(map(fixed,v[10:13]))
            scaled=tuple(map(fixed,v[13:16]))
            coeff=[]
            noise=0
            # Charge the sum of all coefficient interval radii including conversion.
            for s,t in zip(v[16::2],v[17::2],strict=True):
                x,y=float.fromhex(s).as_integer_ratio()
                lo=x*S//y
                hi=ceilFloat(t,S)
                coeff.append((lo+hi)//2)
                noise+=(hi-lo+1)//2
            rem=up(4*M*(b-a)**17*S,R*(4*rt)**17)+up(24*M*(h-c)**17*S,R*(4*ru)**17)
            yield dict(box=(a,b,c,h),params=(rt,ru,M,err,uncert,noise),direct=direct,scaled=scaled,
                       old=visits,cs=coeff,rem=rem+2*uncert+noise)

def profile(z):
    k,v=[[int(F(x)*R) for x in z[key]] for key in ('knots','h')]
    def floor(a,b,line):
        x,y,s=line
        def at(t,h):
            return h-y-(s*(t-x)+R-1)//R
        def interp(t,i):
            if i==len(k): return at(t,0)
            return at(t,(v[i-1]*(k[i]-t)+v[i]*(t-k[i-1]))//(k[i]-k[i-1]))
        i,j=bisect.bisect_right(k,a),bisect.bisect_right(k,b)
        best=min(interp(a,i),interp(b,j))
        for l in range(i,j): best=min(best,at(k[l],v[l]))
        return best
    return floor

class Limit(Exception): pass

def cover(p,d,floor,maxcount=16000,keep=False):
    den,T,U,A,B,C,D=tensors(d)
    cs=p['cs']
    cm=[[cs[17*i+j] for j in range(d+1)] for i in range(d+1)]
    charge=sum(map(abs,cs))-sum(abs(c) for row in cm for c in row)
    rem=p['rem']+charge
    poly=T*fmpz_mat(cm)*U
    count=0
    passed=[]
    # Normalize all de Casteljau subdivisions with integer powers of two.
    def sub(z,a,b,c,h,k):
        nonlocal count
        if count>=maxcount: raise Limit
        u=floor(c,h,p['direct'])
        v=floor(a*c//R,up(b*h,R),p['scaled'])
        rhs=(u+((a if v>=0 else b)**6*v//R**6))*S//R
        margin=(rhs-rem)*(den<<(d*k))
        top=int(max(z.entries()))
        if top<=margin:
            count+=1
            if keep:passed.append((a,b,c,h,k,rhs,top))
            return '.leaf' if keep else 0
        if k>=16: raise Limit
        if k%2:
            m=(a+b)//2
            l=sub(A*z,a,m,c,h,k+1)
            r=sub(B*z,m,b,c,h,k+1)
        else:
            m=(c+h)//2
            l=sub(z*C,a,b,c,m,k+1)
            r=sub(z*D,a,b,m,h,k+1)
        return f'(.fork {l} {r})' if keep else 1+max(l,r)
    try:
        depth=sub(poly,*p['box'],0)
    except Limit:
        return None
    return dict(degree=d,depth=depth,leaves=count,charge=charge,passed=passed)

def main(name):
    z=json.loads((W/(name+'.json')).read_text())
    floor=profile(z)
    ps=sorted(read(name),key=lambda p:p['box'])
    logs=(W/(name+'.panels')).read_text().splitlines()[-1]
    if not logs.startswith('PASS covering'): raise ValueError('incomplete export')
    n=int(re.search('accepted panels (\\d+)',logs)[1])
    if n!=len(ps):raise ValueError(n)
    res=[]
    for i,p in enumerate(ps):
        full=cover(p,16,floor)
        if full is None:
            res.append(dict(index=i,old=p['old'],fail=True))
            continue
        best=full
        def metric(q):
            return (q['degree']+1)**2*(1+q['leaves'])
        for d in (2,4,6,8,10,12):
            if (d+1)**2*2>=metric(best):break
            q=cover(p,d,floor,maxcount=min(2*full['leaves']+4,metric(best)//(d+1)**2))
            if q and metric(q)<metric(best):best=q
        res.append(dict(index=i,old=p['old'],full=full['leaves'],degree=best['degree'],leaves=best['leaves'],depth=best['depth']))
        if i%500==0: print(name,i,flush=True)
    (W/(name+'.bern.json')).write_text(json.dumps(res,allow_nan=False)+'\n')
    print(name,len(ps),sum(q['old'] for q in res),sum(q.get('full',0) for q in res),
          sum(q.get('leaves',0) for q in res),Counter(q.get('degree') for q in res),flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:main(name)
