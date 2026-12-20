"""Integer interval proof of fixed-power and all-power upper bounds from physical trial masses."""
import json
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
from functools import lru_cache
import numpy as np
from shell_search import moment

HERE=Path(__file__).resolve().parent
S=1<<80

def up(i,j): return -((-i)//j)

def coefficients(obj,row):
    L,axes,nr,b=obj['degree'],obj['axes'],obj['radii'],F(obj['base'])
    counts=row['counts']
    assert 0<axes<=3 and all(0<=a<axes and 0<=i<nr and 0<=k<=L and w>0 for a,i,k,w in counts)
    first=min(r[1] for r in counts)
    n=max(r[1] for r in counts)-first+1
    tot=sum(r[-1] for r in counts)
    masses=[0]*n
    for a,i,k,w in counts: masses[i-first]+=w
    upper=[0]*n
    for l in range(L+1):
        ms=[moment(k,l,L) for k in range(L+1)]
        d=lcm(*(v.denominator for v in ms))
        v=[int(x*d) for x in ms]
        m=[[0]*axes for _ in range(n)]
        for a,i,k,w in counts: m[i-first][a]+=w*v[k]
        cross=(F(0) if l%2 else F((-1)**(l//2)*comb(l,l//2),2**l))
        # Each field is the signed decayed sum, rounded outwards in units 1/S.
        def scan(indices,decay):
            fields=[None]*n
            lo=[0]*axes; hi=lo.copy()
            for i in indices:
                lo=[(x*decay.numerator)//decay.denominator for x in lo]
                hi=[up(x*decay.numerator,decay.denominator) for x in hi]
                fields[i]=list(zip(lo,hi))
                lo=[x+S*y for x,y in zip(lo,m[i])]
                hi=[x+S*y for x,y in zip(hi,m[i])]
            return fields
        left=scan(range(n),b**(-l)); right=scan(reversed(range(n)),b**(-l-1))
        for i in range(n):
            total=0
            for a in range(axes):
                coeff=m[i][a]*cross.denominator+(sum(m[i])-m[i][a])*cross.numerator
                lo,hi=left[i][a]; x,y=right[i][a]
                total+=coeff*(S*m[i][a]+(hi+y if coeff>=0 else lo+x))
            upper[i]+=up(total,d*d*cross.denominator*tot*tot)
    den=[F(m,tot) for m in masses]
    return [F(k,S) for k in upper],den

def at_power(b,s):
    # z=b^(1-s), isolate z by rational powers.
    s=F(s)
    target=b**(1-s).numerator
    degree=(1-s).denominator
    lo,hi=0,S
    while hi-lo>1:
        mid=(hi+lo)//2
        if F(mid,S)**degree<=target: lo=mid
        else: hi=mid
    return F(lo,S),F(hi,S)

def horner(a,x):
    v=F(0)
    for k in a: v=v*x+k
    return v

def qbound(pair,b,s):
    n,d=pair
    lo,hi=at_power(b,s)
    assert min(n)>=0 and min(d)>=0
    return horner(n,hi)/horner(d,lo)

def bernstein(pair,q):
    n,d=pair
    a=[q*y-x for x,y in zip(reversed(n),reversed(d))]
    N=len(a)-1
    return [sum(a[h]*F(comb(k,h),comb(N,h)) for h in range(k+1)) for k in range(N+1)]

def split(p):
    left=[];right=[]
    while p:
        left.append(p[0]);right.append(p[-1])
        p=[(a+b)/2 for a,b in zip(p,p[1:])]
    return left,right[::-1]

def cover(pairs,q):
    polys={key:bernstein(pair,q) for key,pair in pairs.items()}
    leaves=[]
    def branch(P,lo,hi,depth):
        for key,coeff in P.items():
            if min(coeff)>0:
                leaves.append([str(lo),str(hi),key])
                return True
        if depth>=22: return False
        mid=(lo+hi)/2
        both={key:split(c) for key,c in P.items() if max(c)>0}
        return bool(both) and branch({k:p[0] for k,p in both.items()},lo,mid,depth+1) and branch({k:p[1] for k,p in both.items()},mid,hi,depth+1)
    return leaves if branch(polys,F(0),F(1),0) else None

def main():
    sources=['shell_1_axes.json','shell_3_axes.json','tilted_shells.json','fine_shells.json']
    pairs={}; fixed={}; data={}; grid=np.linspace(0,1,80001)
    for name in sources:
        path=HERE/name
        if not path.exists():continue
        obj=json.loads(path.read_text()); b=F(obj['base'])
        assert b==F(103,100)
        for s,rows in obj['seeds'].items():
            # Search metadata selects a physical candidate. Recompute its value from counts.
            key0=min(rows,key=lambda k:rows[k]['search_value'])
            key=f'{name}/{s}/{key0}'
            pair=coefficients(obj,rows[key0])
            fixed[key]=qbound(pair,b,s)
            pairs[key]=pair
            data[key]=np.polyval([float(v) for v in pair[0]],grid)/np.polyval([float(v) for v in pair[1]],grid)
    keys=list(data)
    vals=np.stack(list(data.values()))
    idx=np.argmin(vals,axis=0)
    peak=vals.min(axis=0).max()
    use={keys[i]:pairs[keys[i]] for i in set(idx)}
    q=F(int(np.ceil(peak*10**6))+8,10**6)
    proof=cover(use,q)
    while proof is None:
        q+=F(1,100000)
        proof=cover(use,q)
    assert q<F(4769,5000)
    out=dict(all_s_upper=str(q),reciprocal_lower=str(1/q),base=str(b),
             coordinate='z=b^(1-s)',strict_bernstein_cover=proof,fixed={})
    for s in sorted(set(k.split('/')[1] for k in keys)):
        group={k:v for k,v in fixed.items() if k.split('/')[1]==s}
        out['fixed'][s]={k:str(F(up(v.numerator*10**8,v.denominator),10**8)) for k,v in group.items()}
    (HERE/'ceiling.json').write_text(json.dumps(out,indent=2)+'\n')
    print('global',q,'leaves',len(proof),flush=True)
    print({s:min(float(F(x)) for x in v.values()) for s,v in out['fixed'].items()})
if __name__=='__main__':main()
