"""Bernstein certificates for a three-level sextic cycle and ordered quintic spectra."""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import comb,prod,factorial,gcd
from functools import cache
from collections import Counter
from pathlib import Path
import sys,json
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'general_m_frontier'),str(HERE.parent/'assault_quartic')]
from gauge import model,ldl
from gram_solver import solve
from quintic_spectra import coeff

@cache
def polys(m,n,k):
    multis=list(combinations_with_replacement(range(3),m))
    if m==5:return dict(zip(multis,coeff(n,k)))
    assert n==m==6
    out={}
    for w in multis:
        lo,mi,hi=(w.count(j) for j in range(3))
        p=[]
        for j in range(k+1):
            count=lambda d,c: (comb(d+c-1,d) if c else int(d==0))
            p.append(comb(n+m-1,n-k)*count(j,mi)*count(k-j,hi)-comb(n+m-1,n)*comb(mi,j)*comb(hi,k-j))
        out[w]=p
    return out

@cache
def structure(m):
    blocks,vs,eq=model(m,3)
    return blocks,vs,eq

def targets(m,n,k,L,R,endpoint,sector):
    # Exact coefficients in the Bernstein basis on [L,R]. Remove the common
    # vanishing endpoint power on words with no distinguished vertex.
    ps={}
    for w,p in polys(m,n,k).items():
        if endpoint is not None and (endpoint in w)!=(sector=='long'):
            ps[w]=[0];continue
        if sector=='short':
            if endpoint==2:
                assert not any(p[:-1])
                p=p[-1:]
            else:
                q=[(-1)**j*sum(comb(i,j)*p[i] for i in range(j,len(p))) for j in range(len(p))]
                assert not any(q[:2])
                q=q[2:]
                p=[(-1)**j*sum(comb(i,j)*q[i] for i in range(j,len(q))) for j in range(len(q))]
        ps[w]=p
    k=max(len(p)-1 for p in ps.values())
    mat=[[sum(F(comb(j,a)*comb(i,a),comb(k,a))*L**(j-a)*(R-L)**a for a in range(min(i,j)+1)) for j in range(k+1)] for i in range(k+1)]
    return [{w:sum(a*b for a,b in zip(row,p)) for w,p in ps.items()} for row in mat]

def gram(m,target):
    bs,vs,eq=structure(m)
    val=[target[tuple(sorted(w))] for w in vs]
    if min(val)<0:return None,'negative scalar'
    if not max(val):return {},'zero'
    keep=[]
    for b in bs:
        ix=[i for i,v in enumerate(b.diagonal()) if val[v]>0]
        if ix:keep.append(b[np.ix_(ix,ix)])
    order=[j for b in keep for i,row in enumerate(b) for j in row[i:]]
    scales=[float(val[b[i,i]]*val[b[j,j]])**.5 for b in keep for i in range(len(b)) for j in range(i,len(b))]
    idx={int(p):j for j,p in enumerate(order)}
    M=[];constraints=[]
    for w,rows in eq:
        W=target[tuple(sorted(w))]
        active=[(idx[p],a) for p,a in rows.items() if p in idx]
        if not active:
            if W:return None,'missing'
            continue
        div=float(W) if W else max(scales[j] for j,a in active)
        row=np.zeros(len(idx)+1)
        for j,a in active:row[j]=a*scales[j]/div
        row[-1]=m*float(W)/div
        M.append(row);constraints.append((W,active))
    pt,_,info=solve(list(map(len,keep)),M,90,tolerance=1e-9)
    if info['scaled_minimum_eigenvalue']<1e-8 or info['scaled_residual']>1e-6:return None,round(info['scaled_minimum_eigenvalue'],8)
    for bits in (12,22,36,48):
        sf=(1<<bits)/max(scales)
        z=[F(round(a*s*sf),1<<bits)*max(val) for a,s in zip(pt,scales)]
        # largest diagonal scale equals max kept diagonal weight, which may differ from max(val)
        mx=max(val[b[i,i]] for b in keep for i in range(len(b)))
        z=[v*mx/max(val) for v in z]
        for W,active in constraints:
            j,c=max(active,key=lambda a:a[1]*scales[a[0]])
            z[j]+=(m*W-sum(z[h]*a for h,a in active))/c
        if all(ldl([[z[idx[q]] for q in row] for row in b]) for b in keep):
            return {int(p):str(z[j]) for p,j in idx.items() if z[j]},'exact'
    return None,'rounding'

def cover(m,n,k,L,R,depth,save):
    endpoint=2 if L==0 else 0 if R==1 else None
    fail=None
    pieces=[]
    for sector in (['short','long'] if endpoint is not None else ['all']):
        records=[]
        for i,w in enumerate(targets(m,n,k,L,R,endpoint,sector)):
            gramdata,status=gram(m,w)
            if gramdata is None:
                fail=(sector,i,status);break
            records.append(gramdata)
        if fail:break
        pieces.append(dict(sector=sector,grams=records))
    if fail:
        if depth==0:
            print('failed',m,n,k,L,R,fail,flush=True)
            return False
        mid=(L+R)/2
        return cover(m,n,k,L,mid,depth-1,save) and cover(m,n,k,mid,R,depth-1,save)
    print('proved',m,n,k,L,R,flush=True)
    save.append(dict(k=k,left=str(L),right=str(R),pieces=pieces))
    return True

if __name__=='__main__':
    m,n,depth=map(int,sys.argv[1:4])
    for k in map(int,sys.argv[4:]):
        boxes=[]
        if all(cover(m,n,k,L,R,depth,boxes) for L,R in [(F(0),F(1,2)),(F(1,2),F(1))]):
            (HERE/f'ordered_{m}_{n}_{k}.json').write_text(json.dumps(boxes,separators=(',',':'))+'\n')
