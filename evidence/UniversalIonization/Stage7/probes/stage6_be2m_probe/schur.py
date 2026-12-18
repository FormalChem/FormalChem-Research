"""Variational lower witnesses on the Schur self-energy using Q excitations in B_12."""
from itertools import combinations,product
from functools import lru_cache
from math import factorial as fac,comb,prod,sqrt
from fractions import Fraction as F
from gmpy2 import mpq as Q
import numpy as np

@lru_cache(None)
def beta(i,j):
    return Q(fac(i)*fac(j),fac(i+j+1))

@lru_cache(None)
def tri(i,a,j,b):
    return sum(comb(i,k)*beta(k,a)*beta(j+i-k,a+b+k+1) for k in range(i+1))

shells=[(1,44,0),(2,10,0),(2,14,1),(2,2,0),(2,2,1),
        (1,90,0),(1,25,0),(2,45,1),(2,80,1),(2,22,1),(2,5,0),(2,5,1),(1,12,0)]
labels=[(i,l) for i in [0,1,3,2,4]+list(range(5,len(shells))) for l in ([1,2,3] if shells[i][2] else [0])]
N=len(labels)
def radial():
    n=len(shells)
    S=np.full((n,n),Q(0)); H=S.copy()
    pairs=[(i,j) for i in range(n) for j in range(i+1)]
    for i,(a,u,l) in enumerate(shells):
        for j,(b,v,m) in enumerate(shells):
            if l!=m: continue
            d=a+b;e=u+v
            S[i,j]=beta(d,e)
            H[i,j]=((a*b+l*(l+1))*beta(d-2,e)-(a*v+b*u)*beta(d-1,e-1)+u*v*beta(d,e-2))/288-beta(d-1,e)/3
    T=np.eye(n,dtype=int).astype(object)*Q(1)
    for i in range(n):
        for j in range(i):
            if shells[i][2]==shells[j][2]:
                T[i]-=T[j]*((T[i]@S@T[j])/(T[j]@S@T[j]))
    M=T@S@T.T
    assert all(i==j or not M[i,j] for i,j in pairs)
    rot=[[ (j,x) for j,x in enumerate(row) if x] for row in T]
    @lru_cache(None)
    def expansion(i,j):
        d={}
        for (a,w),(b,v) in product(rot[i],rot[j]):
            k=(shells[a][0]+shells[b][0],shells[a][1]+shells[b][1])
            d[k]=d.get(k,0)+w*v
        return [(a,b,v) for (a,b),v in d.items() if v]
    @lru_cache(None)
    def rep(i,j,k,l,L):
        return sum(u*v*(tri(a-1-L,b,c+L,d)+tri(c-1-L,d,a+L,b))
                   for a,b,u in expansion(i,j) for c,d,v in expansion(k,l))/12
    return M.diagonal(),T@H@T.T,rep

def model():
    S,H,rep=radial()
    @lru_cache(None)
    def eri(i,j,k,l):
        (a,x),(b,y),(c,v),(d,w)=[labels[r] for r in (i,j,k,l)]
        def F0(L):
            t,u=sorted((sorted((a,b)),sorted((c,d))))
            return rep(*t,*u,L)
        value=F0(0) if x==y and v==w else Q(0)
        if x*y*v*w:
            f=3*((x==v and y==w)+(x==w and y==v))-2*(x==y and v==w)
            if f: value+=f*F0(2)/25
        elif not x*y and not v*w and x+y and x+y==v+w:
            value=F0(1)/3
        return value
    def orb(i):
        return labels[i//2][0]
    def h(i,j):
        return H[orb(i),orb(j)] if i%2==j%2 and labels[i//2][1]==labels[j//2][1] else 0
    def v(i,j,k,l):
        return eri(i//2,k//2,j//2,l//2) if i%2==k%2 and j%2==l%2 else 0
    @lru_cache(None)
    def wt(d):
        return prod(S[orb(i)] for i in d)
    def elem(d,e):
        a=sorted(set(d)-set(e))
        if len(a)>2:return 0
        b=sorted(set(e)-set(d))
        z=sorted(set(d)&set(e))
        val=Q(0)
        for m in range(max(1,len(a)),3):
            for extra in combinations(z,m-len(a)):
                I=sorted(a+list(extra));J=sorted(b+list(extra))
                t=h(*I,*J) if m==1 else v(*I,*J)-v(*I,*J[::-1])
                if t:
                    sign=(-1)**(sum(d.index(i) for i in I)+sum(e.index(i) for i in J))
                    val+=sign*t*wt(tuple(i for i in z if i not in extra))
        return val
    return wt,elem

def generate(d):
    # Only determinants with the same coordinate parities and spin count can couple.
    def sym(i):
        return 1<<labels[i//2][1]
    new=[i for i in range(2*N) if i not in d]
    for i in d:
        for j in new:
            if j>=18 and j%2==i%2 and sym(i)==sym(j):
                yield tuple(sorted(set(d)-{i}|{j}))
    for i,j in combinations(d,2):
        for k,l in combinations(new,2):
            if l>=18 and i%2+j%2==k%2+l%2 and not(sym(i)^sym(j)^sym(k)^sym(l)):
                yield tuple(sorted(set(d)-{i,j}|{k,l}))

def search(p,wt,elem,z,cut=100):
    def value(d,e):
        return float(elem(d,e))/sqrt(float(wt(d)*wt(e)))
    rows=[]
    for d in generate(p):
        a=value(p,d)
        if a:
            b=value(d,d)-float(z)
            assert b>0
            rows.append((a*a/b,d,a,b))
    rows.sort(reverse=True)
    rows=rows[:cut]
    mat=np.diag([r[3] for r in rows])
    for i,j in combinations(range(len(rows)),2):
        mat[i,j]=mat[j,i]=value(rows[i][1],rows[j][1])
    g=np.array([r[2] for r in rows])
    x=np.linalg.solve(mat,g)
    return g@x, [r[1] for r in rows], x

def replay(p,qs,x,wt,elem,z):
    cs=[Q(round(v*1e14*sqrt(float(wt(p)/wt(q)))),10**14) for v,q in zip(x,qs)]
    epp=elem(p,p)/wt(p)
    epq=sum(c*elem(p,q) for c,q in zip(cs,qs))/wt(p)
    norm=sum(c*c*wt(q) for c,q in zip(cs,qs))/wt(p)
    eqq=sum(cs[i]*cs[j]*elem(qs[i],qs[j])*(1 if i==j else 2) for i in range(len(qs)) for j in range(i+1))/wt(p)
    assert norm>0 and eqq>z*norm and max(p)<18 and all(max(q)>=18 for q in qs)
    return epp,epq,norm,eqq,epq**2/(eqq-z*norm),[[list(d),str(c)] for d,c in zip(qs,cs)]

def run(z,configs=None,cut=65):
    wt,elem=model()
    if configs is None:
        configs=[(0,1,2,3,6,7),(0,1,2,3,12,13),(0,1,4,5,12,13),(0,1,6,7,8,9),
                 (0,1,2,3,4,5),(0,1,6,7,12,13),(0,1,2,3,6,8),(0,1,2,3,12,14)]
    best=0
    for p in configs:
        scr,qs,x=search(p,wt,elem,z,cut)
        print(p,scr,flush=True)
        if scr>best:
            opt=(p,qs,x);best=scr
    p,qs,x=opt
    ep,b,n,eq,lower,w=replay(p,qs,x,wt,elem,Q(str(z)))
    print('exact',float(ep),float(b),float(n),float(eq/n),float(lower),flush=True)
    return dict(shells=shells,labels=labels,p=p,q=w,
                moments={key:str(t) for key,t in zip(['P_energy','PHQ','Q_norm_sq','Q_energy_form','Schur_lower'],[ep,b,n,eq,lower])})
if __name__=='__main__':
    run(F('-14.6301238199'))
