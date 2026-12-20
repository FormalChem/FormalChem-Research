"""Joint free Schur tests and particle/hole compression constraints on finite ball modes."""
from itertools import combinations
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from scipy.spatial.distance import cdist
OUT=Path(__file__).resolve().parent
def solve(coords,rad,A,mode,center=False):
    m=A.diagonal().real;h=1-m;n=len(m)
    ii,jj=np.triu_indices(n,1)
    edges={(i,j):k for k,(i,j) in enumerate(zip(ii,jj))}
    distance=cdist(coords,coords)[ii,jj]
    assert np.all(distance>=(rad[ii]+rad[jj])*(1-1e-12))
    I=sum(m**(4/3)/((4*np.pi/3)**(1/3)*rad))
    fixed=.6*np.sum(m*m/rad)
    upper=np.minimum(m[ii]*m[jj],h[ii]*h[jj])
    coeff=np.eye(len(ii))
    M=[];b=[];triples=[]
    for i in range(n):
        M.append(((ii==i)|(jj==i)).astype(float));b.append(m[i]*h[i])
    for i,j,k in combinations(range(n),3):
        ids=np.array([edges[i,j],edges[j,k],edges[i,k]])
        triples.append((ids,np.array([i,j,k])))
        if mode=='joint':
            M.append(np.sum(coeff[ids],axis=0));b.append(m[i]*m[j]*m[k]+h[i]*h[j]*h[k])
    raw=0
    directions=np.random.default_rng(1892).normal(size=(12,len(ii)))
    for it in range(240):
        res=linprog(-1/distance,A_ub=M,b_ub=b,bounds=list(zip(np.zeros_like(upper),upper)),
                    method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-9,
                                             'dual_feasibility_tolerance':1e-9})
        if not res.success: raise RuntimeError(res.message)
        x=res.x;before=len(M);raw=0
        if center:
            # Equal distances create an optimal face. Average exposed points of
            # that face, then separate the average; the original objective is
            # the upper bound. This avoids cycling among interchangeable edges.
            face=np.vstack([M,-1/distance]);price=np.r_[b,res.fun+2e-9]
            points=[x]
            for direction in directions:
                alt=linprog(direction,A_ub=face,b_ub=price,bounds=list(zip(np.zeros_like(upper),upper)),
                            method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-9})
                if alt.success: points.append(alt.x)
            x=np.mean(points,axis=0)
        for diag in (m,h):
            P=np.diag(diag**2);P[ii,jj]=x;P[jj,ii]=x
            for sign,H in [(1,P),(-1,np.diag(diag)-P)]:
                ev,V=np.linalg.eigh(H)
                for val,v in zip(ev,V.T):
                    raw=max(raw,-val)
                    if val< -1e-8:
                        M.append(-sign*2*v[ii]*v[jj])
                        b.append((v*v)@(diag**2 if sign==1 else diag-diag**2))
            if mode=='schur' or (mode=='particle' and diag is h): continue
            for ids,nodes in triples:
                f=diag[nodes];scale=f*f[[1,2,0]]
                # ids are 01,12,02, consistent with scale order.
                p=np.clip(x[ids]/scale,0,1)
                for a,b1,c in [(0,1,2),(1,2,0),(2,0,1)]:
                    z=p[c];diff=p[a]-p[b1]
                    if abs(diff)>=1-z: continue
                    s=diff*np.sqrt(z/max(1e-30,(1-z)*(1-z-diff**2)))
                    alpha=(1+np.clip(s,-1,1))/2;beta=1-alpha
                    tangent_gap=max(0,alpha*p[a]+beta*p[b1]-(1+np.sqrt((alpha-beta)**2+4*alpha*beta*z))/2)
                    r=max(z,min(.025,tangent_gap**2),1e-12)
                    root=np.sqrt((alpha-beta)**2+4*alpha*beta*r)
                    slope=alpha*beta/root
                    intercept=(1+root)/2-slope*r
                    row=alpha*coeff[ids[a]]/scale[a]+beta*coeff[ids[b1]]/scale[b1]-slope*coeff[ids[c]]/scale[c]
                    v=row@x-intercept;raw=max(raw,v)
                    if v>1e-8:
                        M.append(row);b.append(intercept)
        if before==len(M): break
    margins=[]
    for ids,nodes in triples:
        a=m[nodes];d=1-a;xx=x[ids]
        L=a[[2,0,1]]@xx-np.prod(a);U=np.prod(d)-d[[2,0,1]]@xx
        v=2*np.sqrt(np.prod(xx));margins.append(min(U-L,v-L,U+v))
    return {'upper_restricted_modes':(fixed-res.fun)/I,'physical':(fixed+sum(abs(A[ii,jj])**2/distance))/I,
            'extra_rows':len(M)-n,'iterations':it+1,'last_sep_violation':raw,
            'min_exact_common_phase_margin':min(margins),'candidate_to_upper_gap':max(0.,(-res.fun-x@(1/distance))/I)}
def main():
    rng=np.random.default_rng(729);data={}
    for name,coords,rad in [
        ('half_filled_triangle',np.array([[0,0,0],[1,0,0],[.5,np.sqrt(.75),0]]),np.full(3,.5)),
        ('cube',np.array(list(__import__('itertools').product([0.,1.],repeat=3))),np.full(8,.49)),
        ('core_satellites',np.r_[np.zeros((1,3)),2*np.eye(3),-2*np.eye(3)],np.r_[1.,np.full(6,.55)]),
        ('irregular_cloud',rng.normal(size=(11,3)),None)]:
        n=len(coords)
        if rad is None:
            d=cdist(coords,coords);np.fill_diagonal(d,np.inf);rad=.485*d.min(axis=1)
        z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));U=np.linalg.qr(z)[0]
        occ=np.linspace(0,1,n) if name!='half_filled_triangle' else np.array([1.,.5,0])
        A=(U*occ)@U.conj().T
        if name=='half_filled_triangle':
            U=np.exp(2j*np.pi*np.arange(n)[:,None]*np.arange(n)/n)/np.sqrt(n);A=(U*occ)@U.conj().T
        data[name]={mode:solve(coords,rad,A,mode,center=(name=='core_satellites' and mode=='joint')) for mode in ('schur','particle','joint')}
    print(json.dumps(data,indent=1))
    (OUT/'finite_contractions.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__': main()
