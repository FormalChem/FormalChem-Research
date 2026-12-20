"""Rotationally complete s,p multiplets, Slater integrals and Schur complements."""
import json
from math import pi,sqrt
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,eye
from scipy.sparse.linalg import eigsh,spsolve
from scipy.linalg import eigh
from scipy.special import roots_legendre,sph_harm_y
from orbitals import basis,ci_matrix,remove

ROOT = Path(__file__).resolve().parent

def angular_integrals(radius,extended):
    h,_,radials,_,ell = basis(radius,extended=extended,rotational=True)
    radial,l,m=np.array([(i,l,m) for i,l in enumerate(ell) for m in range(-l,l+1)]).T
    n=len(l)
    x,w=roots_legendre(10)
    theta=np.arccos(x)
    y=np.array([sph_harm_y(li,mi,theta,0).real for li,mi in zip(l,m)])
    eri=np.zeros((n,)*4)
    qdiff=m[:,None]-m
    for k,rad in enumerate(radials):
        coef=np.zeros((n,n))
        for q in range(-k,k+1):
            op=sph_harm_y(k,q,theta,0).real*sqrt(4*pi/(2*k+1))
            entry=2*pi*(y*(w*op))@y.T
            coef+=np.where((qdiff==q)&((l[:,None]+l+k)%2==0)&(l[:,None]+l>=k),entry,0)
        angular=coef[:,:,None,None]*coef[None,None,:,:]
        angular*=np.where(qdiff%2, -1,1)[:,:,None,None]
        angular*=qdiff[:,:,None,None]==-qdiff
        eri+=rad[np.ix_(radial,radial,radial,radial)]*angular
    # Rotate s orbitals so the core projector is the compressed nuclear 1s eigenspace.
    hs=h[np.ix_(radial,radial)]*(m[:,None]==m)
    s=np.flatnonzero(l==0)
    _,rotation=np.linalg.eigh(hs[np.ix_(s,s)])
    t=np.eye(n); t[np.ix_(s,s)]=rotation
    eri=np.einsum('ia,jb,kc,ld,ijkl->abcd',t,t,t,t,eri,optimize=True)
    eri[np.abs(eri)<1e-15]=0
    return t.T@hs@t,eri,radial,l,m

def lowest(mat,vector=False):
    if len(mat.shape)!=2 or mat.shape[0]==0:
        raise ValueError('empty space')
    if mat.shape[0]<32:
        vals,vec=eigh(mat.toarray(),subset_by_index=[0,0])
    else:
        vals,vec=eigsh(mat,k=1,which='SA',tol=2e-12,
                       v0=np.random.default_rng(47).normal(size=mat.shape[0]))
    return (float(vals[0]),vec[:,0]) if vector else float(vals[0])

def raise_map(dets,n,trans):
    rows=[];cols=[];data=[];index={}
    for j,det in enumerate(dets):
        for a,b,val in trans:
            if det&(1<<a) and not det&(1<<b):
                mid,s1=remove(det,a)
                end,s2=remove(mid,b)
                rows.append(index.setdefault(end,len(index)))
                cols.append(j);data.append(s1*s2*val)
    return coo_matrix((data,(rows,cols)),shape=(len(index),len(dets))).tocsr()

def main():
    rows=[]; symmetry=[]
    for r in [8,12,16,20,25]:
        h,v,radial,l,m=angular_integrals(r,True)
        for n in (4,5,6):
            mat,dets=ci_matrix(h,v,n,m)
            val,vec=lowest(mat,True)
            p=np.array([mask&3==3 for mask in dets])
            a,b,c=mat[p][:,p],mat[p][:,~p],mat[~p][:,~p]
            energy_p,energy_q=lowest(a),lowest(c)
            z=-14.667356
            bv=b.T@vec[p]
            correction=float(bv@spsolve((c-z*eye(c.shape[0])).tocsc(),bv)/(vec[p]@vec[p]))
            row=dict(R=r,N=n,FCI=val,P_projection_energy=energy_p,
                     Q_projection_energy=energy_q,core_occupation_weight=float(vec[p]@vec[p]),
                     schur_subtraction_at_reference_along_ground_P=correction,dimension=len(dets))
            rows.append(row); print(r,n,val,energy_q,flush=True)
        if r==16:
            # All spin and L<=2 sectors; use M_S=S,M_L=L, remove higher irreps by Casimir penalties.
            spin=[(2*i+1,2*i,1.) for i in range(len(m))]
            orbital=[]
            for a in range(len(m)):
                if m[a]<l[a]:
                    b=next(i for i in range(len(m)) if radial[i]==radial[a] and m[i]==m[a]+1)
                    orbital.extend([(2*a+s,2*b+s,sqrt(l[a]*(l[a]+1)-m[a]*(m[a]+1))) for s in range(2)])
            for S in range(4):
                for L in range(3):
                    mat,dets=ci_matrix(h,v,6,m,ml=L,twice_ms=2*S)
                    ps=raise_map(dets,6,spin); pl=raise_map(dets,6,orbital)
                    vpen,vec=lowest(mat+20*(ps.T@ps+pl.T@pl),True)
                    error=float(np.linalg.norm(ps@vec)**2+np.linalg.norm(pl@vec)**2)
                    if error>1e-9:
                        raise ArithmeticError((S,L,error))
                    symmetry.append(dict(S=S,L=L,R=r,N=6,energy=float(vec@(mat@vec)),
                                         raising_norm_squared=error))
        (ROOT/'schur.json').write_text(json.dumps(dict(box=rows,sectors=symmetry,
            core='two occupied spin partners of the lowest compressed nuclear s orbital',
            basis='four s radial functions, two complete p shells; no d or higher partial waves',
            interpretation='all energy entries floating-point Galerkin quantities'),indent=2)+'\n')
if __name__=='__main__':
    main()
