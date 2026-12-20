"""Construct a measure with explicitly extendible marks, for the specified finite bank."""
from pathlib import Path
import json
from itertools import product
import numpy as np
from scipy.optimize._highspy._core import _Highs,HighsModelStatus
from scipy.sparse import csr_matrix
from triangle_fit import mark_matrices
OUT=Path(__file__).resolve().parent
def fit():
    theta,u=np.meshgrid(np.linspace(.12,1,14),np.geomspace(.03,2.,49),indexing='ij')
    t=np.round(theta.ravel(),8);u=np.round(u.ravel(),8);w=t**3
    mats,diag=mark_matrices(t,u)
    constraints=[];caps=[]
    size=len(t);triples=np.array(list(product(range(1,6),repeat=3)))
    shapes=[(1.,1.,2.),(.8,1.,1.36),(1.,1.,1.),(.7,1.15,1.61)]
    n=size+len(shapes)*len(triples)
    def add(a,b,extra=None):
        row=np.zeros(n);row[:size]=a
        if extra is not None: row[extra[0]]=extra[1]
        constraints.append(row);caps.append(b)
    add(w*u*(1+t),1)
    edges=np.r_[0,np.geomspace(.016,4.01,44)]
    for a,b in zip(edges,edges[1:]):
        mask=lambda z:((z>=a)&(z<b)).astype(float)
        add((mask(u)+t**6*mask(t*u))/2,np.pi*(b*b-a*a))
    labels=np.array([.14,.30,.46,.62,.92,1.55])
    for si,shape in enumerate(shapes):
        cols=size+si*len(triples)+np.arange(len(triples))
        usage=[]
        for edge,ell in enumerate(shape):
            a=np.searchsorted(labels,u/ell,side='right')
            b=np.searchsorted(labels,t*u/ell,side='right')
            priced=(a>0)&(b>0)&(a<len(labels))&(b<len(labels))
            # Dedicate independent triple intensity to each edge with the other
            # vertex unobserved. Split orientations equally.
            usage.append(np.array([priced*((a==i).astype(float)+(b==i).astype(float))*ell**4/(4*np.pi*u**6)
                                   for i in range(1,len(labels))]))
            v1,v2=[(0,1),(1,2),(0,2)][edge]
            for l in range(1,len(labels)):
                for j in range(1,len(labels)):
                    pick=cols[(triples[:,v1]==l)&(triples[:,v2]==j)]
                    mask=(a==max(l,j))&(b==min(l,j))
                    observed=ell**4/(2*np.pi*u**6)/(1 if l==j else 2)
                    add(-mask.astype(float)*observed,0,(pick,1))
        cap=(labels[:-1]**-4-labels[1:]**-4)/4
        for vertex,(i,j) in enumerate([(0,2),(0,1),(1,2)]):
            for lab,(row,ub) in enumerate(zip(usage[i]+usage[j],cap),1):
                add(row,ub,(cols[triples[:,vertex]==lab],-1))
    h=_Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.setOptionValue('primal_feasibility_tolerance',1e-9)
    h.addVars(n,np.zeros(n),np.full(n,np.inf));h.changeColsCost(n,np.arange(n,dtype=np.int32),np.r_[-w,np.zeros(n-size)])
    margin=2e-6
    inserted=0
    for it in range(150):
        a=csr_matrix(constraints[inserted:]);b=np.array(caps[inserted:])
        h.addRows(len(b),np.full(len(b),-np.inf),b,a.nnz,a.indptr,a.indices,a.data)
        inserted=len(caps)
        h.run()
        if h.getModelStatus()!=HighsModelStatus.kOptimal:raise RuntimeError(str(h.getModelStatus()))
        solution=np.array(h.getSolution().col_value);mu=solution[:size]
        for A in mats:
            M=A@mu
            for sign,H in [(1,M),(-1,np.diag(diag/2)-M)]:
                ev,V=np.linalg.eigh(H)
                for vec in V[:,ev<margin].T:
                    form=np.einsum('i,ijn,j->n',vec,A,vec)
                    add(-sign*form,(-2*margin if sign==1 else vec**2@diag/2-2*margin))
        if inserted==len(caps):break
    # Leave strictly positive slack for capacity checks.
    mu=np.round(mu*(1-2e-6),12);sel=mu>0
    out={'objective':w@mu,'iterations':it+1,'active':int(sum(sel)),'min_matrix_eigen':
         min(min(np.linalg.eigvalsh(H)) for A in mats for H in (A@mu,np.diag(diag/2)-A@mu)),
         'shared_triples':[np.round(solution[size:].reshape(4,-1)[i]*(1-3e-6),12).tolist() for i in range(4)],
         'atoms':np.stack([t[sel],u[sel],mu[sel]],axis=1).tolist()}
    print({k:v for k,v in out.items() if k not in ('atoms','shared_triples')},flush=True)
    (OUT/'triangle_witness.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':fit()
