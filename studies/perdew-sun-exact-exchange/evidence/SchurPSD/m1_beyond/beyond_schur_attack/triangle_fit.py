"""Exchange-measure LP with unrestricted symmetric mark matrices for each frequency.

Their PSD primal/dual cones use elementary eigenvector separation. Shape extension
variables implement the joint orbital Gram constraints of three normalized vectors.
The exchange support is discretized; the objective is NOT a continuum certificate.
"""
import json
from itertools import product,combinations_with_replacement
from pathlib import Path
import numpy as np
from scipy.optimize._highspy._core import _Highs, HighsModelStatus
from scipy.sparse import coo_matrix
from scipy.special import sici
OUT=Path(__file__).resolve().parent

class Rows:
    def __init__(self):
        self.i=[];self.j=[];self.v=[];self.b=[]
    def add(self,cols,vals,rhs):
        self.i.extend([len(self.b)]*len(cols));self.j.extend(cols);self.v.extend(vals);self.b.append(rhs)
    def dense(self,a,rhs):
        ids=np.flatnonzero(a)
        self.add(ids,a[ids],rhs)
    def matrix(self,n):
        return coo_matrix((self.v,(self.i,self.j)),shape=(len(self.b),n)).tocsr()

def mark_matrices(t,u):
    nq=len(u);w=t**3
    me=np.array([.10,.24,.43,.64,.90,1.24,1.85,3.1])
    nb=len(me)-1
    marks=list(zip(me[:-1],me[1:]))
    diag=1/me[:-1]-1/me[1:]
    mats=[]
    for k in (0.,2.5,5.,7.5,11.,16.,23.,34.):
        A=np.empty((nb,nb,nq))
        for i,(a,b) in enumerate(marks):
            for j,(c,d) in enumerate(marks):
                l=np.maximum(1/b,t/d);h=np.maximum(l,np.minimum(1/a,t/c))
                integ=h-l if k==0 else (sici(k*u*h)[0]-sici(k*u*l)[0])/(k*u)
                A[i,j]=w*u*integ
        mats.append((A+A.transpose(1,0,2))/2)
    return mats,diag

def joint(nt,nr,shapes,maxiter=55):
    theta,rr=np.meshgrid(np.linspace(.12,1,nt),np.geomspace(.025,4,nr),indexing='ij')
    t=theta.ravel();u=rr.ravel()
    nq=len(u);w=t**3
    ub=Rows();eq=Rows()
    ub.dense(w*u*(1+t),1)
    # Physical box constraints from any nonnegative piecewise constant H.
    edges=np.r_[0,np.geomspace(.016,4.01,44)]
    for a,b in zip(edges,edges[1:]):
        f=lambda x: ((x>=a)&(x<b)).astype(float)
        ub.dense(.5*(f(u)+t**6*f(t*u)),np.pi*(b*b-a*a))
    # Fresh scale marks m_j(a/s). All symmetric cross terms are free for every k.
    mats,diag=mark_matrices(t,u)
    nb=len(diag)
    label_edges=np.array([.14,.30,.46,.62,.92,1.55])
    nbins=len(label_edges)-1
    L=range(nbins+1)
    triples=np.array([tri for tri in product(L,repeat=3) if any(tri)])
    ordered_sides=((0,1),(1,2),(0,2))
    pairbins=list(combinations_with_replacement(range(1,nbins+1),2))
    intensity=(label_edges[:-1]**-4-label_edges[1:]**-4)/4
    instances=[]; pos=nq
    for shape in shapes:
        variables=pos+4*np.arange(len(triples))
        for vertex in range(3):
            for lab in range(1,nbins+1):
                ids=variables[triples[:,vertex]==lab]
                eq.add(ids,np.ones(len(ids)),intensity[lab-1])
        for side,(i,j) in enumerate(ordered_sides):
            ell=shape[side]
            labels=np.searchsorted(label_edges,u/ell,side='right')
            other=np.searchsorted(label_edges,t*u/ell,side='right')
            for a,b in pairbins:
                mask=((triples[:,i]==a)&(triples[:,j]==b))|((triples[:,i]==b)&(triples[:,j]==a))
                cols=variables[mask]+1+side
                ix=np.flatnonzero((labels==b)&(other==a))
                eq.add(np.r_[cols,ix],np.r_[np.ones(len(cols)),-ell**4/(2*np.pi*u[ix]**6)],0)
            for m in variables:
                ub.add([m+side+1,m],[1,-1],0)
        instances.extend(variables[np.all(triples!=0,axis=1)].tolist())
        pos+=4*len(triples)
    obj=np.zeros(pos);obj[:nq]=-w
    Aeq=eq.matrix(pos) if shapes else None
    trace=[];nv=0;nc=0;initial=True
    # Nonnegative diagonal forms seed the free-matrix outer approximation.
    for A in mats:
        for j in range(nb):
            ub.dense(-A[j,j],0);ub.dense(A[j,j],diag[j]/2)
    # Reuse the LP basis when separating matrices or orbital triples.
    solver=_Highs()
    for key,value in [('output_flag',False),('threads',1),('primal_feasibility_tolerance',1e-8),
                      ('dual_feasibility_tolerance',1e-8)]:
        solver.setOptionValue(key,value)
    solver.addVars(pos,np.zeros(pos),np.full(pos,np.inf))
    solver.changeColsCost(pos,np.arange(pos,dtype=np.int32),obj)
    def append(block,lower,upper):
        solver.addRows(block.shape[0],np.asarray(lower),np.asarray(upper),block.nnz,
                       block.indptr,block.indices,block.data)
    if shapes:
        append(Aeq,eq.b,eq.b)
    inserted=0
    for iteration in range(maxiter):
        block=ub.matrix(pos)[inserted:]
        append(block,np.full(block.shape[0],-np.inf),ub.b[inserted:])
        inserted=len(ub.b)
        solver.run()
        if solver.getModelStatus()!=HighsModelStatus.kOptimal:
            raise RuntimeError(str(solver.getModelStatus()))
        solution=np.asarray(solver.getSolution().col_value)
        score=-(obj@solution)
        q=solution[:nq];err=0;added=0
        for A in mats:
            AM=A@q
            for sign,H in [(1,AM),(-1,np.diag(diag/2)-AM)]:
                vals,vec=np.linalg.eigh(H)
                err=max(err,-min(vals))
                for vec1 in vec[:,vals< -3e-7].T:
                    mat=np.einsum('i,ijn,j->n',vec1,A,vec1)
                    ub.dense(-sign*mat,0 if sign==1 else (vec1**2@diag)/2)
                    added+=1;nv+=1
        terr=0
        for m in instances:
            mass=solution[m]
            if mass<1e-8: continue
            e=np.clip(solution[m+1:m+4]/mass,0,1)
            for a,b,c in ((0,1,2),(1,2,0),(2,0,1)):
                # Exact maximizer over all relative endpoint weights. With
                # s=2*alpha-1 maximize s*(x-y)-sqrt(z+(1-z)*s^2).
                z=float(e[c]);diff=float(e[a]-e[b])
                if abs(diff)>=1-z: continue
                s=diff*np.sqrt(z/max(1e-30,(1-z)*((1-z)-diff*diff)))
                alpha=(1+np.clip(s,-1,1))/2;beta=1-alpha
                gap=max(0,alpha*e[a]+beta*e[b]-(1+np.sqrt((alpha-beta)**2+4*alpha*beta*z))/2)
                z0=max(z,min(.04,gap**2),2e-5)
                root=np.sqrt((alpha-beta)**2+4*alpha*beta*z0)
                slope=alpha*beta/root
                intercept=(1+root)/2-slope*z0
                viol=alpha*e[a]+beta*e[b]-slope*e[c]-intercept
                terr=max(terr,viol*mass)
                if viol*mass>3e-7:
                    scale=max(1,slope,intercept)
                    ub.add([m+1+a,m+1+b,m+1+c,m],np.array([alpha,beta,-slope,-intercept])/scale,0)
                    added+=1;nc+=1
        trace.append([iteration,score,err,terr,added])
        if iteration%10==0: print(nt,nr,len(shapes),trace[-1],flush=True)
        if not added: break
    return {'grid':[nt,nr],'mark_count':nb,'frequencies':len(mats),'shapes':shapes,
            'shape_labels':label_edges.tolist(),'C_grid':score,'variables':pos,'eigen_cuts':nv,
            'triangle_cuts':nc,'iterations':len(trace),'last':trace[-1],
            'first':trace[0],'trace':trace,'terminated_with_no_added_cuts':not bool(trace[-1][-1])}

if __name__=='__main__':
    results=[]
    shapes=[(1.,1.,2.),(.8,1.,1.36),(1.,1.,1.),(.7,1.15,1.61)]
    for nt,nr,S in [(13,49,[]),(13,49,shapes),(20,71,shapes)]:
        val=joint(nt,nr,S,15 if S else 55)
        results.append(val)
        print({k:v for k,v in val.items() if k!='trace'},flush=True)
        (OUT/'triangles.json').write_text(json.dumps(results,indent=2)+'\n')
