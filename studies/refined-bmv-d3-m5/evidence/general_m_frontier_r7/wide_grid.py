"""Scaled dual search at individual physical spectra, independent of a polynomial ansatz."""
from ordered_gram import *
import clarabel
from scipy import sparse
from itertools import chain
def weights(w,a):
    h=[1]+[0]*6
    for i in w:
        for j in range(1,7):h[j]+=a[i]*h[j-1]
    return h[-1]-462*prod(a[i] for i in w)
def find(spec):
    n=len(spec);bs,vs,eq=model(6,n)
    labels={w:j for j,(w,r) in enumerate(eq)}
    W={w:weights(w,spec) for w,r in eq}
    varco={k:(labels[w],a/W[w]) for w,row in eq for k,a in row.items()}
    rr=[];cc=[];dat=[];rhs=[];cones=[];rownum=0
    # dual feasibility with a normalized trace of all PSD blocks, margin-maximizing
    # primal expressed directly as a sparse cone problem, one variable per Gram entry.
    for j,(w,items) in enumerate(eq):
        for p,a in items.items():rr.append(j);cc.append(p);dat.append(float(a/W[w]))
    diag=np.empty(len(vs));scale=np.empty(len(vs))
    for b in bs:
        v=np.sqrt([float(W[vs[q]]) for q in b.diagonal()])
        scale[b]=v[:,None]*v
    dat=[x*scale[p] for x,p in zip(dat,cc)]
    rhs=[6.]*len(eq);cones=[clarabel.ZeroConeT(len(eq))];rownum=len(eq)
    for b in bs:
        for j in range(len(b)):
            for i in range(j+1):
                rr.append(rownum);cc.append(b[i,j]);dat.append(-1 if i==j else -2**.5);rhs.append(0)
                if i==j:rr.append(rownum);cc.append(len(vs));dat.append(1)
                rownum+=1
        cones.append(clarabel.PSDTriangleConeT(len(b)))
    rr.append(rownum);cc.append(len(vs));dat.append(1);rhs.append(1);cones.append(clarabel.NonnegativeConeT(1))
    M=sparse.csc_matrix((dat,(rr,cc)),shape=(rownum+1,len(vs)+1))
    st=clarabel.DefaultSettings();st.max_threads=1;st.verbose=False;st.max_iter=100
    st.chordal_decomposition_enable=False
    result=clarabel.DefaultSolver(sparse.csc_matrix((len(vs)+1,len(vs)+1)),np.r_[np.zeros(len(vs)),-1],M,np.array(rhs),cones,st).solve()
    margin=result.x[-1];print(spec,result.status,margin,flush=True)
    if margin<-1e-5:
        (HERE/('candidate_grid_dual_'+'_'.join(map(str,spec))+'.json')).write_text(json.dumps([result.z[:len(eq)],spec])+'\n')
if __name__=='__main__':
    for spec in [(0,1,10),(0,1,30),(0,1,100),(0,1,3,10),(0,1,10,100),(1,10,100,1000),(0,1,2,3,7),(0,1,2,4,16),(0,1,4,16,64)]:
        find(spec)
