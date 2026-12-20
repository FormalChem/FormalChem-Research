"""Search bounded, strictly separating pooled moment functionals using a linear objective."""
from dual import *
def run(e):
    specs,keys,rows=layout(6,e,True)
    M=np.array(rows,dtype=float);goal=M[:,-1]
    n=len(keys);R=[];rhs=[];cones=[]
    # Scale the target and ask that every minimum eigenvalue and minus the
    # target pairing exceed the same margin h, with |moment|<=1.
    R.append(np.r_[goal/max(abs(goal)),1][None,:]);rhs.append(0.)
    R.append(np.c_[np.eye(n),np.zeros(n)]);rhs.extend([1.]*n)
    R.append(np.c_[-np.eye(n),np.zeros(n)]);rhs.extend([1.]*n)
    cones.append(clarabel.NonnegativeConeT(1+2*n))
    idx=0
    for _,_,f in specs:
        d=len(f);indices={p:i for i,p in enumerate(combinations_with_replacement(range(d),2),idx)}
        ii=[(i,j) for j in range(d) for i in range(j+1)]
        rr=np.array([np.r_[-M[:,indices[i,j]]*(1 if i==j else 2**-.5),float(i==j)] for i,j in ii])
        R.append(rr);rhs.extend([0.]*len(ii));cones.append(clarabel.PSDTriangleConeT(d));idx+=len(ii)
    st=clarabel.DefaultSettings();st.max_threads=1;st.max_iter=200;st.verbose=False
    st.tol_gap_abs=st.tol_gap_rel=st.tol_feas=1e-11;st.chordal_decomposition_enable=False
    res=clarabel.DefaultSolver(sparse.csc_matrix((n+1,n+1)),np.r_[np.zeros(n),-1.],sparse.csc_matrix(np.vstack(R)),np.array(rhs),cones,st).solve()
    print('linear',e,res.status,res.x[-1],flush=True)
    for prec in [10**k for k in range(6,13)]:
        yw=[round(v*prec) for v in res.x[:-1]]
        vals=[sum(a*b for a,b in zip(yw,col)) for col in zip(*rows)]
        if vals[-1]>=0:continue
        idx=0
        for _,_,f in specs:
            A=np.zeros((len(f),len(f)))
            for i,j in combinations_with_replacement(range(len(f)),2):
                A[i,j]=A[j,i]=vals[idx]/(1+(i!=j));idx+=1
            if min(np.linalg.eigvalsh(A))<1:break
        else:
            print('rounded',e,vals[-1],prec,flush=True)
            (HERE/f'pooled_dual_6_{e}.json').write_text(json.dumps(dict(n=6,total_sum_power=e,pooled=True,constant_evaluation_offset=10**25,moments=[[*k,v] for k,v in zip(keys,yw) if v],target_pairing=vals[-1]))+'\n')
            return
if __name__=='__main__':
    for e in map(int,sys.argv[1:]):run(e)
