"""Fixed-column refit under 483 additional D3 + Jordan inequalities.
All results here are training-grid contrasts on a frozen spectral dictionary."""
from support import *
from dual_exchange import *
def refit(name):
    z=np.load(name+'.npz');k=z['k'];tt=z['tt'];uu=z['uu']
    t=np.repeat(tt,len(uu));u=np.tile(uu,len(tt))
    ar=Archive();mo=Mellin();scale=np.maximum(.0005,t*t)
    Q=np.array([np.outer(v.conj(),v).ravel() for v in z['v']])
    cols=[]
    for v in tt:
        basis=mo.features(v,uu)
        phase=np.exp(1j*np.log(v)*z['omega'][z['ids']])
        cols.append(np.column_stack([base_rows(v,uu,k,ar),basis@(phase[:,None]*Q).real.T]))
    P=np.vstack(cols)/scale[:,None]
    b=-t**3/scale
    c=np.r_[1.,hat_cost(k),ar.cost,abs(z['v'][:,0])**2]
    geom=geometric(t,u).T
    specs=list(mark_specs())
    weak=[]
    for A,B,L in specs:
        IA=(A[0]**-4-A[1]**-4)/4;IB=(B[0]**-4-B[1]**-4)/4;h=1/(8*L)
        weak.append((IA+2*h*IB)/((2-2*h)*IA+2*h*IB))
    geo=csr_matrix(b[:,None]*geom)
    report={}
    ids=np.unique(np.r_[np.flatnonzero(z['price']>0),np.flatnonzero((u==0)|(t==1)),np.arange(0,len(t),83)])
    for key,extra in [('baseline',None),('weaker',1/np.array(weak)),('D3_Jordan',np.ones(len(specs)))]:
        for it in range(65):
            mat=csr_matrix(P[ids])
            if extra is not None:
                from scipy.sparse import hstack
                mat=hstack([mat,geo[ids]],format='csr')
            sol=linprog(c if extra is None else np.r_[c,extra],A_ub=mat,b_ub=b[ids],bounds=(0,None),method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
            if not sol.success:raise ArithmeticError(sol.message)
            residual=P@sol.x[:len(c)]-b
            if extra is not None:residual+=geo@sol.x[len(c):]
            bad=np.flatnonzero(residual>4.e-8)
            if not len(bad):break
            ids=np.unique(np.r_[ids[sol.slack<1.e-5],bad[np.argsort(residual[bad])[-200:]]])
        val=-sol.ineqlin.marginals*(-b[ids])
        report[key]=dict(C=float(sol.fun),max_scaled_residual=float(max(residual)),active_extra=int(sum(sol.x[len(c):]>1e-10)),
                         max_strong_score=float(max(geom[ids].T@val)),rounds=it)
        show(key,report[key])
    Path(name+'_refit.json').write_text(json.dumps(report,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':refit(sys.argv[1])
