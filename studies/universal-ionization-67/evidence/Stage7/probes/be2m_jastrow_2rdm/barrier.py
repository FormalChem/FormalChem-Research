"""Dense normal equations in invariant RDM coordinates for full T2 cones."""
import json
import os
import sys
from fractions import Fraction as F
from time import monotonic
import numpy as np
from scipy.linalg import cho_factor,cho_solve,solve_triangular
from rdm import ROOT,Model,encode,tri
from rotations import RotationSolver


def full_matrices(blocks):
    out=[]
    for _,_,_,u,a,b in blocks:
        n=u.shape[1]; i,j=tri(n)
        packed=np.column_stack((b,a.toarray())).T/np.where(i==j,1,np.sqrt(2))
        matrices=np.empty((len(packed),n,n)); matrices[:,i,j]=packed; matrices[:,j,i]=packed
        out.append(matrices)
    return out


def optimize(rot,ints,upper,raw,active,level):
    model=rot.model
    obj=model.objective(ints); scale=ints['scale']
    eng=np.array(obj[1:])/scale
    c=rot.basis.T@eng
    x=np.zeros_like(c); best=None
    rank=sum(a.shape[1] for a in raw)
    def evaluate(x,mu,derivatives):
        val=c@x
        grad=c.copy(); hess=np.zeros((len(c),len(c)))
        factors=[]
        for block in raw:
            n=block.shape[1]
            a=block[0]+(x@block[1:].reshape(len(x),-1)).reshape(n,n)
            try:
                l=np.linalg.cholesky(a)
            except np.linalg.LinAlgError:
                return np.inf,None,None,None
            val-=2*mu*np.log(np.diag(l)).sum()
            if derivatives:
                inv=solve_triangular(l,np.eye(n),lower=True,check_finite=False)
                scaled=inv@(block[1:]@inv.T)
                grad-=mu*scaled.trace(axis1=1,axis2=2)
                flat=scaled.reshape(len(x),-1)
                hess+=mu*(flat@flat.T)
                factors.append((inv,flat))
        return val,grad,hess,factors
    for mu in 0.015*0.30**np.arange(22):
        for count in range(90):
            val,grad,hess,factors=evaluate(x,mu,True)
            try:
                d=cho_solve(cho_factor(hess,check_finite=False),-grad,check_finite=False)
            except np.linalg.LinAlgError:
                d=np.linalg.lstsq(hess,-grad,rcond=1e-15)[0]
            dec=-grad@d
            if dec<=mu*0.007 or dec<1e-21:
                break
            # Never accept a Newton step arbitrarily close to the cone boundary.
            # Such steps can satisfy Armijo while destroying numerical centering
            # when active angular/spin sectors change at a given box radius.
            most_negative=min(np.linalg.eigvalsh((d@flat).reshape(len(inv),len(inv)))[0]
                              for inv,flat in factors)
            step=min(1.,-0.85/most_negative) if most_negative<0 else 1.
            while step>2**-32:
                if evaluate(x+step*d,mu,False)[0] <= val-0.03*step*dec+1e-14:
                    x+=step*d; break
                step*=0.5
            else:
                break
        if os.getenv('BARRIER_TRACE'):
            print('central',mu,count,dec,eng@rot.center+c@x,np.linalg.norm(grad),flush=True)
        if mu>2e-4:
            continue
        # Re-evaluate at current iterate even if a loop limit ended after a step.
        _,grad,hess,factors=evaluate(x,mu,True)
        try:
            d=cho_solve(cho_factor(hess,check_finite=False),-grad,check_finite=False)
        except np.linalg.LinAlgError:
            d=np.linalg.lstsq(hess,-grad,rcond=1e-15)[0]
        full=[]; blocks=[]; zcoef=np.zeros(model.d); dual_const=0.
        for (name,size,mat,u,_,b),(inv,flat) in zip(active,factors):
            n=len(inv)
            core=np.eye(n)-(d@flat).reshape(n,n)
            e,v=np.linalg.eigh(core); core=(v*np.maximum(e,0))@v.T
            z=mu*inv.T@core@inv
            i,j=tri(n)
            dual_const-=b@(z[i,j]*np.where(i==j,1,np.sqrt(2)))
            z=u@z@u.T; i,j=tri(size)
            zcoef+=mat.T@(z[i,j]*np.where(i==j,1,2))
            full.extend(z[i,j]*np.where(i==j,1,np.sqrt(2)))
            blocks.append((size,mat))
        y=solve_triangular(rot.r,rot.q.T@(zcoef[1:]-eng))
        dual=np.r_[y,full]
        residual=rot.basis.T@(zcoef[1:]-eng)
        # Cheap score to select which exact certificate to construct.
        score=eng@rot.center+dual_const-20*np.linalg.norm(residual)
        if os.getenv('BARRIER_TRACE'):
            print('dual',score,np.linalg.norm(residual),dual_const,flush=True)
        if best is None or score>best[0]:
            best=score,dual,x.copy(),blocks,mu
        if rank*mu<3e-8:
            break
    _,z,x,blocks,mu=best
    err=F(model.n*model.m+model.trace*len(model.pairs))*F(ints['max_entry_error'])
    lo=model.dual(blocks,obj,scale,z,eq=rot.eq)-err
    physical=rot.center+rot.basis@x
    primal_blocks=[(size,mat) for name,size,mat in model.blocks if name in level]
    hi,mix=model.primal(primal_blocks,obj,scale,physical)
    return dict(R=ints['R'],N=model.n,spin_orbitals=model.m,level=level,
                method='full invariant cones, primal logarithmic barrier and corrected dual Gram witness',
                lower=str(lo),upper=str(min(hi+err,upper)),upper_Ha=float(min(hi+err,upper)),
                lower_Ha=float(lo),physical_integral_error=str(err),rdm_upper=str(hi+err),
                FCI_upper=str(upper),primal_mix=str(mix),mu=mu,
                dual_proposal_f64le_zlib_base85=encode(z),primal_proposal_f64le_zlib_base85=encode(physical))


if __name__=='__main__':
    from argparse import ArgumentParser
    parser=ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('radii',type=int,nargs='*')
    parser.add_argument('--orbitals',type=int,choices=[12,20],default=20)
    parser.add_argument('--levels',nargs='+',choices=['PQG','PQGT1','PQGT1T2'],default=['PQGT1T2'])
    args=parser.parse_args()
    n=args.n; m=args.orbitals; radii=args.radii or [25,12,16,20]
    prefix='' if m==12 else str(m)
    ints=json.loads((ROOT/f'integrals{prefix}_R25.json').read_text())
    rot=RotationSolver(Model(m,ints['ell'],ints['mag'],n),ints['ell'],ints['mag'])
    ci=json.loads((ROOT/f'finite_ci{prefix}.json').read_text())
    for level in args.levels:
        active=[item for item in rot.small if item[0] in level]
        raw=full_matrices(active)
        for r in radii:
            ints=json.loads((ROOT/f'integrals{prefix}_R{r}.json').read_text())
            upper=F(next(x['physical_variational_upper'] for x in ci if x['R']==r and x['N']==n))
            st=monotonic(); row=optimize(rot,ints,upper,raw,active,level)
            row['wall_seconds']=monotonic()-st
            (ROOT/f'barrier{m}_{level}_N{n}_R{r}.json').write_text(json.dumps(row,separators=(',',':'))+'\n')
            print(n,r,level,row['lower_Ha'],row['upper_Ha'],row['wall_seconds'],flush=True)
