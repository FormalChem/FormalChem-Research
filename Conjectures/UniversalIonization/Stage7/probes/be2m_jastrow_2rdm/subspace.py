"""Adaptive T2 subspace solves. Both bounds are verified for the full 20-orbital SDP.

Projection directions merely generate dual Gram proposals. The final dual is
extended by zero to the original PSD blocks; an exact primal check uses ALL
original blocks. Uniform-density mixing and the CI trial provide rigorous upper
bounds even if the cutting iteration terminates early.
"""
import json
import sys
from fractions import Fraction as F
from time import monotonic

import numpy as np
import clarabel
from scipy import sparse
from scipy.linalg import solve_triangular

from rdm import Model,ROOT,tri,encode,decode
from rotations import RotationSolver


def unsvec(v,size):
    i,j=tri(size)
    a=np.empty((size,size))
    a[i,j]=v/np.where(i==j,1,np.sqrt(2))
    a[j,i]=a[i,j]
    return a


def compress(data,w):
    size=w.shape[0]; small=w.shape[1]; i,j=tri(size); c,d=tri(small)
    ret=np.empty((len(c),data.shape[1])); mult=np.where(i==j,1,np.sqrt(2))
    for start in range(0,data.shape[1],12):
        chunk=data[:,start:start+12].T/mult
        b=np.empty((len(chunk),size,size)); b[:,i,j]=chunk; b[:,j,i]=chunk
        ret[:,start:start+len(chunk)]=(w.T@(b@w))[:,c,d].T
    return ret*np.where(c==d,1,np.sqrt(2))[:,None]


def solve(rot,ints,upper,iterations=4):
    model=rot.model; obj=model.objective(ints); scale=ints['scale']
    eng=np.array(obj[1:])/scale
    path=ROOT/f'rotation20_PQGT1_N{model.n}_R{ints["R"]}.json'
    if path.exists():
        x=rot.basis.T@(decode(json.loads(path.read_text())['primal_proposal_f64le_zlib_base85'])-rot.center)
    else:
        x=np.zeros(rot.basis.shape[1])
    orig=[(nm,size,mat,u,np.column_stack((b,a.toarray()))) for nm,size,mat,u,a,b in rot.small]
    frames=[np.empty((u.shape[1],0)) for _,_,_,u,_ in orig]
    best_lo=None; best_hi=upper; final_st=None
    for step in range(iterations):
        pieces=[]; cones=[]; constants=[]; embed=[]
        for k,(nm,_,mat,u,data) in enumerate(orig):
            size=u.shape[1]
            if nm=='T2' and size>12:
                b=unsvec(data@np.r_[1,x],size)
                w=frames[k]
                if w.shape[1]>=size:
                    new=w
                else:
                    # Search the orthogonal complement and include its least
                    # modes. A cap per step controls computational cost.
                    from scipy.linalg import null_space
                    complement=null_space(w.T) if w.shape[1] else np.eye(size)
                    vals,vec=np.linalg.eigh(complement.T@b@complement)
                    num=min(10,max(2,int(sum(vals<1e-6))),len(vals))
                    new=np.column_stack((w,complement@vec[:,:num]))
                frames[k]=new
                small=compress(data,new)
            else:
                new=np.eye(size); small=data
            cones.append(clarabel.PSDTriangleConeT(new.shape[1]))
            constants.append(small[:,0]); pieces.append(sparse.csc_matrix(-small[:,1:]))
            embed.append(new)
        dim=len(x); opts=clarabel.DefaultSettings(); opts.max_threads=1; opts.verbose=False
        opts.tol_gap_abs=opts.tol_gap_rel=opts.tol_feas=1e-9
        sol=clarabel.DefaultSolver(sparse.csc_matrix((dim,dim)),rot.basis.T@eng,
             sparse.vstack(pieces,format='csc'),np.concatenate(constants),cones,opts).solve()
        x=np.asarray(sol.x); physical=rot.center+rot.basis@x
        full=[]; blocks=[]; zcoef=np.zeros(model.d); pos=0
        for (_,size,mat,u,_),w in zip(orig,embed):
            n=w.shape[1]; i,j=tri(n); nw=len(i)
            z=unsvec(np.array(sol.z[pos:pos+nw]),n); pos+=nw
            w=u@w; a=w@z@w.T
            i,j=tri(size)
            zcoef+=mat.T@(a[i,j]*np.where(i==j,1,2))
            full.extend(a[i,j]*np.where(i==j,1,np.sqrt(2)))
            blocks.append((size,mat))
        y=solve_triangular(rot.r,rot.q.T@(zcoef[1:]-eng))
        z=np.r_[y,full]
        err=F(model.n*model.m+model.trace*len(model.pairs))*F(ints['max_entry_error'])
        lo=model.dual(blocks,obj,scale,z,eq=rot.eq)-err
        if best_lo is None or lo>best_lo:
            best_lo=lo; best_z=z
        final_st=str(sol.status)
        print('projection',model.n,ints['R'],step,float(lo),float(upper-lo),flush=True)
        if upper-best_lo<F(1,100000) or step==iterations-1:
            break
    blocks=[(size,mat) for _,size,mat in model.blocks]
    raw_hi,mix=model.primal(blocks,obj,scale,physical)
    best_hi=min(upper,raw_hi+err)
    return dict(R=ints['R'],N=model.n,spin_orbitals=model.m,level='PQGT1T2',status=final_st,
                lower=str(best_lo),upper=str(best_hi),physical_integral_error=str(err),
                rdm_upper=str(raw_hi+err),FCI_upper=str(upper),primal_mix=str(mix),
                lower_Ha=float(best_lo),upper_Ha=float(best_hi),cutting_iterations=step+1,
                dual_proposal_f64le_zlib_base85=encode(best_z),primal_proposal_f64le_zlib_base85=encode(physical))


if __name__=='__main__':
    n=int(sys.argv[1]); radii=list(map(int,sys.argv[2:])) or [25,12,16,20]
    ints=json.loads((ROOT/'integrals20_R25.json').read_text())
    rot=RotationSolver(Model(20,ints['ell'],ints['mag'],n),ints['ell'],ints['mag'])
    ci=json.loads((ROOT/'finite_ci20.json').read_text())
    for r in radii:
        ints=json.loads((ROOT/f'integrals20_R{r}.json').read_text())
        upper=F(next(x['physical_variational_upper'] for x in ci if x['R']==r and x['N']==n))
        st=monotonic(); record=solve(rot,ints,upper)
        record['wall_seconds']=monotonic()-st
        (ROOT/f'subspace20_PQGT1T2_N{n}_R{r}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
        print('certified',r,record['lower_Ha'],record['upper_Ha'],record['wall_seconds'],flush=True)
