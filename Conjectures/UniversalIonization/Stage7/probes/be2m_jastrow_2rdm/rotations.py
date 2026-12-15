"""Symmetry-adapted SDP proposals; certify them by exact arithmetic on the original CAR maps.

Spin SU(2), orbital SO(3), and parity commute with every input Hamiltonian (full p
multiplets). Invariant moments obey <[L_+,w]>=<[S_+,w]>=0. Within each family of
excitation words positivity need only be proposed on joint highest-weight spaces.
Certification uses lifted full-space Gram witnesses and exact Ward equalities.
The primal verifier uses all original PSD blocks and does not require Ward identities.
"""
import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import product
from time import monotonic

import numpy as np
import clarabel
from scipy import sparse
from scipy.linalg import null_space,qr,solve_triangular
from rdm import Model,ROOT,adj,tri,make_sparse,encode,LEVELS


def canonical(word):
    # Raising changes an index, never its creation/annihilation type. Signed
    # sorting within each group therefore introduces no contractions.
    parts=[]
    sign=1
    for pos in (True,False):
        a=[x for x in word if (x>0)==pos]
        if len(a)!=len(set(a)):
            return (),0
        sign*=(-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
        parts+=sorted(a)
    return tuple(parts),sign


class RotationSolver:
    def __init__(self,model,ell,mag):
        self.model=model
        spin_raise={2*i+1:2*i+2 for i in range(len(ell))}
        orbit_raise={}
        for i,(l,m) in enumerate(zip(ell,mag)):
            if l and m<l:
                assert l==1 and mag[i+1]==m+1
                for s in (1,2):
                    orbit_raise[2*i+s]=2*(i+1)+s
        gens=[]
        for trans in (spin_raise,orbit_raise):
            g={i:(j,1) for i,j in trans.items()}
            g.update({-j:(-i,-1) for i,j in trans.items()})
            gens.append(g)
        def raise_word(word,gen):
            out=Counter()
            for i,x in enumerate(word):
                if x in gen:
                    y,s=gen[x]
                    key,t=canonical(word[:i]+(y,)+word[i+1:])
                    if t:
                        out[key]+=s*t
            return out
        rows=[]
        for items in (model.one,model.pairs):
            for a,b in product(items,repeat=2):
                w=a+adj(b)
                for gen in gens:
                    row=Counter()
                    for v,c in raise_word(w,gen).items():
                        idx=model.keys.get(v)
                        if idx is not None:
                            row[idx]+=c
                    if any(row.values()):
                        rows.append(row)
        eq=sparse.vstack((model.eq,make_sparse(rows,model.d)),format='csr')
        # A basis of independent integer rows, chosen numerically. Discarding an
        # equation is safe for dual certification. Uniform state is exact center.
        raw=eq[:,1:].T.toarray().astype(float)
        q,r,piv=qr(raw,pivoting=True,mode='full',check_finite=False)
        rank=int(np.sum(np.abs(r.diagonal())>1e-8))
        self.eq=eq[piv[:rank]].tocsr()
        self.q=q[:,:rank]; self.r=r[:rank,:rank]
        self.basis=q[:,rank:]
        self.center=np.array([model.n/model.m if len(a)==1 else model.trace/len(model.pairs)
                              for a,b in model.coords])*np.array([a==b for a,b in model.coords])
        assert np.max(np.abs(eq@np.r_[1,self.center]))<1e-12
        self.small=[]
        for (name,size,mat),(sector,words) in zip(model.blocks,model.groups):
            if min(sector[:2])<0:
                continue
            targets={}; entries=[]
            for col,word in enumerate(words):
                for k,gen in enumerate(gens):
                    for target,c in raise_word(word,gen).items():
                        idx=targets.setdefault((k,target),len(targets))
                        entries.append((idx,col,c))
            raise_mat=np.zeros((len(targets),size))
            for i,j,c in entries:
                raise_mat[i,j]+=c
            u=null_space(raise_mat) if len(targets) else np.eye(size)
            if not u.shape[1]:
                continue
            # map real symmetric matrices to orthonormal highest-weight basis
            i,j=tri(size); small=u.shape[1]
            c,d=tri(small)
            raw=mat[:,1:]@self.basis
            b=np.asarray(mat@np.r_[1,self.center])
            # Apply U^T B_j U in batches; materializing the tensor of all
            # pairwise coefficient products costs O(size^2 small^2) storage.
            packed=np.column_stack((b,raw))
            compressed=np.empty((len(c),packed.shape[1]))
            for start in range(0,packed.shape[1],12):
                chunk=packed[:,start:start+12].T
                matrices=np.empty((len(chunk),size,size))
                matrices[:,i,j]=chunk; matrices[:,j,i]=chunk
                projected=u.T@(matrices@u)
                compressed[:,start:start+len(chunk)]=projected[:,c,d].T
            compressed*=np.where(c==d,1,np.sqrt(2))[:,None]
            reduced=compressed[:,1:]
            reduced[np.abs(reduced)<1e-13]=0
            self.small.append((name,size,mat,u,sparse.csc_matrix(reduced),compressed[:,0]))
        print('invariant coordinates',self.basis.shape[1], 'max PSD', max(x[3].shape[1] for x in self.small),flush=True)

    def solve(self,ints,level,upper_ci):
        scale=ints['scale']; model=self.model
        obj=model.objective(ints); energy=np.array(obj[1:])/scale
        small=[x for x in self.small if x[0] in level]
        opts=clarabel.DefaultSettings()
        opts.max_threads=1; opts.verbose=False; opts.tol_feas=1e-10
        opts.tol_gap_abs=2e-10; opts.tol_gap_rel=2e-10; opts.max_iter=100
        dim=self.basis.shape[1]
        solver=clarabel.DefaultSolver(sparse.csc_matrix((dim,dim)),self.basis.T@energy,
            -sparse.vstack([x[4] for x in small],format='csc'),np.concatenate([x[5] for x in small]),
            [clarabel.PSDTriangleConeT(x[3].shape[1]) for x in small],opts)
        sol=solver.solve()
        x=self.center+self.basis@sol.x
        zcoef=np.zeros(model.d); full=[]; pos=0; blocks=[]
        for name,size,mat,u,_,_ in small:
            i,j=tri(u.shape[1]); width=len(i)
            local=np.empty((u.shape[1],)*2)
            local[i,j]=np.asarray(sol.z[pos:pos+width])/np.where(i==j,1,np.sqrt(2))
            local[j,i]=local[i,j]; pos+=width
            z=u@local@u.T
            i,j=tri(size)
            zcoef+=mat.T@(z[i,j]*np.where(i==j,1,2))
            full.extend(z[i,j]*np.where(i==j,1,np.sqrt(2)))
            blocks.append((size,mat))
        y=solve_triangular(self.r,self.q.T@(zcoef[1:]-energy))
        z=np.r_[y,full]
        lo=model.dual(blocks,obj,scale,z,eq=self.eq)
        err=F(model.n*model.m+model.trace*len(model.pairs))*F(ints['max_entry_error'])
        primal_blocks=[(size,mat) for name,size,mat in model.blocks if name in level]
        hi,mix=model.primal(primal_blocks,obj,scale,x)
        return dict(R=ints['R'],N=model.n,spin_orbitals=model.m,level=level,
                    status=str(sol.status),iterations=sol.iterations,lower=str(lo-err),
                    upper=str(min(hi+err,upper_ci)),rdm_upper=str(hi+err),FCI_upper=str(upper_ci),
                    primal_mix=str(mix),physical_integral_error=str(err),
                    lower_Ha=float(lo-err),upper_Ha=float(min(hi+err,upper_ci)),
                    primal_proposal_f64le_zlib_base85=encode(x),dual_proposal_f64le_zlib_base85=encode(z),
                    dual_equations_scipy_pivoted_qr=self.eq.shape[0],
                    solver_float=float(energy@x),max_reduced_PSD=max(a[3].shape[1] for a in small))


if __name__=='__main__':
    m,n=int(sys.argv[1]),int(sys.argv[2])
    use=sys.argv[3:] or list(LEVELS)
    prefix='' if m==12 else str(m)
    ints=json.loads((ROOT/f'integrals{prefix}_R25.json').read_text())
    model=Model(m,ints['ell'],ints['mag'],n)
    solver=RotationSolver(model,ints['ell'],ints['mag'])
    for r in (25,12,16,20):
        ints=json.loads((ROOT/f'integrals{prefix}_R{r}.json').read_text())
        cis=json.loads((ROOT/f'finite_ci{prefix}.json').read_text())
        upper=F(next(x['physical_variational_upper'] for x in cis if x['R']==r and x['N']==n))
        for level in use:
            st=monotonic(); row=solver.solve(ints,level,upper)
            row['wall_seconds']=monotonic()-st
            (ROOT/f'rotation{m}_{level}_N{n}_R{r}.json').write_text(json.dumps(row,separators=(',',':'))+'\n')
            print(r,n,level,row['lower_Ha'],row['upper_Ha'],row['wall_seconds'],flush=True)
