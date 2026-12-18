"""Unit cells with the hybrid.py row completion, using a generic K+2F_off.
All input vectors are grouped by cell. The diagonal paid by a screen
is separate from the projected test. The cell averages of M are raised
to their maximum BEFORE computing T. With d_ij=b-<1_i,H1_j>,
T_ij=(M-V_j)(M'-V_i)/d_ij. The two factors have the same integral by
symmetry. Diagonal blocks are zero. For H=K+2F_off the self term
must use H too, so C1 cannot simply replace it.

"budget" uses the largest uniform lower floor on L+delta compatible
with the envelope at PS (if any). Failure here only excludes that
one-parameter family. Exact positive-part cost uses sorted prefix sums.
"""
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from variation import PS


def largest(op,n):
    mat = LinearOperator((n,n),matvec=op,dtype=float)
    seed = np.random.default_rng(612).standard_normal(n)
    vals,vec = eigsh(mat,k=1,v0=seed,ncv=16,which='LA',tol=2.e-7)
    return vals[0],np.linalg.norm(op(vec[:,0])-vals[0]*vec[:,0])


class Cells:
    def __init__(self,mass,a,label,V,charge=0.):
        m = mass
        self.mass,self.a,self.label = m,a,label
        self.I = I = m@a
        self.N = N = label[-1]+1
        self.groups = groups = [slice(l,h) for l,h in zip(*[
            np.searchsorted(label, np.arange(N)+i) for i in (0,1)])]
        err = abs(self.sums(m)-1).max()
        if err>2.e-10 or m.min()<=0:
            raise ArithmeticError((err,m.min()))
        own = V[label,np.arange(len(m))].copy()
        V[label,np.arange(len(m))] = -np.inf
        M = V.max(axis=0)
        av = self.sums(m*M)
        b = av.max()
        M += (b-av)[label]
        self.L = (own-M)/2
        self.neg = np.maximum(.5*b-M,0.)
        self.base = (m@own)/2/I
        self.charge = charge
        self.clip = m@self.neg/I
        self.constant = self.base+self.charge+self.clip
        V[label,np.arange(len(m))] = M
        V *= -1
        V += M
        den = np.stack([V[:,g]@m[g] for g in groups])
        mismatch = np.max(abs(den-den.T))
        if mismatch>1.e-8*max(1,abs(b)):
            raise ArithmeticError(mismatch)
        # Optional improvement: T=ex+ey-d + theta*(ex-d)*(ey-d)/d.
        # For 0<=theta<=1 this is increasing in each argument, so
        # the smallest feasible theta is set by the two block minima.
        # Projection kills every additive term. Original theta is one.
        low = np.stack([V[:,g].min(axis=1) for g in groups])
        norm = .5*(den+den.T)
        defect = norm-low-low.T
        need = defect>1.e-13
        self.theta = np.zeros_like(norm)
        self.theta[need] = np.minimum(1.,norm[need]*defect[need]/
            ((norm-low)[need]*(norm-low.T)[need]))
        self.V = blocks = []
        for i,g in enumerate(groups):
            scale = np.sqrt(np.maximum(0.,.5*(den[i]+den[:,i])))
            nz = scale>1.e-7
            block = np.ascontiguousarray(V[:,g])
            block[~nz] = 0
            block[nz] /= scale[nz,None]
            blocks.append(block)
        self.stats = dict(N=N,nodes=len(m),I=I,contrast=N*N*(m@a**3)/I**3,
            max_cell_mass_error=err,raw_M_means=[min(av),max(av)],b=b,max_M_raise=b-min(av),
            max_denominator_mismatch=mismatch,min_L=self.L.min(),
            negative_L_mass_fraction=m[self.L<0].sum()/N,screened_self_over_I=self.base,
            screen_contact_over_I=charge,clip=self.clip,
            envelope_lower_before_spectrum=self.constant+2*(m@np.maximum(-self.L,0))/I)

    def sums(self,x):
        return np.bincount(self.label,weights=x)

    def add_T(self,x,out,variant):
        # Products are tiny for 64 cells, avoid dispatching threaded GEMVs.
        tmp = np.array([np.einsum('ij,j->i',v,x[g]) for g,v in zip(self.groups,self.V)])
        if variant=='additive':
            tmp *= self.theta
        if variant=='omit':
            return out
        for g,v,y in zip(self.groups,self.V,tmp.T):
            out[g] += np.einsum('i,ij->j',y,v)
        return out

    def floor_budget(self):
        target = .5*(PS-self.constant)*self.I
        if target <= self.mass@np.maximum(-self.L,0):
            return None
        low,high = 0.,max(0.,self.L.max())+target/self.N
        for _ in range(42):
            mid = (low+high)/2
            if self.mass@np.maximum(mid-self.L,0)<target:
                low=mid
            else:
                high=mid
        return low

    def evaluate(self,H,eps,sectors=(),multiplier=None,variant='product'):
        m,L = self.mass,self.L
        d = np.maximum(eps if multiplier is None else multiplier*self.a,L)
        if d.min()<=0:
            raise ArithmeticError(d.min())
        delta = d-L
        extra = (m@delta)/self.I
        pair = 0.
        for g in self.groups:
            y = delta[g]+.5*self.neg[g]
            order = y.argsort()
            y,w = y[order],m[g][order]
            u = m[g]@delta[g]-y
            idx = y.searchsorted(u)
            pair += w@(u*np.r_[0.,w.cumsum()][idx]-np.r_[0.,(w*y).cumsum()][idx])
        f = np.sqrt(m/d)
        denom = self.sums(f*f)
        def project(x):
            return x-f*(self.sums(f*x)/denom)[self.label]
        def op(x):
            y = f*project(x)
            return project(.5*f*self.add_T(y,H(y),variant))
        val,err = largest(op,len(m))
        vals = [val]
        for block in sectors:
            v,r = largest(lambda x:.5*f*block(f*x),len(m))
            err = max(err,r)
            vals.append(v)
        bound = self.constant+2*extra
        exact = self.constant+extra+pair/self.I
        return dict(T=variant,floor=eps if multiplier is None else None,local_multiplier=multiplier,
                    extra_contact=extra,pair_positive=pair/self.I,envelope=bound,
                    conditional_J_over_I=exact,minus_PS=exact-PS,
                    spectrum=vals,lambda_max=max(vals),max_residual=err,
                    sampled_pass=variant!='omit' and max(vals)<=1 and exact<PS)

    def scan(self,H,eps,sectors=(),tune=True):
        out = dict(self.stats)
        out['fixed'] = self.evaluate(H,eps,sectors)
        if tune:
            budget = self.floor_budget()
            out['budget'] = None if budget is None else self.evaluate(H,budget,sectors)
            # Universal local candidate: d=max(L,c a), c spends the same
            # available envelope budget. This is not an optimum over d.
            if budget is not None:
                lo,hi = 0.,max(0.,(self.L/self.a).max())+.5*(PS-self.constant)
                for _ in range(55):
                    mid = (lo+hi)/2
                    if self.constant+2*(self.mass@np.maximum(mid*self.a-self.L,0))/self.I<PS:
                        lo = mid
                    else:
                        hi = mid
                out['local'] = self.evaluate(H,None,sectors,lo)
        return out
