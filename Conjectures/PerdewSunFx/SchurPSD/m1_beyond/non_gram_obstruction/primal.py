"""Positive spherical heat shells on geometric label slices, with exact frequency shifts."""
import argparse
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linprog
from scipy.special import erf

HERE = Path(__file__).resolve().parent


def shell_value(r, R, s):
    """Spherical average of the N(center,s^2 I) density at distance r."""
    z = np.asarray(r)[..., None]
    t = z*R/s**2
    a = np.divide(-np.expm1(-2*t), 2*t, out=np.ones_like(t), where=t!=0)
    return (2*np.pi*s*s)**-1.5 * np.exp(-0.5*((z-R)/s)**2) * a


def shell_ft(k, R, s):
    k = np.asarray(k)[..., None]
    return np.exp(-0.5*(s*k)**2) * np.sinc(k*R/np.pi)


class Dictionary:
    def __init__(self, ratio, marks, dr, sigmas, a):
        self.ratio, self.marks, self.a = ratio, marks, a
        self.theta = ratio**np.arange(marks)
        self.R, self.s = np.broadcast_arrays(np.arange(0, 2.161, dr)[None,:],
                                             np.array(sigmas)[:,None])
        self.R, self.s = self.R.flatten(), self.s.flatten()
        if len(sigmas)==1 and sigmas[0]<0:
            self.R=np.r_[0.,np.geomspace(.012,.14,8),np.arange(.18,2.16,dr)]
            self.s=-sigmas[0]+.038*self.R
        self.nr = len(self.R)
        self.n = marks*self.nr+1
        self.A = np.r_[np.repeat(self.theta**3*(1+self.theta),self.nr), 2.]
        I = np.divide(erf(self.R/(2**.5*self.s)),self.R,
                      out=(2/np.pi)**.5/self.s,where=self.R!=0)
        self.E = np.r_[np.outer(self.theta**3,I).ravel(), a/2]
        # Variable rescaling replaces raw off-diagonal mass with theta^3 mass.
        self.scale = np.r_[np.repeat(self.theta**-3,self.nr), 1.]

    def M(self,r):
        r=np.asarray(r)
        s0=shell_value(r,self.R,self.s)
        return np.column_stack([np.column_stack([s0 + th**4*shell_value(r/th,self.R,self.s)
                          for th in self.theta]), self.a**3/(4*np.pi)*np.exp(-self.a*r)])

    def constant(self,omegas):
        z=np.cos(np.outer(omegas,np.arange(self.marks))) * self.theta**3.5
        return 2*np.column_stack([np.repeat(z,self.nr,axis=1),np.ones(len(z))])

    def fiber(self,phase):
        k=self.ratio**(-np.arange(-25, int(np.ceil(np.log(270)/-np.log(self.ratio)))+1)-phase)
        # Congruence exposes the polynomial tail to the eigenvector oracle.
        w=(1+(k/9)**2)**.85
        ft=shell_ft(k,self.R,self.s)
        mat=np.zeros((self.n,len(k),len(k)))
        for j,th in enumerate(self.theta):
            i=np.arange(len(k)-j)
            v=th**3.5 * (w[i]*w[i+j])[:,None]*ft[i]
            rows=np.arange(j*self.nr,(j+1)*self.nr)
            mat[rows[:,None],i,i+j]=v.T
            mat[rows[:,None],i+j,i]+=v.T
        i=np.arange(len(k))
        mat[-1,i,i]=2*w*w*(self.a**2/(k*k+self.a**2))**2
        return mat,k

    def run(self, iters, label, phases=3, margin=1e-6):
        cuts=[]
        r=np.arange(0,2.31,.0125)
        rr=np.arange(0,2.41,.001)
        mm=self.M(rr)
        base=np.vstack([self.A,self.M(r),-self.constant(np.linspace(0,np.pi,161))])
        rhs=np.r_[np.ones(1+len(r)),np.full(161,-margin)]
        mats=[self.fiber(x)[0] for x in np.arange(phases)/phases]
        m0=mats[0].shape[-1]
        flat=[m.reshape(self.n,-1) for m in mats]
        scale=self.scale
        for it in range(iters):
            lhs=np.vstack([base]+([-np.array(cuts)] if cuts else []))
            bounds=np.r_[rhs,np.full(len(cuts),-margin)]
            opt=linprog(-self.E*scale,A_ub=lhs*scale,b_ub=bounds,bounds=[(0,None)]*(self.n-1)+[(1e-6,None)],
                        method='highs-ipm', options={'threads':1,'primal_feasibility_tolerance':1e-8,'dual_feasibility_tolerance':1e-8})
            if not opt.success: raise RuntimeError(opt.message)
            x=opt.x*scale
            bad=mm@x
            j=int(np.argmax(bad))
            if bad[j]>1+3e-7:
                base=np.vstack([base,mm[j]]); rhs=np.r_[rhs,1.]
            if len(cuts)>135 and it%8==0:
                keep=opt.ineqlin.residual[-len(cuts):]<3e-5
                cuts=[c for c,yes in zip(cuts,keep) if yes]
            oracle=[]
            for mat in flat:
                h=(x@mat).reshape(m0,m0)
                ev,vec=eigh(h,driver='evr',subset_by_value=(-np.inf,margin-2e-8))
                if ev.size:
                    for e,v in zip(ev[:7],vec.T[:7]):
                        oracle.append((e,mat@np.outer(v,v).ravel()))
            oracle.sort(key=lambda z:z[0])
            # Multiple phases share many cuts. Keep most negative at each index.
            for val,row in oracle:
                cuts.append(row)
            minbad=oracle[0][0] if oracle else margin
            if it%8==0 or not oracle or it==iters-1:
                print(it, -opt.fun,minbad,bad[j],len(cuts),flush=True)
                np.savez(HERE/(label+'.npz'),x=x,E=self.E@x,A=self.A@x,ratio=self.ratio,
                         marks=self.marks,R=self.R,s=self.s,a=self.a, sampled_min=minbad,majorant_max=bad[j])
            if not oracle and bad[j]<=1+3e-7: break
        return x


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--ratio',type=float,default=.84)
    p.add_argument('--marks',type=int,default=11)
    p.add_argument('--dr',type=float,default=.10)
    p.add_argument('--sigma',type=float,nargs='+',default=[.08])
    p.add_argument('--a',type=float,default=8.)
    p.add_argument('--iters',type=int,default=145)
    p.add_argument('--phases',type=int,default=3)
    p.add_argument('--margin',type=float,default=.00002)
    p.add_argument('--label',default='shell_search')
    q=p.parse_args()
    Dictionary(q.ratio,q.marks,q.dr,q.sigma,q.a).run(q.iters,q.label,q.phases,q.margin)
