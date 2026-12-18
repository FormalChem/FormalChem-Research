"""Radial cross-check, including explicit nonzero M1 and M2 screens.

For rho=N p, p the same unit Lane-Emden profile, the bare B equals
N^(2/3) B_p. The screened sectors sample a fixed positive mixture at the
density-dependent M2 scale I/N. Diagonal contact c0 is added separately.
The projected compression and the m>=1 modes commute with radial prices.
All screened numbers here are diagnostics for ell=0..3. The form-order
argument in spectral.py is independent of the quadrature or angular cutoff.
"""
import numpy as np
from scipy.special import eval_legendre, roots_legendre
from spectral import C1, fields, lane_rho, minimize_price
from kernels import C0, Mellin, m2_phi


def sectors(n,N,mellin):
    r = (np.arange(n)+.5)/n
    g,h,raw = fields(lane_rho(r)*N,4*np.pi*r*r/n,N)
    scale = h@h/N
    i,j = np.triu_indices(n)
    lo,hi = r[i],r[j]
    a = h/g
    big = np.maximum(a[i],a[j])
    t = np.minimum(a[i],a[j])/big
    z,w = roots_legendre(2*n)
    d = hi[:,None]+lo[:,None]*z
    x = 1-((d-(hi-lo)[:,None])*(d+(hi-lo)[:,None]))/(2*lo*hi)[:,None]
    v0 = mellin(t,np.zeros_like(t))
    reg = mellin(t[:,None],big[:,None]*d)-v0[:,None]
    m2 = m2_phi(scale*d)
    def mat(q):
        A = np.empty((n,n))
        A[i,j] = A[j,i] = .5*g[i]*g[j]*q
        return A
    matrices = []
    for ell in range(4):
        singular = (lo/hi)**ell/((2*ell+1)*hi)
        singular[i==j] -= 1/(12*n*r*r)
        wt = (.5/hi[:,None])*w*eval_legendre(ell,x)
        matrices.append((mat(singular),mat(v0*singular+np.sum(wt*reg,axis=1)),
                         mat(np.sum(wt*m2,axis=1))))
    out = dict(n=n,N=N,raw_mass=raw,panels=2*n,m2_scale=scale)
    P = np.eye(n)-np.outer(g,g)/(g@g)
    for name,l1,l2 in [('bare',0.,0.),('M2',0.,.25),('M1',.25,0.),('mixed',.25,.25)]:
        B = [K+l1*F1+l2*F2 for K,F1,F2 in matrices]
        vals = np.array([np.linalg.eigvalsh(b)[-1] for b in B])
        compressed = np.linalg.eigvalsh(P@B[0]@P)[-1]
        row = dict(m1_weight=l1,m2_weight=l2,c0=l1*C0,ell_top=vals,
                   projected_ell0=compressed,charged_ell_top=vals+l1*C0,
                   ell_block_psd_min=min(np.linalg.eigvalsh(b-triple[0])[0]+l1*C0
                                         for b,triple in zip(B,matrices)))
        if name=='bare':
            t = max(compressed,vals[1])
            row['optimum'] = minimize_price(B[0].__matmul__,g,h,t,C1/3 if N==1 else None)
            if N==1:
                v = (2*C1/3)*h
                c = max(np.linalg.eigvalsh(B[0]-.5*(np.outer(v,g)+np.outer(g,v)))[-1],t)
                row['given_price'] = dict(c=c,c_minus_C1_third=c-C1/3,
                                          total=c+v@h/(h@h),C1=C1)
        out[name] = row
    return out


def mass_series():
    mellin = Mellin()
    return [sectors(n,N,mellin) for n in [64,112] for N in [1,2,4,8,64]]
