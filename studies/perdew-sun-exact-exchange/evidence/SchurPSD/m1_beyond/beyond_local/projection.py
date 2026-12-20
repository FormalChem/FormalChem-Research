"""Projection reduction by separated replicas with exactly the same diagonal density.

Finite rank, compact support, rational occupations lambda_i=k_i/L: put L
translated, disjoint copies of the orbital domain in R^3. In the copy index
occupy the first k_i orthonormal DFT modes for orbital i. The result is
a projection with every diagonal spatial block equal to the original gamma.
The density integral and intrablock exchange are each multiplied by L.
All interblock exchange is nonnegative, so sup over projections equals
sup over contractions. For general gamma with integrable rho^(4/3), first
truncate to a bounded region (finite local trace), truncate the resulting
spectral expansion, then approximate the occupations from below by rationals.
The densities converge under an integrable majorant; orbital Cauchy-Schwarz
and finite local Hartree (HLS) justify convergence of the truncated exchange.
Increasing the region recovers the full integrals by monotone convergence.
Consequently a projection-only upper bound at ALL ranks would suffice.
"""
import numpy as np
from scipy.spatial.distance import cdist


def replica_check():
    rng=np.random.default_rng(936)
    centers=np.array([[0.,0.,0.],[2.1,0.,0.],[0.,2.4,0.],[.1,-.3,2.6]])
    v=rng.normal(size=(4,3))+1j*rng.normal(size=(4,3))
    v,_=np.linalg.qr(v)
    occ=np.array([1.,.75,.25])
    copies=4
    fourier=np.exp(2j*np.pi*np.outer(np.arange(copies),np.arange(copies))/copies)/np.sqrt(copies)
    expanded=[]
    for i,k in enumerate(np.rint(copies*occ).astype(int)):
        for j in range(k):
            expanded.append(np.kron(fourier[:,j],v[:,i]))
    frame=np.column_stack(expanded)
    G=frame@frame.conj().T
    g=(v*occ)@v.conj().T
    err=np.linalg.norm(G@G-G,ord=2)
    assert err<1e-13
    for j in range(copies):
        assert np.max(abs(G[4*j:4*j+4,4*j:4*j+4]-g))<1e-13
    def exchange(centers,matrix):
        d=cdist(centers,centers)
        np.fill_diagonal(d,5/6)
        assert min(d[np.triu_indices(len(d),1)])>=2
        return np.sum(abs(matrix)**2/d)/2
    I=np.sum(g.diagonal().real**(4/3))/(4*np.pi/3)**(1/3)
    old=exchange(centers,g)/I
    big=np.vstack([centers+[7*j,0,0] for j in range(copies)])
    new=exchange(big,G)/(copies*I)
    assert new>old
    return old,new,err
