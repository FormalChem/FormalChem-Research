"""Radial cells. The uncharged Coulomb ell=1 kernel dominates every
ell>=2 entrywise, and T affects only ell=0. For M2, use the exact angular
addition formula sinc(k|x-y|)_ell = j_ell(kr) j_ell(ks), checking only
the indicated finite set of modes. The continuum dipole lower bound is
independent of numerical truncation.

For radial M,T,d and screens with h>=K/2, apply PSD to all three coordinate
components of x/|x|. Each has zero mean on each shell. T drops out. The
sum of their squared norms is 1 pointwise. Thus even the actual charge
Y >= int d >= (1/6) int int r_</r_>^2 dm(r) dm(s) =: Ddip.
This also holds for nonradial d when T is radial in each variable.
Ddip/I scales as N^(2/3) at fixed profile. For fixed absolute floor,
lambda_1 >= Ddip/int max(eps,L) in the bare case. Newton gives L<=0
on every shell except the first, whose potential is <= V_total(0)
and for a bounded profile is O(N^(1/3)) by splitting at N^(-1/3).
Indeed M>=1/r on every outer shell, own<=1/r. Strict negativity in
the interior follows if the own shell has nonzero exterior mass there.
For a rigorous example at N=64 use the same p0 as barrier.py.
"""
from math import comb
from fractions import Fraction as Q
import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.integrate import cumulative_trapezoid
from scipy.special import roots_legendre, spherical_jn
from cells import Cells
from densities import lane_rho
from kernels import K,W
from barrier import beta
from variation import M2


def dipole_record():
    a,N = 1/beta(3,7),64
    # radial weights a*r^2*(1-r)^6. Inner integral of t^3(1-t)^6.
    D = N**2*a*a/3*sum((-1)**j*comb(6,j)*beta(5+j,7)/(4+j) for j in range(7))
    pi = Q(M2['pi_lo'])
    I3 = N**4*a**4*beta(3,9)**3/(4*pi)
    ps3 = Q('1.174')**3*81/(32*pi)
    return dict(profile='64 p0 (barrier.py)',Ddip=str(D),I_cube_hi=str(I3),
                ratio_lower_approx=float(D**3/I3)**(1/3),cube_slack=str(D**3-ps3*I3),
                strict=D**3>ps3*I3,scope='radial shells and radial T, any feasible variable diagonal, form-PSD screens')


def profile(name,r):
    if name=='lane':
        return lane_rho(r)
    if name=='core_halo':
        return np.where(r<.16,320.,1.)
    if name=='exponential':
        return np.exp(-26*r)
    if name=='cusp':
        return r**(-.8)*np.exp(-24*r)
    raise ValueError(name)


def mesh(name,N,order):
    x = np.linspace(0,1,100001)
    density = profile(name,np.maximum(x,1.e-30))
    if name=='core_halo':
        mass = x**3+319*np.minimum(.16,x)**3
    else:
        mass = cumulative_trapezoid(density*x*x,x,initial=0)
    # Invert only at internal quantiles. Last CDF increments may round away.
    u,idx = np.unique(mass/mass[-1],return_index=True)
    edges = np.r_[0.,PchipInterpolator(u,x[idx])(np.arange(1,N)/N),1.]
    r,m,label = [],[],[]
    for i,(l,h) in enumerate(zip(edges,edges[1:])):
        nodes = [l,h]
        if name=='core_halo' and l<.16<h:
            nodes.insert(1,.16)
        for left,right in zip(nodes,nodes[1:]):
            z,w = roots_legendre(order*(3 if i in (0,N-1) else 1))
            r.extend(left+(right-left)*.5*(z+1))
            m.extend(.5*(right-left)*w)
            label.extend([i]*len(z))
    r,label = np.asarray(r),np.asarray(label)
    vol = 4*np.pi*r*r*np.asarray(m)
    m = vol*profile(name,r)
    raw = np.bincount(label,weights=m)
    m /= raw[label]
    return r,m,np.cbrt(m/vol),label,np.ptp(raw)/raw.mean()


def solve(name,N,order,screen):
    r,m,a,label,err = mesh(name,N,order)
    hi = np.maximum.outer(r,r)
    ratio = np.minimum.outer(r,r)/hi
    I = m@a
    scale = I/N
    weights = m[:,None]*(label[:,None]==np.arange(N))
    dip = (m@((ratio/hi)@m))/(6*I)
    def block(ell):
        H = ratio**ell/((2*ell+1)*hi)
        if screen=='M2':
            b = spherical_jn(ell,K[:,None]*scale*r)*np.sqrt(2*scale*W[:,None])
            H += b.T@b
        return H
    H = block(0)
    cells = Cells(m,a,label,(H@weights).T.copy())
    mats = [block(j) for j in range(1,5 if screen=='M2' else 2)]
    data = cells.scan(H.__matmul__,.016*scale/1.374,[B.__matmul__ for B in mats],tune=False)
    data.update(profile=name,order=order,screen=screen,raw_cell_mass_spread=err,
                dipole_lower=dip,ell_max=len(mats))
    return data
