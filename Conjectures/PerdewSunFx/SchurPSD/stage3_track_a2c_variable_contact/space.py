"""Cartesian midpoint free-space convolution. No periodic images.
Grid labels are sorted once. All cells have unit mass by construction.
The crystal is an open q^3 cluster of identical cubic tiles. Each tile
contains a Lane droplet plus all its nearest periodic images truncated
to the tile (infinite periodic density restricted to a finite cube).
Only the density uses these images. The operator sums the finite cluster.

M2 uses a global scale 0.15 I/N to resolve its highest frequency in
these 3D grids. The Yukawa option uses H=exp(-beta r)/r plus the contact
(1/2) int (K-H) dm. Its screen is PSD since it acts by the graph energy
(1/4) int int (K-H)(f(x)-f(y))^2 dm dm. Unpaid Yukawa replacement would
be invalid. The two-cell obstruction includes other form-PSD screens too.

Why the product T can grow even when local neutrality controls K:
on a fixed tile let v=M-b in the interior of a large open crystal.
For the bare Coulomb kernel all sufficiently interior tiles have the
same M and b, since the maximum is attained at bounded separation
and boundary tiles see only a subset of the translates. M is nonconstant
(e.g., take separated radius-one radial balls at spacing >2, where
the exterior potential is exactly inverse distance). Use v on these
tiles, zero on the other tiles. For a pair at large separation,
int_i v e_ij tends uniformly to int_i v^2 and d_ij tends to b>0.
Thus each such ordered pair contributes a positive constant asymptotically
to <v,Tv>. The finitely many close offsets per tile contribute O(N)
in absolute value by bounded v and int int T_ij=d_ij<=b. Since K is
PSD the projected quadratic form grows at least as N^2. Any eligible
diagonal of total O(N) gives a quotient growing at least linearly in N.
This argument is for product T and these fixed translates. Additive
completion removes the far blocks after projection whenever
min e_ij + min e_ji >= d_ij, as happens eventually for the separated
ball example (2 min M>b for sufficiently large fixed spacing).
No extrapolation of the sampled repaired spectra to all N is implied.
"""
from itertools import product
import numpy as np
from scipy.fft import rfftn,irfftn,next_fast_len
from cartesian import DIAGONAL
from spectral import lane_rho
from kernels import K,W,m2_phi
from cells import Cells


def cluster(q,n,d):
    h = d/n
    x = (np.arange(n)+.5)*h-.5*d
    tile = np.zeros((n,)*3)
    for shifts in product((-d,0,d),repeat=3):
        a,b,c = [(x+s)**2 for s in shifts]
        r = np.sqrt(a[:,None,None]+b[:,None]+c)
        mask = r<1
        if np.any(mask):
            tile[mask] += lane_rho(r[mask])
    index = np.arange(q*n)//n
    label = index[:,None,None]*q*q+index[:,None]*q+index
    return np.tile(tile,(q,q,q)),label,h


def droplets(d,radii,spacing):
    # Disjoint balls and, for a pair only, overlapping balls split by
    # the closest equal-mass axial plane. Renormalize each side, record
    # the induced mass change. For disjoint balls use their exact labels.
    z = np.r_[0.,np.cumsum(d)]
    R = np.asarray(radii)
    lo,hi = min(z-R),max(z+R)
    n = 2*int(np.ceil(max(R)/spacing))
    x = (np.arange(n)+.5-n/2)*spacing
    y = (np.arange(int(np.ceil((hi-lo)/spacing)))+.5)*spacing+lo
    rho = np.zeros((n,n,len(y)))
    label = np.zeros_like(rho,dtype=int)
    for i,(r,c) in enumerate(zip(R,z)):
        t = np.sqrt(x[:,None,None]**2+x[:,None]**2+(y-c)**2)/r
        mask = t<1
        rho[mask] += lane_rho(t[mask])/r**3
        label[mask] = i
    if np.any(d<R[:-1]+R[1:]):
        if len(R)!=2:
            raise ValueError('overlap only implemented for pairs')
        cum = np.cumsum(rho.sum(axis=(0,1)))
        plane = np.argmin(abs(cum-cum[-1]/2))
        label[:] = 0
        label[:,:,plane+1:] = 1
    return rho,label,spacing


class Grid:
    def __init__(self,rho,label,h):
        self.h = h
        self.shape = rho.shape
        self.pad = tuple(next_fast_len(2*n,real=True) for n in rho.shape)
        lab = label.ravel()
        ix = np.flatnonzero(rho.ravel()>0)
        self.ix = ix[lab[ix].argsort(kind='stable')]
        self.label = lab[self.ix]
        m = rho.ravel()[self.ix]*h**3
        raw = np.bincount(self.label,weights=m)
        self.mass = m/raw[self.label]
        self.max_raw_error = np.max(abs(1-raw))
        self.a = np.cbrt(self.mass)/h
        self.scale = self.mass@self.a/len(raw)
        self.N = len(raw)
        x,y,z = [np.minimum(np.arange(n),n-np.arange(n)).astype(float)**2 for n in self.pad]
        self.r = h*np.sqrt(x[:,None,None]+y[:,None]+z)
        self.r[0,0,0] = h/DIAGONAL
        self.coulomb = 1/self.r

    def convolution(self,H):
        symbol = rfftn(H,workers=2).real.copy()
        sl = tuple(slice(n) for n in self.shape)
        def mv(x):
            v = np.zeros(self.shape)
            v.ravel()[self.ix] = x
            w = rfftn(v,s=self.pad,workers=2,overwrite_x=True)
            w *= symbol
            v = irfftn(w,s=self.pad,workers=2,overwrite_x=True)
            return v[sl].ravel()[self.ix]
        return mv

    def solve(self,screen,eps,tune=True,compare=False):
        H = self.coulomb
        charge = rate = 0.
        if screen=='M2':
            rate = .15*self.scale
            H = H*(1+m2_phi(rate*self.r))
            H[0,0,0] = self.coulomb[0,0,0]+2*rate*W.sum()
        elif screen=='Yukawa':
            rate = self.scale
            H = H*np.exp(-rate*self.r)
            H[0,0,0] = self.coulomb[0,0,0]-rate
            charge = self.mass@self.convolution(self.coulomb-H)(self.mass)/(2*self.N*self.scale)
        elif screen!='bare':
            raise ValueError(screen)
        op = self.convolution(H)
        V = np.empty((self.N,len(self.mass)))
        for i in range(self.N):
            V[i] = op(self.mass*(self.label==i))
        cell = Cells(self.mass,self.a,self.label,V,charge)
        del V
        result = cell.scan(op,eps,tune=tune)
        if compare:
            result['retained_product_fraction'] = cell.theta.sum()/(self.N*(self.N-1))
            result['additive'] = cell.evaluate(op,eps,variant='additive')
            result['omit_T_lambda_only'] = cell.evaluate(op,eps,variant='omit')['lambda_max']
        result.update(screen=screen,rate=rate,grid=self.shape,h=self.h,
                      max_raw_cell_mass_error=self.max_raw_error,
                      M2_max_k_h=rate*self.h*max(K) if screen=='M2' else None)
        return result
