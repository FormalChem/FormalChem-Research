"""Free-space Cartesian midpoint Nyström with finite, zero-padded convolution.

The same-cell coefficient is calibrated by integrating exp(-r^2/w^2)/r
on the unit lattice (w=4,...,8). Extrapolate in inverse squared width to remove the
first curvature bias in the coefficient. No periodic image interactions.
For the cube, decompose into the eight characters of (Z/2)^3. On a
cell-centered even/odd grid the DCT-II/DST-II implement the padded real
Fourier transform, with the same kernel symbol sampled at 0..2n-1 (even)
or 1..2n (odd) in each dimension. Permutations identify sectors with
the same number of odd axes. Eigenvectors themselves have no imposed
permutation symmetry. The general three-center branch uses ordinary FFT.
"""
from itertools import product
import numpy as np
from scipy.fft import dctn, dstn, idctn, idstn, irfftn, rfftn
from spectral import fields, dot, top, weighted, lane_rho, minimize_price
from hybrid import cost


def diag_coeff(width):
    r2 = np.arange(-8*width,8*width+1,dtype=float)**2
    q = r2[:,None,None]+r2[:,None]+r2
    r = q[q>0]
    return 2*np.pi*width**2-np.sum(np.exp(-r/width**2)/np.sqrt(r))


WIDTHS = np.arange(4, 9)
DIAGONAL = np.polynomial.polynomial.polyfit(WIDTHS.astype(float)**-2,
                    [diag_coeff(w) for w in WIDTHS],4)[0]
CHARS = list(product([0,1],repeat=3))
SIGN = (-1)**(np.array(CHARS)@np.array(CHARS).T)


def kernel_table(r2,h):
    q = r2[:,None,None]+r2[:,None]+r2
    q[0,0,0] = DIAGONAL**-2
    np.sqrt(q,out=q)
    return (1/h)/q


class Octants:
    def __init__(self,n,h):
        self.n = n
        self.k = dctn(kernel_table(np.arange(2*n+1,dtype=float)**2,h),type=1,
                      overwrite_x=True,workers=2)

    def block(self,bits):
        n = self.n
        sl = (slice(0,n),)*3
        symbol = np.ascontiguousarray(self.k[tuple(slice(b,2*n+b) for b in bits)]) / 8
        even = tuple(i for i,b in enumerate(bits) if not b)
        odd = tuple(i for i,b in enumerate(bits) if b)
        kw = dict(type=2,norm='ortho',overwrite_x=True,workers=2)
        def mv(v):
            x = np.zeros((2*n,)*3)
            x[sl] = v.reshape((n,)*3)
            if even:
                x = dctn(x,axes=even,**kw)
            if odd:
                x = dstn(x,axes=odd,**kw)
            x *= symbol
            if odd:
                x = idstn(x,axes=odd,**kw)
            if even:
                x = idctn(x,axes=even,**kw)
            return x[sl].ravel()
        return mv


def cube_hybrid(grid,g,h,eps=.032):
    mass = g*h
    V = SIGN @ np.stack([grid.block(bits)(mass) for bits in CHARS])/8
    own,M = V[0],V[1:].max(axis=0)
    f,row = cost(mass,own,M,dot(h,h),eps)
    # T averaged over eight octants. Denominator int_i e dm = <e,mass>/8.
    E = M - V[1:]
    denom = E @ mass
    T = E / np.sqrt(denom[:,None])
    vals,errs = {},[]
    for j in (0,1,3,7):
        K = grid.block(CHARS[j])
        def U(v):
            return K(v) + (SIGN[j,1:]*(T @ v)) @ T
        val,err = top(weighted(U,f),f,f,tol=3.e-9)
        vals[str(sum(CHARS[j]))] = val
        errs.append(err)
    row.update(spectrum=vals,condition_margin=1-max(vals.values()),
               min_T_denominator=denom.min()/8,max_spectral_residual=max(errs))
    return row


def run_cube(n, d=1.45,hybrid=True):
    dx = (1+d/2)/n
    z = dx*(np.arange(n)+.5)
    rho = np.zeros((n,n,n))
    for x,y,w in product((z-d/2,z+d/2),repeat=3):
        dist = np.sqrt(x[:,None,None]**2+y[:,None]**2+w**2)
        valid = dist<1
        if np.any(valid):
            rho[valid] += lane_rho(dist[valid])
    g,h,raw = fields(rho,8*dx**3,8)
    grid = Octants(n,dx)
    B = weighted(grid.block(CHARS[0]),g)
    full,e0 = top(B,h)
    t,e1 = top(B,h,g)
    vals = {'0':full,'0_projected':t}
    errs = [e0,e1]
    for j in (1,3,7):
        val,err = top(weighted(grid.block(CHARS[j]),g),h)
        vals[str(sum(CHARS[j]))] = val
        t = max(t,val)
        errs.append(err)
    row = dict(d=d,full_grid=[2*n]*3,dx=dx,raw_mass=raw,spectrum=vals,
               max_spectral_residual=max(errs),**minimize_price(B,g,h,t))
    if hybrid:
        row['hybrid'] = cube_hybrid(grid,g,h)
    return row


def direct_fft(n,dx):
    shape = (2*n,)*3
    sl = (slice(n),)*3
    r2 = np.minimum(np.arange(2*n),2*n-np.arange(2*n)).astype(float)**2
    symbol = rfftn(kernel_table(r2,dx)).real.copy()
    def mv(v):
        y = rfftn(v.reshape((n,)*3),s=shape,workers=2)
        y *= symbol
        return irfftn(y,s=shape,workers=2,overwrite_x=True)[sl].ravel()
    return mv


def triangle(n,par,detail=True):
    """Arbitrary triangle (side d, third vertex (x,y)) and radial warps."""
    d,x,y,r1,r2,m1,m2,b0,b1,b2 = par
    centers = np.array([[0.,0.,0.],[d,0.,0.],[x,y,0.]])
    radii = np.array([1.,r1,r2])
    masses = np.array([3-m1-m2,m1,m2])
    lo = (centers-radii[:,None]).min(axis=0)
    hi = (centers+radii[:,None]).max(axis=0)
    dx = (hi-lo).max()/n
    z = dx*(np.arange(n)+.5-n/2)
    rho = np.zeros((n,)*3)
    for c,R,m,b in zip(centers-(lo+hi)/2,radii,masses,[b0,b1,b2]):
        dist = np.sqrt((z[:,None,None]-c[0])**2+(z[:,None]-c[1])**2+(z-c[2])**2)/R
        inside = dist<1
        u = dist[inside]
        p = lane_rho(u)*np.exp(b*u**2)
        rho[inside] += p*(m/(p.sum()*dx**3))
    g,h,raw = fields(rho,dx**3,3)
    B = weighted(direct_fft(n,dx),g)
    t,err = top(B,h,g,tol=1.e-9)
    if not detail:
        return dot(h,B(h))/(3*dot(h,h))+(2/3)*t
    return dict(par=par,n=n,dx=dx,raw_mass=raw,projected_residual=err,
                **minimize_price(B,g,h,t))

