"""Dirichlet Slater orbitals. Atomic units, u=r times the radial orbital, real m=0."""
from itertools import combinations
from math import sqrt
import numpy as np
from scipy.linalg import eigh
from scipy.special import roots_legendre


def basis(radius, order=96, extended=False, rotational=False):
    # (angular momentum, radial power of u, exponential decay).
    specs = [(0, 1, 3.68), (0, 2, 0.94), (0, 2, 2.5/radius), (1, 2, 3/radius)]
    if extended:
        specs += [(0, 2, 2.4), (1, 2, 1.1)]
    ell = np.array([l for l, _, _ in specs])
    def raw(r, derivative=False):
        x = r[..., None]
        n = np.array([power for _, power, _ in specs])
        z = np.array([zeta for _, _, zeta in specs])
        t = x**n * np.exp(-z*x)
        cutoff = 1-(x/radius)**4
        if derivative:
            return t*((n/x-z)*cutoff-4*x**3/radius**4)
        return t*cutoff

    q, w = roots_legendre(order)
    q, w = (q+1)/2, w/2
    r, wr = radius*q, radius*w
    overlap = raw(r).T @ (wr[:, None]*raw(r))
    transform = np.zeros_like(overlap)
    for l in set(ell):
        ids = np.flatnonzero(ell == l)
        chol = np.linalg.cholesky(overlap[np.ix_(ids, ids)])
        transform[np.ix_(ids, ids)] = np.linalg.inv(chol.T)

    def values(r, derivative=False):
        return raw(r, derivative) @ transform

    u, du = values(r), values(r, True)
    def one(weight, weight_second, potential):
        matrix = du.T @ ((0.5*wr*weight)[:, None]*du)
        v = potential - weight_second/4
        matrix += u.T @ ((wr*v)[:, None]*u)
        matrix += (u.T @ ((wr*weight/(2*r*r))[:, None]*u))*(ell*(ell+1))
        return np.where(ell[:,None] == ell, (matrix+matrix.T)/2, 0)

    atomic = one(1, 0, -4/r)
    # g=-4r removes the linear nuclear attraction from the separable spectral part.
    r_squared_screened = one(r*r, 2, 0*r)
    def coulomb(limit):
        # Split the square into two triangles, inner radius t=s*q.
        # No sampling across the kink at r1=r2. The core indicator is 1_[0,limit].
        s = limit*q
        outer, inner = values(s), values(s[:,None]*q)
        n = len(ell)
        radials = []
        mat = np.zeros((n*n, n*n))
        for rank in range(3):
            mono = (ell[:,None] == ell).astype(float)
            if rank == 1:
                mono = (ell[:,None] != ell)/sqrt(3)
            if rank == 2:
                mono = (ell[:,None]*ell)*(2/5)
            if rotational:
                mono = np.ones_like(mono)
            left = (outer[:,:,None]*outer[:,None,:]*mono).reshape(order,-1)
            right = (inner[:,:,:,None]*inner[:,:,None,:]*mono).reshape(order,order,-1)
            # Jacobian s cancels 1/s, leaving q**rank.
            tri = left.T @ ((limit*w)[:,None]*np.einsum('j,ijk->ik',w*q**rank,right))
            radials.append((tri+tri.T).reshape((n,)*4))
            mat += tri+tri.T
        if rotational:
            return radials
        return mat.reshape((n,)*4)
    return atomic, r_squared_screened, coulomb(radius), coulomb(min(1.,radius)), ell


def spin_integrals(h, eri):
    m = 2*len(h)
    pairs = list(combinations(range(m),2))
    hs = np.kron(h,np.eye(2))
    p,q = np.array(pairs).T
    def direct(a,b,c,d):
        return eri[a//2,c//2,b//2,d//2]*(a%2==c%2)*(b%2==d%2)
    v = direct(p[:,None],q[:,None],p,q)-direct(p[:,None],q[:,None],q,p)
    return hs,v,pairs


def remove(mask, orbital):
    sign = (-1)**((mask & ((1<<orbital)-1)).bit_count())
    return mask^(1<<orbital),sign


def ci_matrix(h, eri, n, magnetic=None, ml=0, twice_ms=None, spin_data=None):
    from scipy.sparse import coo_matrix
    hs,v,pairs = spin_integrals(h,eri) if spin_data is None else spin_data
    m=len(hs)
    # Minimum |M_S| contains the ground multiplet for spin-independent Hamiltonians.
    ndown = (n-(n%2 if twice_ms is None else twice_ms))//2
    dets = [sum(1<<p for p in d) for d in combinations(range(m),n)
            if sum(p%2 for p in d)==ndown and
            (magnetic is None or sum(magnetic[p//2] for p in d)==ml)]
    index = {mask:i for i,mask in enumerate(dets)}
    rows,cols,data=[],[],[]
    def add(mask,col,value):
        if value:
            rows.append(index[mask]); cols.append(col); data.append(value)
    one_targets=[np.flatnonzero(hs[:,q]) for q in range(m)]
    pair_targets=[np.flatnonzero(v[:,k]) for k in range(len(pairs))]
    for col,mask in enumerate(dets):
        for q in range(m):
            if mask & (1<<q):
                mid,s1=remove(mask,q)
                for p0 in one_targets[q]:
                    p=int(p0)
                    if not mid & (1<<p):
                        end,s2=remove(mid,p)
                        add(end,col,s1*s2*hs[p,q])
        for k,(r,s) in enumerate(pairs):
            if not (mask & (1<<r) and mask & (1<<s)):
                continue
            mid,s1=remove(mask,r)
            mid,s2=remove(mid,s)
            for j in pair_targets[k]:
                p,q=pairs[j]
                if mid & ((1<<p)|(1<<q)):
                    continue
                temp,s3=remove(mid,q)
                end,s4=remove(temp,p)
                add(end,col,s1*s2*s3*s4*v[j,k])
    mat=coo_matrix((data,(rows,cols)),shape=(len(dets),)*2).tocsr()
    return mat,dets


def fci(h,eri,n):
    mat,_=ci_matrix(h,eri,n)
    return float(eigh(mat.toarray(),subset_by_index=[0,0],eigvals_only=True)[0])
