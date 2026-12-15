"""Exact structural flags and scale-free floating diagnostics for an input."""
from fractions import Fraction
from flint import fmpz_mat
import numpy as np

from rational import signed_gram,scaled


def phase_residual(b,integer):
    # Maximum-weight spanning forest, with parallel exact arithmetic for
    # whether a diagonal unitary can make every nonzero entry real.
    d = len(integer)
    phase = np.ones(d,dtype=complex)
    gauge = [(1,0)]*d
    seen = {0}
    todo = set(range(1,d))
    while todo:
        _,i,j = max((abs(b[i,j]),i,j) for i in seen for j in todo)
        x,y = integer[i][j]
        if x or y:
            u,v = gauge[i]
            gauge[j] = (u*x+v*y,v*x-u*y)
            phase[j] = phase[i]*b[i,j].conjugate()/abs(b[i,j])
        seen.add(j)
        todo.remove(j)
    real = True
    for i,(u,v) in enumerate(gauge):
        for j,(r,s) in enumerate(gauge[:i]):
            x,y = integer[i][j]
            if u*(x*s+y*r)-v*(x*r-y*s):
                real = False
    return real,float(np.linalg.norm((phase.conj()[:,None]*b*phase).imag))


def exact_rank(integer):
    re = [[q[0] for q in row] for row in integer]
    im = [[q[1] for q in row] for row in integer]
    matrix = [r+[-x for x in s] for r,s in zip(re,im)]+[s+r for r,s in zip(re,im)]
    return fmpz_mat(matrix).rank()//2


def corner_ratio(p):
    x,_ = scaled(p["z"])
    levels = sorted({q**p["m"] for q in x})
    return Fraction(levels[-2]-levels[0],levels[-1]-levels[0])


def geometry(p):
    integer,den = signed_gram(p["V"],p["J"])
    z = p["z"]
    rank = exact_rank(integer)
    b = np.array([[complex(x/den,y/den) for x,y in row] for row in integer])
    b /= np.linalg.norm(b)
    real,residual = phase_residual(b,integer)
    h = p["n"]*p["m"]*np.log(z) if p["n"] else np.array(z)
    eig = np.linalg.eigvalsh(b)
    op = np.max(abs(eig))
    freq = (h-h.max())/np.ptp(h)
    comm = np.linalg.norm((freq[:,None]-freq)*b)
    exact_commute = all(z[i]==z[j] or q==(0,0) for i,row in enumerate(integer)
                        for j,q in enumerate(row))
    return dict(rank=rank,effective_rank=int((abs(eig)>1.e-7*op).sum()),
                full_row_rank=rank==len(p["J"]),eigenvalues=eig.tolist(),
                stable_rank=float(1/op**2),exact_commute=exact_commute,
                relative_commutator=float(comm),gauge_real=real,phase_residual=residual,
                distinct_levels=len(set(z)),span=float(np.ptp(h)),
                min_gap=float(min(np.diff(np.sort(np.unique(h))))),
                top_row_norm=float(np.linalg.norm(b[h==h.max()])))
