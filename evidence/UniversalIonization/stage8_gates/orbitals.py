"""One-centre spherical Gaussian and radial finite-element integrals, atomic units."""
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[key] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"

from dataclasses import dataclass
from functools import lru_cache
from math import gamma, pi
from pathlib import Path
import json

import numpy as np
from numpy.polynomial.legendre import Legendre, leggauss
from scipy.linalg import block_diag, eigh
from pyscf import gto, lib, symm
from sympy.physics.wigner import gaunt

lib.num_threads(1)
HERE = Path(__file__).resolve().parent


def write(name, obj):
    (HERE / name).write_text(json.dumps(obj, indent=2, allow_nan=False) + "\n")


def harmonics(ls):
    return block_diag(*(symm.sph.sph_pure2real(l) for l in ls))


def transform(v, u):
    # New orbitals = old orbitals @ u, chemists' order.
    return np.einsum('ia,jb,kc,ld,ijkl->abcd', u.conj(), u, u.conj(), u, v,
                     optimize=True).real.copy()


@dataclass
class Basis:
    ls: tuple
    h: np.ndarray
    v: np.ndarray
    r: np.ndarray
    meta: dict

    def complex_eri(self):
        return transform(self.v, harmonics(self.ls).conj().T)

    def select(self, shells):
        offsets = np.cumsum([0] + [2*l+1 for l in self.ls])
        ix = np.concatenate([np.arange(offsets[i], offsets[i+1]) for i in shells])
        return Basis(tuple(self.ls[i] for i in shells), self.h[np.ix_(ix, ix)],
                     self.v[np.ix_(ix, ix, ix, ix)], self.r[np.ix_(ix, ix)], self.meta)

    def rotate_core(self):
        # Restricted Hartree-Fock occupied projector in the entire radial s space.
        ns = self.ls.count(0)
        h = self.h[:ns, :ns]
        v = self.v[:ns, :ns, :ns, :ns]
        c = eigh(h)[1]
        for _ in range(200):
            p = c[:, :2] @ c[:, :2].T
            f = h + np.einsum('ijkl,kl->ij', 2*v-v.transpose(0, 2, 1, 3), p)
            c = eigh(f)[1]
            if np.linalg.norm(p-c[:, :2] @ c[:, :2].T) < 2e-12:
                break
        u = block_diag(c, np.eye(len(self.h)-ns))
        return Basis(self.ls, u.T@self.h@u, transform(self.v, u), u.T@self.r@u,
                     dict(self.meta, RHF_commutator=float(np.linalg.norm(f@p-p@f)),
                          E_RHF4=float(np.sum(p*(h+f))))), u


def gaussian(family, extras=False):
    basis = gto.basis.load(family, "Be")
    if extras:
        basis.extend([[0, [.006, 1.]], [1, [.006, 1.]]])
    mol = gto.M(atom="Be 0 0 0", basis={"Be": basis}, verbose=0)
    ls = tuple(l for i in range(mol.nbas) for l in [mol.bas_angular(i)]*mol.bas_nctr(i))
    s = mol.intor_symmetric('int1e_ovlp')
    h = mol.intor_symmetric('int1e_kin') + mol.intor_symmetric('int1e_nuc')
    r = np.zeros_like(s)
    offsets = mol.ao_loc_nr()
    for i in range(mol.nbas):
        l = mol.bas_angular(i)
        for j in range(mol.nbas):
            if mol.bas_angular(j) != l:
                continue
            a = np.add.outer(mol.bas_exp(i), mol.bas_exp(j))
            value = mol._libcint_ctr_coeff(i).T @ (gamma(l+2)/(2*a**(l+2)))
            value = value @ mol._libcint_ctr_coeff(j)
            r[offsets[i]:offsets[i+1], offsets[j]:offsets[j+1]] = np.kron(value, np.eye(2*l+1))
    u = np.linalg.inv(np.linalg.cholesky(s).T)
    return Basis(ls, u.T@h@u, transform(mol.intor('int2e'), u), u.T@r@u,
                 dict(gaussian=family, integrals="libcint analytic spherical",
                      S_error=float(np.max(np.abs(u.T@s@u-np.eye(len(u)))))))


def radial_grid(radius, degree, elements, nq):
    edges = np.expm1(np.linspace(0, np.log1p(radius/.05), elements+1))*.05
    nodes = np.r_[-1., Legendre.basis(degree).deriv().roots().real, 1.]
    x, w = leggauss(nq)
    a = edges[:-1, None]
    dr = np.diff(edges)[:, None]/2
    r = (a+dr*(1+x)).ravel()
    weights = (w*dr).ravel()
    shape = (elements, nq, elements*degree+1)
    b, db = np.zeros(shape), np.zeros(shape)
    coeff = np.linalg.inv(np.polynomial.legendre.legvander(nodes, degree))
    polynomials = [Legendre(c) for c in coeff.T]
    def lagrange(t):
        return np.stack([p(t) for p in polynomials], axis=-1)
    for i, step in enumerate(dr):
        col = slice(degree*i, degree*(i+1)+1)
        b[i, :, col] = lagrange(x)
        db[i, :, col] = np.stack([p.deriv()(x) for p in polynomials], axis=-1)/step
    b, db = [v.reshape(len(r), -1)[:, 1:-1] for v in (b, db)]
    # Smaller coordinate t on [a,r], splitting each diagonal element at the cusp.
    local = lagrange((1+x[:, None])*(1+x[None, :])/2-1)
    t = a[:, :, None]+(r.reshape(elements, nq, 1)-a[:, :, None])*(1+x)/2
    tw = (r.reshape(elements, nq, 1)-a[:, :, None])*w/2
    return r, weights, b, db, local, t, tw


@lru_cache(None)
def angular(ls):
    lm = [(l, m) for l in ls for m in range(-l, l+1)]
    matrices = []
    for k in range(2*max(ls)+1):
        coeff = np.zeros((2*k+1, len(lm), len(lm)))
        for i, (l, m) in enumerate(lm):
            for j, (p, q) in enumerate(lm):
                if abs(m-q) <= k:
                    coeff[k+m-q, i, j] = (-1)**m*float(gaunt(l, p, k, -m, q, m-q))
        v = np.einsum('mij,mlk->ijkl', coeff, coeff) * (4*pi/(2*k+1))
        matrices.append(transform(v, harmonics(ls)))
    return matrices


def box(radius, counts=(4, 2, 1), degree=6, elements=28, nq=14):
    r, w, b, db, local, t, tw = radial_grid(radius, degree, elements, nq)
    kinetic = db.T @ ((w/2)[:, None]*db)
    s = b.T@(w[:, None]*b)
    def op(f):
        return b.T@((w*f)[:, None]*b)
    h0 = kinetic-op(4/r)
    # DVR used only for choosing orbitals. Re-integrate the selected Galerkin
    # subspace with split radial integrals below, including the same-cell term.
    lo, hi = np.minimum.outer(r, r), np.maximum.outer(r, r)
    u = b@eigh(h0+op(3.6/(r+1)), s, subset_by_index=[0, 1])[1]
    p = u@u.T
    for it in range(120):
        coul = op(2*((1/hi)@(w*p.diagonal())))
        exch = w[:, None]*p*w[None, :]/hi
        f = h0+coul-b.T@exch@b
        u = b@eigh(f, s, subset_by_index=[0, 1])[1]
        err = np.max(abs(p-u@u.T))
        if err < 2e-10:
            break
        p = .3*p+.7*(u@u.T)
    hs, cs, ls = [], [], []
    for l, count in enumerate(counts):
        h = h0 + op(l*(l+1)/(2*r*r))
        f = h+coul-b.T@(exch*(lo/hi)**l/(2*l+1))@b
        c = eigh(f, s, subset_by_index=[0, count-1])[1]
        if l == 1:
            # Retain a compact 2p correlation channel as the box expands.
            compact = np.linalg.solve(s, b.T@(w*r**2*np.exp(-1.15*r)))
            c = np.column_stack([compact, c[:, :-1]])
            c = c @ np.linalg.inv(np.linalg.cholesky(c.T@s@c).T)
        cs.append(c)
        hs.append(np.kron(c.T@h@c, np.eye(2*l+1)))
        ls.extend([l]*count)
    ls = tuple(ls)
    c = np.column_stack(cs)
    u = b@c
    values = np.pad(c, ((1, 1), (0, 0)))[np.arange(elements)[:, None]*degree+np.arange(degree+1)]
    small = np.einsum('xyz,ezp->exyp', local, values)
    pairs = np.einsum('ip,iq->ipq', u, u).reshape(len(r), -1)
    shell = np.repeat(np.arange(len(ls)), [2*l+1 for l in ls])
    mapping = shell[:, None]*len(ls)+shell[None, :]
    v = 0.
    for k, a in enumerate(angular(ls)):
        # Inner ordered integral of r_<^k / r_>^(k+1).
        whole = ((w*r**k)[:, None]*pairs).reshape(elements, nq, -1).sum(axis=1)
        before = np.vstack([np.zeros_like(whole[:1]), whole.cumsum(axis=0)[:-1]])
        part = np.einsum('exy,exyp,exyq->expq', tw*t**k, small, small)
        inner = part.reshape(len(r), -1)+before.repeat(nq, axis=0)
        val = pairs.T@((w/r**(k+1))[:, None]*inner)
        v = v+a*(val+val.T)[mapping[:, :, None, None], mapping[None, None, :, :]]
    radial = [np.kron(d.T@op(r)@d, np.eye(2*l+1)) for l, d in enumerate(cs)]
    return Basis(ls, block_diag(*hs), v, block_diag(*radial),
                 dict(R_box_bohr=radius, elements=elements, degree=degree, gauss_order=nq,
                      SCF_grid_max_change=float(err), finite_elements=elements*degree-1,
                      endpoints="Dirichlet u(0)=u(R)=0, u=r*radial",
                      integrals="Gaunt + elementwise Gauss, split t<r and t>r",
                      S_error=float(max(np.max(abs(d.T@s@d-np.eye(d.shape[1]))) for d in cs))))
