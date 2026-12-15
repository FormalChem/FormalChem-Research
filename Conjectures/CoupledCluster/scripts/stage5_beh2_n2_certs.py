"""STO-3G tensor data for CCBeH2N2TensorCert.lean.

Run with one BLAS/OMP thread. PySCF supplies RHF and integrals only. Use the
same core, spin, excitation signs, ordered BCH derivatives and basis parameters
as w46_real_molecules_benchmark. All Lean numerators share an explicit scale.

Scope & trust-boundary notes:
- Basis precision (BSE v0/v1): BeH2 uses the explicit STO3G_TABLES primitive
  parameters from w46_real_molecules_benchmark.py. Be/N exponents are BSE v0
  (sto/bse_v0/STO-3G.0.json, matching PySCF 2.15.1 sto-3g.dat), e.g. Be 2s/2p
  exponent 0.0993707 with 10-digit contraction coefficients; H parameters are
  BSE v1 (sto/STO-3G.1.json). BSE v1 lists the Be exponent as 0.0993707456.
  Three Frobenius distances quantify linear-matrix sensitivity: (a) integer
  quantization between unrounded and rounded repo linear matrices: 1.70e-8
  (z=2.70) / 1.80e-8 (z=2.74); (b) single-exponent v0->v1 shift vs. unrounded
  repo linear matrix: 1.03e-7 / 1.05e-7 (vs. rounded repo matrix at z=2.74:
  1.108642e-7) and <= 8.93e-8 on higher derivatives; (c) full v1 table vs.
  rounded repo linear matrix: 1.265355e-7 (z=2.70) / 1.334495e-7 (z=2.74),
  factors 7.90x / 7.49x inside CloseLinear's 1e-6 linear tolerance (while
  exceeding the 1e-7 raw derivative budget below); repository derivative-tensor
  quantization <= 2.695e-8 < 1e-7 (2.69438e-8). All three logged in
  data/stage6_beh2_active_mo.json.
- Python derivation layer vs. Lean premises: the 1e-7 raw derivative-tensor
  Frobenius error budgets and symmetry/structural-zero reductions live in this
  Python derivation script; inside CCBeH2N2TensorCert.lean, CloseLinear takes
  explicit matrix/constant error bounds, CoupledBounds takes explicit
  smoothness, inner majorant, 4096-point net, and Lipschitz hypotheses, the
  identity outer preconditioner (ContinuousLinearEquiv.refl) is instantiated
  inside the nested-Brouwer proof, and off-grid continuous-interval bounds are
  carried by explicit per-patch BoundedAt hypotheses.
"""
from __future__ import annotations

import itertools as it
import json
import math
import os
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
import pyscf
from pyscf import gto, scf, symm
from sqtools import apply_string
from w46_real_molecules_benchmark import (
    STO3G_TABLES, build_active_space_spinorb, build_fci_sz0,
)

BASE = Path(__file__).resolve().parents[1]
LEAN = BASE / 'CCBeH2N2TensorCert.lean'
NLEAN = BASE / 'CCN2TensorCert.lean'
DATA = BASE / 'data/stage5_molecular_certs.json'
S = 10**8


def molecule(z, n2=False):
    y = 2.54 - .46*z
    atoms = ([('N', (0, 0, -z/2)), ('N', (0, 0, z/2))] if n2 else
             [('Be', (0, 0, 0)), ('H', (0, y, z)), ('H', (0, -y, z))])
    basis = {el: [[int(sh.endswith('p')), *rows] for sh, rows in shells.items()]
             for el, shells in STO3G_TABLES.items()}
    mol = gto.M(atom=atoms, unit='Bohr', basis=basis,
                symmetry='D2h' if n2 else 'C2v', verbose=0)
    mf = scf.RHF(mol)
    mf.chkfile = None
    if not n2:
        # Follow the diabatic insertion branch beyond the avoided crossing.
        mf.irrep_nelec = {'A1': 4, 'B2': 2}
    mf.conv_tol = 1.e-13
    mf.conv_tol_grad = 1.e-10
    mf.kernel()
    if not mf.converged:
        raise ArithmeticError(f'RHF at {z}')
    C = mf.mo_coeff.copy()
    names = list(symm.label_orb_symm(mol, mol.irrep_name, mol.symm_orb, C))
    if n2:
        order = ['B2u', 'B3u', 'Ag', 'B2g', 'B3g', 'B1u']
        active = [names.index(ir, 4) for ir in order]
        core = list(range(4))
    else:
        order = ['A1', 'B2', 'A1', 'B1']
        active, core = [1, 2, 3, 4], [0]
        assert names[1:5] == order
        # Continuous phase convention on this interval.
        for i, j in zip([1, 3, 1, 2], active):
            assert abs(C[i, j]) > .2
            C[:, j] *= np.sign(C[i, j])
    h, g, _ = build_active_space_spinorb(
        mf.get_hcore(), mol.intor('int2e'), C, core, active)
    H, dets = build_fci_sz0(h, g, len(active))
    irreps = tuple(symm.irrep_name2id(mol.groupname, ir) for ir in order)
    return H, tuple(dets), irreps, mf.e_tot


@lru_cache(None)
def operators(dets, irreps):
    n = len(irreps)
    idx = {d: i for i, d in enumerate(dets)}
    ref = idx[tuple(range(n))]
    exc, ops = [], []
    for rank in ([2] if n == 6 else [1, 2]):
        for holes in it.combinations(range(n), rank):
            for parts in it.combinations(range(n, 2*n), rank):
                if sum(i%2 for i in holes) != sum(i%2 for i in parts):
                    continue
                rep = 0
                for i in holes + parts:
                    rep ^= irreps[i//2]
                # 51 inversion-even Sz-preserving doubles in D2h orbitals.
                # Keeping only Ag doubles would instead give dimension 27.
                if (rep & 4 if n == 6 else rep):
                    continue
                word = [('c', i) for i in parts] + [('a', i) for i in reversed(holes)]
                T = np.zeros((len(dets), len(dets)))
                for j, d in enumerate(dets):
                    v = apply_string(word, d)
                    if v is not None:
                        T[idx[v[1]], j] = v[0]
                ops.append(T)
                exc.append((holes, parts))
    assert len(ops) == (51 if n == 6 else 6)
    T = np.stack(ops)
    return T, T[:, :, ref], ref, exc


@lru_cache(None)
def tensors(z, n2=False):
    H, dets, irreps, energy = molecule(float(z), n2)
    T, proj, ref, exc = operators(dets, irreps)
    m = len(T)
    # Distinct commuting excitation operators. For pure doubles only ad^2
    # survives projection, and the mixed terms simplify to outer products.
    b = proj @ H[:, ref]
    A = proj @ H @ proj.T - (T @ H[:, ref]).dot(proj.T).T
    if n2:
        d2 = np.stack([(proj @ H) @ (op @ proj.T) for op in T], axis=1)
        d2 -= np.einsum('ai,j->aij', np.eye(m), b) + np.einsum('aj,i->aij', np.eye(m), b)
        return [b, A, d2], energy, exc
    out = [b, A] + [np.zeros((m,)*(k+1)) for k in (2, 3, 4)]

    def bch(D, indices, weight):
        if len(indices) >= 2:
            vec = proj @ D[:, ref]
            for p in set(it.permutations(indices)):
                out[len(indices)][(slice(None),)+p] = vec
        # Excitation rank cannot exceed four since H can lower it by two.
        for j in range(indices[-1] if indices else 0, m):
            w = weight + (1 if j < 2 else 2)
            if w <= 4:
                bch(D@T[j] - T[j]@D, indices+(j,), w)

    bch(H, (), 0)
    return out, energy, exc


def shifted(T, t):
    """Raw BCH coefficients at t, without inverse or factorial factors."""
    out = []
    for k, base in enumerate(T):
        v = base.copy()
        for j, high in enumerate(T[k+1:], 1):
            coeff = high
            for _ in range(j):
                coeff = coeff @ t
            v += coeff/math.factorial(j)
        out.append(v)
    return out


def root(T, start=None):
    t = np.zeros(len(T[0])) if start is None else start.copy()
    for _ in range(35):
        val, J, *_ = shifted(T, t)
        if np.linalg.norm(val) < 1.e-14:
            return t
        t -= np.linalg.solve(J, val)
    raise ArithmeticError('Newton did not converge')


def normalized(T):
    P = np.linalg.inv(T[1])
    return [P@T[0], P] + [np.tensordot(P, C, axes=1) for C in T[2:]]


def spectral(C):
    return np.linalg.norm(C.reshape(len(C), -1), 2)


def ints(T, scale=S):
    return np.vectorize(lambda x: int(round(x*scale)), otypes=[object])(T)


def ldl(Z):
    """Fraction-free elimination. Cancel each column gcd before taking the lcm."""
    n = len(Z)
    A, L = Z.copy(), np.zeros_like(Z)
    prev = 1
    ds = []
    for k in range(n):
        p = A[k, k]
        assert p > 0
        v = A[k:, k].copy()
        g = math.gcd(*v)
        L[k:, k] = v//g
        ds.append(F(g*g, p*prev))
        A[k:, k:] = (p*A[k:, k:] - np.outer(v, v))//prev
        prev = p
    den = math.lcm(*(d.denominator for d in ds))
    D = np.array([int(d*den) for d in ds], dtype=object)
    assert np.array_equal((L*D) @ L.T, den*Z)
    return den, L, D


def flat(T):
    return np.stack([a.flatten(order='F') for a in T])


def model(z):
    n2 = z == 2.068
    T, en, exc = tensors(z, n2)
    b, A = T[:2]
    bp, P, *Cs = normalized(T)
    m = len(b)
    a, p, u = ints(A), ints(P), ints(b[:, None])
    pa, pu = p@a, p@u
    eta = math.ceil(np.linalg.norm(np.asarray(pu/S**2, float))*10**6)
    assert np.linalg.norm(np.asarray(pa/S**2, float) - np.eye(m)) <= 1.e-5
    assert np.linalg.norm(P) < 20
    info = dict(geometry_bohr=z, rhf_energy=en, excitations=exc,
                beta=float(np.linalg.norm(bp)), M=[float(spectral(C)) for C in Cs],
                eta_Pb0_num=eta, eta_Pb0_den=10**6,
                observed_F_A=np.linalg.norm(A-np.asarray(a/S, float)),
                observed_F_b=np.linalg.norm(b-np.asarray(u[:, 0]/S, float)),
                observed_defect=np.linalg.norm(np.eye(m)-np.asarray(p/S, float)@A))
    matrices = dict(A=a, P=p, b=u, PA=pa, Pb=pu)
    if n2:
        M = flat(Cs[0])
        G = M@M.T
        G0 = ints(G, 10**7)*(S**2//10**7)
        info['observed_F_gram'] = np.linalg.norm(G-np.asarray(G0/S**2, float))
        matrices['G2'] = G0
        info.update(mu_num=14583, mu_den=10000, gram_error='1/1000')
    else:
        for k, C in enumerate(Cs, 2):
            M = flat(C)
            Z = ints(M)
            info['observed_F_C'+str(k)] = np.linalg.norm(M-np.asarray(Z/S, float))
            matrices['C'+str(k)] = Z
            if z != 2.74 or k == 4:
                matrices['G'+str(k)] = Z@Z.T
        if z == 2.74:
            # Round to multiples of 400 and 4 so both transforms are exact.
            C2 = ints(Cs[0], S//400)
            C3 = ints(Cs[1], S//4)
            W = 58*C2 + 171*(C2.swapaxes(0, 1)+C2.swapaxes(0, 2))
            Q = sum(C3.swapaxes(0, j) for j in range(4)).reshape(36, 36)
            B = np.zeros((36, 21), dtype=object)
            for k, (i, j) in enumerate(it.combinations_with_replacement(range(6), 2)):
                B[6*i+j, k] = B[6*j+i, k] = 1
            assert np.array_equal(Q, Q.T)
            C2g = flat(W)
            matrices.update(C2=flat(C2*400), C3=flat(C3*4), C2g=C2g, G2=C2g@C2g.T,
                            Q=Q, BtQ=B.T@Q, BtQB=B.T@Q@B, BtB=B.T@B)
            info.update(theta='171/200', one_sided_alpha='93/1000',
                        observed_F_C2=np.linalg.norm(Cs[0]-np.asarray(C2*400/S, float)),
                        observed_F_C3=np.linalg.norm(Cs[1]-np.asarray(C3*4/S, float)),
                        observed_F_C2g=np.linalg.norm(.145*Cs[0]+.4275*(
                            Cs[0].swapaxes(0, 1)+Cs[0].swapaxes(0, 2))-np.asarray(W/S, float)),
                        observed_F_Q=np.linalg.norm(
                            sum(Cs[1].swapaxes(0, j) for j in range(4)).reshape(36,36)/4
                            - np.asarray(Q/S, float)))
    return matrices, info


def pack(name, Z):
    """Low column first, with a sign bit in the least significant position."""
    width = max(abs(int(v)).bit_length() for v in Z.flat) + 1
    rows = [sum((2*abs(int(v)) + int(v < 0)) << (j*width) for j, v in enumerate(row))
            for row in Z]
    lit = ',\n    '.join(hex(t) for t in rows)
    return f'def {name} : ZMat {len(Z)} {len(Z[0])} := unpack {width} ![\n    {lit}]\n'


def factors(key, A):
    d, L, D = ldl(A)
    return (pack('L'+key, L) + pack('diag'+key, D[:, None]) +
            f'def den{key} : ℤ := {hex(d)}\n')


def emit_point(z, matrices, info):
    name = 'N2068' if z == 2.068 else 'Be'+str(round(z*100))
    s = f'\nnamespace {name}\n\n'
    for key, value in matrices.items():
        if key == 'C4':
            support = np.flatnonzero(value.any(0))
            assert list(support) == [7,37,42,217,222,252]
            s += pack('C4small', value[:,support])
            s += 'noncomputable def C4 : ZMat 6 (6^4) := pad support4 C4small\n'
        else:
            s += pack(key, value)
    s += f"def data : LinearData {len(matrices['A'])} := ⟨A, P, b, PA, Pb, {info['eta_Pb0_num']}⟩\n"
    s += "private theorem linear_ok : data.check = true := by decide +kernel\n"
    mus = {2.62: [129880, 97330, 39820], 2.65: [142590, 105220, 40680],
           2.74: [101550, None, 46730], 2.068: [145830]}[z]
    for k, mu in enumerate(mus, 2):
        if mu is None:
            continue
        G = matrices[f'G{k}']
        s += factors(str(k), (mu*1000)**2*np.eye(len(G), dtype=object)-G)
        if z != 2.068:
            key = 'C2g' if z == 2.74 and k == 2 else f'C{k}'
            proof = ('pad_gram support4_inj (X := C4small) (by decide +kernel)' if k == 4
                     else 'by decide +kernel')
            s += f'private theorem gram{k} : checkMul G{k} {key} {key}ᵀ = true := {proof}\n'
        s += (f'private theorem ldl{k} : goodGram G{k} {mu*1000} den{k} L{k} diag{k} = true := '
              'by decide +kernel\n')
    if z == 2.74:
        s += factors('Q', matrices['BtQB']+55740000*matrices['BtB'])
    return s + f'\nend {name}\n'


def sqrt_up(q, scale=10**12):
    """Upper grid endpoint, computed using only integer square roots."""
    q = F(q)
    return F(math.isqrt(q.numerator*scale**2//q.denominator)+1, scale)


def norm_up(A, den):
    return sqrt_up(F(sum(int(x)**2 for x in A.flat), den**2))


def sparse_polynomial(A):
    # 24*S times each raw polynomial, grouped into monomials. Repeated
    # permutations in a derivative contribute to the same coefficient.
    out = []
    for j in range(6):
        terms = {}
        for k, C in enumerate(A):
            for idx in (np.argwhere(C[j]) if k else [()]):
                key = tuple(sorted(map(int, idx)))
                terms[key] = terms.get(key, 0) + int(C[(j,*idx)])*(24//math.factorial(k))
        out.append([(key, v) for key, v in terms.items() if v])
    return out


def nested(z):
    T = tensors(z)[0]
    R, eta, mu, r, big, H, lower = (
        (F(2,1000), F(301,1000), F(1), F(4,10), F(8,10), F(6,1000), F(1,10**7))
        if z == 2.7 else
        (F(7,1000), F(384,1000), F(123,100), F(65,100), F(9,10), F(26,1000), F(15,10**7)))
    rho = R + F(1,10000)
    A = [ints(C) for C in T]
    # Structural zeros are exact by excitation rank. Each remaining raw
    # derivative has one Frobenius error budget, shared by all its blocks.
    err = F(1, 10**7)
    observed = [np.linalg.norm(C-np.asarray(Z/S, float)) for C, Z in zip(T, A)]
    assert max(observed) < err
    P = ints(np.linalg.inv(T[1][2:, 2:]))
    pn = norm_up(P, S)
    d, s = {}, {}
    for k, C in enumerate(A):
        for j in range(k+1):
            ix = (slice(2,None),)*j+(slice(None,2),)*(k-j)
            v, u = C[(slice(2,None), *ix)], C[(slice(2), *ix)]
            if k+j > 4:
                assert not np.any(v)
            else:
                pv = np.tensordot(P, v, axes=1)
                if (k,j) == (1,1):
                    pv -= S**2*np.eye(4, dtype=object)
                d[k-j,j] = norm_up(pv, S**2) + pn*err
            if k+j > 3:
                assert not np.any(u)
            else:
                s[k-j,j] = norm_up(u, S) + err

    def bound(blocks, dx, dy, max_y):
        return sum(v*rho**(i-dx)*max_y**(j-dy) /
                   (math.factorial(i-dx)*math.factorial(j-dy))
                   for (i,j),v in blocks.items() if i >= dx and j >= dy)

    defect = bound(d, 0, 1, F(0))
    beta = bound(d, 0, 0, F(0))/(1-defect)
    m2 = d[0,2]/(1-defect)
    # On the ball of radius r, y -> y - P f2(x,y) has derivative <= q.
    q = defect + d[0,2]*r
    assert defect < 1 and q < 1 and beta <= eta and m2 <= mu
    phi = lambda t: eta+mu*t*t/2-t
    assert phi(r) < 0 and phi(big) < 0 and mu*r < 1
    Ly = bound(d, 1, 0, r)/(1-q)
    Sy = bound(s, 0, 1, r)
    Ls = bound(s, 1, 0, r)+Sy*Ly
    poly = sparse_polynomial(A)
    D = 10**10
    # Uniform raw residual error for t=(x,y) with ||t|| <= rho+r.
    resid_err = err*sum((rho+r)**k/math.factorial(k) for k in range(5))
    seed = root(T)[2:]
    samples = []

    def at(a, b, c):
        # x=(a,b)/c. Newton only proposes a witness. Arithmetic after
        # rounding y to the grid is entirely rational, including residuals.
        x = np.array([a/c, b/c])
        t = np.r_[x, np.zeros(4)]
        f, J, C, *_ = shifted(T, t)
        y = seed.copy()
        C = C[2:, 2:, 2:]
        for _ in range(4):
            W = C@y
            y -= np.linalg.solve(J[2:, 2:] + W, f[2:] + (J[2:, 2:]+.5*W)@y)
        y0 = [round(float(v)*D) for v in y]
        assert sum(u*u for u in y0) <= (r*D)**2
        v = [a*D,b*D]+[u*c for u in y0]
        h = c*D
        vals = [sum(w*math.prod(v[i] for i in ids)*h**(4-len(ids))
                    for ids,w in row) for row in poly]
        den = 24*S*h**4
        dy = pn*(norm_up(np.array(vals[2:], dtype=object), den)+resid_err)/(1-q)
        e = Sy*dy + resid_err
        if a == b == 0:
            return norm_up(np.array(vals[:2], dtype=object), den) + e
        samples.append(y0)
        return F(vals[0]*a+vals[1]*b, den*c) - R*e

    # ||s(x)|| <= ||s(0)|| + R Ls, hence the real angle is H-Lipschitz.
    s0 = at(0, 0, 1)
    actual_H = s0 + 2*R*Ls
    assert actual_H <= H
    N = 1024
    margins = []
    # (1-t²,2t)/(1+t²), t in [0,1] has speed at most two.
    # With adjacent endpoints the distance to the nearest node is <= R/N.
    for j in range(N):
        a, b, c = (N*N-j*j)*R.numerator, 2*j*N*R.numerator, (N*N+j*j)*R.denominator
        for _ in range(4):
            assert F(a*a+b*b, c*c) == R*R
            margins.append(at(a,b,c))
            a,b = -b,a
    floor = F(math.floor(min(margins)*10**12), 10**12)
    assert floor >= lower and lower > H*R/N
    def up(x):
        return str(F(math.ceil(x*10**12), 10**12))
    return dict(z=z, R1=str(R), open_radius=str(rho), inner_r=str(r), inner_R=str(big),
                eta=str(eta), M2=str(mu), ratio=str(2*eta*mu),
                phi_r=str(phi(r)), phi_R=str(phi(big)), psi_prime=str(mu*r),
                observed_raw_F_errors=observed, raw_error=str(err),
                hypothesis='Raw derivatives through order 4 within raw_error in Frobenius norm, '
                           'input symmetric, exact zeros by excitation rank.',
                preconditioner_num=P.tolist(), scale=S, raw_terms_times_24S=poly,
                uniform_defect_upper=up(defect), uniform_beta_upper=up(beta),
                uniform_M2_upper=up(m2), picard_lipschitz_upper=up(q),
                branch_lipschitz_upper=up(Ly), reduced_lipschitz_upper=up(Ls),
                angle_lipschitz_upper=up(actual_H), angle_lipschitz_cap=str(H),
                net_order='j=0..1023, t=j/1024, then four successive quarter turns',
                grid_count=4*N, net_radius=str(R/N), doubles_den=D, doubles_num=samples,
                min_sample_lower=str(floor), lean_sample_lower=str(lower),
                full_circle_lower=str(floor-H*R/N), lean_circle_lower=str(lower-H*R/N))


def cover():
    """Certify the rational grid. The continuous bridge is explicitly conditional.

    The cover is for the shifted coefficients at a fixed center per patch.
    Errors to a nearby grid tensor are hypotheses, not extrapolated from the
    sampled secants. No regularity of the floating point RHF solver is assumed.
    """
    unit, pad = 10**6, 100
    r, R = F(12,100), F(39,100)
    caps = [F(8,100), F(36,10), F(22,10), F(1)]
    eps = [F(1,100), F(1,10), F(1,10), F(1,10)]
    beta, m2, m3, m4 = caps
    def phi(t):
        return beta + m2*t**2/2 + m3*t**3/6 + m4*t**4/24 - t
    slope = m2*r+m3*r**2/2+m4*r**3/6
    assert phi(r) < 0 and phi(R) < 0 and slope < 1

    def node(z, center):
        T = tensors(F(z,unit))[0]
        b, _, *C = normalized(shifted(T, center))
        return [b, *map(flat, C)]

    def evaluate(lo, hi, start):
        midpoint = (lo+hi)//2
        try:
            t = root(tensors(F(midpoint,unit))[0], start)
        except ArithmeticError:
            return None
        center = np.round(t, 8)
        if np.linalg.norm(center-start) > float(R-r):
            return None
        n = 8
        zs = [lo-pad+((hi-lo+2*pad)*j)//n for j in range(n+1)]
        grid = [None]*(n+1)
        for j in [0,n,*range(1,n)]:
            T = node(zs[j], center)
            vals = [np.linalg.norm(T[0]), *map(spectral,T[1:])]
            if any(u >= float(v-e)-1.e-5 for u,v,e in zip(vals,caps,eps)):
                return None
            grid[j] = T
        # Numerical evidence about interpolation error, not a derivative bound.
        secants = [max(np.linalg.norm(U[i]-V[i]) for U,V in zip(grid,grid[1:]))
                   for i in range(4)]
        if any(v > 2*float(e)*.95 for v,e in zip(secants,eps)):
            return None
        zdata = []
        for z,T in zip(zs, grid):
            # Strict rational upper bounds at each rounded grid tensor. The
            # spectral checks are exact integer Sylvester/LDL computations.
            nums = [ints(M) for M in T]
            bounds = [math.ceil((np.linalg.norm(T[0])+1e-6)*10**6)]
            bounds.extend(math.ceil((spectral(M)+1e-6)*10**6) for M in T[1:])
            assert norm_up(nums[0], S) <= F(bounds[0],10**6)
            for M,bnd in zip(nums[1:],bounds[1:]):
                ldl((bnd*100)**2*np.eye(6,dtype=object)-M@M.T)
            assert all(F(bnd,10**6) + e <= a for bnd,e,a in zip(bounds,eps,caps))
            zdata.append(dict(z=z, upper_num=bounds,
                              step_ratio_upper=str(F(bounds[0],10**6)/(beta-phi(r)))))
        uniform = [max(F(row['upper_num'][j], 10**6) for row in zdata)+e
                   for j,e in enumerate(eps)]
        cap = r-sum(u*r**j/math.factorial(j) for j,u in enumerate(uniform[1:],2))
        assert 0 < uniform[0] < cap
        return dict(interval=[lo,hi], open_interval=[lo-pad,hi+pad], center_z=midpoint,
                    conditional_upper=list(map(str,uniform)),
                    conditional_step_ratio_upper=str(uniform[0]/cap),
                    center=ints(center).tolist(), grid=zdata, observed_max_neighbor_F=secants,
                    half_mesh=str(F(max(b-a for a,b in zip(zs,zs[1:])),2*unit)))

    initial = root(tensors(F(5,2))[0])
    cells = []

    def visit(lo, hi, start):
        c = evaluate(lo, hi, start)
        if c is None:
            assert hi-lo > 1000, (lo,hi)
            mid = (lo+hi)//2
            t = visit(lo, mid, start)
            return visit(mid, hi, t)
        cells.append(c)
        return np.array(c['center'])/S

    visit(2500000,3150000,initial)
    for c,d in zip(cells,cells[1:]):
        u = norm_up(np.array(d['center'])-np.array(c['center']),S)
        assert u+r < R and c['interval'][1] == d['interval'][0]
        c.update(next_distance_upper=str(u), inclusion_slack=str(R-r-u),
                 overlap_width=str(F(2*pad,unit)))
    worst = max(F(c['conditional_step_ratio_upper']) for c in cells)
    return dict(count=len(cells), parameter_scale=unit, center_scale=S,
                max_conditional_step_ratio_upper=str(worst),
                bound_scale=10**6, order=['beta','M2','M3','M4'], caps=list(map(str,caps)),
                assumed_grid_F_errors=list(map(str,eps)), r=str(r), R=str(R),
                phi_r=str(phi(r)), phi_R=str(phi(R)), psi_prime_r=str(slope),
                step_ratio_upper=str(beta/(beta-phi(r))),
                grid='Exact norm bounds on rounded recentered PySCF samples.',
                continuous='Requires uniform shifted majorants on each open patch and joint C1. '
                           'Sufficient tensor condition: on each half-mesh the preconditioned '
                           'Taylor coefficients differ from the nearest rounded grid tensors by '
                           'at most assumed_grid_F_errors. This condition is not inferred from samples.',
                cells=cells)


def emit_cover(c):
    cells = c['cells']
    points = [row['interval'][0] for row in cells] + [cells[-1]['interval'][1]]
    centers = np.array([row['center'] for row in cells],dtype=object)
    return (f"def mesh : Fin {len(points)} → ℕ := ![" +
            ', '.join(map(str,points)) + ']\n' + pack('centerNum', centers))


def section(source, name, body):
    a,b = '-- BEGIN '+name, '-- END '+name
    return source.split(a)[0]+a+'\n'+body+'\n'+b+source.split(b)[1]


def main():
    src = LEAN.read_text()
    points = []
    out = dict(pyscf=pyscf.__version__, basis='w46_real_molecules_benchmark.STO3G_TABLES',
               beh2='C2v Be at origin, H at (0,+/-(2.54-0.46z),z), CAS(4,4), A1/B2/A1/B1',
               n2='D2h orbitals B2u/B3u/Ag/B2g/B3g/B1u, CAS(6,6), 51 inversion-even doubles',
               common_scale=S, linear_error='1/1000000', constant_error='1/10000000',
               defect_upper='1/10000', points=[], nested=[])
    for z in [2.62,2.65,2.74,2.068]:
        matrices, info = model(z)
        points.append(emit_point(z, matrices, info))
        if z == 2.068:
            info.update(upper=['0.2828','1.46','0','0'], ratio='825776/1000000',
                        radii=['40/100','96/100'])
        elif z == 2.74:
            info.update(upper=['0.3800','1.016','0.093','0.468'], radius='78/100',
                        error_C2g_Q_C4='1/10000', order=['beta','gauge_M2','alpha4','M4'])
        else:
            info.update(upper=(['0.2081','1.2989','0.9734','0.3983'] if z == 2.62 else
                               ['0.2354','1.4260','1.0523','0.4069']),
                        radii=(['26/100','94/100'] if z == 2.62 else ['32/100','81/100']),
                        error_C2_C3_C4='1/1000000')
        cap_b = F(info['eta_Pb0_num']+2,10**6)/F(9999,10000)
        assert cap_b <= F(info['upper'][0])
        info['eta_upper_from_inverse'] = str(cap_b)
        b,m2,m3,m4 = map(F, info['upper'])
        if z == 2.74:
            m3 *= 6
        rs = info['radii'] if 'radii' in info else [info['radius']]
        def margin(t):
            return t-(b+m2*t**2/2+m3*t**3/6+m4*t**4/24)
        info['positive_margins'] = [str(margin(F(t))) for t in rs]
        assert all(F(v)>0 for v in info['positive_margins'])
        out['points'].append(info)
        print(z, info['beta'], info['M'])
    for z in [2.70,2.74]:
        d = nested(z)
        out['nested'].append(d)
        print(z, d['ratio'], d['full_circle_lower'])
    out['cover'] = c = cover()
    print('cover', c['count'], c['step_ratio_upper'])
    src = section(src, 'GENERATED', ''.join(points[:-1]))
    nsrc = section(NLEAN.read_text(), 'GENERATED', points[-1].replace('private theorem','theorem'))
    if nsrc != NLEAN.read_text():
        NLEAN.write_text(nsrc)
    src = section(src, 'COVER', emit_cover(c))
    if src != LEAN.read_text():
        LEAN.write_text(src)
    DATA.write_text(json.dumps(out, indent=2, allow_nan=False)+'\n')


if __name__ == '__main__':
    main()
