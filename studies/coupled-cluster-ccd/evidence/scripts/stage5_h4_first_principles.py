"""Rectangular H4 in bohr. Generate integer witnesses and cross-check the
independent determinant and integral calculations. No numerical oracle for Lean.
"""
from __future__ import annotations

import argparse
import re
from fractions import Fraction as Rat
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, lcm
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.special import hyp1f1

from sqtools import apply_string
from w46_real_molecules_benchmark import build_fci_sz0

EXP = ("3.425250914", "0.6239137298", "0.1688554040")
COEFF = ("0.1543289673", "0.5353281423", "0.4446345422")
# Column 1 changes sign across the long edge. The corresponding MO is occupied.
W = np.array([[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, -1, 1], [1, -1, 1, -1]])
REF, QUAD = tuple(range(4)), tuple(range(4, 8))
OUT = Path(__file__).resolve().parents[1] / "CCH4FirstPrinciples.lean"
SCALE = 100000


def geometry(r):
    return np.array([[-1, -r/2, 0], [1, -r/2, 0], [1, r/2, 0], [-1, r/2, 0]])


def ao_integrals(r):
    xyz = geometry(r)
    a = np.array(list(map(float, EXP)))
    d = np.array(list(map(float, COEFF))) * (2*a/np.pi)**0.75
    u, v = np.indices((3, 3)).reshape(2, 9)
    p = a[u]+a[v]
    mu = a[u]*a[v]/p
    dr = np.sum((xyz[:, None] - xyz)**2, axis=2)
    k = d[u]*d[v]*np.exp(-mu*dr[:, :, None])
    cen = (a[u, None]*xyz[:, None, None] + a[v, None]*xyz[None, :, None])/p[:, None]
    s = k*(np.pi/p)**1.5
    t = s*mu*(3-2*mu*dr[:, :, None])
    rp = np.sum((cen[..., None, :] - xyz)**2, axis=-1)
    nuc = -k*(2*np.pi/p)*hyp1f1(.5, 1.5, -p[:, None]*rp).sum(axis=-1)
    rpq = np.sum((cen[:, :, None, None, :, None, :] - cen[None, None, :, :, None, :, :])**2, axis=-1)
    f = hyp1f1(.5, 1.5, -p[:, None]*p/(p[:, None]+p)*rpq)
    pref = 2*np.pi**2.5/(p[:, None]*p*np.sqrt(p[:, None]+p))
    eri = np.einsum("ijp,klq,pq,ijklpq->ijkl", k, k, pref, f)
    return s.sum(-1), t.sum(-1), nuc.sum(-1), eri


def mos(s, t, v, eri):
    c = W.T / np.sqrt(np.diag(W @ s @ W.T))
    h = c.T @ (t+v) @ c
    g = np.einsum("pqrs,pi,qj,rk,sl->ijkl", eri, c, c, c, c, optimize=True)
    f = h + sum(2*g[:, :, i, i] - g[:, i, i, :] for i in range(2))
    np.testing.assert_allclose(c.T @ s @ c, np.eye(4), atol=1e-12)
    np.testing.assert_allclose(f, np.diag(f.diagonal()), atol=1e-12)
    if not np.all(np.diff(f.diagonal()) > 0):
        raise ArithmeticError(f.diagonal())
    return c, h, g, f


def pyscf_check(r, ao):
    from pyscf import gto, scf
    import pyscf
    basis = [[0, *[[float(a), float(d)] for a, d in zip(EXP, COEFF)]]]
    mol = gto.M(atom=[("H", tuple(x)) for x in geometry(r)], basis={"H": basis},
                unit="Bohr", spin=0, verbose=0, max_memory=600)
    raw = [mol.intor("int1e_ovlp"), mol.intor("int1e_kin"),
           mol.intor("int1e_nuc"), mol.intor("int2e")]
    # libcint normalizes contractions, unlike the printed EMSL coefficients.
    errors = [np.max(np.abs(x / ao[0][0, 0]**(x.ndim//2) - y)) for x, y in zip(ao, raw)]
    mf = scf.RHF(mol)
    mf.conv_tol = 1e-13
    mf.kernel()
    _, h, g, f = mos(*ao)
    energy = np.trace((h + f)[:2, :2]) + mol.energy_nuc()
    np.testing.assert_allclose(energy, mf.e_tot, atol=1e-10, rtol=0)
    np.testing.assert_allclose(f.diagonal(), mf.mo_energy, atol=1e-9, rtol=0)
    if not mf.converged or max(errors) > 1e-11:
        raise ArithmeticError(errors)
    print(f"PySCF {pyscf.__version__}  R2={r}  E_RHF={mf.e_tot:.13f}  "
          f"max|AO diff|={max(errors):.3g}  max|eps diff|={np.max(abs(f.diagonal()-mf.mo_energy)):.3g}")


def excitations():
    for rank in [1, 2]:
        for holes in combinations(REF, rank):
            for parts in combinations(QUAD, rank):
                if sum(i%2 for i in holes) != sum(i%2 for i in parts):
                    continue
                ops = [("c", i) for i in parts] + [("a", i) for i in reversed(holes)]
                sign, det = apply_string(ops, REF)
                irrep = int(np.bitwise_xor.reduce(np.array(det)//2))
                yield irrep, ops, sign, det


ACTIVE = [e for e in excitations() if not e[0]]
OTHER = [e for e in excitations() if e[0]]


def complementary():
    j = np.zeros((10, 10), dtype=int)
    for k, (_, _, s, det) in enumerate(ACTIVE):
        for l, (_, ops, _, _) in enumerate(ACTIVE):
            y = apply_string(ops, det)
            if y:
                assert y[1] == QUAD
                j[k, l] = s*y[0]
    np.testing.assert_array_equal(j @ j, np.eye(10))
    return j


J = complementary()


def coefficients(h, g):
    idx = np.arange(8)
    spin = (idx[:, None]%2 == idx%2)
    direct = g[np.ix_(*(idx//2,)*4)].transpose(0, 2, 1, 3) * spin[:, None, :, None]*spin[None, :, None, :]
    mat, basis = build_fci_sz0(np.kron(h, np.eye(2)), direct - direct.swapaxes(2, 3), 4)
    active = [basis.index(REF)] + [basis.index(e[3]) for e in ACTIVE] + [basis.index(QUAD)]
    rest = [i for i in range(36) if i not in active]
    np.testing.assert_allclose(mat[np.ix_(rest, active)], 0, atol=1e-12)
    signs = np.array([1] + [e[2] for e in ACTIVE] + [1])
    block = mat[np.ix_(active, active)] * signs[:, None]*signs
    b = block[1:-1, 0]
    q = block[1:-1, -1]
    a = block[1:-1, 1:-1] - block[0, 0]*np.eye(10)
    np.testing.assert_allclose(q, J @ b, atol=1e-12)
    return b, a, q


def quadratic(b, q):
    m = np.eye(10, dtype=int)
    return np.array([[q*J[i, j] - m[i]*b[j] - m[j]*b[i]
                      for j in range(10)] for i in range(10)]).reshape(100, 10).T


def evaluate(r, cross=False):
    ao = ao_integrals(r)
    _, h, g, f = mos(*ao)
    b, a, q = coefficients(h, g)
    inv = np.linalg.inv(a)
    B = inv @ quadratic(b, q)
    eta = np.linalg.norm(inv @ b)
    m = np.linalg.norm(B, 2)
    root = np.sqrt(1 - 2*m*eta)
    print(f"R2={r}  eta={eta:.12f}  M2={m:.12f}  margin={1-2*m*eta:.12f}  "
          f"rMin={(1-root)/m:.12f}  rMax={(1+root)/m:.12f}")
    if cross:
        pyscf_check(r, ao)
    return b, a, q


def integers(arr):
    return np.rint(SCALE*arr).astype(np.int64).astype(object)


def witness():
    b, a, q = evaluate(3)
    p = integers(np.linalg.inv(a))
    b0, a0, q0 = [integers(z) for z in (b, a, q)]
    c0 = quadratic(b0, q0)
    assert (c0 == np.trunc(np.asarray(c0, dtype=float))).all()
    z = p @ c0
    gram = z @ z.T
    gap = (117*SCALE**2//100)**2*np.eye(10, dtype=object) - gram
    ll, dd = sp.Matrix(gap).LDLdecomposition(hermitian=False)
    ds = []
    for j in range(10):
        scale = lcm(*(int(y.q) for y in ll[:, j]))
        ll[:, j] *= scale
        ds.append(dd[j, j]/scale**2)
    common = lcm(*(int(y.q) for y in ds))
    ds = sp.Matrix([int(y*common) for y in ds])
    assert min(ds) > 0 and ll*sp.diag(*ds)*ll.T == common*sp.Matrix(gap)
    identity = np.eye(10, dtype=object)
    assert sum((p**2).flat) < (5*SCALE)**2
    assert sum(((SCALE**2*identity - p@a0)**2).flat) < (SCALE**2//10000)**2
    assert sum(((p@b0)**2).flat) < (323*SCALE**2//1000)**2
    assert sum((b0**2).flat) < (SCALE//2)**2
    assert sum((c0**2).flat) < (2*SCALE)**2
    print(f"integer certificate  scale={SCALE}  LDL denominator digits={len(str(common))}"
          f"  min pivot positive={min(ds)>0}")
    return dict(pInt=p, aInt=a0, bInt=b0[:, None], cInt=c0, pcInt=z, gramInt=gram,
                paInt=p@a0, pbInt=(p@b0)[:, None], lowerInt=np.array(ll),
                diagInt=np.array(ds).ravel(), denominator=common)


def vector(xs):
    return "![" + ", ".join(str(int(y)) for y in xs) + "]"


def lean_data(w):
    lines = ["-- BEGIN H4 INTEGER DATA"]
    for key, v in w.items():
        if key == "denominator":
            lines.append(f"def {key} : ℤ := {v}")
        elif v.ndim == 1:
            lines.append(f"def {key} : Fin {len(v)} → ℤ :=\n  {vector(v)}")
        else:
            rows, cols = v.shape
            if cols == 100:
                # Store signed integers in fixed-width offset binary.
                bits = max(abs(int(x)).bit_length() for x in v.flat)+1
                offset = 1 << (bits-1)
                packed = [sum((int(x)+offset) << (bits*i) for i, x in enumerate(row)) for row in v]
                lines.append(f"def {key} : Matrix (Fin {rows}) (Fin {cols}) ℤ :=\n"
                             f"  let data : Fin {rows} → ℕ := ![" + ",\n   ".join(str(y) for y in packed)
                             + f"]\n  fun i j => ((data i >>> ({bits} * j.val)) % {2*offset} : ℕ) - ({offset} : ℤ)")
                continue
            lines.append(f"def {key} : Matrix (Fin {rows}) (Fin {cols}) ℤ :=\n  ![" +
                         ",\n   ".join(vector(row) for row in v) + "]")
    lines.append("-- END H4 INTEGER DATA")
    return "\n\n".join(lines)



# Optional independent interval calculation. Integers at scale U enclose the
# scalar inputs of each patch. The only floating-point operation used to pick
# witnesses is inversion of a midpoint. Every witness is checked subsequently.

U = 10**8
GRID = 1024
SUB = 2**24
PI_LO = Rat(314159265358979323846, 10**20)
PI_HI = PI_LO + Rat(1, 10**20)


def ceildiv(x, y):
    return -((-x)//y)


def floor_scaled(q, scale=U):
    return (scale*q.numerator)//q.denominator


def ceil_scaled(q, scale=U):
    return -floor_scaled(-q, scale)


def radical(q, twice=False):
    s = 10**30
    n = isqrt(floor_scaled(q, s**(4 if twice else 2)))
    return Rat(isqrt(n) if twice else n, s)


@lru_cache(None)
def exp_boys_node(i, denominator=GRID, unit=U):
    # Fixed point alternating expansion. Each truncating recurrence step has
    # absolute error < 1/T. The propagated error in the sum is at most
    # (n+1)*exp(x)/T, using exp(1)<3. Stop only after the first omitted
    # term is negligible, well past the maximum term.
    x = ceildiv(i, denominator)
    n = 3*x + (32 if unit == U else 60)
    T = 10**94
    t = T
    s = b = 0
    for k in range(n+1):
        sg = 1 if k%2 == 0 else -1
        s += sg*t
        b += sg*(t//(2*k+1))
        t = (t*i)//((k+1)*denominator)
    assert max(t, (n+3)*3**x)*unit*100 < T
    return s*unit//T, b*unit//T


def curve(args, x, y, m, boys):
    # x+y*n/m for n=0..m. Both special functions are decreasing, convex,
    # and have |f''| <= 1 (<= 1/5 for Boys). Use the chord and its error.
    a = floor_scaled(x, GRID*SUB)
    b = floor_scaled(y/m, GRID*SUB)
    n = np.arange(m+1, dtype=np.int64)
    s = a+b*n
    assert 0 <= a and b >= 0 and int(s[-1]) < 120*GRID*SUB
    table = args[int(boys)]
    def chord(z):
        j, k = divmod(z, SUB)
        return (table[j]*(SUB-k) + table[j+1]*k)//SUB
    l = chord(s[1:]+n[1:]+1) - 2 - ceildiv(U, (40 if boys else 8)*GRID**2)
    u = chord(s[:-1]) + 3
    return np.maximum(0, l), np.minimum(U, u)


def reps():
    def orbit(i, j, k, l):
        return min((a^b, a^c, a^d)
                   for p, q in [((i,j),(k,l)), ((k,l),(i,j))]
                   for a, b in (p,p[::-1]) for c, d in (q,q[::-1]))
    all4 = list(product(range(4), repeat=4))
    keys = sorted({orbit(*s) for s in all4})
    return keys, [keys.index(orbit(*s)) for s in all4]


def primitive_pairs(i, j):
    xy = ((0,0),(1,0),(1,1),(0,1))
    a, b = [Rat(EXP[k]) for k in (i, j)]
    p = a+b
    mu = a*b/p
    coeff = Rat(COEFF[i])*Rat(COEFF[j])
    base = radical((4*mu/p)**3, twice=True)
    def pair(A, B):
        x = tuple((a*u+b*v)/p for u,v in zip(xy[A], xy[B]))
        return (p, mu, coeff*base, coeff*(base+Rat(1,10**30)), x,
                4*mu*(xy[A][0]-xy[B][0])**2, mu*(xy[A][1]-xy[B][1])**2)
    return pair


def ao_boxes(m, point=False):
    unit = 10**15 if point else U
    dtype = object if point else np.int64
    keys, _ = reps()
    t0, t1 = Rat(2799,1000)**2, Rat(3501,1000)**2
    if point:
        t0 = t1 = Rat(9)
    dt = t1-t0
    data = None if point else np.array([exp_boys_node(i) for i in range(120*GRID+2)], dtype=np.int64).T
    pairs = [primitive_pairs(i,j) for i,j in product(range(3),repeat=2)]
    result = np.zeros((2, m, 31), dtype=dtype)
    @lru_cache(None)
    def kernel(a, b, boys):
        if point:
            arg = a+b*t0
            value = exp_boys_node(arg.numerator, arg.denominator, unit)[int(boys)]
            return max(value-1,0), min(value+2,unit)
        return curve(data, a+b*t0, b*dt, m, boys)
    def add(k, lo, hi):
        result[0,:,k] += lo
        result[1,:,k] += hi
    def coul(k, x, y, u, v, a, b, z, neg=False):
        lo = floor_scaled(2*u*radical(z/PI_HI),unit)
        hi = ceil_scaled(2*v*(radical(z/PI_LO)+Rat(1,10**30)),unit)
        assert 0 <= lo <= hi < 10*unit
        el, eh = kernel(a,b,False)
        fl, fh = kernel(4*z*(x[0]-y[0])**2, z*(x[1]-y[1])**2, True)
        l = ((lo*el)//unit*fl)//unit
        h = ceildiv(ceildiv(hi*eh,unit)*fh,unit)
        add(k,-h,-l) if neg else add(k,l,h)
    for j in range(4):
        for pair in pairs:
            p, mu, u, v, x, a, b = pair(0,j)
            lo, hi = kernel(a,b,False)
            l, h = lo*floor_scaled(u,unit)//unit, ceildiv(hi*ceil_scaled(v,unit),unit)
            add(j,l,h)
            edges = np.arange(m+1,dtype=dtype)
            d = floor_scaled(mu*(3-2*(a+b*t0)),unit*m) - edges*ceil_scaled(2*mu*b*dt,unit)
            e = ceil_scaled(mu*(3-2*(a+b*t0)),unit*m) - edges*floor_scaled(2*mu*b*dt,unit)
            dl, dh = d[1:]//m, ceildiv(e[:-1],m)
            assert np.max(abs(dl)) < 200*unit and np.max(abs(dh)) < 200*unit
            add(4+j, np.minimum(l*dl,h*dl)//unit, ceildiv(np.maximum(l*dh,h*dh),unit))
            for y in ((0,0),(1,0),(1,1),(0,1)):
                coul(8+j,x,y,u,v,a,b,p,True)
    for k,(j,c,d) in enumerate(keys):
        for pq,rs in product(pairs, repeat=2):
            p,_,u,v,x,a,b = pq(0,j)
            q,_,u2,v2,y,a2,b2 = rs(c,d)
            coul(12+k,x,y,u*u2,v*v2,a+a2,b+b2,p*q/(p+q))
    return result



def lin_box(box, mat):
    lo, hi = box
    pos, neg = np.maximum(mat,0), np.minimum(mat,0)
    return np.stack([lo@pos + hi@neg, hi@pos + lo@neg])


def divide_box(num, denom, unit):
    lo, hi = denom
    assert lo.min() > 0 and np.max(abs(num)) < 500*unit
    a,b = num*unit
    return np.stack([np.minimum(a//lo, a//hi), np.maximum(ceildiv(b,lo), ceildiv(b,hi))])


def eri_label(t):
    p,q,k,l = t
    return tuple(sorted((tuple(sorted((p,q))), tuple(sorted((k,l))))))


def maps():
    keys, idx = reps()
    points = list(product(range(4), repeat=4))
    labels = sorted({eri_label(t) for t in points if np.bitwise_xor.reduce(t)==0})
    assert len(labels)==len(keys)==19
    z = np.array([np.eye(19,dtype=np.int64)[j] for j in idx])
    trans = np.zeros((19, 19), dtype=np.int64)
    coeff = []
    for j in range(23):
        h = np.zeros((4,4),dtype=np.int64)
        g = np.zeros((4,4,4,4),dtype=np.int64)
        if j<4:
            h[j,j] = 1
        else:
            t = sum(labels[j-4], ())
            row = np.prod([W[m,np.array(points)[:,i]] for i,m in enumerate(t)],axis=0)
            trans[:,j-4] = row@z
            for p in points:
                if eri_label(p)==labels[j-4]:
                    g[p] = 1
        # All entries in this call are small integers. The determinant
        # routine stores them in float64 without rounding.
        b,a,q = coefficients(h,g)
        c = np.r_[b, a.flatten(), q]
        assert np.array_equal(c,c.astype(np.int64))
        coeff.append(c.astype(np.int64))
    assert np.all(trans%4==0)
    return trans//4, np.array([sum(t,()) for t in labels]), np.array(coeff)


def hamiltonian_boxes(raw, unit=U):
    trans, labels, coeff = maps()
    s = lin_box(raw[:,:,:4], W.T)
    assert s.min()>0 and s.max()<2*unit
    h = divide_box(lin_box(raw[:,:,4:8]+raw[:,:,8:12], W.T),s,unit)
    lo,hi = np.array([isqrt(int(x)*unit) for x in s.flat], dtype=raw.dtype).reshape(s.shape)
    low, high = unit, unit
    for j in range(4):
        low = low*lo[:,labels[:,j]]//unit
        high = ceildiv(high*(hi[:,labels[:,j]]+1),unit)
    g = divide_box(lin_box(raw[:,:,12:], trans),np.stack([4*low,4*high]),unit)
    return lin_box(np.concatenate([h,g],axis=2), coeff)


def positive_ldl(mat):
    # Fraction-free elimination, exact positive leading minors.
    a = mat.tolist()
    d = 1
    for i in range(10):
        p = a[i][i]
        if p <= 0:
            return False
        for j in range(i+1,10):
            for k in range(j,10):
                a[j][k] = (p*a[j][k]-a[i][j]*a[i][k])//d
        d = p
    return True


def box_norm_up(matrix):
    # Frobenius upper bound in millionths, rounding each entry outwards.
    vals = ceildiv(abs(matrix),U)
    assert np.max(vals)<5000000
    return np.sum(vals**2,axis=(-2,-1))


def check_patches(raw):
    lo,hi = hamiltonian_boxes(raw)
    mid = (lo+hi)//2
    width = hi-mid
    worst = np.zeros(3,dtype=np.int64)
    for first in range(0,len(mid),128):
        m,w = mid[first:first+128],width[first:first+128]
        a = m[:,10:110].reshape(-1,10,10)
        da = w[:,10:110].reshape(-1,10,10)
        p = np.rint(10**6*np.linalg.inv(a/U)).astype(np.int64)
        assert np.max(abs(p))<4*10**6 and np.max(abs(m)+w)<5*U
        delta = abs(10**6*U*np.eye(10,dtype=np.int64)-p@a) + abs(p)@da
        pb = abs(p@m[:,:10,None]) + abs(p)@w[:,:10,None]
        e = np.eye(10,dtype=np.int64)
        def term(b,sg):
            return (b[:,110:,None,None]*J + sg*(b[:,None,None,:10]*e[None,:,:,None] +
                    b[:,None,:10,None]*e[None,:,None,:])).reshape(-1,10,100)
        pc = p@term(m,-1)
        dpc = abs(p)@term(w,1)
        pc0 = (pc+5*U)//(10*U)
        err = box_norm_up(dpc+abs(pc-10*U*pc0))
        assert np.max(abs(pc0))<500000
        # 1.38 minus the measured perturbation. Truncate to 1/100000.
        rho = np.array([ceildiv(isqrt(int(x))+1,10) for x in err])
        mu = 138000-rho
        assert mu.min()>0
        gram_gap = mu[:,None,None]**2*e - pc0@pc0.transpose(0,2,1)
        for k,g in enumerate(gram_gap):
            if not positive_ldl(g):
                raise ArithmeticError(f"LDL pivot in cell {first+k}")
        worst = np.maximum(worst,[box_norm_up(delta).max(),box_norm_up(pb).max(),err.max()])
    print(f"integer interval cells={len(lo)}  range=(2.799,3.501)  "
          f"delta<={(isqrt(worst[0])+1)/1e6}  ||Pb||<={(isqrt(worst[1])+1)/1e6}  "
          f"PC perturbation<={(isqrt(worst[2])+1)/1e6}")
    assert worst[0]<=10000**2 and worst[1]<=346000**2
    print("all integer interval patches satisfy delta<=.01, ||Pb||<=.346, ||PC||<=1.38")


def verify_point(w):
    integral_file = OUT.with_name("CCH4Integrals.lean")
    text = integral_file.read_text().split("def centerAO",1)[1].split("![",1)[1].split("]",1)[0]
    centers = np.array([int(x) for x in re.findall(r"-?\d+",text)], dtype=object)
    unit = 10**15
    lo,hi = ao_boxes(1,point=True)
    assert np.all(lo >= (centers-10)*(unit//10**10))
    assert np.all(hi <= (centers+10)*(unit//10**10))
    pinned = np.stack([centers-10, centers+10])[:,None,:]*(unit//10**10)
    left,right = hamiltonian_boxes(pinned,unit)
    ref = np.concatenate((w["bInt"][:,0],w["aInt"].flatten(),w["bInt"][::-1,0]))
    assert np.all(left >= (ref-1)*(unit//SCALE)) and np.all(right <= (ref+1)*(unit//SCALE))
    print("point R2=3  31 AO windows and 120 integral coefficients reproduced by integer bounds")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pyscf", action="store_true", help="cross-check custom EMSL basis in PySCF")
    ap.add_argument("--emit", action="store_true", help="write the Lean integer section to stdout")
    ap.add_argument("--verify", action="store_true", help="compare to the exact section in the Lean file")
    ap.add_argument("--interval", type=int, default=0, metavar="CELLS", help="verify rational patches on (2.799,3.501)")
    args = ap.parse_args()
    if args.interval:
        check_patches(ao_boxes(args.interval))
    w = witness()
    data = lean_data(w)
    for r in (2.8, 3., 3.5):
        evaluate(r, args.pyscf)
    if args.emit:
        print(data)
    if args.verify:
        verify_point(w)
        if data not in OUT.read_text():
            raise ValueError(f"integer data differs from {OUT}")
        print("Lean integer data reproduced")


if __name__ == "__main__":
    main()
