"""Stage 7. Exact seed-703 linear space and virtual five-space calculations.

Run with python3 -B. The rational coordinates share one denominator.
The optional --lean-data prints the packed integer witnesses on stdout.
"""
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys

import numpy as np
import sympy as sp

from verify_z511_plane_pfaffian import right_inverse
from verify_z511_pfaffian_f10007 import (
    P, H2, V2, V4, build_B_mod_p, build_K_mod_p, build_LU_mod_p,
    det_mod_p, perm_sign, pfaffian_mod_p, z410_eval_mod_p,
)

SEED = 703
MON = list(combinations_with_replacement(range(4), 2))
OUTPUT = Path(__file__).resolve().parents[1] / "data/stage7_z511_p3_and_v5.json"


def signed_lu(u):
    """Integer coefficients. Reduction of U before applying signs loses the lift."""
    out = np.zeros((15, 45), dtype=np.int64)
    for i, quad in enumerate(V4):
        for v in combinations(quad, 2):
            w = tuple(k for k in quad if k not in v)
            for h in range(3):
                out[i, 15*h + V2.index(v)] = (
                    (-1)**h * perm_sign(w + v) * u[15*h + V2.index(w)])
    assert np.array_equal(out % P, build_LU_mod_p(u.tolist()))
    return out


def polar(u):
    maps = [signed_lu(row) for row in u]
    a = np.zeros((10, 15, 4, 45), dtype=np.int64)
    for r, (i, j) in enumerate(MON):
        a[r, :, j] = maps[i]
        a[r, :, i] = maps[j]
    return a.reshape(150, 180)


def points(u, v):
    return np.hstack((u, v.reshape(4, 3, 15)[:, ::-1, :].reshape(4, 45)))


def lift(u, v, a, piv, free):
    # Fraction-free solve A[:,piv] w = -A[:,free] v_free over the integers.
    m = sp.Matrix(a.tolist())
    fixed = sp.Matrix(v[free].tolist())
    left, rhs = m[:, piv], -m[:, free] * fixed
    w, den = left.to_DM().solve_den(rhs.to_DM(), method="rref")
    den = int(den)
    nums = [0] * 180
    for j, n in zip(piv, w.to_Matrix()):
        nums[j] = int(n)
    for j in free:
        nums[j] = den * int(v[j])
    assert m * sp.Matrix(nums) == sp.zeros(150, 1)
    assert den % P and all((n - den * int(t)) % P == 0 for n, t in zip(nums, v))
    x = points(u.astype(object) * den, np.array(nums, dtype=object))
    # Independent 18-term expansions of all quadrics over Z.
    def q(y):
        return [sum((-1)**h * perm_sign(vv + ww)
                    * y[h*15 + V2.index(vv)] * y[(5-h)*15 + V2.index(ww)]
                    for h in range(3) for vv in combinations(quad, 2)
                    for ww in [tuple(k for k in quad if k not in vv)]) for quad in V4]
    assert all(not any(q(row)) for row in x)
    assert all(not any(q(x[i] + x[j])) for i, j in combinations(range(4), 2))
    return dict(denominator=den, V_numerators=nums, fixed_V_free=v[free].tolist(),
                polarized_equations=[0]*150, reduction_mod_p=v.tolist())


def plane(with_lift):
    rng = np.random.default_rng(SEED)
    u = rng.integers(1, P, size=(4, 45), dtype=np.int64)
    a = polar(u)
    piv, right = right_inverse(a % P)
    free = sorted(set(range(180)) - set(piv))
    v = np.zeros(180, dtype=np.int64)
    v[free] = rng.integers(1, P, size=len(free), dtype=np.int64)
    v = (v - right @ (a @ v % P)) % P
    x = points(u, v)
    base = [np.array(z410_eval_mod_p(row.tolist())) for row in x]
    eqs = [base[i] if i == j else
           (z410_eval_mod_p((x[i] + x[j]).tolist()) - base[i] - base[j]) % P
           for i, j in MON]
    assert not np.any(eqs) and np.array_equal(np.ravel(eqs), a @ v % P)
    det = det_mod_p((a[:, piv] % P).tolist())
    assert det == 2439, det
    data = dict(U=u.tolist(), V=v.reshape(4, 45).tolist(), X=x.tolist(),
                polarized_equations=np.array(eqs).tolist(), M_pol=(a % P).tolist(),
                pivot_columns=piv, free_columns=free, pivot_det=det, R_inv=right.tolist())
    if with_lift:
        data["rational_lift"] = lift(u, v, a, piv, free)
    return x, a, right, data


def blocks(x):
    b = np.array([build_B_mod_p(row.tolist()) for row in x], dtype=np.int64)
    k = np.array([build_K_mod_p(row.tolist()) for row in x], dtype=np.int64)
    for i, j in MON:
        assert not ((b[i] @ k[j] + b[j] @ k[i]) % P).any()
    def pf(row):
        a, b1, c, d, e, f = row.reshape(6, 15)
        return a*f - b1*e + c*d
    coeffs = np.array([pf(x[i]) if i == j else
                       pf(x[i]+x[j]) - pf(x[i]) - pf(x[j]) for i, j in MON]).T % P
    c = coeffs[:10]
    _, ci = right_inverse(c)
    drop = [0, 15, 30, 45]
    keep = [i for i in range(60) if i not in drop]
    block = b[0][np.ix_(keep, keep)]
    _, bi = right_inverse(block)
    det, detk = det_mod_p(c.tolist()), det_mod_p(k[0, drop].tolist())
    pf56 = pfaffian_mod_p(block.tolist())
    assert (det, detk, pf56) == (3844, 8668, 9968), (det, detk, pf56)
    assert pf56**2 % P == det_mod_p(block.tolist())
    return bi, ci, dict(C_pf=c.tolist(), C_pf_inv=ci.tolist(), C_pf_det=det,
                        drop=drop, keep=keep, B_keep=block.tolist(), B_inv=bi.tolist(),
                        det_K_drop=detk, Pf_56=pf56)


def vec(name, rows, bits, shift=0):
    print(f"private def {name} : Vector ℕ {len(rows)} := #v[")
    def pack(row):
        assert all(0 <= int(t)+shift < 2**bits for t in row)
        return hex(sum((int(t)+shift) << (bits*j) for j, t in enumerate(row)))
    print(",\n".join("  "+pack(row) for row in rows) + "]\n")


def lean_data(x, a, b, bi, ci, data):
    vec("pointWords", x, 16)
    for name, left, right in [
            ("pol", a, b),
            ("base", np.array(data["B_keep"]), bi)]:
        if name == "base":
            # A negative coefficient uses -X. Recover the sign before reduction.
            signs = np.array(build_B_mod_p([1]*90))[np.ix_(data["keep"], data["keep"])]
            left = np.where(signs == P-1, left-P, left)
        diff = left @ right - np.eye(len(left), dtype=np.int64)
        assert not (diff % P).any()
        vec(name+"Packed", right, 48)
        vec(name+"Quot", diff//P, 48, 2**23)
        mask = sum(1 << (48*i) for i in range(len(left)))
        for letter, bits in [("B", 16), ("Q", 24)]:
            print(f"private def {name}Mask{letter} : ℕ := {hex(mask*(2**bits-1))}\n")
    vec("pfInvWords", ci, 16)


def wedge(alpha, n):
    pairs = list(combinations(range(n), 2))
    triples = list(combinations(range(n), 3))
    m = np.zeros((len(triples), len(pairs)), dtype=np.int64)
    for i, a in enumerate(alpha):
        for j, uv in enumerate(pairs):
            if i not in uv:
                t = (i,) + uv
                m[triples.index(tuple(sorted(t))), j] = a * perm_sign(t)
    return m


def virtual_five():
    # The complementary triples are in reverse lexicographic order.
    pairs = list(combinations(range(5), 2))
    rows = [i*15 + V2.index(j) for i in range(4) for j in pairs]
    cols = [i*15 + V2.index((i, 5)) for i in range(4)]
    signs = np.array([(-1)**a * perm_sign(tuple(k for k in range(5) if k not in u) + u)
                      for a in range(4) for u in pairs])
    amplitudes = np.zeros((60, 90), dtype=np.int64)
    amplitudes[:, [i*15 + V2.index(j) for i in range(6) for j in pairs]] = np.eye(60, dtype=int)
    fibers = np.asarray([build_B_mod_p(x.tolist()) for x in amplitudes])[:, rows, :]
    dual = np.zeros((40, 60), dtype=np.int64)
    ranks = []
    for i in range(4):
        term = np.kron(wedge(np.eye(4, dtype=int)[i], 4), wedge(np.eye(5, dtype=int)[i], 5))
        assert not ((term[::-1] - signs[:, None] * fibers[:, :, cols[i]].T) % P).any()
        dual += term
        ranks.append(sp.Matrix(dual.tolist()).rank())
        if i == 1:
            w = np.zeros(60, dtype=np.int64)
            w[[7, 50]] = 1
            y = dual @ w
            ext = np.zeros((6, 15), dtype=np.int64)
            ext[:, [V2.index(v) for v in combinations(range(5), 2)]] = w.reshape(6, 10)
            q = z410_eval_mod_p(ext.ravel().tolist())[0]
            assert not y.any() and q == 1
    assert ranks == [18, 27, 34, 40]
    samples = []
    for a in [*np.eye(5, dtype=int), np.arange(1, 6)]:
        m = wedge(a, 5)
        k = np.array([a[i]*np.eye(5, dtype=int)[j] - a[j]*np.eye(5, dtype=int)[i]
                      for i, j in combinations(range(5), 2)])
        assert not (m @ k).any() and sp.Matrix(k).rank() == 4
        assert sp.Matrix(m).rank() == 6
        samples.append(dict(alpha=a.tolist(), wedge=m.tolist(), rank=6, kernel_map=k.tolist()))
    return dict(orbit_ranks=ranks, witness=dict(X=w.tolist(), image=y.tolist(), q0123=q),
                z49_wedge=samples, fiber_rows=rows, diagonal_columns=cols,
                complementary_triple_signs=signs.tolist())


def main():
    emit = sys.argv[1:] == ["--lean-data"]
    x, a, b, plane_data = plane(not emit)
    bi, ci, block_data = blocks(x)
    if emit:
        lean_data(x, a, b, bi, ci, block_data)
        return
    v5 = virtual_five()
    result = dict(modulus=P, seed=SEED, monomials=MON, plane=plane_data,
                  pfaffians=block_data, virtual_five=v5)
    OUTPUT.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf8")
    print("150 polarized equations over Q and F_10007 verified")
    print("pivot det", plane_data["pivot_det"], "C_pf det", block_data["C_pf_det"],
          "det K_drop", block_data["det_K_drop"], "Pf_56", block_data["Pf_56"])
    print("orbit ranks", v5["orbit_ranks"], "q0123", v5["witness"]["q0123"],
          "wedge ranks", [item["rank"] for item in v5["z49_wedge"]])


if __name__ == "__main__":
    main()
