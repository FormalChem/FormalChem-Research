"""Exact integral spaces in Z(4,10) and characteristic-zero transfer witnesses.

Coordinates use increasing pairs, hole first. The last three hole blocks
are reversed in the input to the polarization map. FLINT checks the integral
Pfaffian identity, and the two finite-field scans concern rational points only.
Run with -B, optionally --lean-data to print the embedded certificates.
"""
from itertools import combinations, combinations_with_replacement
import json
import math
from pathlib import Path
import sys

import flint as fl
import numpy as np
from numba import njit

from stage7_z511_p3_and_v5 import signed_lu
from verify_z511_pfaffian_f10007 import (P, H2, V2, V4, perm_sign, build_B_mod_p,
                                         build_K_mod_p, pfaffian_mod_p)

OUTPUT = Path(__file__).resolve().parents[1] / "data/stage8_z511_charzero_and_dual.json"
KEEP = [i for i in range(60) if i % 15]


def polar(u):
    n = len(u)
    a = np.zeros((n*(n+1)//2, 15, n, 45), dtype=np.int64)
    lu = [signed_lu(row) for row in u]
    for r, (i, j) in enumerate(combinations_with_replacement(range(n), 2)):
        a[r, :, j], a[r, :, i] = lu[i], lu[j]
    return a.reshape(-1, n*45)


def lift(n, seed, density):
    rng = np.random.default_rng(seed)
    u = rng.choice([-1, 0, 1], (n, 45), p=[density/2, 1-density, density/2])
    a = polar(u)
    null, k = fl.fmpz_mat(a.tolist()).nullspace()
    if k != n * 45 - len(a):
        return
    w = rng.integers(-1, 2, size=k).tolist()
    v = [sum(int(null[i, j])*w[j] for j in range(k)) for i in range(n*45)]
    g = math.gcd(*v)
    v = [t//g for t in v]
    assert fl.fmpz_mat(a.tolist()) * fl.fmpz_mat(len(v), 1, v) == fl.fmpz_mat(len(a), 1)
    x = [row.tolist() + [v[45*i+15*h+j] for h in (2, 1, 0) for j in range(15)]
         for i, row in enumerate(u)]
    return x, a


def pf(row):
    return [row[i]*row[i+75]-row[i+15]*row[i+60]+row[i+30]*row[i+45] for i in range(15)]


def pf_matrix(x):
    rows = []
    for i, j in combinations_with_replacement(range(len(x)), 2):
        a, b = x[i], x[j]
        rows.append(pf(a) if i == j else [t-u-v for t, u, v in
                     zip(pf([p+q for p, q in zip(a, b)]), pf(a), pf(b))])
    return fl.nmod_mat([r[:len(rows)] for r in rows], P).transpose()


def fiber(row):
    out = [[0]*60 for _ in range(60)]
    for i, j in combinations(range(60), 2):
        a, p = divmod(i, 15)
        b, q = divmod(j, 15)
        uv = V2[p] + V2[q]
        if a != b and len(set(uv)) == 4:
            h = tuple(k for k in range(4) if k not in (a, b))
            w = tuple(k for k in range(6) if k not in uv)
            v = row[15*H2.index(h)+V2.index(w)]*perm_sign(h+(a, b))*perm_sign(w+uv)
            out[i][j], out[j][i] = v, -v
    assert [[t % P for t in line] for line in out] == build_B_mod_p(row)
    return out


@njit
def scan(blocks, p):
    inverses = np.zeros(p, np.int64)
    for i in range(1, p):
        for j in range(1, p):
            if i*j % p == 1:
                inverses[i] = j
    hist = np.zeros(61, np.int64)
    for first in range(4):
        for point in range(p**(3-first)):
            a = blocks[first].copy()
            for i in range(first+1, 4):
                a += blocks[i]*(point % p)
                point //= p
            a %= p
            r = 0
            for j in range(60):
                k = r
                while k < 60 and a[k, j] == 0:
                    k += 1
                if k == 60:
                    continue
                for t in range(j, 60):
                    a[k, t], a[r, t] = a[r, t], a[k, t]
                for i in range(r+1, 60):
                    if a[i, j]:
                        f = a[i, j]*inverses[a[r, j]] % p
                        for t in range(j+1, 60):
                            a[i, t] = (a[i, t]-f*a[r, t]) % p
                r += 1
            hist[60-r] += 1
    return hist


def pfaffian(a):
    """Fraction-free skew elimination over the FLINT polynomial ring."""
    sign, prev = 1, 1
    n = len(a)
    for i in range(0, n, 2):
        j = next(k for k in range(i+1, n) if a[i][k])
        if j != i+1:
            a[i+1], a[j] = a[j], a[i+1]
            for row in a:
                row[i+1], row[j] = row[j], row[i+1]
            sign *= -1
        pivot = a[i][i+1]
        for r, s in combinations(range(i+2, n), 2):
            val = a[r][s]*pivot-a[i][r]*a[i+1][s]+a[i][s]*a[i+1][r]
            q, rem = divmod(val, prev)
            assert not rem
            a[r][s], a[s][r] = q, -q
        prev = pivot
    return sign*prev


def reduced(rows):
    ctx = fl.fmpz_mpoly_ctx.get(("x", "y"))
    x, y = ctx.gens()
    z = [a+x*b+y*c for a, b, c in zip(*rows)]
    blocks = list(map(fiber, rows))
    mat = [[blocks[0][i][j]+x*blocks[1][i][j]+y*blocks[2][i][j]
            for j in KEEP] for i in KEEP]
    num, den = pfaffian(mat), pf(z)[0]**2
    c = int(den.content())
    g, rem = divmod(c*num, den)
    assert not rem and c*num == den*g and g.total_degree() == 24
    return c, num, den, g


def space(n, seed):
    from verify_z511_plane_pfaffian import right_inverse
    rows, a = lift(n, seed, .22)
    piv, section = right_inverse(a % P)
    mon = list(combinations_with_replacement(range(n), 2))
    def q(row):
        return [sum((-1)**h * perm_sign(v+w) * row[h*15+V2.index(v)] *
                    row[(5-h)*15+V2.index(w)] for h in range(3)
                    for v in combinations(quad, 2)
                    for w in [tuple(i for i in quad if i not in v)]) for quad in V4]
    eqs = [q(rows[i]) if i == j else
           [u-v-w for u, v, w in zip(q([a+b for a, b in zip(rows[i], rows[j])]),
                                      q(rows[i]), q(rows[j]))] for i, j in mon]
    assert all(not any(e) for e in eqs)
    b = np.array(list(map(fiber, rows)), np.int64)
    k = np.array(list(map(build_K_mod_p, rows)), np.int64)
    for i, j in mon:
        assert not ((b[i] % P @ k[j] + b[j] % P @ k[i]) % P).any()
    base = b[0][np.ix_(KEEP, KEEP)] % P
    pf56 = pfaffian_mod_p(base.tolist())
    det4 = int(fl.nmod_mat(k[0, ::15].tolist(), P).det())
    assert pf56 and det4 and det4 == pf(rows[0])[0]**2 % P
    result = dict(seed=seed, density=.22, X=rows, monomials=mon,
                  max_bits=max(abs(z) for row in rows for z in row).bit_length(),
                  polarized_equations=eqs, keep=KEEP, Pf56=pf56, det_K_drop=det4)
    for name, m in [('polar', fl.nmod_mat(a[:, piv].tolist(), P)),
                    ('pf', pf_matrix(rows)), ('base', fl.nmod_mat(base.tolist(), P))]:
        result[name] = dict(det=int(m.det()), matrix=[[int(t) for t in r] for r in m.tolist()],
                            inverse=[[int(t) for t in r] for r in m.inv().tolist()])
    result["polar"]["pivot_columns"] = piv
    assert result["base"]["det"] == pf56**2 % P
    assert result["polar"]["inverse"] == section[piv].tolist()
    if n == 4:
        result["finite_field_evidence_only"] = {}
        for p in (17, 19):
            hist = scan(b % p, p)
            assert sum(hist) == sum(p**i for i in range(4)) and not hist[8:].any()
            result["finite_field_evidence_only"][str(p)] = dict(
                points=int(sum(hist)), corank_ge_8=int(sum(hist[8:])),
                coranks={str(i):int(t) for i, t in enumerate(hist) if t})
    return result


SUPPORTS = [[0], [0, 9], [0, 9, 14], [0, 16], [0, 24], [4, 12, 23, 32, 37],
            [6, 10, 19, 24, 32, 37, 38], [1, 6, 17, 40, 44, 53, 55]]


def dual():
    b = np.array([fiber(row) for row in np.eye(90, dtype=int).tolist()]).transpose(1, 2, 0)
    out = []
    for cols, rank in zip(SUPPORTS, (18, 30, 45, 27, 33, 45, 57, 59)):
        y = np.zeros(60, dtype=int)
        y[cols] = 1
        hole = fl.fmpz_mat(y.reshape(4, 15).tolist()).rank()
        a = b[:, cols].sum(axis=1)
        def pivots(m):
            x, k = fl.nmod_mat(m.tolist(), P).rref()
            assert k == rank
            return [next(j for j in range(x.ncols()) if x[i, j]) for i in range(k)]
        i, j = pivots(a.T), pivots(a)
        m = fl.fmpz_mat(a[np.ix_(i, j)].tolist())
        inv = m.inv()
        d = math.lcm(*(int(t.q) for t in inv.entries()))
        z = np.array([[int(t*d) for t in row] for row in inv.tolist()])
        c = a[:, j] @ z
        assert (d*a == c @ a[i]).all() and d > 0 and fl.fmpz_mat(a.tolist()).rank() == rank
        out.append(dict(Y_support=cols, hole_rank=hole, rank=rank, pivot_rows=i, pivot_cols=j,
                        scale=d, inverse_numerators=z.tolist(), factor=c.tolist()))
    return out


def coeffs(f):
    return [int(v) for v in f.coeffs()]


def bezout(f):
    g, u, v = f.xgcd(f.derivative())
    assert g == 1 and u*f+v*f.derivative() == 1
    return dict(f=coeffs(f), u=coeffs(u), v=coeffs(v), degree=f.degree())


def common_root(f, r):
    """Euclid in (F_p[x]/R)[y]. All divisors used here have unit leading term."""
    g = [i*f[i] for i in range(1, len(f))]
    while len(g) > 2:
        d, t, _ = g[-1].xgcd(r)
        assert d == 1
        while len(f) >= len(g):
            u = f[-1]*t % r
            for j, a in enumerate(g):
                f[j-len(g)] = (f[j-len(g)]-a*u) % r
            assert not f.pop()
        f, g = g, f
    d, t, _ = g[1].xgcd(r)
    assert d == 1
    return (-g[0]*t) % r


def provenance(rows):
    c, num, den, g = reduced(rows)
    def table(f):
        return [[int(f[i, j]) for i in range(1+int(f.total_degree())-j)]
                for j in range(int(f.total_degree())+1)]
    gp = fl.nmod_mpoly_ctx.get(("x", "y"), P).from_dict(
        {ij:int(t) % P for ij, t in g.terms()})
    res = gp.resultant(gp.derivative(1), 1)
    f = [fl.nmod_poly(row, P) for row in table(gp)]
    inf = fl.nmod_poly([int(a[24-i]) for i, a in enumerate(f)], P)
    r = fl.nmod_poly(table(res)[0], P)
    assert res.degrees() == (552, 0) and inf.degree() == 24
    sample = fl.nmod_poly([int(a[0]) for a in f], P)
    assert sample.resultant(sample.derivative()) == r[0] and r[0]
    h = common_root(f.copy(), r)
    def horner(values):
        v = fl.nmod_poly([], P)
        steps = []
        for a in reversed(values):
            q, v = divmod(v*h+a, r)
            steps.append(dict(q=coeffs(q), value=coeffs(v)))
        assert not v
        return steps[::-1]
    return dict(c=c, Pf56=table(num), det_K_drop=table(den), G=table(g), G_mod_p=table(gp),
                infinity=bezout(inf), resultant=bezout(r), sample=coeffs(sample),
                common_root=coeffs(h), horner=horner(f),
                horner_derivative=horner([i*f[i] for i in range(1, len(f))]))


def generate():
    plane, space3 = space(3, 116), space(4, 50)
    print("integer spaces", plane["max_bits"], space3["max_bits"],
          "bits. Projective finite-field evidence only", space3["finite_field_evidence_only"],
          flush=True)
    proof = provenance(plane["X"])
    assert proof["Pf56"][0][0] % P == plane["Pf56"]
    ranks = dual()
    print("integral Pfaffian identity, degrees", proof["infinity"]["degree"],
          proof["resultant"]["degree"], "dual ranks", [r["rank"] for r in ranks])
    return dict(modulus=P, coefficients="outer y ascending, inner x ascending",
                plane=plane, three_space=space3, integral_and_modular=proof,
                dual_representatives=ranks)



def pack(a, bits=48, bias=0):
    assert all(0 <= int(t)+bias < 2**bits for t in a)
    return sum((int(t)+bias) << (bits*j) for j, t in enumerate(a))


def vector(name, a):
    print(f"private def {name} : Vector ℕ {len(a)} := #v[")
    print(",\n".join("  "+hex(t) for t in a)+"]\n")


def word(name, a):
    print(f"private def {name} : ℕ := {hex(a)}\n")


def inverse_data(prefix, block):
    a = np.array(block["matrix"], np.int64)
    b = np.array(block["inverse"], np.int64)
    diff = a @ b - np.eye(len(a), dtype=np.int64)
    assert not (diff % P).any()
    vector(prefix+"Inv", [pack(r) for r in b])
    vector(prefix+"Quot", [pack(r, 48, 2**23) for r in diff//P])
    word(prefix+"MaskB", pack([65535]*len(a)))
    word(prefix+"MaskQ", pack([2**24-1]*len(a)))


def lean_spaces(d):
    for name, space in [("plane", d["plane"]), ("space", d["three_space"])]:
        vector(name+"Words", [pack(row, 52, 2**51) for row in space["X"]])
        p = space["polar"]["pivot_columns"]
        n = len(space["X"])*45
        print(f"private def {name}Piv : Vector (Fin {n}) {len(p)} := #v{p}\n")
        for suffix in ["polar", "pf", "base"]:
            inverse_data(name+suffix.title(), space[suffix])
    for i, a in enumerate(d["dual_representatives"]):
        r, c, k = a["pivot_rows"], a["pivot_cols"], a["rank"]
        print(f"private def rows{i} : Vector (Fin 60) {k} := #v{r}")
        section = [[0]*k for _ in range(90)]
        for j, row in zip(c, a["inverse_numerators"]):
            section[j] = row
        combos = [[(j,t) for j,t in enumerate(row) if t] for row in a["factor"]]
        print(f"private def factor{i} : Vector (List (Fin {k} × ℤ)) 60 := #v{combos}")
        vector(f"inv{i}", [pack(row, 48, 128) for row in section])
        word(f"inv{i}Mask", pack([255]*k))


def lean_polys(d):
    data = d["integral_and_modular"]
    for name in ("infinity", "resultant"):
        b = data[name]
        a, u, v = [fl.fmpz_poly(b[key]) for key in ("f", "u", "v")]
        q = (a*u+a.derivative()*v-1)//P
        assert a*u+a.derivative()*v == 1+q*P
        for suffix, f in zip(("Word", "Left", "Right", "Quotient"), (a, u, v, q)):
            word(name+suffix, pack(coeffs(f), 48 if f is q else 16))
    g = data["G_mod_p"]
    vector("planeCoefficients", [pack(row) for row in g])
    vector("derivativeCoefficients", [pack([(j*t) % P for t in row])
                                      for j, row in enumerate(g) if j])
    h = fl.fmpz_poly(data["common_root"])
    r = fl.fmpz_poly(data["resultant"]["f"])
    word("rootWord", pack(coeffs(h)))
    word("resWord", pack(coeffs(r)))
    word("smallMask", pack([65535]*553))
    word("errorMask", pack([2**26-1]*1105))
    word("errorBias", pack([2**25]*1105))
    for name, poly, steps in (("g", g, data["horner"]),
                              ("dy", [[(j*t) % P for t in row] for j, row in enumerate(g) if j],
                               data["horner_derivative"])):
        v = [fl.fmpz_poly(s["value"]) for s in steps]+[fl.fmpz_poly()]
        q = [fl.fmpz_poly(s["q"]) for s in steps]
        err = []
        for i, c in enumerate(poly):
            d = v[i+1]*h+fl.fmpz_poly(c)-v[i]-q[i]*r
            assert d == (d//P)*P
            quotient = d//P
            err.append(pack([int(quotient[j]) for j in range(1105)], 48, 2**25))
        vector(name+"Values", [pack(coeffs(t)) for t in v])
        vector(name+"Quots", [pack(coeffs(t)) for t in q])
        vector(name+"Errors", err)
    f = fl.nmod_poly(data["sample"], P)
    polys = [f, f.derivative()]
    quot = []
    while len(polys) < 25:
        q, rem = divmod(*polys[-2:])
        assert rem.degree() == polys[-1].degree()-1
        polys.append(rem)
        quot.append(q)
    vector("euclid", [pack(coeffs(t), 16) for t in reversed(polys)])
    vector("euclidQ", [pack(coeffs(t), 16) for t in reversed(quot)])
    vector("euclidR", [int(b.resultant(a)) for a, b in
                      zip(reversed(polys[1:]), reversed(polys[:-1]))])


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean-data"]:
        data = json.loads(OUTPUT.read_text(encoding="utf8"))
        lean_spaces(data)
        lean_polys(data)
    else:
        OUTPUT.write_text(json.dumps(generate(), separators=(",", ":"))+"\n", encoding="utf8")
