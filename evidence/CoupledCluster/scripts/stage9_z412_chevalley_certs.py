#!/usr/bin/env python3
"""
Reproducible certificate generator for `CCZ412ChevalleySlice.lean`.

Verifies:
1. The 63 positive reflection roots of W(E7) on the 7-dimensional Cartan slice c,
   preserving W_56 = +-cartanCoefficients, pairwise non-proportional, norm^2 = 4,
   and cartanCoefficients^T * cartanCoefficients = 12 * I_7.
2. The 70x70 integer Jacobian matrix M70 of Phi(T, c) = sl8Wedge4Action (chart T) (cartanEmbed c)
   at (T = I_8, c = cartanWitness), cross-checked directly against the dPair infinitesimal
   formula, and its packed mod-10007 right inverse certificate compatible with
   CCZ412NilpotentOrbits.packedOK 70.
"""

from itertools import combinations, product
import sys

P = 10007
RADIX = 1 << 40

CARTAN_COEFFS = [
    [1, 1, 1, 0, 0, 0, 0],
    [1, -1, -1, 0, 0, 0, 0],
    [-1, 1, -1, 0, 0, 0, 0],
    [-1, -1, 1, 0, 0, 0, 0],
    [-1, 0, 0, 1, 1, 0, 0],
    [-1, 0, 0, -1, -1, 0, 0],
    [1, 0, 0, 1, -1, 0, 0],
    [1, 0, 0, -1, 1, 0, 0],
    [1, 0, 0, 0, 0, 1, 1],
    [1, 0, 0, 0, 0, -1, -1],
    [-1, 0, 0, 0, 0, 1, -1],
    [-1, 0, 0, 0, 0, -1, 1],
    [0, -1, 0, -1, 0, -1, 0],
    [0, -1, 0, 1, 0, 1, 0],
    [0, 1, 0, -1, 0, 1, 0],
    [0, 1, 0, 1, 0, -1, 0],
    [0, 1, 0, 0, -1, 0, -1],
    [0, 1, 0, 0, 1, 0, 1],
    [0, -1, 0, 0, -1, 0, 1],
    [0, -1, 0, 0, 1, 0, -1],
    [0, 0, -1, 1, 0, 0, 1],
    [0, 0, -1, -1, 0, 0, -1],
    [0, 0, 1, 1, 0, 0, -1],
    [0, 0, 1, -1, 0, 0, 1],
    [0, 0, 1, 0, 1, 1, 0],
    [0, 0, 1, 0, -1, -1, 0],
    [0, 0, -1, 0, 1, -1, 0],
    [0, 0, -1, 0, -1, 1, 0],
]

FIRST_QUAD = [0, 9, 14, 20, 23, 27, 28]
CARTAN_WITNESS = [1, 3, 10, 31, 107, 353, 1181]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def generate_roots63():
    roots = []
    # 7 weight-1 roots: 2 e_i
    for i in range(7):
        r = [0] * 7
        r[i] = 2
        roots.append(tuple(r))

    # 7 Fano lines from blocks of 4 in CARTAN_COEFFS
    fano_lines = []
    for block in range(7):
        row = CARTAN_COEFFS[4 * block]
        supp = tuple(i for i in range(7) if row[i] != 0)
        assert len(supp) == 3
        fano_lines.append(supp)
    assert len(set(fano_lines)) == 7

    # 56 weight-4 Fano co-line roots with first nonzero entry +1
    for line in fano_lines:
        coline = [i for i in range(7) if i not in line]
        assert len(coline) == 4
        for signs in product([1, -1], repeat=3):
            r = [0] * 7
            r[coline[0]] = 1
            for idx, s in zip(coline[1:], signs):
                r[idx] = s
            roots.append(tuple(r))

    assert len(roots) == 63
    return roots


def verify_roots63(roots):
    for r in roots:
        assert dot(r, r) == 4

    for i in range(len(roots)):
        for j in range(i + 1, len(roots)):
            r1, r2 = roots[i], roots[j]
            non_prop = any(
                r1[a] * r2[b] != r1[b] * r2[a]
                for a in range(7)
                for b in range(a + 1, 7)
            )
            assert non_prop, f"Proportional roots {i} and {j}"

    for a in range(7):
        for b in range(7):
            s = sum(CARTAN_COEFFS[r][a] * CARTAN_COEFFS[r][b] for r in range(28))
            assert s == (12 if a == b else 0), f"Gram ({a},{b}) = {s}"

    w56_map = {}
    for idx, row in enumerate(CARTAN_COEFFS):
        t = tuple(row)
        nt = tuple(-x for x in row)
        assert t not in w56_map and nt not in w56_map
        w56_map[t] = (idx, 1)
        w56_map[nt] = (idx, -1)

    for k, r in enumerate(roots):
        img_indices = set()
        for idx, row in enumerate(CARTAN_COEFFS):
            ip = dot(row, r)
            assert ip % 2 == 0
            half = ip // 2
            reflected = tuple(row[j] - half * r[j] for j in range(7))
            assert reflected in w56_map
            img_idx, _sign = w56_map[reflected]
            img_indices.add(img_idx)
        assert len(img_indices) == 28
    print("[OK] All 63 reflection roots verified (norm^2=4, non-proportional, preserve W_56, C^T C = 12 I_7).", file=sys.stderr)


def inversions(lst):
    inv = 0
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            if lst[j] < lst[i]:
                inv += 1
    return inv


def signed_byte(q, negative):
    return (128 if negative else 0) + q + 1


def build_basis2():
    return [list(c) for c in combinations(range(8), 2)]


def build_basis4():
    return [list(c) for c in combinations(range(8), 4)]


def sl8_on_quad(basis4, basis4_idx, g, q):
    a = g // 8
    b = g % 8
    s = basis4[q]
    if a == b:
        if (a in s) == (7 in s):
            return 0
        return signed_byte(q, 7 in s)
    elif (b in s) and (a not in s):
        t = [a if x == b else x for x in s]
        idx = basis4_idx[tuple(sorted(t))]
        return signed_byte(idx, (inversions(t) % 2) == 1)
    else:
        return 0


def slot_val(x, code):
    if code == 0:
        return 0
    idx = (code % 128) - 1
    return -x[idx] if code >= 128 else x[idx]


def cartan_embed_int(c):
    x = [0] * 70
    for j, q in enumerate(FIRST_QUAD):
        x[q] += c[j]
        x[69 - q] += c[j]
    return x


def build_density_matrix_dpair(c):
    """Build M70 directly from dPair(-basisDir s) and wedgeMatrix48 (matching Lean)."""
    pairs = build_basis2()
    pair_idx = {tuple(p): i for i, p in enumerate(pairs)}
    quads = build_basis4()
    quad_idx = {tuple(q): i for i, q in enumerate(quads)}

    # epsilon(q) = (-1)^inversions(q ++ comp(q))
    eps = []
    for q in quads:
        comp = [i for i in range(8) if i not in q]
        eps.append(-1 if (inversions(q + comp) % 2 == 1) else 1)

    # W = wedgeMatrix48(cartanEmbed c)
    x = cartan_embed_int(c)
    W = [[0] * 28 for _ in range(28)]
    for i in range(28):
        for j in range(28):
            ij = pairs[i] + pairs[j]
            if len(set(ij)) == 4:
                rest = [t for t in range(8) if t not in ij]
                q = quad_idx[tuple(rest)]
                sgn = -1 if (inversions(ij + rest) % 2 == 1) else 1
                W[i][j] = sgn * x[q]

    M = [[0] * 70 for _ in range(70)]
    for s in range(63):
        a = s // 8
        b = s % 8
        # H = -basisDir(a, b)
        H = [[0] * 8 for _ in range(8)]
        if a == b:
            H[a][a] = -1
            H[7][7] = 1
        else:
            H[a][b] = -1
        # dPair(H)
        dP = [[0] * 28 for _ in range(28)]
        for p in range(28):
            lp, hp = pairs[p]
            for q in range(28):
                lq, hq = pairs[q]
                val = 0
                if hp == hq:
                    val += H[lp][lq]
                if lp == lq:
                    val += H[hp][hq]
                if hp == lq:
                    val -= H[lp][hq]
                if lp == hq:
                    val -= H[hp][lq]
                dP[p][q] = val
        for r in range(70):
            rr = 69 - r
            qr = quads[rr]
            p0 = pair_idx[(qr[0], qr[1])]
            p5 = pair_idx[(qr[2], qr[3])]
            acc = 0
            for k in range(28):
                acc += dP[k][p0] * W[k][p5] + W[p0][k] * dP[k][p5]
            M[r][s] = eps[rr] * acc

    for k in range(7):
        q = FIRST_QUAD[k]
        M[q][63 + k] = 1
        M[69 - q][63 + k] = 1
    return M


def build_density_matrix_actioncode(c):
    basis4 = build_basis4()
    basis4_idx = {tuple(s): i for i, s in enumerate(basis4)}
    x = cartan_embed_int(c)
    M = [[0] * 70 for _ in range(70)]
    for s in range(63):
        a = s // 8
        b = s % 8
        g_trans = 8 * b + a
        for r in range(70):
            code = sl8_on_quad(basis4, basis4_idx, g_trans, r)
            M[r][s] = slot_val(x, code)
    for k in range(7):
        q = FIRST_QUAD[k]
        M[q][63 + k] = 1
        M[69 - q][63 + k] = 1
    return M


def invert_mod_p(A, p):
    n = len(A)
    aug = [
        [(A[i][j] % p) for j in range(n)] + [1 if i == j else 0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            raise ValueError(f"Singular mod {p} at col {col}")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_piv = pow(aug[col][col], p - 2, p)
        aug[col] = [(v * inv_piv) % p for v in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != 0:
                f = aug[row][col]
                aug[row] = [(aug[row][k] - f * aug[col][k]) % p for k in range(2 * n)]
    return [row[n:] for row in aug]


def pack_row(vals):
    acc = 0
    for j, v in enumerate(vals):
        assert 0 <= v < RADIX
        acc += v << (40 * j)
    return acc


def build_packed_cert(M):
    n = len(M)
    assert n == 70
    B = invert_mod_p(M, P)
    for i in range(n):
        for j in range(n):
            s = sum((M[i][k] % P) * B[k][j] for k in range(n)) % P
            assert s == (1 if i == j else 0)

    b_packed = [pack_row(B[k]) for k in range(n)]
    inv_mask = sum(0x3FFF << (40 * j) for j in range(70))
    quot_mask = sum(0xFFFFFF << (40 * j) for j in range(70))

    p_packed = []
    for i in range(n):
        prod_i = 0
        for k in range(n):
            if M[i][k] != 0:
                prod_i += (M[i][k] % P) * b_packed[k]
        diag_i = 1 << (40 * i)
        assert prod_i >= diag_i
        q_i = (prod_i - diag_i) // P
        assert (b_packed[i] & inv_mask) == b_packed[i]
        assert (q_i & quot_mask) == q_i
        assert diag_i + P * q_i == prod_i
        p_packed.append(prod_i)
    return b_packed, p_packed


def compute_reflect_table(roots):
    w56_map = {}
    for idx, row in enumerate(CARTAN_COEFFS):
        t = tuple(row)
        nt = tuple(-x for x in row)
        w56_map[t] = (idx, 0)
        w56_map[nt] = (idx, 1)
    table = []
    for r in roots:
        word = 0
        for idx, row in enumerate(CARTAN_COEFFS):
            ip = dot(row, r)
            assert ip % 2 == 0
            half = ip // 2
            reflected = tuple(row[j] - half * r[j] for j in range(7))
            r_img, s_img = w56_map[reflected]
            code = (r_img << 1) | s_img
            word |= code << (6 * idx)
        table.append(word)
    return table


def pack_roots63(roots):
    packed = []
    for r in roots:
        w = 0
        for j, v in enumerate(r):
            assert -2 <= v <= 5
            w |= (v + 2) << (3 * j)
        packed.append(w)
    return packed


def pack_cartan():
    packed = []
    for row in CARTAN_COEFFS:
        w = 0
        for j, v in enumerate(row):
            assert -1 <= v <= 1
            w |= (v + 1) << (2 * j)
        packed.append(w)
    return packed


def emit_lean(roots, b_packed, p_packed):
    refl_table = compute_reflect_table(roots)
    roots_packed = pack_roots63(roots)
    cartan_packed = pack_cartan()
    print("private def root63Packed : ℕ → ℕ :=")
    print("  lookupTable%[" + ", ".join(hex(w) for w in roots_packed) + "]")
    print()
    print("private def cartanPacked : ℕ → ℕ :=")
    print("  lookupTable%[" + ", ".join(hex(w) for w in cartan_packed) + "]")
    print()
    print("private def root63ReflectTable : ℕ → ℕ :=")
    print("  lookupTable%[")
    for idx, w in enumerate(refl_table):
        comma = "," if idx + 1 < len(refl_table) else "]"
        print(f"    {hex(w)}{comma}")
    print()
    print("private def densityInverse : ℕ → ℕ :=")
    print("  lookupTable%[")
    for idx, x in enumerate(b_packed):
        comma = "," if idx + 1 < len(b_packed) else "]"
        print(f"    {hex(x)}{comma}")
    print()
    print("private def densityProducts : ℕ → ℕ :=")
    print("  lookupTable%[")
    for idx, x in enumerate(p_packed):
        comma = "," if idx + 1 < len(p_packed) else "]"
        print(f"    {hex(x)}{comma}")


def main():
    roots = generate_roots63()
    verify_roots63(roots)

    M_dp = build_density_matrix_dpair(CARTAN_WITNESS)
    M_ac = build_density_matrix_actioncode(CARTAN_WITNESS)
    assert M_dp == M_ac, "Mismatch between dPair and actionCode density matrices!"
    b_packed, p_packed = build_packed_cert(M_dp)
    nnz = sum(1 for row in M_dp for v in row if v != 0)
    print(f"[OK] Density matrix M70 at cartanWitness={CARTAN_WITNESS}: dPair == actionCode, invertible mod {P}, nnz={nnz}, packedOK=True", file=sys.stderr)

    if "--emit-lean" in sys.argv:
        emit_lean(roots, b_packed, p_packed)


if __name__ == "__main__":
    main()
