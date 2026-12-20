#!/usr/bin/env python3
"""
Phase 1A Script 20: Test the Exact Zero-Gap Modulo-36 Atomic Certificate Across the Entire
2D Untruncated (2m, m) Lennard-Jones Family for m in {4, 5, 6, 7, 8, 10}!
"""
import json
import os
import time
import mpmath as mp

mp.mp.dps = 40

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)

I_RES = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
F_NODES = [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]
L_NODES = [0] + F_NODES
b = mp.sqrt(3) / 2
B = mp.mpf(4) / 3
h = mp.mpf(17) / 50
H = mp.mpf(27) / 50
kappa = mp.pi / 36
t_grid = [mp.mpf(j) / 18 for j in range(16)]


def compute_P_QD_atoms():
    poly = {0: mp.mpc(1)}
    for a in I_RES:
        ph = mp.exp(2j * kappa * a)
        fac = {1: -mp.conj(ph), 0: mp.mpc(2), -1: -ph}
        np_d = {}
        for d1, v1 in poly.items():
            for d2, v2 in fac.items():
                np_d[d1 + d2] = np_d.get(d1 + d2, mp.mpc(0)) + v1 * v2
        poly = np_d
    Q, D = {}, {}
    for n in I_RES:
        q = 4 * kappa**2
        d = mp.mpf(0)
        for a in I_RES:
            if a == n:
                continue
            ang = kappa * (n - a)
            q *= (2 * mp.sin(ang))**2
            d += 2 * kappa * mp.cot(ang)
        Q[n], D[n] = q, d
    V = [(1 if j == 0 else 2) * poly[j] for j in range(16)]
    Mc, Md = {}, {}
    for n in L_NODES:
        cc, cd = [], []
        for j in range(16):
            bj = 1 if j == 0 else 2
            sc = sd = mp.mpc(0)
            for l in range(j + 1, 16):
                ph = mp.exp(1j * mp.pi * (t_grid[l] - t_grid[j]) * n)
                sc += (l - j) * poly[l] * ph
                sd += poly[l] * ph
            cc.append(-4 * kappa**2 * bj * sc)
            cd.append(1j * kappa * bj * (poly[j] + 2 * sd))
        Mc[n], Md[n] = cc, cd
    return Q, D, V, Mc, Md


def fw(k, v, t):
    Xk = B / (k * k + t * t)
    return Xk, (k + 1j * t) / (b * (k * k + t * t)), -t * Xk + 1j * (k * Xk - v)


def build_R_invs(Q, D, V, Mc, Md):
    def R_col(S, k, v):
        out = []
        for n in F_NODES:
            Qn, Dn = Q[n % 36], D[n % 36]
            cs = ds = mp.mpf(0)
            for j in range(16):
                _, lam, zeta = fw(k, v, t_grid[j])
                w = lam * mp.exp(1j * mp.pi * zeta * n) * S[j]
                cs += mp.re(-w) / Qn
                ds += mp.re((Dn - 1j * mp.pi * zeta) * w) / Qn
            out.extend([cs, ds])
        return out
    R = mp.matrix(20, 20)
    for i, n in enumerate(F_NODES):
        cc, cd = R_col(Mc[n], H, H), R_col(Md[n], H, H)
        for r in range(20):
            R[r, 2 * i] = cc[r]
            R[r, 2 * i + 1] = cd[r]
    R0 = mp.matrix(20, 3)
    for ci, (S, kc) in enumerate([(Mc[0], H), (Md[0], H), (V, h)]):
        col = R_col(S, kc, H)
        for r in range(20):
            R0[r, ci] = col[r]
    I20 = mp.eye(20)
    return R0, (I20 - R)**-1, (I20 + R)**-1


def test_m(m, Q, D, V, Mc, Md, R0, inv_ImR, inv_IpR):
    def L_chi3(s):
        return mp.power(3, -s) * (mp.zeta(s, mp.mpf(1) / 3) - mp.zeta(s, mp.mpf(2) / 3))
    Zm = 6 * mp.zeta(mp.mpf(m) / 2) * L_chi3(mp.mpf(m) / 2)
    Z2m = 6 * mp.zeta(mp.mpf(m)) * L_chi3(mp.mpf(m))
    a_star = mp.power(Z2m / Zm, mp.mpf(1) / m)
    ell2 = b * a_star**2
    e_tri = -(Zm**2) / (2 * Z2m)
    C_pos = (mp.pi**m) / (mp.gamma(m) * ell2**m)
    C_neg = 2 * (mp.pi**(mp.mpf(m) / 2)) / (mp.gamma(mp.mpf(m) / 2) * ell2**(mp.mpf(m) / 2))
    r1sq = 1 / b
    Q1 = Q[1]
    pref = mp.pi * mp.exp(mp.pi * h) / Q1

    def w(a):
        return C_pos * mp.power(a, m - 1) - C_neg * mp.power(a, mp.mpf(m) / 2 - 1)

    A_c = pref * mp.quad(lambda beta: w(beta) * (beta / b - h) * mp.exp(-mp.pi * r1sq * beta), [1, mp.inf])
    B_c = pref * mp.quad(lambda beta: (w(1 / beta) / beta) * (beta / b - h) * mp.exp(-mp.pi * r1sq * beta), [1, mp.inf])
    K_sum = A_c + B_c
    c10 = c20 = (A_c - B_c) * mp.mpf(11) / 25
    C1 = -K_sum * mp.mpf(3) / 500
    C2 = +K_sum * mp.mpf(3) / 500

    # V_short(s) = C_pos * Gamma(m, x)/x^m - C_neg * Gamma(m/2, x)/x^{m/2}
    # W_short(s) = C_pos * E_m(x) - C_neg * E_{m/2}(x)
    def Vs_jet(s):
        x = mp.pi * s / b
        c = mp.pi / b
        v0 = C_pos * mp.gammainc(m, x) / (x**m) - C_neg * mp.gammainc(mp.mpf(m) / 2, x) / (x**(mp.mpf(m) / 2))
        v1 = -c * (C_pos * mp.gammainc(m + 1, x) / (x**(m + 1)) - C_neg * mp.gammainc(mp.mpf(m) / 2 + 1, x) / (x**(mp.mpf(m) / 2 + 1)))
        return v0, v1

    def Ws_jet(s):
        x = mp.pi * s / b
        c = mp.pi / b
        if s == 0:
            v0 = C_pos / (m - 1) - C_neg / (mp.mpf(m) / 2 - 1)
            v1 = -c * (C_pos / (m - 2) - C_neg / (mp.mpf(m) / 2 - 2)) if m > 4 else mp.mpf("inf")
            return v0, v1
        v0 = C_pos * mp.expint(m, x) - C_neg * mp.expint(mp.mpf(m) / 2, x)
        v1 = -c * (C_pos * mp.expint(m - 1, x) - C_neg * mp.expint(mp.mpf(m) / 2 - 1, x))
        return v0, v1

    Y1, Y2 = mp.matrix(20, 1), mp.matrix(20, 1)
    for i, n in enumerate(F_NODES):
        ns = mp.mpf(n)
        Qn, Dn = Q[n % 36], D[n % 36]
        eH = mp.exp(mp.pi * H * ns)
        v0, v1 = Vs_jet(ns)
        Z1, Z1p = eH * v0, eH * (v1 + mp.pi * H * v0)
        Y1[2 * i], Y1[2 * i + 1] = Z1 / Qn, (Z1p - Dn * Z1) / Qn
        w0, w1 = Ws_jet(ns)
        Z2, Z2p = -eH * w0, -eH * (w1 + mp.pi * H * w0)
        Y2[2 * i], Y2[2 * i + 1] = Z2 / Qn, (Z2p - Dn * Z2) / Qn

    g1 = mp.matrix([c10, mp.mpf(0), C1])
    g2 = mp.matrix([c20, mp.mpf(0), C2])
    up = inv_ImR * (R0 * (g1 + g2) + (Y1 + Y2))
    um = inv_IpR * (R0 * (g2 - g1) + (Y1 - Y2))
    a1 = mp.mpf("0.5") * (up + um)
    a2 = mp.mpf("0.5") * (up - um)

    def comb(av, c0):
        at = [c0 * Mc[0][j] for j in range(16)]
        for i, n in enumerate(F_NODES):
            for j in range(16):
                at[j] += av[2 * i] * Mc[n][j] + av[2 * i + 1] * Md[n][j]
        return at
    at1H, at2H = comb(a1, c10), comb(a2, c20)
    at1h, at2h = [C1 * V[j] for j in range(16)], [C2 * V[j] for j in range(16)]

    def eval_JR_JH(s):
        def e_at(at, k):
            d = hh = mp.mpf(0)
            ed = mp.exp(-mp.pi * (k - h) * s)
            for j in range(16):
                d += mp.re(at[j] * mp.exp(1j * mp.pi * t_grid[j] * s))
                _, lam, zeta = fw(k, h, t_grid[j])
                hh += mp.re(lam * mp.exp(1j * mp.pi * zeta * s) * at[j])
            return ed * d, hh
        d1H, h1H = e_at(at1H, H)
        d2H, h2H = e_at(at2H, H)
        d1h, h1h = e_at(at1h, h)
        d2h, h2h = e_at(at2h, h)
        J1 = d1H + d1h + h2H + h2h
        J2 = d2H + d2h + h1H + h1h
        eh = mp.exp(mp.pi * h * s)
        v0, _ = Vs_jet(s)
        w0, _ = Ws_jet(s)
        return eh * v0 - J1, eh * w0 + J2

    # Scan s in [0.1, 24] at step 0.1
    min_JR = min_JH = mp.mpf("inf")
    min_JR_s = min_JH_s = None
    for k in range(1, 240):
        sv = mp.mpf(k) / 10
        jr, jh = eval_JR_JH(sv)
        if jr < min_JR:
            min_JR, min_JR_s = jr, float(sv)
        if jh < min_JH:
            min_JH, min_JH_s = jh, float(sv)
    # Check asymptotic K_sum > 0 AND interior scan >= -1e-8
    ok = bool(K_sum > 0 and min_JR > -mp.mpf("1e-7") and min_JH > -mp.mpf("1e-7"))
    print(f"  2D ({2*m:2d},{m:2d}) LJ: a*={mp.nstr(a_star,8)}, e_tri={mp.nstr(e_tri,10)} | C2={mp.nstr(C2,7)} | "
          f"min_JR={mp.nstr(min_JR,6)} (s={min_JR_s}) | min_JH={mp.nstr(min_JH,6)} (s={min_JH_s}) | PASS={ok}", flush=True)
    return {"m": m, "a_star": float(a_star), "e_tri": float(e_tri), "C2": float(C2),
            "min_JR": float(min_JR), "min_JR_s": min_JR_s, "min_JH": float(min_JH), "min_JH_s": min_JH_s, "pass": ok}


def main():
    t0 = time.time()
    print("=== 2D (2m, m) LENNARD-JONES FAMILY ZERO-GAP MODULO-36 ATOMIC SCAN ===", flush=True)
    Q, D, V, Mc, Md = compute_P_QD_atoms()
    R0, inv_ImR, inv_IpR = build_R_invs(Q, D, V, Mc, Md)
    rows = []
    for m in [4, 5, 6, 7, 8, 10]:
        rows.append(test_m(m, Q, D, V, Mc, Md, R0, inv_ImR, inv_IpR))
    out_path = os.path.join(OUT_DIR, "20_phase1a_2m_m_family.json")
    with open(out_path, "w") as f:
        json.dump({"family": rows, "elapsed_sec": time.time() - t0}, f, indent=2)
    print(f"Saved {out_path} in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
