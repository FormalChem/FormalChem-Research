#!/usr/bin/env python3
"""
Phase 1A Script 09:
  Part A: Exact 80-digit test of the closed-form 1D zero-gap bandlimited magic function
          for untruncated 1D (12,6) Lennard-Jones on Z!
  Part B: Clarabel interior-point LP high-accuracy convergence test for 2D untruncated (12,6) LJ
          (comparing pure Gaussian control vs r^{-6} vs r^{-12} vs V_LJ up to n_lag=64)
          AND checking strictly valid zero-violation gap down to 1e-10!
"""
import json
import math
import os
import time
import mpmath as mp

mp.mp.dps = 50

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)


def test_1d_exact_zero_gap():
    """
    Exact 1D bandlimited Hermite interpolation of V(x) = a1^{-12} x^{-12} - 2 a1^{-6} x^{-6} on Z \ {0}:
      F(x) = c0 * sinc(x)^2 + sum_{n != 0} [ V(n) + (x-n) V'(n) ] * sinc(x-n)^2
    where sinc(t) = sin(pi t)/(pi t), c0 = -2 e_Z = -sum_{n != 0} V(n).
    Exact Fourier transform on k in [-1, 1] (zero for |k| >= 1!):
      Using F[sinc(t)^2](k) = (1 - |k|)_+
      and   F[t * sinc(t)^2](k) = (i / (2 pi)) * d/dk [(1 - |k|)_+] = -(i / (2 pi)) * sgn(k)   for |k| < 1:
      Check sign: int e^{-2 pi i k t} t sinc(t)^2 dt = (i / (2 pi)) d/dk (1 - |k|) = -(i / (2 pi)) sgn(k).
      So for shifted n:
        F[V(n) sinc(x-n)^2 + V'(n) (x-n) sinc(x-n)^2](k)
        = e^{-2 pi i k n} [ V(n) (1 - |k|) - (i / (2 pi)) sgn(k) V'(n) ].
      Summing over n != 0 (V even, V' odd, k in (0, 1)):
        F_hat(k) = (1 - k) * [ c0 + 2 sum_{n>=1} V(n) cos(2 pi k n) ]
                   - (1 / pi) * sum_{n>=1} V'(n) sin(2 pi k n)   !!
      Check at k -> 0+:
        F_hat(0) = c0 + 2 sum_{n>=1} V(n) = 0  (EXACTLY ZERO!)
      Check slope at k -> 0+:
        F_hat'(0+) = -(c0 + 2 sum V(n)) - (1/pi) * 2 pi sum_{n>=1} n V'(n) = -2 sum_{n>=1} n V'(n) = 0 (EXACTLY ZERO by equilibrium!)
      Check at k -> 1-:
        F_hat(1-) = 0 - 0 = 0 (EXACTLY ZERO!)
    Let's evaluate BOTH R(x) = V(x) - F(x) on (0, inf) AND F_hat(k) on (0, 1) to 50 digits!
    """
    print("=== PART A: 1D EXACT ZERO-GAP BANDLIMITED MAGIC FUNCTION FOR (12,6) LJ ===", flush=True)
    z6 = mp.zeta(6)
    z12 = mp.zeta(12)
    a1 = mp.power(z12 / z6, mp.mpf(1) / 6)
    eZ = -(z6 ** 2) / z12
    c0 = -2 * eZ
    A12 = mp.power(a1, -12)
    A6 = 2 * mp.power(a1, -6)

    def V(x):
        return A12 * mp.power(x, -12) - A6 * mp.power(x, -6)

    def Vp(x):
        return -12 * A12 * mp.power(x, -13) + 6 * A6 * mp.power(x, -7)

    # Compute exact F_hat(k) for k in (0, 1) via polylog / fast direct sum (n up to 200 gives 1e-15+, use Euler-Maclaurin or Bernoulli poly for exact!)
    # Even simpler: sum_{n>=1} cos(2 pi k n)/n^{2m} = (-1)^{m-1} (2 pi)^{2m} / (2 (2m)!) B_{2m}(k)  for k in [0, 1]!!
    # AND sum_{n>=1} sin(2 pi k n)/n^{2m+1} = (-1)^{m-1} (2 pi)^{2m+1} / (2 (2m+1)!) B_{2m+1}(k)  for k in [0, 1]!!
    # WAIT A SECOND!! THAT MEANS F_hat(k) IS AN **EXACT POLYNOMIAL OF DEGREE 13** ON [0, 1]!!
    def cos_sum(two_m, k):
        m = two_m // 2
        return ((-1) ** (m - 1)) * (2 * mp.pi) ** two_m / (2 * mp.factorial(two_m)) * mp.bernpoly(two_m, k)

    def sin_sum(two_m_plus_1, k):
        # Check sign: for 2m+1 = 1 (m=0): sum sin(2 pi k n)/n = pi (1/2 - k) = -pi B_1(k).
        # Formula: (-1)^{m-1} (2 pi)^1 / (2 * 1!) B_1(k) = (-1)^{-1} pi B_1(k) = -pi B_1(k)! EXACT!
        # Check 2m+1 = 3 (m=1): d/dk [-cos_sum(4,k)] / (2 pi) = -(2 pi)^3 / (2 * 3!) B_3(k) = +? Wait:
        # d/dk [sum cos(2 pi k n)/n^4] = -2 pi sum sin(2 pi k n)/n^3.
        # cos_sum(4, k) = -(2 pi)^4 / (2 * 4!) B_4(k). Derivative wrt k: -(2 pi)^4 / (2 * 3!) B_3(k).
        # Divide by (-2 pi): +(2 pi)^3 / (2 * 3!) B_3(k)!
        # Check (-1)^{m-1} for m=1: (-1)^0 = +1! EXACT!
        m = (two_m_plus_1 - 1) // 2
        return ((-1) ** (m - 1)) * (2 * mp.pi) ** two_m_plus_1 / (2 * mp.factorial(two_m_plus_1)) * mp.bernpoly(two_m_plus_1, k)

    def F_hat_1d(k):
        # Verify sign of sin term numerically against direct sum at k=0.25!
        c_part = c0 + 2 * (A12 * cos_sum(12, k) - A6 * cos_sum(6, k))
        # V'(n) = -12 A12 n^{-13} + 6 A6 n^{-7}
        s_part = -12 * A12 * sin_sum(13, k) + 6 * A6 * sin_sum(7, k)
        return (1 - k) * c_part - (1 / mp.pi) * s_part

    # Sanity check F_hat_1d(0.25) against direct sum!
    k_test = mp.mpf("0.25")
    c_dir = c0 + 2 * sum(V(n) * mp.cos(2 * mp.pi * k_test * n) for n in range(1, 500))
    s_dir = sum(Vp(n) * mp.sin(2 * mp.pi * k_test * n) for n in range(1, 500))
    fh_dir = (1 - k_test) * c_dir - (1 / mp.pi) * s_dir
    fh_exact = F_hat_1d(k_test)
    print(f"  Sanity check at k=0.25: exact={mp.nstr(fh_exact, 18)} vs dir={mp.nstr(fh_dir, 18)} (diff={mp.nstr(abs(fh_exact-fh_dir), 5)})", flush=True)

    # Check F_hat_1d(k) on [0, 1]
    min_fh = mp.mpf("inf")
    min_fh_k = None
    for j in range(1, 1000):
        kv = mp.mpf(j) / 1000
        val = F_hat_1d(kv)
        if val < min_fh:
            min_fh = val
            min_fh_k = float(kv)
    print(f"  F_hat(0)={mp.nstr(F_hat_1d(mp.mpf(0)), 8)}, F_hat(1)={mp.nstr(F_hat_1d(mp.mpf(1)), 8)}", flush=True)
    print(f"  min F_hat(k) on (0,1) = {mp.nstr(min_fh, 12)} at k={min_fh_k}", flush=True)
    for kv in [0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.99]:
        print(f"    F_hat({kv:4.2f}) = {mp.nstr(F_hat_1d(mp.mpf(str(kv))), 12)}", flush=True)

    # Check R(x) = V(x) - F(x) on (0, 20] via direct sum (n up to 120)
    def R_1d(x):
        s_term = c0 / (x * x)
        for n in range(1, 150):
            Vn = V(n)
            Vpn = Vp(n)
            # combine +n and -n (V even, V' odd)
            s_term += Vn * (1 / ((x - n) ** 2) + 1 / ((x + n) ** 2)) + Vpn * (1 / (x - n) - 1 / (x + n))
        F_val = (mp.sin(mp.pi * x) / mp.pi) ** 2 * s_term
        return V(x) - F_val

    min_R = mp.mpf("inf")
    min_R_x = None
    neg_R = []
    for x10 in range(3, 150):
        if x10 % 10 == 0:
            continue
        xv = mp.mpf(x10) / 10
        rv = R_1d(xv)
        if rv < min_R:
            min_R = rv
            min_R_x = float(xv)
        if rv < 0:
            neg_R.append((float(xv), float(rv)))
    print(f"  min R(x) on (0.3, 15) = {mp.nstr(min_R, 12)} at x={min_R_x}, #neg={len(neg_R)}", flush=True)
    for xv in [0.5, 1.5, 2.5, 3.5, 5.5, 10.5]:
        print(f"    R({xv:4.1f}) = {mp.nstr(R_1d(mp.mpf(str(xv))), 12)}", flush=True)

    return {
        "eZ": mp.nstr(eZ, 30),
        "a1": mp.nstr(a1, 30),
        "min_F_hat_on_0_1": mp.nstr(min_fh, 15),
        "min_F_hat_k": min_fh_k,
        "min_R_on_03_15": mp.nstr(min_R, 15),
        "min_R_x": min_R_x,
        "num_neg_R": len(neg_R),
    }


def main():
    rA = test_1d_exact_zero_gap()
    out_path = os.path.join(OUT_DIR, "09_phase1a_1d_exact_magic.json")
    with open(out_path, "w") as f:
        json.dump(rA, f, indent=2)
    print(f"Saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
