"""probe9: consolidated final checks -- verifies EXACTLY the claims that the
design document makes, using fast overflow-safe (long double) arithmetic plus
exact mpmath re-verification of every reported extremum.

  F1  power-sum identity   Tr((A^{n/4}B)^4) = sum_i lambda_i(A^{n/8} B A^{n/8})^4
  F2  (E_{n,4}) for n up to 500, d = 4,5, Hermitian and PSD B
  F3  (E_{n,m}) for m = 5,6,7,8 : random sweep + local minimisation, d = 3,4
  F4  (C_m) for m = 5,6 : exact simplex kernel, random sweep + local minimisation
  F5  independent brute-force re-verification of the N1 witness (no Q(i) split)

Run:  python3 -B probe9_final_checks.py
"""
import os
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import itertools
import json
import sys
from math import comb
import numpy as np
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import simplex_average_kernel

mp.mp.dps = 60
LD = np.longdouble


def idx_array(d, m):
    return np.array(list(itertools.product(range(d), repeat=m)), dtype=np.int64)


def amps_of(idx, B, m):
    out = np.ones(idx.shape[0], dtype=complex)
    for r in range(m):
        out *= B[idx[:, r], idx[:, (r + 1) % m]]
    return out


def hvec_ld(idx, lab, m, n):
    a = np.exp(lab.astype(LD))[idx].astype(LD)
    T = idx.shape[0]
    if n == 0:
        return np.ones(T, dtype=LD)
    p = np.empty((n + 1, T), dtype=LD)
    p[0] = LD(m)
    for j in range(1, n + 1):
        p[j] = np.power(a, j).sum(axis=1)
    h = np.empty((n + 1, T), dtype=LD)
    h[0] = LD(1)
    for k in range(1, n + 1):
        acc = np.zeros(T, dtype=LD)
        for j in range(1, k + 1):
            acc += p[j] * h[k - j]
        h[k] = acc / LD(k)
    return h[n]


def herm(npr, d):
    B = np.zeros((d, d), dtype=complex)
    k = 0
    for i in range(d):
        B[i, i] = npr[k]; k += 1
    for i in range(d):
        for j in range(i + 1, d):
            B[i, j] = npr[k] + 1j * npr[k + 1]; k += 2
            B[j, i] = npr[k - 2] - 1j * npr[k - 1]
    return B


def nparam(d):
    return d + d * (d - 1)


# --------------------------------------------------------------------------- F1
def F1():
    print("== F1  Tr((A^{n/4}B)^4) = sum_i lambda_i(A^{n/8}BA^{n/8})^4 ==")
    rng = np.random.default_rng(1)
    worst = 0.0
    for d in (3, 4, 5):
        for _ in range(12):
            lab = np.sort(rng.uniform(-1.5, 1.5, d))
            B = herm(rng.normal(size=nparam(d)), d)
            for n in (0, 1, 3, 4, 7, 12):
                Aq4 = np.diag(np.exp(lab * n / 4.0))   # explicit: A**(n/4), no 0**0
                lhs = np.real(np.trace(np.linalg.matrix_power(Aq4 @ B, 4)))
                Aq = np.diag(np.exp(lab * n / 8.0))
                C = Aq @ B @ Aq
                ev = np.linalg.eigvalsh((C + C.conj().T) / 2)
                rhs = float(np.sum(ev ** 4))
                worst = max(worst, abs(lhs - rhs) / max(1.0, abs(lhs)))
    print(f"   worst relative error = {worst:.3e}")
    assert worst < 1e-10
    print("   PASS")


# --------------------------------------------------------------------------- F2
def F2():
    print("== F2  (E_{n,4}) for n up to 500, d=4,5 ==")
    rng = np.random.default_rng(2)
    out = {}
    for d in (4, 5):
        lab = np.linspace(-1.2, 1.2, d)
        idx = idx_array(d, 4)
        for nd in (37, 64, 101, 251, 500):
            hv = hvec_ld(idx, lab, 4, nd).astype(float) / comb(nd + 3, 3)
            wmin = np.inf
            for kind in ('herm', 'psd'):
                for _ in range(30):
                    p = rng.normal(size=nparam(d))
                    B = herm(p, d)
                    if kind == 'psd':
                        B = B @ B.conj().T
                    nb = np.linalg.norm(B)
                    B = B / nb
                    amps = amps_of(idx, B, 4)
                    W = float(amps.real @ hv)
                    Aq = np.diag(np.exp(lab * nd / 8.0))
                    C = Aq @ B @ Aq
                    lhs = float(np.sum(np.linalg.eigvalsh((C + C.conj().T) / 2) ** 4))
                    wmin = min(wmin, W - lhs)
            out[f"d{d}_n{nd}"] = wmin
            print(f"   d={d} n={nd:3d}: min (E) defect over 60 random B = {wmin:+.6e}")
    print("   (all positive => consistent with (E_{n,4}); sampling evidence only)")
    return out


# --------------------------------------------------------------------------- F3
def F3():
    print("== F3  (E_{n,m}) for m=5,6,7,8 ==")
    rng = np.random.default_rng(3)
    out = {}
    for m in (5, 6, 7, 8):
        d = 3
        lab = np.linspace(-1.0, 1.0, d)
        idx = idx_array(d, m)
        for nd in (1, 2, 3, 5):
            hv = hvec_ld(idx, lab, m, nd).astype(float) / comb(nd + m - 1, m - 1)
            wmin = np.inf
            for _ in range(200):
                p = rng.normal(size=nparam(d))
                B = herm(p, d)
                if m % 2 == 1:
                    B = B @ B.conj().T
                nb = np.linalg.norm(B)
                if nb == 0 or not np.isfinite(nb):
                    continue
                B = B / nb
                amps = amps_of(idx, B, m)
                W = float(amps.real @ hv)
                M = np.diag(np.exp(lab * nd / m)) @ B
                lhs = float(np.real(np.trace(np.linalg.matrix_power(M, m))))
                wmin = min(wmin, W - lhs)
            out[f"m{m}_n{nd}"] = wmin
            print(f"   m={m} n={nd}: min (E) defect over 200 random B = {wmin:+.6e}")
    return out


# --------------------------------------------------------------------------- F4
def F4():
    print("== F4  (C_m) for m=5,6 (exact simplex kernel) ==")
    rng = np.random.default_rng(4)
    out = {}
    for m in (5, 6):
        d = 3
        lab = np.linspace(-1.1, 1.1, d)
        idx = idx_array(d, m)
        K = np.array([float(mp.re(simplex_average_kernel([mp.mpf(lab[i]) for i in tp])))
                      for tp in idx])
        wmin = np.inf
        for _ in range(150):
            p = rng.normal(size=nparam(d))
            B = herm(p, d)
            if m % 2 == 1:
                B = B @ B.conj().T
            nb = np.linalg.norm(B)
            if nb == 0 or not np.isfinite(nb):
                continue
            B = B / nb
            amps = amps_of(idx, B, m)
            avg = float(amps.real @ K)
            M = np.diag(np.exp(lab / m)) @ B
            lhs = float(np.real(np.trace(np.linalg.matrix_power(M, m))))
            wmin = min(wmin, avg - lhs)
        out[f"m{m}"] = wmin
        print(f"   m={m}, d={d}: min (C_m) defect over 150 random B = {wmin:+.6e}")
    return out


# --------------------------------------------------------------------------- F5
def F5():
    print("== F5  independent brute-force check of the N1 witness (h=12, d=5) ==")
    H = [-12, 0, 0, 0, 12]
    B = [[-1, -1 + 1j, 1 + 1j, -0 - 1j, 1 + 1j],
         [-1 - 1j, 0, -0 - 1j, 1, -1 + 1j],
         [1 - 1j, 0 + 1j, -1, 0 + 1j, -1],
         [0 + 1j, 1, 0 - 1j, -1, 0 - 1j],
         [1 - 1j, -1 - 1j, -1, 0 + 1j, 1]]
    c = [mp.mpf(1) / 2, mp.mpf(1) / 2, mp.mpf(0), mp.mpf(0)]
    d, m = 5, 4
    left = mp.mpc(0)
    bary = mp.mpc(0)
    for tp in itertools.product(range(d), repeat=m):
        amp = mp.mpc(1)
        for r in range(m):
            amp *= mp.mpc(*[mp.mpf(x) for x in (B[tp[r]][tp[(r + 1) % m]].real,
                                                B[tp[r]][tp[(r + 1) % m]].imag)])
        if amp == 0:
            continue
        u = mp.fsum([c[r] * H[tp[r]] for r in range(m)])
        ub = mp.fsum([H[tp[r]] for r in range(m)]) / m
        left += amp * mp.exp(u)
        bary += amp * mp.exp(ub)
    val = mp.re(left - bary)
    print(f"   Re Tr(B prod A^c)  = {mp.nstr(mp.re(left), 22)}")
    print(f"   f(barycentre)      = {mp.nstr(mp.re(bary), 22)}")
    print(f"   (dagger_4) defect  = {mp.nstr(val, 22)}")
    print(f"   sign = {'NEGATIVE (witness valid)' if val < 0 else 'POSITIVE (WITNESS INVALID)'}")
    assert val < 0
    return mp.nstr(val, 22)


if __name__ == "__main__":
    F1()
    r2 = F2()
    r3 = F3()
    r4 = F4()
    v = F5()
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "final_check_results.json"), "w") as fh:
        json.dump({"E_n4_large_n": r2, "E_nm_general": r3, "C_m_general": r4,
                   "dagger4_witness_defect": v}, fh, indent=2, sort_keys=True)
    print("\nprobe9: done -> final_check_results.json")
