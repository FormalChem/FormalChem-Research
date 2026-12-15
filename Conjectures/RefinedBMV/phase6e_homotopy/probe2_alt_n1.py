"""Phase 6E probe 2 - the n=1 anchor is Araki-Lieb-Thirring (ALT), and the
even-m indefinite extension.

Facts under test:
  (W1) wordAvg(1,m,A,B) = Tr(A B^m)   [exact Q(i)]
  (E_{1,m}) PSD:  Tr((A^{1/m}B)^m) <= Tr(A B^m), A,B >=0   [= classic ALT, p=m]
  (E_{1,m}) even-m indefinite:  Re Tr((A^{1/m}B)^m) <= Tr(A B^m), B Hermitian
  Proof-chain links (adversarial, want all to hold):
     (L1) sum|mu_i|^m <= sum sigma_i^m          (Weyl log-majorisation)  [always]
     (L2) Tr((B Y B)^{m/2}) = Tr((|B| Y |B|)^{m/2})   (sign operator)    [always]
     (L3) Tr((|B| Y |B|)^p) <= Tr(Y^p (B^2)^p)   (ALT, p=m/2)            [always]
  and the literal task chain:
     (T1) |Tr((X B)^m)| <= Tr((X |B|)^m)  for X PSD, B Hermitian (?)
"""
import sys, json
sys.path.insert(0, ".")
from fractions import Fraction
import numpy as np
from scipy.linalg import sqrtm, fractional_matrix_power
import common6e as C

OUT = {}
RNG = np.random.default_rng(2024)


def rand_psd(d, rng):
    L = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    return L @ L.conj().T


def rand_herm(d, rng):
    M = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    return M + M.conj().T


def absmat(B):
    w, V = np.linalg.eigh(B)
    return V @ np.diag(np.abs(w)) @ V.conj().T


def mpow(M, p):
    return fractional_matrix_power(M, p)


def verify_W1_exact():
    """wordAvg(1,m,A,B) = Tr(A B^m) exactly for rational diagonal A, Q(i) B."""
    rng = np.random.default_rng(1)
    ok = True
    import random
    rr = random.Random(5)
    for m in [2, 3, 4, 5, 6]:
        d = 3
        a = [C.Q2(Fraction(rr.randint(1, 5)), 0) for _ in range(d)]
        B = [[None] * d for _ in range(d)]
        for i in range(d):
            B[i][i] = C.Q2(Fraction(rr.randint(-3, 3)), 0)
            for j in range(i + 1, d):
                z = C.Q2(Fraction(rr.randint(-3, 3)), Fraction(rr.randint(-3, 3)))
                B[i][j] = z; B[j][i] = z.conj()
        # wordAvg(1,m): C(m,m-1)^{-1} sum over single-A placements = Tr(A B^m)
        Amat = [[a[i] if i == j else C.Q2(0) for j in range(d)] for i in range(d)]
        Bpow = C.qmat_pow(B, m)
        rhs = C.qmat_trace(C.qmat_mul(Amat, Bpow))
        # LHS brute: average of Re Tr(B A^{c1} ... B A^{cm}), |c|=1
        from itertools import product
        acc = C.Q2(0); cnt = 0
        for c in C.compositions(1, m):
            word = None
            for r in range(m):
                Ar = C.qmat_pow(Amat, c[r])
                blk = C.qmat_mul(B, Ar)
                word = blk if word is None else C.qmat_mul(word, blk)
            acc = acc + C.qmat_trace(word); cnt += 1
        lhs = acc / C.Q2(cnt)
        ok &= (lhs == rhs)
    OUT["W1_wordavg1_eq_TrABm_exact"] = bool(ok)
    print("W1 wordAvg(1,m)=Tr(A B^m) exact:", ok, flush=True)


def defect_E1m(A, B, m):
    """Tr(A B^m) - Re Tr((A^{1/m} B)^m)."""
    Anm = mpow(A, 1.0 / m)
    M = Anm @ B
    tgt = np.trace(np.linalg.matrix_power(M, m)).real
    lhs = np.trace(A @ np.linalg.matrix_power(B, m)).real
    return float(lhs - tgt), float(lhs), float(tgt)


def adversarial_E1m():
    from scipy.optimize import minimize
    res = []
    for m in [2, 3, 4, 5, 6]:
        for mode in (["psd", "herm"] if m % 2 == 0 else ["psd"]):
            for d in [3, 4]:
                def obj(x):
                    A = C.psd_from_vec(x[:d * d], d) + 1e-6 * np.eye(d)
                    if mode == "psd":
                        B = C.psd_from_vec(x[d * d:], d)
                    else:
                        B = C.herm_from_vec(x[d * d:], d)
                    nb = np.linalg.norm(B, 'fro')
                    na = np.linalg.norm(A, 'fro')
                    if nb < 1e-9 or na < 1e-9:
                        return 1.0
                    dd, _, _ = defect_E1m(A / na, B / nb, m)
                    return dd
                best = np.inf; bx = None
                for _ in range(15):
                    x0 = RNG.normal(size=2 * d * d)
                    r = minimize(obj, x0, method="Nelder-Mead",
                                 options={"maxiter": 3000, "fatol": 1e-12,
                                          "xatol": 1e-8})
                    if r.fun < best:
                        best = r.fun
                res.append({"m": m, "mode": mode, "d": d,
                            "min_defect_normalised": float(best)})
                print(f"  E1m m={m} {mode} d={d}: min defect = {best:.3e}",
                      flush=True)
    OUT["E1m_adversarial"] = res


def verify_chain_links():
    """Numerically confirm (L1),(L2),(L3),(T1) over random inputs."""
    stats = {"L1_min_slack": np.inf, "L2_max_err": 0.0,
             "L3_min_slack": np.inf, "T1_min_slack": np.inf,
             "T1_holds": True}
    for _ in range(400):
        d = int(RNG.integers(2, 6))
        m = int(RNG.choice([2, 4, 6]))
        A = rand_psd(d, RNG)
        B = rand_herm(d, RNG)
        X = mpow(A, 1.0 / m)            # X PSD
        absB = absmat(B)
        # (L1): sum|mu|^m <= sum sigma^m  for C = X B
        Cc = X @ B
        mu = np.linalg.eigvals(Cc)
        sig = np.linalg.svd(Cc, compute_uv=False)
        l1 = float(np.sum(sig**m) - np.sum(np.abs(mu)**m))
        stats["L1_min_slack"] = min(stats["L1_min_slack"], l1)
        # (L2): Tr((B Y B)^{m/2}) == Tr((|B| Y |B|)^{m/2}), Y = X^2 = A^{2/m}
        Y = X @ X
        p = m // 2
        lhs = np.trace(np.linalg.matrix_power(B @ Y @ B, p)).real
        rhs = np.trace(np.linalg.matrix_power(absB @ Y @ absB, p)).real
        stats["L2_max_err"] = max(stats["L2_max_err"],
                                  abs(lhs - rhs) / (abs(lhs) + 1e-12))
        # (L3): Tr((|B| Y |B|)^p) <= Tr(Y^p (B^2)^p)
        l3 = float(np.trace(np.linalg.matrix_power(Y, p)
                            @ np.linalg.matrix_power(B @ B, p)).real - rhs)
        stats["L3_min_slack"] = min(stats["L3_min_slack"], l3)
        # (T1): |Tr((X B)^m)| <= Tr((X |B|)^m)
        t_lhs = abs(np.trace(np.linalg.matrix_power(X @ B, m)))
        t_rhs = np.trace(np.linalg.matrix_power(X @ absB, m)).real
        slack = float(t_rhs - t_lhs)
        stats["T1_min_slack"] = min(stats["T1_min_slack"], slack)
        if slack < -1e-7 * (abs(t_rhs) + 1):
            stats["T1_holds"] = False
    for k in stats:
        if isinstance(stats[k], (np.floating, float)):
            stats[k] = float(stats[k])
    OUT["chain_links"] = stats
    print("CHAIN links:", json.dumps(stats, indent=0), flush=True)


if __name__ == "__main__":
    verify_W1_exact()
    verify_chain_links()
    adversarial_E1m()
    with open("out/probe2_alt_n1.json", "w") as f:
        json.dump(OUT, f, indent=2)
    print("wrote out/probe2_alt_n1.json", flush=True)
