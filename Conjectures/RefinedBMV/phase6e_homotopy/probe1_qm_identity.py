"""Phase 6E probe 1 - the B-eigenbasis identity for Q_m and its pointwise
zero-cancellation positivity.

Verifies, with zero-tolerance Q(i) arithmetic:
  (I1) combinatorial Q_m == trace-form (m/2) sum_k [2 Tr(D^2 B^m)-2 Tr(D B^k D B^{m-k})]
  (I2) combinatorial Q_m == eigenbasis (m/2) sum_k sum_{ab} |X_ab|^2
                                   (lam_a^k-lam_b^k)(lam_a^{m-k}-lam_b^{m-k})
       with B = U Lam U^* for an *exact rational* Cayley unitary U.
Then the pointwise positivity of every single eigenbasis term:
  (P-even) even m, arbitrary real lam  -> term >= 0
  (P-odd)  odd m,  lam >= 0 (PSD)      -> term >= 0 ; indefinite CAN be negative.
"""
import sys, json, random, itertools
sys.path.insert(0, ".")
from fractions import Fraction

import numpy as np
import common6e as C

OUT = {"identity_exact": [], "pointwise": {}, "global_opt": []}


def rand_D_q2(d, rng):
    return [C.Q2(Fraction(rng.randint(-5, 5)), 0) for _ in range(d)]


def rand_herm_q2(d, rng):
    B = [[None] * d for _ in range(d)]
    for i in range(d):
        B[i][i] = C.Q2(Fraction(rng.randint(-4, 4)), 0)
        for j in range(i + 1, d):
            z = C.Q2(Fraction(rng.randint(-4, 4)), Fraction(rng.randint(-4, 4)))
            B[i][j] = z
            B[j][i] = z.conj()
    return B


def rand_cayley(d, rng):
    S = [[C.Q2(0, 0) for _ in range(d)] for _ in range(d)]
    for i in range(d):
        S[i][i] = C.Q2(0, Fraction(rng.randint(-3, 3)))
        for j in range(i + 1, d):
            z = C.Q2(Fraction(rng.randint(-3, 3)), Fraction(rng.randint(-3, 3)))
            S[i][j] = z
            S[j][i] = C.Q2(-z.re, z.im)
    return C.rational_unitary(S)


def run_identity():
    rng = random.Random(12345)
    allok = True
    configs = [(2, [2, 3, 4]), (3, [2, 3, 4]), (4, [2, 3, 4]),
               (5, [2, 3]), (6, [2, 3])]
    for m, ds in configs:
        for d in ds:
            for trial in range(3):
                D = rand_D_q2(d, rng)
                B = rand_herm_q2(d, rng)
                lhs = C.qm_combinatorial(D, B, m)
                tf = C.qm_traceform(D, B, m)
                ok1 = (lhs == tf)
                # exact eigenbasis via rational Cayley unitary
                U = rand_cayley(d, rng)
                lam = [C.Q2(Fraction(rng.randint(-5, 5)), 0) for _ in range(d)]
                Lam = [[lam[i] if i == j else C.Q2(0) for j in range(d)]
                       for i in range(d)]
                Bc = C.qmat_mul(C.qmat_mul(U, Lam), C.qmat_dagger(U))
                Ud = C.qmat_dagger(U)
                Dm = [[D[i] if i == j else C.Q2(0) for j in range(d)]
                      for i in range(d)]
                X = C.qmat_mul(C.qmat_mul(Ud, Dm), U)
                lhs2 = C.qm_combinatorial(D, Bc, m)
                rhs2, _ = C.qm_eigenbasis_exact(X, lam, m)
                ok2 = (lhs2 == rhs2)
                allok &= ok1 and ok2
                if trial == 0:
                    OUT["identity_exact"].append(
                        {"m": m, "d": d, "combo_eq_trace": ok1,
                         "combo_eq_eigenbasis": ok2})
    # float cross-check for larger m
    rng2 = np.random.default_rng(7)
    float_ok = True
    for m in [7, 8]:
        d = 3
        Df = rng2.normal(size=d)
        Br = rng2.normal(size=(d, d)) + 1j * rng2.normal(size=(d, d))
        Bf = Br + Br.conj().T
        v1 = C.qm_float(Df, Bf, m)
        v2, _ = C.qm_eigenbasis_float(Df, Bf, m)
        rel = abs(v1 - v2) / (abs(v1) + 1e-30)
        float_ok &= rel < 1e-9
        OUT["identity_exact"].append(
            {"m": m, "d": d, "float_rel_err": float(rel)})
    OUT["identity_all_exact_ok"] = bool(allok)
    OUT["identity_float_ok"] = bool(float_ok)
    print("IDENTITY exact all-ok:", allok, " float ok:", float_ok, flush=True)


def run_pointwise():
    """Pointwise term T_ab(k) = (la^k-lb^k)(la^{m-k}-lb^{m-k})."""
    res = {}
    # dense scan
    for m in [2, 3, 4, 5, 6, 7, 8]:
        gpos = np.linspace(0, 6, 241)
        gall = np.linspace(-6, 6, 241)
        min_even_indef = np.inf   # even m, arbitrary real -> expect >=0
        min_odd_psd = np.inf      # odd m, lam>=0 -> expect >=0
        min_odd_indef = np.inf    # odd m, indefinite -> expect can be <0
        for k in range(1, m):
            LA, LB = np.meshgrid(gall, gall)
            term = (LA**k - LB**k) * (LA**(m - k) - LB**(m - k))
            if m % 2 == 0:
                min_even_indef = min(min_even_indef, float(term.min()))
            else:
                min_odd_indef = min(min_odd_indef, float(term.min()))
                LAp, LBp = np.meshgrid(gpos, gpos)
                tp = (LAp**k - LBp**k) * (LAp**(m - k) - LBp**(m - k))
                min_odd_psd = min(min_odd_psd, float(tp.min()))
        entry = {}
        if m % 2 == 0:
            entry["min_pointwise_term_arbitrary_real"] = min_even_indef
        else:
            entry["min_pointwise_term_PSD"] = min_odd_psd
            entry["min_pointwise_term_indefinite"] = min_odd_indef
        res[str(m)] = entry
    OUT["pointwise"] = res
    # explicit odd-m indefinite negative witness (k=1, m-k=2): term=(la-lb)^2(la+lb)
    la, lb = 1.0, -3.0  # la+lb<0
    w = (la - lb) * (la**2 - lb**2)
    OUT["odd_m_indefinite_negative_witness"] = {
        "m": 3, "k": 1, "lam_a": la, "lam_b": lb, "term": float(w)}
    print("POINTWISE term minima:", json.dumps(res, indent=0))
    print("odd-m indefinite witness term (m=3,k=1,la=1,lb=-3):", w)


def run_global_opt():
    """Adversarial min of normalised Q_m over (D,B): confirm no negative value.
    even m -> B Hermitian (indefinite allowed); odd m -> B PSD."""
    from scipy.optimize import minimize
    rng = np.random.default_rng(99)
    for m in [2, 3, 4, 5, 6]:
        for d in [3, 4, 5]:
            if d**m > 20000:
                continue
            psd = (m % 2 == 1)

            def obj(x):
                D = x[:d]
                D = D - D.mean()
                bx = x[d:]
                if psd:
                    B = C.psd_from_vec(bx, d)
                else:
                    B = C.herm_from_vec(bx, d)
                nrm = (np.linalg.norm(D)**2) * (np.linalg.norm(B, 'fro')**m) + 1e-300
                return float(C.qm_float_fast(D, B, m).real) / nrm

            best = np.inf
            for _ in range(12):
                x0 = rng.normal(size=d + d * d)
                r = minimize(obj, x0, method="Nelder-Mead",
                             options={"maxiter": 2500, "xatol": 1e-8,
                                      "fatol": 1e-12})
                best = min(best, r.fun)
            OUT["global_opt"].append(
                {"m": m, "d": d, "B": "psd" if psd else "herm",
                 "min_normalised_Qm": float(best)})
            print(f"  global-opt m={m} d={d} {'psd' if psd else 'herm'}: "
                  f"min Qm/norm = {best:.3e}", flush=True)


if __name__ == "__main__":
    run_identity()
    run_pointwise()
    run_global_opt()
    with open("out/probe1_qm_identity.json", "w") as f:
        json.dump(OUT, f, indent=2)
    print("wrote out/probe1_qm_identity.json")
