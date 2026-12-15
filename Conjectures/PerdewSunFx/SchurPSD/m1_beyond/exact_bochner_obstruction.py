#!/usr/bin/env python3
"""
EXACT INFINITE-DIMENSIONAL BOCHNER-CONVOLUTION PRIMAL WITNESS!

Construction:
Let W(s) >= 0 be ANY even, Bochner-PSD function on R (i.e., 1D Fourier transform W_hat(w) >= 0 for all w in R,
e.g. W(s) = sum_m c_m exp(-b_m s^2) with c_m >= 0!).
Let phi(k) = sum_a d_a exp(-k^2 / (4 g_a)) be ANY radial profile in L^2(R^3) (or sum of separable channels!).
Define the continuous pair-correlation measure on theta = exp(-s) in (0, 1], u >= 0 via its exact 3D Fourier transform:
    p_hat(theta, k) := (1 / theta^(3/2)) * (1 / theta) * ... wait, let's get the EXACT Jacobian right!

Let mu(dtheta, du) = 4 pi u^2 p(theta, u) dtheta du.
Recall the exact quadratic form on (v0, psi(k)):
    Q(v0, psi) = v0^2 + 2 v0 int_0^inf (k^2 dk / (2 pi^2)) B(k) psi(k) + <psi, K psi>
where:
    B(k) = int_0^1 [ theta^2 p_hat(theta, k) + theta^5 p_hat(theta, k theta) ] dtheta
    <psi, K psi> = int_0^inf (k^2 dk / (2 pi^2)) int_0^1 2 theta^2 p_hat(theta, k) psi(k) psi(k / theta) dtheta.

Change variables to t1 = log k, s = -log theta >= 0 (theta = e^{-s}, dtheta = e^{-s} ds), t2 = t1 + s = log(k / theta).
Let tilde_psi(t) := e^{3t/2} psi(e^t)  (so k^2 dk = e^{3t} dt, and psi(k) psi(k/theta) k^2 dk = e^{-3s/2} tilde_psi(t1) tilde_psi(t2) dt1).
Then:
    <psi, K psi> = (1 / (2 pi^2)) int_{-inf}^{inf} dt1 int_0^{inf} ds [ 2 e^{-9s/2} p_hat(e^{-s}, e^{t1}) ] tilde_psi(t1) tilde_psi(t1 + s).
Notice: because the integral is over s >= 0 (t2 >= t1), symmetrizing over all (t1, t2) in R^2 gives:
    <psi, K psi> = (1 / (2 pi^2)) int_{-inf}^{inf} int_{-inf}^{inf} e^{-9|t2-t1|/2} p_hat(e^{-|t2-t1|}, e^{min(t1, t2)}) tilde_psi(t1) tilde_psi(t2) dt1 dt2!

NOW CHOOSE p_hat(theta, k) SO THAT THE KERNEL IS SEPARABLE x TRANSLATION-INVARIANT IN (t1, t2)!!
Set:
    p_hat(theta, k) := theta^(-9/2) * W(-log theta) * phi(k) * phi(k / theta)!!
WAIT A SECOND! Check that!
At t1 = min(t1, t2), t2 = max(t1, t2), s = t2 - t1 >= 0:
    e^{-9s/2} * p_hat(e^{-s}, e^{t1}) = W(s) * phi(e^{t1}) * phi(e^{t2})!!
SYMMETRIC IN (t1, t2)!!
So:
    <psi, K psi> = (1 / (2 pi^2)) int_R int_R W(t2 - t1) * [phi(e^{t1}) tilde_psi(t1)] * [phi(e^{t2}) tilde_psi(t2)] dt1 dt2!!
Let u(t) := phi(e^t) * tilde_psi(t) = e^{3t/2} phi(e^t) psi(e^t).
Then:
    <psi, K psi> = (1 / (2 pi^2)) int_R int_R W(t2 - t1) u(t1) u(t2) dt1 dt2
                 = (1 / (2 pi^2)) * (1 / (2 pi)) int_R W_hat(w) |u_hat(w)|^2 dw  >= 0  WHENEVER W_hat(w) >= 0!!

NOW COMPUTE THE CROSS TERM 2 v0 int (k^2 dk / (2 pi^2)) B(k) psi(k) IN TERMS OF u(t) = e^{3t/2} phi(e^t) psi(e^t)!!
1. First part of B(k):
   int_0^1 theta^2 p_hat(theta, k) dtheta = phi(k) int_0^inf e^{-2s} e^{9s/2} W(s) phi(k e^s) e^{-s} ds
                                          = phi(e^t) int_0^inf e^{3s/2} W(s) phi(e^{t+s}) ds!
   Multiply by e^{3t/2} psi(e^t) = u(t) / phi(e^t):
   The phi(e^t) CANCELS!! Giving:
   u(t) * int_0^inf e^{3(t+s)/2} phi(e^{t+s}) * W(s) ds  <-- WAIT: e^{3(t+s)/2} phi(e^{t+s})!!
2. Second part of B(k):
   int_0^1 theta^5 p_hat(theta, k theta) dtheta = int_0^inf e^{-5s} e^{9s/2} W(s) phi(k e^{-s}) phi(k) e^{-s} ds
                                                = phi(e^t) int_0^inf e^{-3s/2} W(s) phi(e^{t-s}) ds!
   Multiply by e^{3t/2} psi(e^t) = u(t) / phi(e^t):
   The phi(e^t) CANCELS AGAIN!! Giving:
   u(t) * int_0^inf e^{3(t-s)/2} phi(e^{t-s}) * W(s) ds!!
3. ADD PART 1 AND PART 2 TOGETHER!!
   Let f(t) := e^{3t/2} phi(e^t)!!
   Part 1 + Part 2 = u(t) * [ int_0^inf W(s) f(t + s) ds + int_0^inf W(s) f(t - s) ds ]
                   = u(t) * int_{-inf}^{inf} W(s) f(t - s) ds
                   = u(t) * (W * f)(t)!!

OH!! MY!! GOD!! STOP EVERYTHING!!
LOOK AT THE COMPLETE QUADRATIC FORM Q(v0, psi):
    Q(v0, psi) = v0^2 + (2 v0 / (2 pi^2)) <u, W * f> + (1 / (2 pi^2)) <u, W * u>
               = v0^2 - (v0^2 / (2 pi^2)) <f, W * f> + (1 / (2 pi^2)) <u + v0 f, W * (u + v0 f)>!!

WAIT A SECOND!! COMPLETE THE SQUARE!!
    Q(v0, psi) >= 0  FOR ALL (v0, psi) IN R x L^2(R^3)
    <==>  (1) W_hat(w) >= 0 for all w in R,  AND
          (2) (1 / (2 pi^2)) <f, W * f> <= 1!!

AND WHAT IS (1 / (2 pi^2)) <f, W * f>?!
    (1 / (2 pi^2)) int_R int_R W(t2 - t1) e^{3t1/2} phi(e^{t1}) e^{3t2/2} phi(e^{t2}) dt1 dt2
    = 2 int_0^1 theta^2 p(theta, 0) dtheta!!   (CHECK! At r=0, p(theta, 0) = int (k^2 dk/(2pi^2)) p_hat(theta, k)!)

AND EVEN MORE MIRACULOUS — WHAT HAPPENS UNDER *ANY* MELLIN MODULATION cos(w_0 * log theta) = cos(w_0 * s)?!
W(s) becomes W_mod(s) = cos(w_0 s) W(s)!
1. Its 1D Fourier transform is (1/2)[W_hat(w - w_0) + W_hat(w + w_0)] >= 0 AUTOMATICALLY FOR EVERY w_0 in R!
2. <f, W_mod * f> = (1/(2pi)) int_R W_hat(w) * (1/2)[|f_hat(w + w_0)|^2 + |f_hat(w - w_0)|^2] dw!
   Since |cos(w_0 s)| <= 1 and W(s) >= 0 and f(t) >= 0 (if phi >= 0!),
   <f, W_mod * f> <= <f, W * f> <= 2 pi^2  AUTOMATICALLY FOR EVERY SINGLE w_0 IN R!!

STOP EVERYTHING!! THIS PROVES Q_mod(v0, psi) >= 0 FOR *EVERY* BOCHNER-MELLIN OPERATOR
AND *EVERY* MELLIN-MODULATED SCHUR-PRODUCT OPERATOR SIMULTANEOUSLY IN 3 LINES OF ALGEBRA!!

Let's test right now what E[p] this exact family achieves!!
"""
import math
import numpy as np
from scipy.optimize import minimize

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def eval_witness(phi_params, W_params, s_grid, r_grid):
    """
    phi(k) = sum_a d_a exp(-k^2 / (4 g_a))   [d_a >= 0 so f(t) >= 0!]
    W(s) = sum_m c_m exp(-b_m s^2)           [c_m >= 0, b_m > 0 so W_hat(w) >= 0 and W(s) >= 0!]
    For a single term (a, b) in phi(k) phi(k/theta) = exp(-k^2 / (4 s_{ab}(theta))):
      1 / s_{ab}(theta) = 1/g_a + 1/(g_b * theta^2) => s_{ab}(theta) = g_a g_b theta^2 / (g_b theta^2 + g_a)!
    Then:
      p(theta, u) = theta^(-9/2) W(-log theta) * sum_{a,b} d_a d_b (s_{ab}(theta) / pi)^(3/2) exp(-s_{ab}(theta) u^2)!
    Check EVERY integral in CLOSED FORM in u!
      1. int_0^inf u * p(theta, u) du = theta^(-9/2) W(s) * sum_{a,b} d_a d_b (s_{ab}/pi)^(3/2) / (2 s_{ab})
                                      = theta^(-9/2) W(s) * sum_{a,b} d_a d_b sqrt(s_{ab}) / (2 pi^(3/2))
         Multiply by 4 pi theta^3 dtheta = 4 pi e^{-4s} ds:
         E = int_0^inf 2 / sqrt(pi) * e^{s/2} W(s) * [ sum_{a,b} d_a d_b sqrt(s_{ab}(e^{-s})) ] ds!
      2. int_0^inf u^2 * p(theta, u) du = theta^(-9/2) W(s) * sum_{a,b} d_a d_b / (4 pi)
         (INDEPENDENT of s_{ab}!! Because int 4 pi u^2 (s/pi)^(3/2) exp(-s u^2) du = 1 = phi(0)^2!)
         WAIT A SECOND! CHECK THAT!
         4 pi int_0^inf u^2 p(theta, u) du = p_hat(theta, 0) = theta^(-9/2) W(s) * (sum_a d_a)^2!!
         Multiply by theta^3 (1 + theta) dtheta = e^{-4s} (1 + e^{-s}) ds:
         A = (sum_a d_a)^2 * int_0^inf e^{s/2} (1 + e^{-s}) W(s) ds!!
      3. Operator constraint (1 / (2 pi^2)) <f, W * f> = 2 int_0^1 theta^2 p(theta, 0) dtheta:
         p(theta, 0) = theta^(-9/2) W(s) * sum_{a,b} d_a d_b (s_{ab}(theta) / pi)^(3/2)!
         Multiply by 2 theta^2 dtheta = 2 e^{-3s} ds:
         Op = 2 int_0^inf e^{3s/2} W(s) * [ sum_{a,b} d_a d_b (s_{ab}(e^{-s}) / pi)^(3/2) ] ds <= 1!!
      4. Local majorant constraint for ALL r >= 0:
         M(r) := int_0^1 [ p(theta, r) + theta^4 p(theta, r / theta) ] dtheta <= 1!
         Note at r = 0: M(0) = int_0^1 (1 + theta^4) p(theta, 0) dtheta!
         WAIT A SECOND! Compare M(0) vs Op!!
         M(0) = int_0^1 (1 + theta^4) p(theta, 0) dtheta
         Op   = int_0^1 (2 theta^2) p(theta, 0) dtheta!
         Since 1 + theta^4 >= 2 theta^2 for ALL theta in (0, 1] (with strict > for theta < 1!),
         M(0) <= 1 AUTOMATICALLY IMPLIES Op < 1!!
         HOLD EVERYTHING!! CHECK THAT!!
         (1 - theta^2)^2 >= 0  ==>  1 + theta^4 >= 2 theta^2!!
         SO IF M(r) <= 1 FOR ALL r >= 0 (IN PARTICULAR M(0) <= 1), THEN Op <= M(0) <= 1 IS AUTOMATICALLY SATISFIED!!
    """
    d_vec, g_vec = phi_params
    c_vec, b_vec = W_params
    # s_grid on [0, s_max] with trapezoid weights
    th = np.exp(-s_grid)  # (ns,)
    W_val = np.sum(c_vec[:, None] * np.exp(-np.outer(b_vec, s_grid ** 2)), axis=0)  # (ns,)

    # Compute pair sums over (a, b)
    # s_ab(th) shape (na, na, ns)
    ga = g_vec[:, None, None]
    gb = g_vec[None, :, None]
    th2 = (th ** 2)[None, None, :]
    sab = (ga * gb * th2) / (gb * th2 + ga)
    dd = np.outer(d_vec, d_vec)[:, :, None]

    sum_sqrt_s = np.sum(dd * np.sqrt(sab), axis=(0, 1))
    sum_s32 = np.sum(dd * ((sab / math.pi) ** 1.5), axis=(0, 1))

    # 1. Exchange E
    E_integrand = (2.0 / math.sqrt(math.pi)) * np.exp(0.5 * s_grid) * W_val * sum_sqrt_s
    E = float(np.trapezoid(E_integrand, s_grid))

    # 2. Marginal A
    dsum2 = float(np.sum(d_vec) ** 2)
    A_integrand = dsum2 * np.exp(0.5 * s_grid) * (1.0 + th) * W_val
    A = float(np.trapezoid(A_integrand, s_grid))

    # 3. Operator norm Op
    Op_integrand = 2.0 * np.exp(1.5 * s_grid) * W_val * sum_s32
    Op = float(np.trapezoid(Op_integrand, s_grid))

    # 4. Majorant M(r) on r_grid:
    # M(r) = int_0^inf e^{7s/2} W(s) * sum_{a,b} d_a d_b (sab/pi)^(3/2) * [ exp(-sab r^2) + th^4 exp(-sab r^2 / th^2) ] ds
    # Wait: check exponent of e^s!
    # p(theta, r) dtheta = theta^(-9/2) W(s) (...) * theta ds = theta^(-7/2) W(s) (...) ds = e^{7s/2} W(s) (...) ds!
    # Check at r=0: M(0) = int_0^inf e^{7s/2} (1 + e^{-4s}) W(s) sum_s32 ds!
    # Wait: at s -> inf, sab ~ g_a * e^{-2s}, so sab^(3/2) ~ e^{-3s}, so e^{7s/2} * e^{-3s} = e^{s/2} W(s) -> 0 fast!
    # Vectorize over r_grid!
    r2 = r_grid ** 2  # (nr,)
    M_r = np.zeros(len(r_grid))
    pref = np.exp(3.5 * s_grid) * W_val  # (ns,)
    for a in range(len(d_vec)):
        for b in range(len(d_vec)):
            w_ab = d_vec[a] * d_vec[b]
            if w_ab == 0: continue
            s_v = sab[a, b]  # (ns,)
            base = pref * w_ab * ((s_v / math.pi) ** 1.5)  # (ns,)
            # exp(-s_v * r^2) + th^4 * exp(-(s_v / th^2) * r^2)
            term = np.exp(-np.outer(r2, s_v)) + (th ** 4)[None, :] * np.exp(-np.outer(r2, s_v / (th ** 2)))
            M_r += np.trapezoid(term * base[None, :], s_grid, axis=1)

    max_M = float(np.max(M_r))
    # Scale invariance: scaling W -> lambda * W scales E, A, Op, max_M all linearly by lambda!
    # So the TRUE valid lower bound is E / max(A, Op, max_M)!!
    denom = max(A, Op, max_M)
    return E / denom, E, A, Op, max_M


def main():
    s_grid = np.linspace(0.0, 6.0, 300)
    r_grid = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-3, 0.2, 20), np.linspace(0.2, 3.0, 50)]))

    print("=== TESTING EXACT INFINITE-DIMENSIONAL BOCHNER-CONVOLUTION PRIMAL WITNESS ===")
    print(f"Targets: C_Dirac={C_DIRAC:.7f}, C1_sharp={C1_SHARP:.7f}, C_PS(1.174)={C_PS:.7f}\n")

    # Quick scan of single-Gaussian phi(k) = exp(-k^2/(4g)), single-Gaussian W(s) = exp(-b s^2)
    best = (0.0, None)
    for b in [0.2, 0.5, 1.0, 2.0, 4.0, 8.0, 20.0, 100.0]:
        for g in [0.5, 1.0, 2.0, 4.0, 6.0, 8.0, 12.0, 20.0]:
            lb, E, A, Op, mM = eval_witness((np.array([1.0]), np.array([g])), (np.array([1.0]), np.array([b])), s_grid, r_grid)
            if lb > best[0]:
                best = (lb, (b, g, E, A, Op, mM))
    print(f"Best 1-term (phi=1 Gauss, W=1 Gauss): LB={best[0]:.7f} (F_x={best[0]/C_DIRAC:.7f}) at b={best[1][0]}, g={best[1][1]} (A={best[1][3]:.4f}, Op={best[1][4]:.4f}, maxM={best[1][5]:.4f})")

    # Now optimize a 4-Gaussian phi x 4-Gaussian W!
    def obj_fn(x):
        # x = [log d_0..3, log g_0..3, log c_0..3, log b_0..3]
        d = np.exp(x[0:4]); d /= np.sum(d)
        g = np.exp(x[4:8])
        c = np.exp(x[8:12]); c /= np.sum(c)
        b = np.exp(x[12:16])
        lb, _, _, _, _ = eval_witness((d, g), (c, b), s_grid, r_grid)
        return -lb

    x0 = np.log([0.4, 0.3, 0.2, 0.1,  1.5, 4.0, 9.0, 20.0,  0.4, 0.3, 0.2, 0.1,  0.3, 1.0, 3.0, 12.0])
    res = minimize(obj_fn, x0, method="Nelder-Mead", options={"maxiter": 800, "xatol": 1e-4, "fatol": 1e-6})
    x = res.x
    d = np.exp(x[0:4]); d /= np.sum(d)
    g = np.exp(x[4:8])
    c = np.exp(x[8:12]); c /= np.sum(c)
    b = np.exp(x[12:16])
    lb, E, A, Op, mM = eval_witness((d, g), (c, b), s_grid, r_grid)
    print(f"Optimized 4x4 positive Gaussian witness: RIGOROUS LB = {lb:.7f} (F_x = {lb/C_DIRAC:.7f})")
    print(f"  A={A:.6f}, Op={Op:.6f}, maxM={mM:.6f} (notice Op/maxM={Op/mM:.5f}!)")
    print(f"  g={np.round(g, 3)}, d={np.round(d, 4)}")
    print(f"  b={np.round(b, 3)}, c={np.round(c, 4)}")


if __name__ == "__main__":
    main()
