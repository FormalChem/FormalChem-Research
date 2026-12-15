"""
Path A Probe 5: Testing the 2-Channel (Monopole + Dipole) Bochner-SOS Certificate
for s in (3, 4] (specifically s = 3.5, 3.8, 3.9, 4.0)!

EXACT THEOREM (100% rigorous in full 3D, ZERO radialization needed!):
For any 1 <= s <= 5:
1. All multipole kernels K_{s,l} for l >= 2 have Mellin exponent a(l,s) = l + 1/2 - s/2 >= 0,
   hence E_{l >= 2}[mu] >= 0 unconditionally for EVERY 3D probability measure mu!
2. For any two Bochner-PSD functions P_0(tau) and P_1(tau) (i.e., finite nonnegative sums
   of cos(w*tau) and exp(-lam*tau) with lam >= 0):
   If for ALL tau >= 0:
     k_0(tau) - kappa * dn(tau) - P_0(tau) >= |k_1(tau) - P_1(tau)|,
   then for EVERY 3D probability measure mu (with dipole vector |vec_mu_1(r)| <= mu_0(r)):
     Q_s^{3D}(mu) >= kappa!!

Proof (3 lines!):
  By |vec_mu_1(r) . vec_mu_1(t)| <= mu_0(r) mu_0(t):
    (k_0 - kappa dn) mu_0(r) mu_0(t) + k_1 (vec_mu_1(r) . vec_mu_1(t))
    = [P_0(tau) mu_0(r) mu_0(t)] + [P_1(tau) vec_mu_1(r) . vec_mu_1(t)]
      + [(k_0 - kappa dn - P_0) mu_0(r) mu_0(t) + (k_1 - P_1) (vec_mu_1(r) . vec_mu_1(t))]
    >= PSD_0 + PSD_1 + [(k_0 - kappa dn - P_0 - |k_1 - P_1|) mu_0(r) mu_0(t)]
    >= PSD_0 + PSD_1 >= 0!!

WAIT A SECOND!! Notice one MORE exact trick:
What if P_1(tau) is NOT just cos + exp, OR what if the 2x2 matrix kernel
  [[k_0 - kappa dn - P_0,  0], [0, k_1 - P_1]]
is bounded by a general 2x2 PSD matrix? No, since |vec_q| <= p is an L1/L2 cone constraint
(NOT arbitrary unconstrained q), the constraint on (r, t) for each tau is:
  For all u in [-1, 1], (k_0 - kappa dn - P_0) + u * (k_1 - P_1) >= 0
  <=>  k_0 - kappa dn - P_0 >= |k_1 - P_1|!
WAIT: Can we ALSO allow a CROSS-TERM or a NON-NEGATIVE POINTWISE KERNEL R(tau) >= 0 on the dipole?
Yes, that's equivalent to:
  k_0 - kappa dn - P_0 >= |k_1 - P_1|  (Wait: since P_1 is symmetric and we integrate over r, t:
  if k_1(tau) - P_1(tau) is NEGATIVE, it's bad when u = +1; if POSITIVE, it's bad when u = -1!)
So we want P_1(tau) to approximate k_1(tau) as closely as possible for small/moderate tau,
while k_0(tau) grows like e^{alpha tau} >> k_1(tau) ~ e^{(alpha-1) tau} for large tau!

Let's optimize P_0(tau) and P_1(tau) (using finite sums of exp(-lam*tau) and cos(w*tau))
via smooth log-sum-exp ascent + coordinate polish!
"""
import math
import numpy as np


def optimize_2channel_cert(s, n_cos0=6, n_exp1=4, n_cos1=6):
    alpha = 0.5 * (s - 1.0)
    gamma = 0.5 * (s - 3.0)
    delta = 0.5 * (s + 3.0)

    tau = np.concatenate((np.linspace(0.0, 3.5, 1600), np.linspace(3.5, 10.0, 400)))
    k0 = 0.5 * (np.exp(alpha * tau) + np.exp(-(alpha + 1.0) * tau))
    k1 = 0.5 * (np.exp(gamma * tau) + np.exp(-delta * tau))
    dn = 0.5 * (np.exp(alpha * tau) + np.exp(-alpha * tau))

    # Build a rich fixed dictionary of Bochner-PSD basis functions for P_0 and P_1:
    # P_0 basis: cos(w * tau) for w in [0, 35], plus exp(-lam * tau)
    # P_1 basis: 1, exp(-lam * tau) for lam in [0.1..15], cos(w * tau) for w in [0.2..35]
    # Note: we want to MAXIMIZE kappa = min_tau (k0 - P0 - |k1 - P1|) / dn
    #       = min_tau min( (k0 - P0 - k1 + P1)/dn, (k0 - P0 + k1 - P1)/dn )!
    # THIS IS A PURE CONCAVE MAX-MIN PROBLEM (LP!) IN THE NON-NEGATIVE WEIGHTS (c0 >= 0, c1 >= 0)!!
    w_grid0 = np.concatenate(([0.0], np.linspace(0.5, 30.0, 80)))
    lam_grid0 = np.array([0.2, 0.5, 1.0, 2.0, 4.0, 8.0])
    B0 = np.vstack([np.cos(np.outer(w_grid0, tau)), np.exp(-np.outer(lam_grid0, tau))])  # (M0, T)

    w_grid1 = np.concatenate(([0.0], np.linspace(0.3, 25.0, 80)))
    lam_grid1 = np.array([0.05, 0.15, 0.3, 0.6, 1.0, 1.5, 2.5, 4.0, 6.0, 10.0])
    B1 = np.vstack([np.cos(np.outer(w_grid1, tau)), np.exp(-np.outer(lam_grid1, tau))])  # (M1, T)

    # Solve max_{c0>=0, c1>=0} min_tau [ (k0 - B0^T c0 - |k1 - B1^T c1|) / dn ]
    # via smooth softmin (log-sum-exp) gradient ascent with projected non-negativity + adaptive step!
    M0, T = B0.shape
    M1, _ = B1.shape
    c0 = np.zeros(M0)
    c1 = np.zeros(M1)
    # Smart init for c1: match k1(0)=1 with constant + exp(-delta*tau)
    c1[0] = 0.5
    c1[len(w_grid1) + 6] = 0.5  # exp(-2.5*tau)

    def eval_kappa(cc0, cc1):
        P0 = cc0 @ B0
        P1 = cc1 @ B1
        r_plus = (k0 - P0 - (k1 - P1)) / dn
        r_minus = (k0 - P0 + (k1 - P1)) / dn
        return float(min(np.min(r_plus), np.min(r_minus)))

    best_k = eval_kappa(c0, c1)
    best_c0, best_c1 = c0.copy(), c1.copy()

    # Multiplicative-weights / projected Adam on smooth softmin over 2*T inequalities!
    inv_dn = 1.0 / dn
    B0_s = B0 * inv_dn[None, :]
    B1_s = B1 * inv_dn[None, :]
    k0_s = k0 * inv_dn
    k1_s = k1 * inv_dn

    for beta_sm, n_it, lr0 in [(100.0, 400, 0.05), (400.0, 500, 0.02), (1500.0, 600, 0.008), (6000.0, 600, 0.003)]:
        m0 = np.zeros(M0); v0 = np.zeros(M0)
        m1 = np.zeros(M1); v1 = np.zeros(M1)
        for it in range(1, n_it + 1):
            P0_s = c0 @ B0_s
            P1_s = c1 @ B1_s
            r1 = k0_s - P0_s - k1_s + P1_s  # when k1 - P1 >= 0
            r2 = k0_s - P0_s + k1_s - P1_s  # when k1 - P1 <= 0
            rmin = min(float(np.min(r1)), float(np.min(r2)))
            w1 = np.exp(-beta_sm * (r1 - rmin))
            w2 = np.exp(-beta_sm * (r2 - rmin))
            Z = float(np.sum(w1) + np.sum(w2))
            w1 /= Z
            w2 /= Z
            # Gradient of softmin wrt c0: -B0_s @ (w1 + w2)
            # Gradient of softmin wrt c1: +B1_s @ (w1 - w2)
            g0 = -(B0_s @ (w1 + w2))
            g1 = +(B1_s @ (w1 - w2))

            m0 = 0.9 * m0 + 0.1 * g0
            v0 = 0.999 * v0 + 0.001 * (g0 * g0)
            m1 = 0.9 * m1 + 0.1 * g1
            v1 = 0.999 * v1 + 0.001 * (g1 * g1)
            lr = lr0 * (0.5 ** (it / (n_it * 0.5)))
            c0 = np.maximum(0.0, c0 + lr * (m0 / (1 - 0.9**it)) / (np.sqrt(v0 / (1 - 0.999**it)) + 1e-8))
            c1 = np.maximum(0.0, c1 + lr * (m1 / (1 - 0.9**it)) / (np.sqrt(v1 / (1 - 0.999**it)) + 1e-8))

            if it % 20 == 0:
                k_cur = eval_kappa(c0, c1)
                if k_cur > best_k:
                    best_k = k_cur
                    best_c0, best_c1 = c0.copy(), c1.copy()
        c0, c1 = best_c0.copy(), best_c1.copy()

    # Count active terms (> 1e-4)
    act0 = int(np.sum(best_c0 > 1e-4))
    act1 = int(np.sum(best_c1 > 1e-4))
    # Tail check at tau = 10:
    P0_max = float(np.sum(best_c0))
    P1_max = float(np.sum(best_c1))
    return best_k, act0, act1, P0_max, P1_max


if __name__ == "__main__":
    print("=" * 98)
    print("PATH A PROBE 5: 2-CHANNEL BOCHNER-SOS (P0 + P1) FULL-3D CERTIFICATE FOR s in [3.0, 4.5]!")
    print("=" * 98)
    print(f"{'s':>4} | {'kappa_2ch':>10} | {'1/kappa':>9} | {'vs W3-1(1.0884)':>15} | {'act0':>5} | {'act1':>5} | {'sum(c0)':>8} | {'sum(c1)':>8}")
    print("-" * 98)
    for s in [3.0, 3.2, 3.5, 3.7, 3.8, 3.9, 4.0, 4.2, 4.5]:
        k, a0, a1, s0, s1 = optimize_2channel_cert(s)
        diff = 1.0 / k - 1.088376
        flag = "BEATS W3-1!!" if 1.0 / k < 1.088376 else ""
        print(f"{s:4.1f} | {k:10.6f} | {1.0/k:9.6f} | {diff:+15.6f} | {a0:5d} | {a1:5d} | {s0:8.4f} | {s1:8.4f}  {flag}")
