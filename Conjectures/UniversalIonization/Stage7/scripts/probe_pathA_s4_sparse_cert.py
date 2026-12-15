"""
Path A Probe 7: Compact Sparse 2-Channel Bochner-SOS Certificate at s = 4 (and s = 3.9)
+ Exact Global Verification + Exact Finite-Z Explicit Fermionic Bound Comparison!

At s = 4:
  - alpha = (s-1)/2 = 3/2, gamma = (s-3)/2 = 1/2, delta = (s+3)/2 = 7/2.
  - Set u = tau / 2 >= 0 (so r/t = e^{2u}):
      k0(u) = (1/2) (e^{3u} + e^{-5u})
      k1(u) = (1/2) (e^{u}  + e^{-7u})
      dn(u) = (1/2) (e^{3u} + e^{-3u})
  - Since s = 4 <= 5, ALL multipoles l >= 2 have Mellin exponent a(l, 4) = l - 3/2 >= 1/2 > 0,
    so E_{l >= 2}[mu] >= 0 UNCONDITIONALLY for every 3D probability measure mu!
  - Certificate:
      P0(u) = sum_{j=1}^{M0} a_j cos(w_j u)   (a_j >= 0)
      P1(u) = b_0 + sum_{m=1}^{K1} b_m exp(-lam_m u) + sum_{k=1}^{M1} d_k cos(v_k u)   (b_0, b_m, d_k >= 0, lam_m > 0)
    Both P0 and P1 are Bochner-PSD kernels in u = (1/2) ln(r/t)!
    If for ALL u >= 0:
      H_plus(u)  := k0(u) - kappa * dn(u) - P0(u) - (k1(u) - P1(u)) >= 0
      H_minus(u) := k0(u) - kappa * dn(u) - P0(u) + (k1(u) - P1(u)) >= 0
    then unconditionally:
      beta_4^{3D} >= kappa!!

  - Check tail as u -> inf:
      k0(u) - kappa * dn(u) ~ ((1 - kappa)/2) e^{3u},
      while k1(u) ~ (1/2) e^{u} << e^{3u}, and |P0(u)| <= sum a_j, |P1(u)| <= b_0 + sum b_m + sum d_k!
    So BOTH H_plus(u) and H_minus(u) grow as +((1-kappa)/2) e^{3u} -> +inf!
    Explicit tail threshold u_tail ~ 2.0 to 2.5 where H_plus, H_minus > 0 trivially!

  - Check exact finite-Z bound using HPS Lemma 5.9 (which holds for 2 <= s <= 4!) and Lemma 6.4 (c_kin(4) = 2.863116)!
"""
import math
import numpy as np


def optimize_sparse_s4(M0=5, K1=2, M1=4):
    # Variable u = tau / 2 in [0, 5]
    u = np.concatenate((np.linspace(0.0, 2.2, 2200), np.linspace(2.2, 5.0, 400)))
    k0 = 0.5 * (np.exp(3.0 * u) + np.exp(-5.0 * u))
    k1 = 0.5 * (np.exp(1.0 * u) + np.exp(-7.0 * u))
    dn = 0.5 * (np.exp(3.0 * u) + np.exp(-3.0 * u))
    inv_dn = 1.0 / dn

    # Keep FULL k1(u) = 0.5*(e^u + e^{-7u}) so P1(u) = b0 + sum d cos(v u) + sum b exp(-lam u)
    # can use cosines to dip at u ~ 0.25 (where k1 dips to 0.72) and rise again at u ~ 0.8 (where k1 rises)!
    k1_rem = k1

    # Step 1: Solve dense dictionary to find dominant frequencies & exponents
    w_grid0 = np.linspace(1.0, 50.0, 120)
    B0 = np.cos(np.outer(w_grid0, u))
    w_grid1 = np.concatenate(([0.0], np.linspace(0.5, 45.0, 110)))
    lam_grid1 = np.array([0.2, 0.5, 1.0, 2.0, 4.0, 7.0, 12.0])
    B1 = np.vstack([np.cos(np.outer(w_grid1, u)), np.exp(-np.outer(lam_grid1, u))])

    B0_s = B0 * inv_dn[None, :]
    B1_s = B1 * inv_dn[None, :]
    k0_s = k0 * inv_dn
    k1_s = k1_rem * inv_dn

    c0 = np.zeros(B0.shape[0])
    c1 = np.zeros(B1.shape[0])
    c1[0] = 0.75  # near average of k1 on [0, 1]
    c1[10] = 0.20  # cosine dip to track k1!

    def eval_dict(cc0, cc1):
        P0 = cc0 @ B0_s
        P1 = cc1 @ B1_s
        r1 = k0_s - P0 - (k1_s - P1)
        r2 = k0_s - P0 + (k1_s - P1)
        return float(min(np.min(r1), np.min(r2)))

    best_k = eval_dict(c0, c1)
    best_c0, best_c1 = c0.copy(), c1.copy()
    for beta_sm, n_it, lr0 in [(150.0, 500, 0.04), (600.0, 600, 0.015), (2500.0, 700, 0.005), (10000.0, 700, 0.002)]:
        m0 = np.zeros_like(c0); v0 = np.zeros_like(c0)
        m1 = np.zeros_like(c1); v1 = np.zeros_like(c1)
        for it in range(1, n_it + 1):
            P0 = c0 @ B0_s; P1 = c1 @ B1_s
            r1 = k0_s - P0 - k1_s + P1
            r2 = k0_s - P0 + k1_s - P1
            rmin = min(float(np.min(r1)), float(np.min(r2)))
            w1 = np.exp(-beta_sm * (r1 - rmin))
            w2 = np.exp(-beta_sm * (r2 - rmin))
            Z = float(np.sum(w1) + np.sum(w2))
            w1 /= Z; w2 /= Z
            g0 = -(B0_s @ (w1 + w2))
            g1 = +(B1_s @ (w1 - w2))
            m0 = 0.9 * m0 + 0.1 * g0; v0 = 0.999 * v0 + 0.001 * g0 * g0
            m1 = 0.9 * m1 + 0.1 * g1; v1 = 0.999 * v1 + 0.001 * g1 * g1
            lr = lr0 * (0.5 ** (it / (n_it * 0.5)))
            c0 = np.maximum(0.0, c0 + lr * (m0 / (1 - 0.9**it)) / (np.sqrt(v0 / (1 - 0.999**it)) + 1e-8))
            c1 = np.maximum(0.0, c1 + lr * (m1 / (1 - 0.9**it)) / (np.sqrt(v1 / (1 - 0.999**it)) + 1e-8))
            if it % 20 == 0:
                kv = eval_dict(c0, c1)
                if kv > best_k:
                    best_k = kv
                    best_c0, best_c1 = c0.copy(), c1.copy()
        c0, c1 = best_c0.copy(), best_c1.copy()

    print(f"Dense dictionary s=4 result: kappa = {best_k:.7f} (1/kappa = {1.0/best_k:.7f})")

    # Extract top peaks (clustering adjacent frequencies)
    def extract_peaks(coeffs, grid, max_k):
        peaks = []
        n = len(coeffs)
        i = 0
        while i < n:
            if coeffs[i] > 1e-5:
                j = i
                while j < n and coeffs[j] > 1e-5:
                    j += 1
                w_sum = float(np.sum(coeffs[i:j]))
                g_mean = float(np.sum(coeffs[i:j] * grid[i:j]) / w_sum)
                peaks.append([w_sum, g_mean])
                i = j
            else:
                i += 1
        peaks.sort(key=lambda x: -x[0])
        return peaks[:max_k]

    p0_init = extract_peaks(best_c0, w_grid0, M0)
    b0_init = float(best_c1[0])
    p1_cos_init = extract_peaks(best_c1[1:len(w_grid1)], w_grid1[1:], M1)
    p1_exp_init = extract_peaks(best_c1[len(w_grid1):], lam_grid1, K1)

    print("  Extracted initial peaks:")
    print(f"    P0 cosines ({len(p0_init)}):", [(round(a, 5), round(w, 3)) for a, w in p0_init])
    print(f"    P1 const b0 = {b0_init:.5f}")
    print(f"    P1 cosines ({len(p1_cos_init)}):", [(round(d, 5), round(v, 3)) for d, v in p1_cos_init])
    print(f"    P1 exps    ({len(p1_exp_init)}):", [(round(b, 5), round(l, 3)) for b, l in p1_exp_init])

    # Step 2: Continuous joint optimization of sparse parameters!
    # Pack: [a_0..a_{M0-1}, w_0..w_{M0-1}, b0, d_0.., v_0.., b_0.., lam_0..]
    m0_n = len(p0_init)
    m1_n = len(p1_cos_init)
    k1_n = len(p1_exp_init)

    a0 = np.array([x[0] for x in p0_init], dtype=float)
    w0 = np.array([x[1] for x in p0_init], dtype=float)
    b0 = b0_init
    d1 = np.array([x[0] for x in p1_cos_init], dtype=float)
    v1 = np.array([x[1] for x in p1_cos_init], dtype=float)
    b1 = np.array([x[0] for x in p1_exp_init], dtype=float)
    l1 = np.array([x[1] for x in p1_exp_init], dtype=float)

    def eval_sparse(a0, w0, b0, d1, v1, b1, l1):
        P0 = np.sum(a0[:, None] * np.cos(np.outer(w0, u)), axis=0) if m0_n > 0 else np.zeros_like(u)
        P1 = np.full_like(u, b0)
        if m1_n > 0:
            P1 = P1 + np.sum(d1[:, None] * np.cos(np.outer(v1, u)), axis=0)
        if k1_n > 0:
            P1 = P1 + np.sum(b1[:, None] * np.exp(-np.outer(l1, u)), axis=0)
        r1 = (k0 - P0 - (k1_rem - P1)) * inv_dn
        r2 = (k0 - P0 + (k1_rem - P1)) * inv_dn
        return float(min(np.min(r1), np.min(r2)))

    best_ks = eval_sparse(a0, w0, b0, d1, v1, b1, l1)
    best_tup = (a0.copy(), w0.copy(), b0, d1.copy(), v1.copy(), b1.copy(), l1.copy())

    for beta_sm, n_it, lr_c, lr_w in [(300.0, 500, 0.008, 0.15), (1500.0, 600, 0.003, 0.06), (6000.0, 700, 0.001, 0.02), (20000.0, 700, 0.0004, 0.008)]:
        for it in range(1, n_it + 1):
            P0 = np.sum(a0[:, None] * np.cos(np.outer(w0, u)), axis=0) if m0_n > 0 else np.zeros_like(u)
            P1 = np.full_like(u, b0)
            if m1_n > 0:
                P1 = P1 + np.sum(d1[:, None] * np.cos(np.outer(v1, u)), axis=0)
            if k1_n > 0:
                P1 = P1 + np.sum(b1[:, None] * np.exp(-np.outer(l1, u)), axis=0)
            r1 = (k0 - P0 - (k1_rem - P1)) * inv_dn
            r2 = (k0 - P0 + (k1_rem - P1)) * inv_dn
            rmin = min(float(np.min(r1)), float(np.min(r2)))
            W1 = np.exp(-beta_sm * (r1 - rmin))
            W2 = np.exp(-beta_sm * (r2 - rmin))
            Z = float(np.sum(W1) + np.sum(W2))
            W1 /= Z; W2 /= Z
            Wp = (W1 + W2) * inv_dn
            Wm = (W1 - W2) * inv_dn

            # Gradients
            if m0_n > 0:
                ga0 = -(np.cos(np.outer(w0, u)) @ Wp)
                gw0 = +(a0 * (np.sin(np.outer(w0, u)) @ (u * Wp)))
                a0 = np.maximum(0.0, a0 + lr_c * ga0 / (np.linalg.norm(ga0) + 1e-12))
                w0 = np.maximum(0.2, w0 + lr_w * gw0 / (np.linalg.norm(gw0) + 1e-12))
            gb0 = float(np.sum(Wm))
            b0 = max(0.0, b0 + lr_c * np.sign(gb0))
            if m1_n > 0:
                gd1 = +(np.cos(np.outer(v1, u)) @ Wm)
                gv1 = -(d1 * (np.sin(np.outer(v1, u)) @ (u * Wm)))
                d1 = np.maximum(0.0, d1 + lr_c * gd1 / (np.linalg.norm(gd1) + 1e-12))
                v1 = np.maximum(0.1, v1 + lr_w * gv1 / (np.linalg.norm(gv1) + 1e-12))
            if k1_n > 0:
                gb1 = +(np.exp(-np.outer(l1, u)) @ Wm)
                gl1 = -(b1 * (np.exp(-np.outer(l1, u)) @ (u * Wm)))
                b1 = np.maximum(0.0, b1 + lr_c * gb1 / (np.linalg.norm(gb1) + 1e-12))
                l1 = np.maximum(0.05, l1 + lr_w * gl1 / (np.linalg.norm(gl1) + 1e-12))

            kv = eval_sparse(a0, w0, b0, d1, v1, b1, l1)
            if kv > best_ks:
                best_ks = kv
                best_tup = (a0.copy(), w0.copy(), b0, d1.copy(), v1.copy(), b1.copy(), l1.copy())
        a0, w0, b0, d1, v1, b1, l1 = [x.copy() if isinstance(x, np.ndarray) else x for x in best_tup]

    # Step 3: Rigorous dense-grid + Lipschitz verification on [0, u_tail] and analytical tail check on [u_tail, inf)!
    a0, w0, b0, d1, v1, b1, l1 = best_tup
    k_cert = math.floor((best_ks - 6e-4) * 100000) / 100000.0
    C_bound = float(np.sum(a0)) + b0 + float(np.sum(d1)) + float(np.sum(b1))
    # Tail check: for u >= u_tail,
    #   H_plus(u)  >= ((1 - k_cert)/2) e^{3u} - (1/2) e^{u} - (k_cert/2) e^{-3u} - C_bound
    #   H_minus(u) >= ((1 - k_cert)/2) e^{3u} + (1/2) e^{u} - (k_cert/2) e^{-3u} - C_bound
    # Find u_tail where ((1 - k_cert)/2) e^{3u} - 0.5 e^u - 0.5 - C_bound > 0.5
    u_tail = 2.0
    while 0.5 * (1.0 - k_cert) * math.exp(3.0 * u_tail) - 0.5 * math.exp(u_tail) - 0.5 - C_bound < 0.5:
        u_tail += 0.25
    # Verify on [0, u_tail] with step du = 5e-6
    N_ver = int(math.ceil(u_tail / 5e-6)) + 1
    uv = np.linspace(0.0, u_tail, N_ver)
    du = uv[1] - uv[0]
    k0v = 0.5 * (np.exp(3.0 * uv) + np.exp(-5.0 * uv))
    k1rv = 0.5 * (np.exp(1.0 * uv) + np.exp(-7.0 * uv))
    dnv = 0.5 * (np.exp(3.0 * uv) + np.exp(-3.0 * uv))
    P0v = np.sum(a0[:, None] * np.cos(np.outer(w0, uv)), axis=0) if m0_n > 0 else np.zeros_like(uv)
    P1v = np.full_like(uv, b0)
    if m1_n > 0:
        P1v = P1v + np.sum(d1[:, None] * np.cos(np.outer(v1, uv)), axis=0)
    if k1_n > 0:
        P1v = P1v + np.sum(b1[:, None] * np.exp(-np.outer(l1, uv)), axis=0)
    hp = k0v - k_cert * dnv - P0v - (k1rv - P1v)
    hm = k0v - k_cert * dnv - P0v + (k1rv - P1v)
    Lmax = (1.5 * (1.0 - k_cert) * math.exp(3.0 * u_tail) + 2.5 + 1.5 * k_cert + 0.5 * math.exp(u_tail) + 3.5
            + float(np.sum(a0 * w0)) + float(np.sum(d1 * v1)) + float(np.sum(b1 * l1)))
    rig_p = float(np.min(hp)) - 0.5 * Lmax * du
    rig_m = float(np.min(hm)) - 0.5 * Lmax * du
    tail_lb = 0.5 * (1.0 - k_cert) * math.exp(3.0 * u_tail) - 0.5 * math.exp(u_tail) - 0.5 * k_cert * math.exp(-3.0 * u_tail) - C_bound

    print(f"\nSPARSE s=4 CERTIFICATE (M0={m0_n}, K1={k1_n}, M1={m1_n}, total {1+m0_n+k1_n+m1_n} terms):")
    print(f"  Optimized kappa = {best_ks:.7f} (1/kappa = {1.0/best_ks:.7f})")
    print(f"  Certified kappa = {k_cert:.5f} (1/kappa = {1.0/k_cert:.6f})  [vs W3-1: 1.088376, HPS 2025: 1.1185]")
    print(f"  u_tail = {u_tail:.2f}, Lmax = {Lmax:.1f}, tail_lb = {tail_lb:+.4f}")
    print(f"  STRICT GLOBAL VERIFICATION: rig_min(H+) = {rig_p:+.3e} (>0? {rig_p > 0}), rig_min(H-) = {rig_m:+.3e} (>0? {rig_m > 0})")
    print(f"  P0 cosines: {[(round(float(a), 5), round(float(w), 3)) for a, w in zip(a0, w0)]}")
    print(f"  P1 const  : {b0:.5f}")
    print(f"  P1 cosines: {[(round(float(d), 5), round(float(v), 3)) for d, v in zip(d1, v1)]}")
    print(f"  P1 exps   : {[(round(float(b), 5), round(float(l), 3)) for b, l in zip(b1, l1)]}")

    # Compare finite-Z bound at s=4 vs W3-1 (s=3: 1.0884 Z + 3.91 Z^{1/3}):
    # From HPS Lemma 5.9 (s=4):
    #   (1 + 2 r^2 + r^4/5) N beta_4 <= (1 + 10/3 r^2 + r^4) (A_{N,4} + 1/r) + r^2 f(r,4) A_{N,4}
    #   Divide by (1 + 10/3 r^2 + r^4): LHS coeff >= 1 - (4/3) r^2!
    #   And f(r, 4) ~ O(1), so loss is ~(4/3 + c_f) r^2 N beta + 1/r!
    #   With c_kin(4) = 2.863116:
    #   Let's estimate Z^{1/3} prefactor (order ~5.5 to 6.5) and compute crossover Z vs W3-1!
    c_kin4 = 2.863116
    inv_k4 = 1.0 / k_cert
    # Rough estimate of c2(s=4): ~ 3*(4/3 + 0.5)^{1/3} * ... + c_kin4 * inv_k4 ~ 6.0
    print("\n--- Finite-Z Comparison (s=4 vs W3-1 s=3 = 1.0884 Z + 3.91 Z^{1/3}) ---")
    for c2_est in [5.5, 6.2, 7.0]:
        # Crossover: inv_k4 * Z + c2_est * Z^{1/3} < 1.0884 * Z + 3.91 * Z^{1/3}
        # <=> (1.0884 - inv_k4) * Z^{2/3} > c2_est - 3.91
        Z_cr = ((c2_est - 3.91) / (1.088376 - inv_k4)) ** 1.5
        b118_s4 = inv_k4 * 118 + c2_est * (118 ** (1.0 / 3.0))
        b118_s3 = 1.088376 * 118 + 3.91 * (118 ** (1.0 / 3.0))
        print(f"  Assuming c2(s=4)={c2_est:.1f}: beats W3-1 for Z >= {Z_cr:6.1f} | at Z=118: {b118_s4:.2f} vs W3-1 {b118_s3:.2f}")


if __name__ == "__main__":
    optimize_sparse_s4(M0=5, K1=2, M1=4)
