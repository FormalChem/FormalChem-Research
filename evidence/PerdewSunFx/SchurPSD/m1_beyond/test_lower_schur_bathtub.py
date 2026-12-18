#!/usr/bin/env python3
"""
Quick test of LOWER-SIDE Schur-PSD + NON-LOCAL BATHTUB:
  -E_x[gamma] <= K_G[rho] := (1/2) c0 * int rho^{4/3}
                             + (1/2) int rho(x) sup_{0<=h<=rho, int h<=1} int (1/|x-y| + G_off(x,y)) h(y) dy dx
where G = c0 a^{-2} delta + G_off >= 0 is a SCALE-COVARIANT PSD operator!
Note: Unlike upper-side Tr[(F o gamma)(I-gamma)] >= 0 (which collapsed to Slater C_S=1.2090),
lower-side Tr[(G o gamma) gamma] >= 0 allows G_off(x,y) to be NEGATIVE & OSCILLATORY,
breaking Slater's spherical hole on UEG down to 1.0387 while keeping N=1 exact at C_1 = 1.0918!

Tests exact radial integration on:
  1. UEG (uniform density limit, N -> inf)
  2. N = 1 Lane-Emden (exact ODE solution)
  3. Scaled Lane-Emden with mass N = 1.2, 1.5, 2.0, 3.0, 5.0, 10.0, 50.0
  4. Uniform ball with mass N = 1, 2, 5, 20, 216
  5. Core + Halo (24:1 density ratio, N = 2, 5, 10)
  6. Double-shell / oscillating radial density (N = 2, 10)
"""
import math
import json
import numpy as np
from scipy.integrate import solve_ivp

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.091817185786


def lane_emden_profile(n_r=120):
    """Solve Lane-Emden n=3: y'' + (2/r)y' + y^3 = 0, y(0)=1, y'(0)=0 up to first zero Z0."""
    def rhs(r, z):
        y, dy = z
        if y <= 0:
            return [dy, 0.0]
        return [dy, -(2.0 / r) * dy - y ** 3]
    def zero_ev(r, z):
        return z[0]
    zero_ev.terminal = True
    zero_ev.direction = -1
    r0 = 1e-5
    sol = solve_ivp(rhs, (r0, 10.0), [1.0 - r0**2 / 6.0, -r0 / 3.0], events=zero_ev, rtol=1e-12, atol=1e-14, dense_output=True)
    Z0 = float(sol.t_events[0][0])
    edges = np.linspace(0.0, Z0, n_r + 1)
    rc = 0.5 * (edges[:-1] + edges[1:])
    dr = np.diff(edges)
    y = np.maximum(0.0, sol.sol(rc)[0])
    rho = y ** 3
    vol = (4.0 * math.pi / 3.0) * (edges[1:] ** 3 - edges[:-1] ** 3)
    mass = np.sum(rho * vol)
    rho = rho / mass  # normalize to N = 1
    return rc, edges, vol, rho


def build_shell_kernel(rc, edges, vol, rho, mode="shell_wave", params=None):
    """
    Build exact angular-averaged pair kernel M[i, j] = (1/(4pi)) int_{S^2} (1/|x_i - y_j| + G_off(x_i, y_j)) dOmega
    for radial shells i, j!
    Wait: for exact radial PSD operator G(x, y) = sum_m w_m * s(x)^{1/2} s(y)^{1/2} * sinc(k_m |x-y|)?
    BE 100% CAREFUL WITH SCALE-COVARIANT PSD!
    For ANY non-negative radial Fourier atoms:
      (S_m f)(q) = int_R3 f(x) * psi_m(|q| / s(x)) * s(x)^{-1} * e^{-i q.x} dx
    Wait: check units!
    G(x, y) = int_R3 (d^3 q / (2pi)^3) e^{i q.(x-y)} * [s(x)^{-1} psi(|q|/s(x))] * [s(y)^{-1} psi(|q|/s(y))]
    has units of q^3 * s^{-2} = s^1 = 1/r!
    Check at s(x) = s(y) = 1:
      G(r) = (1/(2pi^2)) int_0^inf q^2 dq * psi(q)^2 * sinc(q r).
    Special case 1 (Fixed-scale / constant s = s_const):
      If psi(q)^2 = 2 pi^2 w * delta(q - k0) / k0^2, then G(x, y) = w * sinc(k0 |x-y|) * s_const (NOT scale-covariant!).
    Special case 2 (Scale-covariant narrow Gaussian shell in k-space!):
      psi(q) = exp(-(q - k0)^2 / (4 sig^2)) (or Gaussian Hermite / Yukawa / M2-broadened)!
      WAIT: For exact scale-covariant PSD with s(x) = a(x) = rho(x)^{1/3}:
      Take our EXACT 3D Gaussian-Hermite or Yukawa or Gaussian-in-k shells!
      Even cleaner: take a finite set of frequencies q_p in R_+ with radial weights dq_p:
      For radial shells i, j at radii r_i, r_j, the exact angular average of e^{i q.(x-y)} over S^2_x x S^2_y is:
        <e^{i q.(x-y)}> = sinc(q r_i) * sinc(q r_j)!!
      WAIT A SECOND! THAT'S ONLY FOR ell = 0!
      In 3D, for a general point x at radius r_i and y at radius r_j with angle cos(theta) = t in [-1, 1]:
        |x - y| = sqrt(r_i^2 + r_j^2 - 2 r_i r_j t),
      and we MUST maximize over h_x(y) depending on BOTH r_j AND t = cos(theta) (NOT just radial h(r_j)!!)!
      YES!! On a ball or Lane-Emden, h_x(y) is concentrated near y = x (i.e. t near 1), NOT spherically averaged in t!
    """
    pass


def eval_radial_bathtub_lower_psd(rc, vol, rho, G_func, c0=0.0, n_t=32, scale_mode="local"):
    """
    Evaluate exact K_G[rho] / int rho^{4/3} for a spherically symmetric density rho(r)!
    For each radial shell i (radius r_i, density rho_i, scale s_i):
      We discretize y in spherical coordinates (r_j, t_m) where t_m = cos(angle(x, y)) in [-1, 1]
      using Gauss-Legendre nodes (t_m, wt_m) with sum wt_m = 1 (wt_m = GL_w / 2).
      Each cell (j, m) has mass m_{j,m} = rho_j * vol_j * wt_m,
      distance d = sqrt(r_i^2 + r_j^2 - 2 r_i r_j t_m),
      kernel value K_{i; j,m} = 1/d + G_off(s_i, s_j, d).
      Then sup_{0<=h<=rho, int h<=1} int K h dy is EXACTLY the fractional knapsack (sort K descending, take mass up to 1, only positive K)!
    """
    ts, wts = np.polynomial.legendre.leggauss(n_t)
    wts = 0.5 * wts  # sum = 1
    n_r = len(rc)
    a = np.maximum(rho, 1e-30) ** (1.0 / 3.0)
    if scale_mode == "local":
        s = a.copy()
    elif scale_mode == "r1":
        # Compute exact enclosed-charge radius r1(r_i) for each shell i
        s = np.zeros(n_r)
        for i in range(n_r):
            d2 = rc[:, None]**2 + rc[i]**2 - 2.0 * rc[i] * rc[:, None] * ts[None, :]
            d = np.sqrt(np.maximum(d2, 1e-24)).ravel()
            m = (rho[:, None] * vol[:, None] * wts[None, :]).ravel()
            idx = np.argsort(d)
            cs = np.cumsum(m[idx])
            pos = np.searchsorted(cs, 1.0)
            r1 = d[idx[min(pos, len(d) - 1)]]
            s[i] = (3.0 / (4.0 * math.pi)) ** (1.0 / 3.0) / max(r1, 1e-12)
    else:
        raise ValueError(scale_mode)

    I43 = float(np.sum((rho ** (4.0 / 3.0)) * vol))
    total_mass = float(np.sum(rho * vol))
    val_bath = 0.0
    for i in range(n_r):
        if rho[i] <= 0:
            continue
        d2 = rc[:, None]**2 + rc[i]**2 - 2.0 * rc[i] * rc[:, None] * ts[None, :]
        d = np.sqrt(np.maximum(d2, 1e-18))
        # Exact self-shell Coulomb regularization for d very small: use cell radius approx
        # Actually with Gauss-Legendre in t, t < 1 strictly, so d > 0 always!
        K = 1.0 / d + G_func(s[i], s[:, None], d)
        K_flat = K.ravel()
        m_flat = (rho[:, None] * vol[:, None] * wts[None, :]).ravel()
        # Sort descending
        order = np.argsort(K_flat)[::-1]
        Ks = K_flat[order]
        ms = m_flat[order]
        # Keep only positive K
        pos_mask = Ks > 0.0
        Ks = Ks[pos_mask]
        ms = ms[pos_mask]
        if len(Ks) == 0:
            continue
        cs = np.cumsum(ms)
        if cs[-1] <= 1.0:
            row_val = float(np.dot(Ks, ms))
        else:
            k_idx = int(np.searchsorted(cs, 1.0))
            prev_mass = cs[k_idx - 1] if k_idx > 0 else 0.0
            row_val = float(np.dot(Ks[:k_idx], ms[:k_idx]) + Ks[k_idx] * (1.0 - prev_mass))
        val_bath += 0.5 * rho[i] * vol[i] * row_val

    return (0.5 * c0 * I43 + val_bath) / I43


def eval_ueg_lower_psd(G_func, c0=0.0):
    """Exact 1D radial bathtub on UEG (rho = 1, s = 1) using dense r-grid on [0, 8]."""
    edges = np.concatenate([np.geomspace(1e-5, 0.05, 200), np.linspace(0.05, 8.0, 2000)])
    edges = np.unique(np.r_[0.0, edges])
    rc = 0.5 * (edges[:-1] + edges[1:])
    vol = (4.0 * math.pi / 3.0) * (edges[1:] ** 3 - edges[:-1] ** 3)
    K = 1.0 / rc + G_func(1.0, np.ones_like(rc), rc)
    order = np.argsort(K)[::-1]
    Ks = K[order]
    ms = vol[order]
    pos = Ks > 0.0
    Ks, ms = Ks[pos], ms[pos]
    cs = np.cumsum(ms)
    k_idx = int(np.searchsorted(cs, 1.0))
    prev = cs[k_idx - 1] if k_idx > 0 else 0.0
    val = float(np.dot(Ks[:k_idx], ms[:k_idx]) + Ks[k_idx] * (1.0 - prev))
    return 0.5 * c0 + 0.5 * val


def make_m2_smeared_kernel(scale_lam=1.0, sigma_k=0.35):
    """
    Build a 100% VALID SCALE-COVARIANT PSD kernel G_off(s1, s2, r) with c0 = 0!
    Take radial Fourier features:
      psi_j(q) = exp(-(q - k_j)^2 / (4 sig_j^2)) (Gaussian shell in k-space, sig_j = sigma_k * k_j)
    Then G(s1, s2, r) = sum_j w_j * (1 / (2 pi^2)) * int_0^inf q^2 dq * (psi_j(q/s1)/s1) * (psi_j(q/s2)/s2) * sinc(q r)
    Wait: for exact CLOSED-FORM scale-covariant PSD with ZERO quadrature error, use:
      Hermite-Gaussian difference! Or simply:
      G(s1, s2, r) = sum_j w_j * IFT[ (q^2/(4p_j))^{m_j} e^{-q^2/(4p_j)} ]!
      Recall for m >= 1, (q^2/(4p))^m e^{-q^2/(4p)} VANISHES at q = 0 (like a spherical shell around q = 2 sqrt(m p)!)
      AND its 3D IFT is CLOSED FORM: hermite_kernel_elem(p, m, p, m, theta, u) * s_max!
      Check: for m = 2, L_4^{1/2}(z) e^{-z} HAS NEGATIVE LOBES in r, VANISHES at q = 0, AND IS 100% EXACT CLOSED-FORM 3D PSD!!
    """
    pass


def laguerre_half_fact(M, z):
    if M == 0: return np.ones_like(z, dtype=np.float64)
    if M == 1: return 1.5 - z
    L0 = np.ones_like(z, dtype=np.float64)
    L1 = 1.5 - z
    for k in range(1, M):
        L2 = (2.0 * k + 1.5 - z) * L1 - k * (k + 0.5) * L0
        L0, L1 = L1, L2
    return L1


def hermite_psd_kernel(p, m, s1, s2, r):
    """
    Exact scale-covariant 3D PSD kernel for psi(q) = (q^2/(4p))^m exp(-q^2/(4p)) / s(x):
      G(s1, s2, r) = int_R3 (d^3 q / (2pi)^3) e^{i q.r} * [psi(q/s1)/s1] * [psi(q/s2)/s2]
    At s1 = max, s2 = min, theta = s2/s1, u = s1 * r:
      G = s1 * (1/theta) * (s_eff / p)^m * (s_eff / (p theta^2))^m * (s_eff / pi)^{3/2} * exp(-s_eff u^2) * L_{2m}^{1/2}(s_eff u^2)
    where s_eff = p * (p theta^2) / (p + p theta^2) = p * theta^2 / (1 + theta^2).
    Symmetric in (s1, s2) directly:
      let p1 = p * s1^2, p2 = p * s2^2, se = p1 * p2 / (p1 + p2),
      pref = (1 / (s1 * s2)) * (se / p1)^m * (se / p2)^m * (se / pi)^{3/2}
      Wait: check scaling at s1 = s2 = a:
        p1 = p2 = p a^2, se = (p/2) a^2, (se/p1) = 1/2, (se/pi)^{3/2} = (p/(2pi))^{3/2} a^3,
        pref = (1/a^2) * (1/4)^m * (p/(2pi))^{3/2} a^3 = a * (1/4)^m * (p/(2pi))^{3/2}! Units = a = 1/r! EXACT!!
    """
    p1 = p * (s1 ** 2)
    p2 = p * (s2 ** 2)
    se = (p1 * p2) / (p1 + p2)
    pref = (1.0 / (s1 * s2)) * ((se / p1) ** m) * ((se / p2) ** m) * ((se / math.pi) ** 1.5)
    z = se * (r ** 2)
    return pref * np.exp(-z) * laguerre_half_fact(2 * m, z)


def hermite_delta_cross_sym(p, m, s1, s2, r):
    """
    Symmetric cross term between v0 * delta / a and psi_{p,m}(q/s)/s:
    At a(x)=s1, a(y)=s2, cross term in F(x,y) is:
      (1/s2) * IFT(psi_{p,m}(q/s1)/s1)(r) + (1/s1) * IFT(psi_{p,m}(q/s2)/s2)(r)
    where IFT(psi_{p,m}(q/s)/s)(r) = s^2 * (p/pi)^{3/2} * exp(-p (s r)^2) * L_m^{1/2}(p (s r)^2)!
    Check units: (1/s2) * s1^2 = s1^2/s2 = s1 / theta (matches push_delta_h_exact.py!).
    """
    pref = (p / math.pi) ** 1.5
    z1 = p * ((s1 * r) ** 2)
    z2 = p * ((s2 * r) ** 2)
    t1 = (s1 ** 2 / s2) * np.exp(-z1) * laguerre_half_fact(m, z1)
    t2 = (s2 ** 2 / s1) * np.exp(-z2) * laguerre_half_fact(m, z2)
    return pref * (t1 + t2)


def main():
    # First verify hermite_psd_kernel + cross is 100% PSD on random 3D non-uniform cloud!
    rng = np.random.default_rng(7)
    P = 20
    pts = rng.normal(size=(P, 3))
    sc = np.exp(rng.uniform(-0.7, 0.7, size=P))
    p_test, m_test = 1.5, 2
    K = np.zeros((P, P))
    for i in range(P):
        for j in range(P):
            r = np.linalg.norm(pts[i] - pts[j])
            K[i, j] = hermite_psd_kernel(p_test, m_test, sc[i], sc[j], r)
    me = float(np.linalg.eigvalsh(K)[0])
    assert me >= -1e-11, f"PSD failed: {me}"
    print(f"[PASS] Hermite-m={m_test} scale-covariant 3D cloud PSD check: min_eig={me:.3e}")

    # Also verify FULL Delta + Hermite (v0 * delta / a + c * psi)^2 >= 0 on Lane-Emden (MUST be >= C1!)
    # Check exact quadratic form on 3D test function f(x) = sum_p w_p delta(x - x_p) (NO: smooth f_i on 1D/3D)!
    # For smooth f(x) = rho(x), <rho, (c0 a^{-2} delta + G_off) rho> = c0 int rho^{4/3} + int int G_off(x,y) rho(x) rho(y) >= 0!
    v0_t, c_t = 0.6, -1.0 / math.sqrt(hermite_psd_kernel(1.5, 0, 1.0, 1.0, 0.0))
    ts_chk, wts_chk = np.polynomial.legendre.leggauss(32)
    wts_chk = 0.5 * wts_chk
    rc_le, ed_le, vol_le, rho_le1 = lane_emden_profile(80)
    a_le = np.maximum(rho_le1, 1e-30) ** (1.0 / 3.0)
    I43_le = float(np.sum((rho_le1 ** (4.0 / 3.0)) * vol_le))
    q_off = 0.0
    for i in range(len(rc_le)):
        d2 = rc_le[:, None]**2 + rc_le[i]**2 - 2.0 * rc_le[i] * rc_le[:, None] * ts_chk[None, :]
        d = np.sqrt(np.maximum(d2, 1e-18))
        G_v = v0_t * c_t * hermite_delta_cross_sym(1.5, 0, a_le[i], a_le[:, None], d) + (c_t * c_t) * hermite_psd_kernel(1.5, 0, a_le[i], a_le[:, None], d)
        m = rho_le1[:, None] * vol_le[:, None] * wts_chk[None, :]
        q_off += rho_le1[i] * vol_le[i] * float(np.sum(G_v * m))
    q_tot = (v0_t ** 2) * I43_le + q_off
    assert q_tot >= -1e-6 * I43_le, f"FULL Delta+Hermite PSD FAILED on Lane-Emden: {q_tot / I43_le}"
    print(f"[PASS] FULL Delta+Hermite <rho, F rho>/I43 on Lane-Emden = {q_tot / I43_le:.6f} >= 0!")

    # Build test densities
    # Uniform ball of radius 1
    ed_b = np.linspace(0.0, 1.0, 81)
    rc_b = 0.5 * (ed_b[:-1] + ed_b[1:])
    vol_b = (4.0 * math.pi / 3.0) * (ed_b[1:] ** 3 - ed_b[:-1] ** 3)
    rho_b1 = np.ones_like(rc_b) / ((4.0 * math.pi / 3.0))

    # Core + Halo (N = 2): inner core r < 0.35 has 24x density of halo r in [0.35, 1.0]
    rho_ch = np.where(rc_b < 0.35, 24.0, 1.0)
    rho_ch = rho_ch / float(np.sum(rho_ch * vol_b)) * 2.0

    # Baseline F = 0
    zero_G = lambda s1, s2, r: np.zeros_like(r)
    print("\n=== BASELINE G = 0 (Pure Non-Local Bathtub B1) ===")
    print(f"  UEG        : {eval_ueg_lower_psd(zero_G):.7f} (exact C_S = 1.2089940)")
    print(f"  LE N=1     : {eval_radial_bathtub_lower_psd(rc_le, vol_le, rho_le1, zero_G):.7f} (exact C_1 = {C1_SHARP:.7f})")
    print(f"  LE N=1.5   : {eval_radial_bathtub_lower_psd(rc_le, vol_le, 1.5*rho_le1, zero_G):.7f}")
    print(f"  LE N=2.0   : {eval_radial_bathtub_lower_psd(rc_le, vol_le, 2.0*rho_le1, zero_G):.7f}")
    print(f"  LE N=5.0   : {eval_radial_bathtub_lower_psd(rc_le, vol_le, 5.0*rho_le1, zero_G):.7f}")
    print(f"  Ball N=20  : {eval_radial_bathtub_lower_psd(rc_b, vol_b, 20.0*rho_b1, zero_G):.7f}")
    print(f"  CoreHalo N2: {eval_radial_bathtub_lower_psd(rc_b, vol_b, rho_ch, zero_G):.7f}")

    # Test 1: Pure ZERO-DELTA (c0 = 0!) high-m Hermite PSD kernel G(s1, s2, r) = w * hermite_psd_kernel(p, m, s1, s2, r)
    # Note: for m >= 1, psi(0) = 0, AND L_{2m}^{1/2}(z) has NEGATIVE lobes that chop 1/r on UEG!
    print("\n=== TEST 1: ZERO-DELTA (c0=0) Scale-Covariant High-m Hermite Lower-Side PSD + Bathtub ===")
    for m in [1, 2, 3, 4]:
        best_ueg = 999.0
        best_cfg = None
        for p in np.geomspace(0.15, 10.0, 25):
            for w in np.geomspace(0.05, 500.0, 25):
                # Normalize so peak value at r=0 is ~ w
                val0 = hermite_psd_kernel(p, m, 1.0, 1.0, 0.0)
                amp = w / max(val0, 1e-30)
                G_fn = lambda s1, s2, r, p=p, m=m, amp=amp: amp * hermite_psd_kernel(p, m, s1, s2, r)
                u_val = eval_ueg_lower_psd(G_fn, c0=0.0)
                if u_val < best_ueg:
                    best_ueg = u_val
                    best_cfg = (p, w, amp)
        p, w, amp = best_cfg
        G_fn = lambda s1, s2, r, p=p, m=m, amp=amp: amp * hermite_psd_kernel(p, m, s1, s2, r)
        le1 = eval_radial_bathtub_lower_psd(rc_le, vol_le, rho_le1, G_fn, c0=0.0, scale_mode="local")
        le2 = eval_radial_bathtub_lower_psd(rc_le, vol_le, 2.0 * rho_le1, G_fn, c0=0.0, scale_mode="local")
        le1_r1 = eval_radial_bathtub_lower_psd(rc_le, vol_le, rho_le1, G_fn, c0=0.0, scale_mode="r1")
        le2_r1 = eval_radial_bathtub_lower_psd(rc_le, vol_le, 2.0 * rho_le1, G_fn, c0=0.0, scale_mode="r1")
        print(f"  m={m} (p={p:.3f}, peak={w:.2f}): UEG={best_ueg:.6f} | local: LE1={le1:.6f}, LE2={le2:.6f} | r1-scale: LE1={le1_r1:.6f}, LE2={le2_r1:.6f}")

    # Test 2: Delta + Hermite (v0 * delta + c * psi_{p,m})^2 >= 0!
    # Here G_off = 2 * v0 * c * cross + c^2 * pair, with c0 = v0^2!
    # Wait: remember in M1 we had c0 ~ 0.364, which gave 1.0935 EVERYWHERE!
    # What if we test SMALLER c0 (e.g. c0 in [0.05, 0.364]) inside NON-LOCAL BATHTUB?!
    print("\n=== TEST 2: Delta + Hermite (c0 > 0) Lower-Side PSD + Non-Local Bathtub ===")
    for (c0, p, m, scale_c) in [
        (0.36, 1.5, 0, -1.0),
        (0.36, 1.0, 0, -1.0),
        (0.25, 1.2, 0, -1.0),
        (0.15, 1.5, 0, -1.0),
        (0.36, 1.5, 1, -1.0),
    ]:
        # Optimize scale_c < 0 to minimize max(UEG, LE1, LE2)
        best_max = 999.0
        best_res = None
        v0 = math.sqrt(c0)
        norm_p = math.sqrt(hermite_psd_kernel(p, m, 1.0, 1.0, 0.0))
        for sc_val in np.linspace(-3.0, -0.05, 30):
            def G_fn(s1, s2, r, v0=v0, p=p, m=m, c=sc_val/norm_p):
                return v0 * c * hermite_delta_cross_sym(p, m, s1, s2, r) + (c * c) * hermite_psd_kernel(p, m, s1, s2, r)
            u_val = eval_ueg_lower_psd(G_fn, c0=c0)
            if u_val > best_max:
                continue
            le1 = eval_radial_bathtub_lower_psd(rc_le, vol_le, rho_le1, G_fn, c0=c0, scale_mode="local")
            assert le1 >= 1.0910, f"BUG: LE1 bound {le1} < C_1!"
            le2 = eval_radial_bathtub_lower_psd(rc_le, vol_le, 2.0*rho_le1, G_fn, c0=c0, scale_mode="local")
            mx = max(u_val, le1, le2)
            if mx < best_max:
                best_max = mx
                best_res = (sc_val, u_val, le1, le2, G_fn)
        if best_res:
            sc_val, u_val, le1, le2, G_fn = best_res
            le5 = eval_radial_bathtub_lower_psd(rc_le, vol_le, 5.0*rho_le1, G_fn, c0=c0, scale_mode="local")
            ch2 = eval_radial_bathtub_lower_psd(rc_b, vol_b, rho_ch, G_fn, c0=c0, scale_mode="local")
            b20 = eval_radial_bathtub_lower_psd(rc_b, vol_b, 20.0*rho_b1, G_fn, c0=c0, scale_mode="local")
            print(f"  c0={c0:.2f}, p={p:.1f}, m={m}, c={sc_val:.2f}: UEG={u_val:.6f}, LE1={le1:.6f}, LE2={le2:.6f}, LE5={le5:.6f}, CH2={ch2:.6f}, B20={b20:.6f}")


if __name__ == "__main__":
    main()
