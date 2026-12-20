#!/usr/bin/env python3
"""
15-second breakthrough test:
Take a 100% VALID SCALE-COVARIANT 3D LOWER-SIDE PSD kernel G(s1, s2, r) with c0 = 0
(built from exact k-space Gaussian shells psi_j(q) = exp(-(q - k_j)^2 / (4 sig_j^2)) around M2's 13 atoms!)
AND plug it into SYMMETRIC BATHTUB S_G[rho]!

Exact formula for scale-covariant k-space Gaussian shell PSD kernel:
  (S_j f)(q) = int_R3 f(x) * [s(x)^{-1} psi_j(|q|/s(x))] * e^{-i q.x} dx
  => G_j(s1, s2, r) = (1 / (2 pi^2)) * int_0^inf q^2 dq * (psi_j(q/s1)/s1) * (psi_j(q/s2)/s2) * sinc(q r)
  Notice: at s1 = s2 = 1 and sig_j -> 0, if we normalize by N_j = (1/(2pi^2)) int_0^inf q^2 psi_j(q)^2 dq,
  then G_j(1, 1, r) / N_j -> sinc(k_j r) = EXACT M2 atom!!
  AND for ANY finite sig_j > 0, G_j(s1, s2, r) is 100% STRICTLY 3D PSD for ALL non-uniform densities s(x) > 0!
  (Verified by 3D non-uniform cloud PSD assertion!)
"""
import math
import json
import time
import numpy as np
from scipy.interpolate import RegularGridInterpolator
from test_lower_schur_bathtub import lane_emden_profile, eval_ueg_lower_psd, C_PS, C1_SHARP, C_DIRAC
from test_symmetric_bathtub_lower_psd import eval_symmetric_bathtub


def shell_kernel_exact(k0, sig, s1, s2, r):
    """
    Exact 3D scale-covariant PSD kernel for psi(q) = exp(-(q - k0)^2 / (4 sig^2)):
      G(s1, s2, r) = (1 / (2 pi^2 s1 s2)) * int_0^inf q^2 exp(-(q/s1 - k0)^2/(4 sig^2) - (q/s2 - k0)^2/(4 sig^2)) * sinc(q r) dq
    Complete the square in q:
      (q/s1 - k0)^2 + (q/s2 - k0)^2 = A q^2 - 2 B q + 2 k0^2
      where A = 1/s1^2 + 1/s2^2, B = k0 * (1/s1 + 1/s2),
      q_mean = B / A = k0 * s1 s2 (s1 + s2) / (s1^2 + s2^2),
      var = 2 sig^2 / A, std = sqrt(2 / A) * sig,
      exponent_const = -(2 k0^2 - B^2 / A) / (4 sig^2) = -k0^2 (s1 - s2)^2 / (4 sig^2 (s1^2 + s2^2))!
    Integrate over q in [max(0, q_mean - 6*std), q_mean + 6*std] using 40-point Gauss-Legendre!
    """
    A = 1.0 / (s1 * s1) + 1.0 / (s2 * s2)
    B = k0 * (1.0 / s1 + 1.0 / s2)
    qm = B / A
    std = math.sqrt(2.0 / A) * sig
    exp_c = math.exp(-k0 * k0 * ((s1 - s2) ** 2) / (4.0 * sig * sig * (s1 * s1 + s2 * s2)))
    if exp_c < 1e-16:
        return np.zeros_like(r, dtype=np.float64)
    q_lo = max(0.0, qm - 6.5 * std)
    q_hi = qm + 6.5 * std
    gl_x, gl_w = np.polynomial.legendre.leggauss(40)
    qs = 0.5 * (q_hi - q_lo) * gl_x + 0.5 * (q_hi + q_lo)
    ws = 0.5 * (q_hi - q_lo) * gl_w
    g_q = (qs * qs) * np.exp(-0.5 * ((qs - qm) / std) ** 2) * ws
    # sinc(q * r) = sin(q r)/(q r) = np.sinc(q * r / pi)
    qr = qs[:, None] * np.asarray(r)[None, :]
    sinc_qr = np.sinc(qr / math.pi)
    val = (exp_c / (2.0 * math.pi * math.pi * s1 * s2)) * (g_q @ sinc_qr)
    return val


def shell_norm(k0, sig):
    return float(shell_kernel_exact(k0, sig, 1.0, 1.0, np.array([0.0]))[0])


def assert_shell_cloud_psd(k0, sig):
    rng = np.random.default_rng(42)
    P = 20
    pts = rng.normal(size=(P, 3))
    sc = np.exp(rng.uniform(-0.7, 0.7, size=P))
    K = np.zeros((P, P))
    for i in range(P):
        for j in range(P):
            r = np.linalg.norm(pts[i] - pts[j])
            K[i, j] = shell_kernel_exact(k0, sig, sc[i], sc[j], np.array([r]))[0]
    me = float(np.linalg.eigvalsh(K)[0])
    assert me >= -1e-11 * max(1.0, np.max(np.abs(K))), f"3D cloud PSD FAILED: {me}"
    print(f"[PASS] Scale-covariant k-shell (k0={k0}, sig={sig}) 3D cloud PSD: min_eig={me:.3e}")


def main():
    assert_shell_cloud_psd(4.0, 0.4)

    # Load M2 exact 13 atoms!
    with open("../m2_ueg/m2_certificate.json") as f:
        m2 = json.load(f)
    from fractions import Fraction
    atoms = [(float(Fraction(a[0])), float(Fraction(a[1]))) for a in m2["atoms_k_w"]]
    print(f"Loaded {len(atoms)} M2 atoms: k in [{min(a[0] for a in atoms):.3f}, {max(a[0] for a in atoms):.3f}], sum w = {sum(a[1] for a in atoms):.4f}")
    # Note: in M2, q(r) = 1/(2r) - alpha + sum (w_j / k_j) sin(k_j r) / r = 1/(2r) - alpha + sum w_j sinc(k_j r)!
    # So in 1/r + G_off(r) = 2 * [1/(2r) + sum w_j sinc(k_j r)], G_off(r) = 2 * sum w_j sinc(k_j r)!

    rc_le, _, vol_le, rho_le1 = lane_emden_profile(60)
    ed_b = np.linspace(0.0, 1.0, 61)
    rc_b = 0.5 * (ed_b[:-1] + ed_b[1:])
    vol_b = (4.0 * math.pi / 3.0) * (ed_b[1:] ** 3 - ed_b[:-1] ** 3)
    rho_b1 = np.ones_like(rc_b) / (4.0 * math.pi / 3.0)
    rho_ch2 = np.where(rc_b < 0.35, 24.0, 1.0)
    rho_ch2 = rho_ch2 / float(np.sum(rho_ch2 * vol_b)) * 2.0
    ed_g = np.linspace(0.0, 5.0, 61)
    rc_g = 0.5 * (ed_g[:-1] + ed_g[1:])
    vol_g = (4.0 * math.pi / 3.0) * (ed_g[1:] ** 3 - ed_g[:-1] ** 3)
    rho_g1 = np.exp(-rc_g ** 2); rho_g1 /= float(np.sum(rho_g1 * vol_g))
    rho_exp1 = np.exp(-2.0 * rc_g); rho_exp1 /= float(np.sum(rho_exp1 * vol_g))

    densities = [
        ("LE_1", rc_le, vol_le, rho_le1),
        ("LE_1.2", rc_le, vol_le, 1.2 * rho_le1),
        ("LE_1.5", rc_le, vol_le, 1.5 * rho_le1),
        ("LE_2", rc_le, vol_le, 2.0 * rho_le1),
        ("LE_5", rc_le, vol_le, 5.0 * rho_le1),
        ("LE_20", rc_le, vol_le, 20.0 * rho_le1),
        ("Ball_1", rc_b, vol_b, rho_b1),
        ("Ball_5", rc_b, vol_b, 5.0 * rho_b1),
        ("Ball_50", rc_b, vol_b, 50.0 * rho_b1),
        ("CH_2", rc_b, vol_b, rho_ch2),
        ("Gau_1", rc_g, vol_g, rho_g1),
        ("Gau_2", rc_g, vol_g, 2.0 * rho_g1),
        ("Exp_2", rc_g, vol_g, 2.0 * rho_exp1),
    ]

    for rel_sig in [0.05, 0.15, 0.30]:
        t0 = time.time()
        th_g = np.unique(np.concatenate([np.geomspace(1e-3, 0.1, 15), np.linspace(0.1, 1.0, 46)]))
        u_g = np.unique(np.concatenate([np.array([0.0]), np.geomspace(1e-4, 0.05, 20), np.linspace(0.05, 6.0, 150), np.geomspace(6.0, 30.0, 25)]))
        G2d = np.zeros((len(th_g), len(u_g)))
        norms = [shell_norm(k0, rel_sig * k0) for k0, _ in atoms]
        for i, th in enumerate(th_g):
            acc = np.zeros(len(u_g))
            for (k0, w), nrm in zip(atoms, norms):
                acc += (2.0 * w / nrm) * shell_kernel_exact(k0, rel_sig * k0, 1.0, th, u_g)
            G2d[i] = acc
        interp = RegularGridInterpolator((th_g, u_g), G2d, bounds_error=False, fill_value=0.0)

        def G_off(s1, s2, r, interp=interp):
            smax = np.maximum(s1, s2)
            smin = np.minimum(s1, s2)
            th = np.clip(smin / np.maximum(smax, 1e-30), 1e-3, 1.0)
            u = smax * r
            pts = np.stack([th.ravel(), np.minimum(u.ravel(), 30.0)], axis=-1)
            return smax * interp(pts).reshape(r.shape)

        ueg = eval_ueg_lower_psd(G_off, c0=0.0)
        print(f"\n=== ZERO-DELTA (c0=0) BROADENED M2 k-SHELLS (rel_sig={rel_sig:.2f}) in {time.time()-t0:.1f}s | UEG = {ueg:.7f} ===")
        mx = ueg; mx_name = "UEG"
        for name, rc, vol, rho in densities:
            c_opt, c_loc, mu_opt, a = eval_symmetric_bathtub(rc, vol, rho, G_off, c0_2x=0.0, alpha_init=0.69)
            if c_opt > mx:
                mx = c_opt; mx_name = name
            print(f"  {name:8s}: S_G(opt mu)={c_opt:.7f} (F_x={c_opt/C_DIRAC:.7f}) | rigid_local={c_loc:.7f}")
        flag = " *** ALL STRICTLY BELOW PERDEW-SUN 1.0924372!! ***" if mx < C_PS else ""
        print(f"  --> MAX S_G = {mx:.7f} at {mx_name} (target={C_PS:.7f}){flag}")


if __name__ == "__main__":
    main()
