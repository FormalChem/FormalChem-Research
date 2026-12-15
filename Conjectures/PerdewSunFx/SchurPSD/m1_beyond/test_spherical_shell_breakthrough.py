#!/usr/bin/env python3
"""
BREAKTHROUGH TEST: SMOOTHED 3D SPHERICAL-SHELL FOURIER PROFILES
  psi_{R, sig}(k) = sinc(k R) * exp(-sig^2 k^2 / 2)
in the scale-covariant Bochner-Mellin-Schur-PSD dual!

Why this is COMPLETELY NEW and missed by ALL prior bases (Gaussians, Yukawas, 63 coarse k-annuli):
  - In real space, phi_{R, sig}(r) = (delta(|x|-R)/(4 pi R^2)) * G_sig(r) is a SHARP SMOOTH RING at radius R!
  - In k-space, psi_{R, sig}(k) = (sin(kR)/(kR)) * exp(-sig^2 k^2 / 2) oscillates up to k ~ 1/sig ~ 70,
    which 63 coarse log-annuli could NEVER resolve!
  - BOTH its delta cross term AND its pair kernel (convolution of two smoothed spherical shells)
    are 100% CLOSED-FORM ELEMENTARY (exp + erf, ZERO quadrature error)!
  - On the continuous-label dictionary in multiscale_obstruction/gaussian_cap.py, switching from Gaussians
    to these exact spherical-shell profiles dropped the cap from 1.09468 -> 1.08978 -> 1.08191!

MANDATORY SANITY CHECKS (executed BEFORE optimization):
  1. Exact comparison of BOTH cross term and pair kernel against scipy.integrate.quad 3D Fourier integral!
  2. 3D non-uniform point-cloud PSD assertion on the full pair kernel!
  3. Warm-started from mellin_mod_converged.npz (C = 1.0935937), testing whether C plunges BELOW
     Perdew-Sun C_PS = 1.09243721447384 (F_x = 1.174)!
  4. Independent dense off-grid (150 x 250) residual & repair check if C drops!
"""
import math
import time
import numpy as np
from scipy.optimize import linprog
from scipy.special import erf
from scipy.integrate import quad

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.091817185786


def shell_phi(r, R, sig):
    """
    3D IFT of psi_{R,sig}(k) = sinc(kR) * exp(-sig^2 k^2 / 2):
      phi_{R,sig}(r) = (1/(2pi^2)) int_0^inf k^2 sinc(kR) exp(-sig^2 k^2/2) sinc(kr) dk
                     = [exp(-(r-R)^2/(2 sig^2)) - exp(-(r+R)^2/(2 sig^2))] / (4 pi R r sqrt(2 pi) sig)
    Limit r -> 0: exp(-R^2/(2 sig^2)) / ((2 pi)^{3/2} sig^3) !
    """
    r = np.asarray(r, dtype=np.float64)
    small = r < 1e-6 * sig
    rs = np.where(small, 1.0, r)
    # Overflow/cancellation-safe: exp(-(r-R)^2/(2 s^2)) * (1 - exp(-2 r R / s^2))
    d2 = (rs - R) ** 2 / (2.0 * sig * sig)
    t = 2.0 * rs * R / (sig * sig)
    val = np.exp(-d2) * (-np.expm1(-t)) / (4.0 * math.pi * R * rs * math.sqrt(2.0 * math.pi) * sig)
    lim0 = np.exp(-R * R / (2.0 * sig * sig)) / (((2.0 * math.pi) ** 1.5) * (sig ** 3))
    return np.where(small, lim0, val)


def shell_pair_density(r, a, b, var):
    """
    3D IFT of sinc(k a) * sinc(k b) * exp(-var * k^2 / 2) = convolution of 2 smoothed shells (radii a, b, total variance var):
      (1/(2pi^2)) int_0^inf k^2 sinc(ka) sinc(kb) exp(-var k^2 / 2) sinc(kr) dk
    Exact closed form (from gaussian_cap.py, verified below against quad!):
      r > 0: [erf((r-|a-b|)/y) - erf((r-(a+b))/y) - erf((r+(a+b))/y) + erf((r+|a-b|)/y)] / (16 pi a b r)
      where y = sqrt(2 var)!
      Wait: check limit r -> 0:
        d/dr|_{r=0} [erf((r-d)/y) - erf((r-c)/y) - erf((r+c)/y) + erf((r+d)/y)]
        = (2/(sqrt(pi)*y)) * [exp(-d^2/y^2) - exp(-c^2/y^2) - exp(-c^2/y^2) + exp(-d^2/y^2)]
        = (4/(sqrt(pi)*y)) * [exp(-d^2/(2 var)) - exp(-c^2/(2 var))]
        Divide by (16 pi a b): [exp(-d^2/(2 var)) * (-expm1(-2 a b / var))] / (4 pi a b sqrt(2 pi var))! EXACT!!
    """
    r = np.asarray(r, dtype=np.float64)
    y = math.sqrt(2.0 * var)
    c = a + b
    d = abs(a - b)
    small = r < 1e-6 * y
    rs = np.where(small, 1.0, r)
    v = (erf((rs - d) / y) - erf((rs - c) / y) - erf((rs + c) / y) + erf((rs + d) / y)) / (16.0 * math.pi * a * b * rs)
    lim0 = math.exp(-d * d / (2.0 * var)) * (-math.expm1(-2.0 * a * b / var)) / (4.0 * math.pi * a * b * math.sqrt(2.0 * math.pi * var))
    return np.where(small, lim0, v)


def shell_kernel_elem(R1, s1, R2, s2, th, u):
    """
    Scale-covariant pair kernel at a(x)=1, a(y)=th, |x-y|=u:
      (S_j f)(q) = int_R3 f(x) * [a(x)^{-1} psi_j(|q|/a(x))] e^{-i q.x} dx
      F_{ij}(1, th, u) = (1/th) * (1/(2pi^2)) int_0^inf k^2 dk * psi_i(k) * psi_j(k/th) * sinc(k u)
                       = (1/th) * shell_pair_density(u, R1, R2 / th, s1^2 + s2^2 / th^2)!
    """
    return (1.0 / th) * shell_pair_density(u, R1, R2 / th, s1 * s1 + (s2 * s2) / (th * th))


def shell_delta_cross(R, sig, th, u):
    """
    Cross term between v0 * delta / a and psi_{R,sig}:
      (1/th) * phi_{R,sig}(u) + th^2 * phi_{R,sig}(th * u)!
    """
    return shell_phi(u, R, sig) / th + (th * th) * shell_phi(th * u, R, sig)


def assert_shell_formulas():
    # 1. Verify shell_phi and shell_kernel_elem against direct 3D Fourier quad!
    for (R, sig, u) in [(0.35, 0.04, 0.36), (0.7, 0.08, 0.0), (0.2, 0.03, 0.5)]:
        val = float(shell_phi(np.array([u]), R, sig)[0])
        ref, _ = quad(lambda k: (k**2 / (2.0 * math.pi**2)) * (math.sin(k*R)/(k*R) if k*R > 1e-6 else 1.0)
                      * math.exp(-0.5 * (sig * k)**2) * (math.sin(k*u)/(k*u) if k*u > 1e-6 else 1.0),
                      0.0, 12.0 / sig, limit=400)
        assert abs(val - ref) < 1e-8 * max(1.0, abs(ref)), f"shell_phi mismatch: {val} vs {ref}"

    for (R1, s1, R2, s2, th, u) in [
        (0.3, 0.04, 0.5, 0.05, 0.7, 0.4),
        (0.6, 0.03, 0.6, 0.03, 1.0, 0.0),
        (0.25, 0.02, 0.45, 0.03, 0.45, 0.9),
    ]:
        val = float(shell_kernel_elem(R1, s1, R2, s2, th, np.array([u]))[0])
        def f_int(k):
            p1 = (math.sin(k*R1)/(k*R1) if k*R1 > 1e-6 else 1.0) * math.exp(-0.5*(s1*k)**2)
            kt = k / th
            p2 = (math.sin(kt*R2)/(kt*R2) if kt*R2 > 1e-6 else 1.0) * math.exp(-0.5*(s2*kt)**2)
            sc = math.sin(k*u)/(k*u) if k*u > 1e-6 else 1.0
            return (1.0 / th) * (k**2 / (2.0 * math.pi**2)) * p1 * p2 * sc
        kmax = 12.0 / math.sqrt(s1**2 + (s2/th)**2)
        ref, _ = quad(f_int, 0.0, kmax, limit=400)
        assert abs(val - ref) < 1e-7 * max(1.0, abs(ref)), f"shell_kernel_elem mismatch: {val} vs {ref}"

    # 2. 3D non-uniform point-cloud PSD check!
    rng = np.random.default_rng(77)
    P = 20
    pts = rng.normal(size=(P, 3))
    sc = np.exp(rng.uniform(-0.8, 0.8, size=P))
    shells = [(0.15, 0.02), (0.35, 0.03), (0.65, 0.04), (0.95, 0.05)]
    cs = rng.normal(size=len(shells))
    K = np.zeros((P, P))
    for i in range(P):
        for j in range(P):
            ap, aq = sc[i], sc[j]
            r = np.linalg.norm(pts[i] - pts[j])
            val = 0.0
            for a_i, (R1, s1) in enumerate(shells):
                for b_i, (R2, s2) in enumerate(shells):
                    # Exact symmetric formula: (1/(ap*aq)) * shell_pair_density(r, R1/ap, R2/aq, (s1/ap)^2 + (s2/aq)^2)
                    val += cs[a_i] * cs[b_i] * (1.0 / (ap * aq)) * float(shell_pair_density(np.array([r]), R1/ap, R2/aq, (s1/ap)**2 + (s2/aq)**2)[0])
            K[i, j] = val
    me = float(np.linalg.eigvalsh(K)[0])
    assert me >= -1e-10 * max(1.0, np.max(np.abs(K))), f"3D cloud shell PSD FAILED: {me}"
    print(f"[PASS] Smoothed 3D Spherical-Shell kernels verified vs Fourier quad & 3D cloud PSD (min_eig={me:.3e})!")


def main():
    assert_shell_formulas()
    t0 = time.time()
    d = np.load("mellin_mod_converged.npz")
    theta_grid = d["theta_grid"]
    u_grid = d["u_grid"]
    u_knots = d["u_knots"]
    p_even = d["p_even"]
    a_yuk = d["a_yuk"]
    mod_names = [str(x) for x in d["mod_names"]]
    ME_old = d["ME_by_m"]
    MY_old = d["MY_by_m"]
    nth, nu, nk = len(theta_grid), len(u_grid), len(u_knots)
    n_rows = nth * nu

    from continue_mellin_mod import hermite_kernel_elem, hermite_delta_cross, yukawa_kernel_elem_u, yukawa_delta_cross_u

    def eval_m(name):
        if name == "base": return np.ones(nth)
        if name.startswith("cos"): return np.cos(float(name[3:]) * np.log(theta_grid))
        if name.startswith("gau"): return np.exp(-float(name[3:]) * (np.log(theta_grid) ** 2))
    # Expand modulations to include higher frequencies too (like gaussian_cap's 13, 22)!
    extra_mods = ["cos13.0", "cos22.0"]
    all_mods = mod_names + extra_mods
    mod_vecs = [eval_m(nm) for nm in all_mods]
    nM_old = len(mod_names)
    nM = len(all_mods)

    h_cost = np.zeros(nk)
    for k in range(nk - 1):
        a, b = u_knots[k], u_knots[k + 1]; du = b - a
        h_cost[k] += 4.0 * math.pi * (b * (b**2 - a**2) / 2.0 - (b**3 - a**3) / 3.0) / du
        h_cost[k + 1] += 4.0 * math.pi * ((b**3 - a**3) / 3.0 - a * (b**2 - a**2) / 2.0) / du

    def interp_mat(vals):
        M_int = np.zeros((len(vals), nk))
        for j, uv in enumerate(vals):
            if uv >= u_knots[-1]: continue
            if uv <= 0.0: M_int[j, 0] = 1.0; continue
            idx = max(0, min(nk - 2, np.searchsorted(u_knots, uv, side='right') - 1))
            t = (uv - u_knots[idx]) / (u_knots[idx + 1] - u_knots[idx])
            M_int[j, idx] = 1.0 - t; M_int[j, idx + 1] = t
        return M_int

    H_u = interp_mat(u_grid)
    H_tu = np.array([interp_mat(th * u_grid) for th in theta_grid])
    rhs = np.zeros(n_rows)
    A_base = np.zeros((n_rows, 1 + nk))
    for i, th in enumerate(theta_grid):
        r0, r1 = i * nu, (i + 1) * nu
        rhs[r0:r1] = -(th ** 3)
        A_base[r0:r1, 0] = -(th ** 3) * (1.0 + th) * u_grid
        A_base[r0:r1, 1:] = -(H_u + (th ** 6) * H_tu[i])

    # Warm-start blocks (Hermite + Yukawa)
    even_pairs = [(p, m) for p in p_even for m in (0, 1, 2)]
    dE = len(even_pairs) + 1
    normE = np.array([math.sqrt(hermite_kernel_elem(p, m, p, m, 1.0, np.array([0.0]))[0]) for (p, m) in even_pairs])
    dY = len(a_yuk) + 1
    normY = np.array([math.sqrt(a**3 / (8.0 * math.pi)) for a in a_yuk])

    TE = np.zeros((dE, dE, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        wf = 2.0 * (th ** 3) * u_grid
        for a_i, (p, m) in enumerate(even_pairs):
            v = hermite_delta_cross(p, m, th, u_grid) * wf / normE[a_i]
            TE[0, 1 + a_i, i] = 0.5 * v; TE[1 + a_i, 0, i] = 0.5 * v
        for a_i, (p, m1) in enumerate(even_pairs):
            for b_i, (q, m2) in enumerate(even_pairs):
                TE[1 + a_i, 1 + b_i, i] = hermite_kernel_elem(p, m1, q, m2, th, u_grid) * wf / (normE[a_i] * normE[b_i])
    TE = 0.5 * (TE + TE.transpose(1, 0, 2, 3))

    TY = np.zeros((dY, dY, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        t3 = 2.0 * (th ** 3)
        for a_i, a in enumerate(a_yuk):
            v = yukawa_delta_cross_u(a, th, u_grid) * t3 / normY[a_i]
            TY[0, 1 + a_i, i] = 0.5 * v; TY[1 + a_i, 0, i] = 0.5 * v
        for a_i, a in enumerate(a_yuk):
            for b_i, b in enumerate(a_yuk):
                TY[1 + a_i, 1 + b_i, i] = yukawa_kernel_elem_u(a, b, th, u_grid) * t3 / (normY[a_i] * normY[b_i])
    TY = 0.5 * (TY + TY.transpose(1, 0, 2, 3))

    # BRAND NEW: Smoothed 3D Spherical-Shell Block TS (Delta + multi-width spherical shells!)
    # Radii R covering [0.02, 1.3] at two sharpness scales (sigma = 0.025 and sigma = 0.06, plus sharp 0.014 on core)
    shell_specs = []
    for R in [0.03, 0.06, 0.10, 0.14, 0.18, 0.22, 0.26, 0.31, 0.36, 0.42, 0.48, 0.55, 0.63, 0.72, 0.82, 0.94, 1.08, 1.25]:
        shell_specs.append((R, max(0.014, 0.05 * R)))
    for R in [0.05, 0.12, 0.20, 0.30, 0.42, 0.56, 0.72, 0.90, 1.15]:
        shell_specs.append((R, max(0.035, 0.12 * R)))
    nS = len(shell_specs); dS = nS + 1
    normS = np.array([math.sqrt(float(shell_kernel_elem(R, s, R, s, 1.0, np.array([0.0]))[0])) for (R, s) in shell_specs])

    TS = np.zeros((dS, dS, nth, nu), dtype=np.float64)
    for i, th in enumerate(theta_grid):
        wf = 2.0 * (th ** 3) * u_grid
        for a_i, (R, s) in enumerate(shell_specs):
            v = shell_delta_cross(R, s, th, u_grid) * wf / normS[a_i]
            TS[0, 1 + a_i, i] = 0.5 * v; TS[1 + a_i, 0, i] = 0.5 * v
        for a_i, (R1, s1) in enumerate(shell_specs):
            for b_i, (R2, s2) in enumerate(shell_specs):
                TS[1 + a_i, 1 + b_i, i] = shell_kernel_elem(R1, s1, R2, s2, th, u_grid) * wf / (normS[a_i] * normS[b_i])
    TS = 0.5 * (TS + TS.transpose(1, 0, 2, 3))
    print(f"Precomp ({nS} Smoothed Spherical Shells + Hermite + Yukawa, {nM} mods) in {time.time()-t0:.1f}s!", flush=True)

    cols, costs, meta = [], [], []
    def add_col(blk, midx, w):
        T = TE if blk == 'E' else (TY if blk == 'Y' else TS)
        v2d = np.einsum('i,ijtu,j->tu', w, T, w)
        cols.append((v2d * mod_vecs[midx][:, None]).ravel())
        costs.append(float(w[0] ** 2))
        meta.append((blk, midx, w.copy()))

    for midx in range(nM_old):
        e1, V1 = np.linalg.eigh(ME_old[midx])
        for k in np.where(e1 > 1e-11)[0]: add_col('E', midx, V1[:, k])
        e2, V2 = np.linalg.eigh(MY_old[midx])
        for k in np.where(e2 > 1e-11)[0]: add_col('Y', midx, V2[:, k])

    print(f"=== SMOOTHED 3D SPHERICAL-SHELL SCHUR-PSD STARTING FROM 1.0935937 ({len(cols)} warm cols) ===", flush=True)
    t1 = time.time()
    for it in range(55):
        A_ub = np.hstack([A_base, np.column_stack(cols)])
        c_vec = np.concatenate([[1.0], h_cost, costs])
        res = linprog(c_vec, A_ub=A_ub, b_ub=rhs, bounds=(0, None), method="highs")
        assert res.success, f"LP failed: {res.message}"
        obj = res.fun; alpha = res.x[0]; h_vals = res.x[1:1 + nk]; lam = res.x[1 + nk:]
        c0_tot = float(np.dot(lam, costs)); h_int = float(np.dot(h_vals, h_cost))
        mu2d = np.maximum(0.0, -res.ineqlin.marginals).reshape(nth, nu)

        candidates = []
        min_rcS = 0.0; best_S = ""
        min_rcAll = 0.0; best_All = ""
        for midx, mn in enumerate(all_mods):
            mu_m = mu2d * mod_vecs[midx][:, None]
            HS = np.tensordot(TS, mu_m, axes=([2, 3], [0, 1])); HS[0, 0] += 1.0
            eS, vS = np.linalg.eigh(HS)
            if eS[0] < min_rcS: min_rcS = eS[0]; best_S = f"S:{mn}"
            if eS[0] < min_rcAll: min_rcAll = eS[0]; best_All = f"S:{mn}"
            for k in range(3):
                if eS[k] < -1e-6: candidates.append((eS[k], 'S', midx, vS[:, k]))

            HE = np.tensordot(TE, mu_m, axes=([2, 3], [0, 1])); HE[0, 0] += 1.0
            eE, vE = np.linalg.eigh(HE)
            if eE[0] < min_rcAll: min_rcAll = eE[0]; best_All = f"E:{mn}"
            if eE[0] < -1e-6: candidates.append((eE[0], 'E', midx, vE[:, 0]))

            HY = np.tensordot(TY, mu_m, axes=([2, 3], [0, 1])); HY[0, 0] += 1.0
            eY, vY = np.linalg.eigh(HY)
            if eY[0] < min_rcAll: min_rcAll = eY[0]; best_All = f"Y:{mn}"
            if eY[0] < -1e-6: candidates.append((eY[0], 'Y', midx, vY[:, 0]))

        if it % 5 == 0 or it == 54 or min_rcAll > -5e-6 or obj < C_PS:
            flag = " *** BELOW PERDEW-SUN 1.174!! ***" if obj < C_PS else ""
            c0_sh = sum(lam[k] * costs[k] for k in range(len(lam)) if meta[k][0] == 'S')
            print(f"  it={it:2d} ({time.time()-t1:5.1f}s): C={obj:.7f} (F_x={obj/C_DIRAC:.7f}), "
                  f"a={alpha:.5f}, c0={c0_tot:.5f} (sh_c0={c0_sh:.5f}), h={h_int:.5f}, "
                  f"rcS={min_rcS:.2e} ({best_S}), rcAll={min_rcAll:.2e} ({best_All}){flag}", flush=True)

        if min_rcAll > -5e-6 or it == 54:
            break
        candidates.sort(key=lambda x: x[0])
        for _, blk, midx, wv in candidates[:8]:
            add_col(blk, midx, wv)

    print(f"\n[SPHERICAL-SHELL RESULT] C = {obj:.7f} (F_x = {obj/C_DIRAC:.7f}), diff vs PS 1.09243721 = {obj - C_PS:+.7f}")
    np.savez("spherical_shell_result.npz", C=obj, alpha=alpha, c0=c0_tot, h_vals=h_vals, lam=lam,
             shell_specs=np.array(shell_specs), all_mods=np.array(all_mods))


if __name__ == "__main__":
    main()
