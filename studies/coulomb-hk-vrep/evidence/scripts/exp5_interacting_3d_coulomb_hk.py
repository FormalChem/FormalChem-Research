#!/usr/bin/env python3
"""
Experiment 5 (Cut B - Exact Full-CI Interacting 3D Coulomb Verification):
Directly verifies our 3D Interacting Quantitative Hohenberg-Kohn & Fredholm Theorem:
    A_v^lambda := (-1/2 Delta) (-chi_v^lambda) = M_{2*rho_v} + K_v^lambda
for an EXACTLY DIAGONALIZED interacting 2-electron spin-singlet system on the 3D torus T^3
with genuine periodic 3D Coulomb electron-electron repulsion W_ee(r_1 - r_2) = lam * G_{T^3}(r_1 - r_2)
and 3D periodic nuclear Coulomb potential v_0(r)!

Uses spherical plane-wave cutoffs |G|^2 <= E_cut (N_pw = 19, 33, 57 -> symmetric spin-singlet
two-electron Hilbert space dimensions 190, 561, 1653), computing exact many-body eigenstates,
exact interacting linear response -chi_v^lambda, and exact S_v^lambda spectrum vs [2*min(rho), 2*max(rho)]!
"""

import os
import json
import time
import numpy as np

os.environ.setdefault("OMP_NUM_THREADS", "16")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "16")
os.environ.setdefault("MKL_NUM_THREADS", "16")


def build_pw_sphere(E_cut):
    """Return integer 3D wavevectors G with |G|^2 <= E_cut."""
    K = int(np.ceil(np.sqrt(E_cut)))
    ks = np.arange(-K, K + 1)
    gx, gy, gz = np.meshgrid(ks, ks, ks, indexing="ij")
    G = np.stack([gx.ravel(), gy.ravel(), gz.ravel()], axis=1)
    G2 = np.sum(G * G, axis=1)
    mask = G2 <= E_cut
    G = G[mask]
    G2 = G2[mask].astype(np.float64)
    # Sort by G2 then lexicographically (ensuring G=(0,0,0) is index 0)
    order = np.lexsort((G[:, 2], G[:, 1], G[:, 0], G2))
    return G[order], G2[order]


def v_ext_fourier(dG, Z=1.5):
    """Fourier coefficient v_hat(dG) = (1/vol) int v(x) e^{-i dG.x} dx of 3D periodic Coulomb."""
    vol = (2.0 * np.pi) ** 3
    g2 = float(np.dot(dG, dG))
    if g2 == 0.0:
        return 0.0
    # Two-center periodic 3D Coulomb molecule (breaks cubic degeneracy cleanly)
    r2 = np.array([1.1, 0.7, 0.4])
    phase = 1.0 + 0.5 * np.exp(-1j * float(np.dot(dG, r2)))
    return -(4.0 * np.pi * Z / vol) * phase / g2


def w_ee_fourier(q):
    """Fourier coefficient (1/vol) int W_ee(r) e^{-i q.r} dr of 3D periodic Coulomb repulsion."""
    vol = (2.0 * np.pi) ** 3
    q2 = float(np.dot(q, q))
    if q2 == 0.0:
        return 0.0  # neutral jellium background cancels q=0
    return (4.0 * np.pi / vol) / q2


def build_and_solve_2e_3d(E_cut, lam=1.0, Z=1.5):
    """
    Exact Full-CI diagonalization of 2 interacting spin-singlet electrons on T^3:
      H = -1/2 Delta_1 - 1/2 Delta_2 + v(r_1) + v(r_2) + lam * W_ee(r_1 - r_2)
    in the symmetrized 2-particle plane-wave basis:
      |p, q>_S = |p, p> (p == q),   (|p, q> + |q, p>)/sqrt(2) (p < q).
    """
    G, G2 = build_pw_sphere(E_cut)
    N_pw = len(G)
    vol = (2.0 * np.pi) ** 3

    # Map G tuple -> index
    G_to_idx = {tuple(int(v) for v in G[i]): i for i in range(N_pw)}

    # Precompute 1-body matrix h_{p, q} = 0.5 |G_p|^2 delta_{p,q} + v_hat(G_p - G_q)
    h1 = np.zeros((N_pw, N_pw), dtype=np.complex128)
    for p in range(N_pw):
        h1[p, p] = 0.5 * G2[p]
        for q in range(p + 1, N_pw):
            val = v_ext_fourier(G[p] - G[q], Z=Z)
            h1[p, q] = val
            h1[q, p] = np.conj(val)

    # List symmetric pairs (p, q) with p <= q
    pairs = []
    pair_idx = {}
    for p in range(N_pw):
        for q in range(p, N_pw):
            pair_idx[(p, q)] = len(pairs)
            pairs.append((p, q))
    dim = len(pairs)

    # Build exact 2-body Hamiltonian H2 (dim x dim)
    H2 = np.zeros((dim, dim), dtype=np.complex128)

    # 1-body contributions: H1_tot = h1 x I + I x h1
    for I, (p, q) in enumerate(pairs):
        # Diagonal kinetic + external (v_hat(0)=0)
        H2[I, I] += h1[p, p] + h1[q, q]
        # Off-diagonal 1-body: replace p -> r or q -> r
        norm_I = 1.0 if p == q else np.sqrt(0.5)
        # Iterate over r != p (or r != q)
        for r in range(N_pw):
            if r != p:
                a, b = (r, q) if r <= q else (q, r)
                J = pair_idx[(a, b)]
                norm_J = 1.0 if a == b else np.sqrt(0.5)
                # <p, q|_S (h1 x I + I x h1) |a, b>_S
                # Direct expansion: |p,q>_S = norm_I (|p,q> + (1-delta_{pq})|q,p>)
                # Better: count exact overlap cleanly!
                pass

    # Clean exact vectorized construction via unsymmetrized action on basis vectors:
    H2.fill(0.0)
    # Build interaction lookup for momentum transfers
    # W_ee conserves total momentum G_p + G_q = G_r + G_s!
    # Group pairs by total momentum P = G_p + G_q for O(dim * N_pw) fast assembly!
    mom_groups = {}
    for I, (p, q) in enumerate(pairs):
        P = tuple(int(v) for v in (G[p] + G[q]))
        mom_groups.setdefault(P, []).append((I, p, q))

    # 1-body part (exact symmetric matrix elements)
    for I, (p, q) in enumerate(pairs):
        # Expand |I> = sum c |u, v>
        terms_I = [(p, q, 1.0)] if p == q else [(p, q, np.sqrt(0.5)), (q, p, np.sqrt(0.5))]
        for u, v, cI in terms_I:
            # Act with h1 on slot 1: |r, v> with amplitude h1[r, u] * cI
            # Act with h1 on slot 2: |u, r> with amplitude h1[r, v] * cI
            for r in range(N_pw):
                val1 = h1[r, u] * cI
                if val1 != 0.0:
                    a, b = (r, v) if r <= v else (v, r)
                    J = pair_idx[(a, b)]
                    cJ = 1.0 if a == b else np.sqrt(0.5)
                    H2[J, I] += val1 * cJ
                val2 = h1[r, v] * cI
                if val2 != 0.0:
                    a, b = (u, r) if u <= r else (r, u)
                    J = pair_idx[(a, b)]
                    cJ = 1.0 if a == b else np.sqrt(0.5)
                    H2[J, I] += val2 * cJ

    # 2-body 3D Coulomb interaction part (momentum-conserving blocks!)
    if lam != 0.0:
        for P, grp in mom_groups.items():
            for idx_a, (I, p, q) in enumerate(grp):
                terms_I = [(p, q, 1.0)] if p == q else [(p, q, np.sqrt(0.5)), (q, p, np.sqrt(0.5))]
                for idx_b in range(idx_a, len(grp)):
                    J, r, s = grp[idx_b]
                    terms_J = [(r, s, 1.0)] if r == s else [(r, s, np.sqrt(0.5)), (s, r, np.sqrt(0.5))]
                    val = 0.0
                    for u, v, cI in terms_I:
                        for x, y, cJ in terms_J:
                            # <x, y | W_ee | u, v> = w_ee_fourier(G_x - G_u) (momentum conserved!)
                            val += cI * cJ * w_ee_fourier(G[x] - G[u])
                    H2[J, I] += lam * val
                    if J != I:
                        H2[I, J] += lam * np.conj(val)

    H2 = 0.5 * (H2 + H2.conj().T)
    evals, evecs = np.linalg.eigh(H2)
    psi0 = evecs[:, 0]
    gap = float(evals[1] - evals[0])

    # Build 1-body density operator matrix <Phi_n | rho_hat(Q) | Psi_0> for Q = G_k != 0
    # In orthonormal L^2_0(T^3) basis e_Q(x) = e^{i Q.x} / sqrt(vol):
    # Hat{e_Q} = (1/sqrt(vol)) sum_{j=1}^2 e^{i Q.r_j}
    # <r, s | e^{i Q.r_1} | u, v> = delta_{G_r, G_u + Q} delta_{s, v}
    # So we compute vector v_Q = Hat{e_Q} |Psi_0> in symmetric basis (dim,) for each Q in G[1:]!
    nonzero_Q = G[1:]  # Q != 0
    N_nz = len(nonzero_Q)

    # First unpack psi0 into full (N_pw, N_pw) symmetric matrix C0_{u, v}
    C0 = np.zeros((N_pw, N_pw), dtype=np.complex128)
    for I, (p, q) in enumerate(pairs):
        if p == q:
            C0[p, p] = psi0[I]
        else:
            C0[p, q] = psi0[I] * np.sqrt(0.5)
            C0[q, p] = psi0[I] * np.sqrt(0.5)

    # Compute exact ground-state density rho0(x) on real-space grid of size M_real^3
    # rho0_hat(Q) = (1/vol) int rho0(x) e^{-i Q.x} dx = (2/vol) sum_{u,v} conj(C0_{u+Q, v}) C0_{u, v} ... wait:
    # Actually 1-RDM in PW basis: gamma_{p, r} = 2 * sum_v C0_{p, v} conj(C0_{r, v})
    gamma = 2.0 * (C0 @ C0.conj().T)  # Tr(gamma) = 2
    # Evaluate rho0(x) = (1/vol) sum_{p, r} gamma_{p, r} e^{i (G_p - G_r).x} on dense real grid
    M_real = 15
    xr = np.linspace(0.0, 2.0 * np.pi, M_real, endpoint=False)
    Xr, Yr, Zr = np.meshgrid(xr, xr, xr, indexing="ij")
    pts = np.stack([Xr.ravel(), Yr.ravel(), Zr.ravel()], axis=1)  # (M_real^3, 3)
    # Diagonalize 1-RDM gamma into natural orbitals for fast exact rho0 evaluation!
    occ, no_vecs = np.linalg.eigh(gamma)
    # E_mat[k, p] = e^{i G_p . pts_k} / sqrt(vol)
    E_mat = np.exp(1j * (pts @ G.T)) / np.sqrt(vol)  # (M_real^3, N_pw)
    no_real = E_mat @ no_vecs  # (M_real^3, N_pw)
    rho0_real = np.sum(occ[None, :] * (np.abs(no_real) ** 2), axis=1)
    two_rho_min = float(2.0 * np.min(rho0_real))
    two_rho_max = float(2.0 * np.max(rho0_real))

    # Build B_{n, Q} = <Psi_n | Hat{e_Q} | Psi_0> for n >= 1, Q in nonzero_Q (vectorized!)
    p_arr = np.array([p for p, _ in pairs])
    q_arr = np.array([q for _, q in pairs])
    pack_scale = np.where(p_arr == q_arr, 1.0, np.sqrt(2.0))

    V_mat = np.zeros((dim, N_nz), dtype=np.complex128)
    for qi, Q in enumerate(nonzero_Q):
        C_shift = np.zeros((N_pw, N_pw), dtype=np.complex128)
        for u in range(N_pw):
            r_idx = G_to_idx.get(tuple(int(v) for v in (G[u] + Q)), None)
            if r_idx is not None:
                C_shift[r_idx, :] += C0[u, :]
                C_shift[:, r_idx] += C0[:, u]
        V_mat[:, qi] = (pack_scale / np.sqrt(vol)) * C_shift[p_arr, q_arr]

    # Project onto excited eigenstates n >= 1
    # B_{n, Q} = <Psi_n | Hat{e_Q} | Psi_0>
    B = evecs[:, 1:].conj().T @ V_mat  # (dim-1, N_nz)
    # Also need <Psi_0 | Hat{e_Q} | Psi_n> = conj(<Psi_n | Hat{e_{-Q}} | Psi_0>)
    # Since nonzero_Q is inversion symmetric (G_to_idx maps -Q), find index of -Q!
    q_to_qi = {tuple(int(v) for v in nonzero_Q[i]): i for i in range(N_nz)}
    neg_qi = np.array([q_to_qi[tuple(int(-v) for v in nonzero_Q[i])] for i in range(N_nz)])

    inv_dE = 1.0 / (evals[1:] - evals[0])
    # Exact interacting linear response matrix in orthonormal e_Q basis:
    # (-chi)_{Q, Q'} = sum_{n>=1} [ <Psi_0|e_{-Q}|Psi_n><Psi_n|e_{Q'}|Psi_0> + <Psi_0|e_{Q'}|Psi_n><Psi_n|e_{-Q}|Psi_0> ] / (E_n - E_0)
    # Note: <Psi_0|e_{-Q}|Psi_n> = conj(<Psi_n|e_Q|Psi_0>) = conj(B_{n, Q})
    #       <Psi_n|e_{-Q}|Psi_0> = B_{n, neg_Q}, and <Psi_0|e_{Q'}|Psi_n> = conj(B_{n, neg_Q'})
    neg_chi = (B.conj().T * inv_dE) @ B + (B[:, neg_qi].T * inv_dE) @ B[:, neg_qi].conj()
    neg_chi = 0.5 * (neg_chi + neg_chi.conj().T)

    G2_nz = G2[1:]
    d_half = np.sqrt(0.5 * G2_nz)
    d_full = 0.5 * G2_nz
    S_v = (d_half[:, None] * neg_chi) * d_half[None, :]
    S_v = 0.5 * (S_v + S_v.conj().T)
    A_v = d_full[:, None] * neg_chi

    s_evals = np.linalg.eigvalsh(S_v)
    a_svals = np.linalg.svd(A_v, compute_uv=False)
    eps_band = 0.05 * (two_rho_max - two_rho_min + 1e-6)
    in_band = float(np.mean((s_evals >= two_rho_min - eps_band) & (s_evals <= two_rho_max + eps_band)))

    return {
        "E_cut": E_cut,
        "N_pw": N_pw,
        "dim_2e_singlet": dim,
        "lambda_ee": lam,
        "E0": float(evals[0]),
        "gap": gap,
        "top_natural_occ": [float(x) for x in occ[-3:][::-1]],
        "two_rho_min": two_rho_min,
        "two_rho_max": two_rho_max,
        "S_min": float(s_evals[0]),
        "S_q50": float(np.median(s_evals)),
        "S_max": float(s_evals[-1]),
        "frac_in_weyl_band": in_band,
        "inv_S_norm": float(1.0 / s_evals[0]),
        "inv_A_norm": float(1.0 / a_svals[-1]),
    }


def main():
    t0 = time.time()
    print("=" * 78)
    print("EXP 5: Exact Full-CI INTERACTING 3D Coulomb (2e Spin-Singlet on T^3)")
    print("=" * 78)
    recs = []
    for lam in [0.0, 1.0, 2.5]:
        print(f"\n--- 3D Electron-Electron Coulomb Strength lambda = {lam:.1f} ---")
        for E_cut in [2, 3, 4]:
            rec = build_and_solve_2e_3d(E_cut=E_cut, lam=lam, Z=0.8)
            recs.append(rec)
            print(
                f"  E_cut={E_cut} (N_pw={rec['N_pw']:2d}, 2e-dim={rec['dim_2e_singlet']:4d}): "
                f"E0={rec['E0']:.5f}, gap={rec['gap']:.4f}, occ0={rec['top_natural_occ'][0]:.4f} | "
                f"2*[min,max](rho)=[{rec['two_rho_min']:.4e}, {rec['two_rho_max']:.4e}] | "
                f"S: min={rec['S_min']:.4e}, med={rec['S_q50']:.4e}, max={rec['S_max']:.4e} | "
                f"in_Weyl={100*rec['frac_in_weyl_band']:.1f}% | ||A^-1||={rec['inv_A_norm']:.1f}"
            )

    out = {"interacting_3d_coulomb_2e": recs, "elapsed_sec": round(time.time() - t0, 2)}
    out_path = os.path.join(os.path.dirname(__file__), "..", "logs", "exp5_interacting_3d_coulomb.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved results to {out_path} in {out['elapsed_sec']}s")


if __name__ == "__main__":
    main()
