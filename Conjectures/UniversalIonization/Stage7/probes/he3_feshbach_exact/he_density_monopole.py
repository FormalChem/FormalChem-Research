"""Monopole cancellation for the k=2 Feshbach sector.

For the outer electron at r3 outside the neutral-He charge cloud, the DIRECT
electrostatic potential it feels is
    V_dir(r3) = <Phi_He| 1/|x1-x3| + 1/|x2-x3| - 2/r3 |Phi_He>.
Newton's theorem for the spherical He density n(r) gives
    V_dir(r3) = (Q_in(r3) - 2)/r3 + 4*pi * int_{r3}^inf n(r) r dr,
with Q_in(r3)=4*pi*int_0^{r3} n r^2 dr the enclosed electron charge.  Since He is
neutral (Q_total = 2 = Z) and n decays like exp(-2*zeta*r), V_dir(r3) -> 0 FASTER
than any power of 1/r3.  Hence the leading long-range interaction is NOT the monopole
but the second-order induced-dipole polarization -alpha/(2 r3^4) handled by Feshbach.

This script builds the He ground-state spin-summed 1-RDM from the CI vector, forms the
spherical radial density, and tabulates V_dir(r3) to exhibit its exponential decay.
Pure CPU, numpy only.
"""
import json
from pathlib import Path
import numpy as np
import hecore as hc

ROOT = Path(__file__).resolve().parent


def rdm_via_action(c, dets, norb):
    index = {m: i for i, m in enumerate(dets)}
    gamma = np.zeros((norb, norb))
    for ps in range(norb):
        for qs in range(norb):
            val = 0.0
            for spin in (0, 1):
                p = 2 * ps + spin
                q = 2 * qs + spin
                for a, mask in enumerate(dets):
                    if not (mask & (1 << q)):
                        continue
                    m1, s1 = hc.remove(mask, q)           # annihilate q
                    if (p != q) and (m1 & (1 << p)):
                        continue
                    # create p
                    sign_p = (-1) ** ((m1 & ((1 << p) - 1)).bit_count())
                    m2 = m1 | (1 << p)
                    b = index.get(m2)
                    if b is None:
                        continue
                    val += c[b] * c[a] * s1 * sign_p
            gamma[ps, qs] = val
    return gamma


def main():
    R = 30
    h, eri, eric, ell, aux = hc.basis(R, order=300)
    mat, dets = hc.ci_matrix(h, eri, 2)
    w, v = np.linalg.eigh(mat)
    c = v[:, 0]
    norb = len(ell)
    gamma = rdm_via_action(c, dets, norb)
    trace = float(np.trace(gamma))

    # Spherical radial density D(r) with int D dr = N = 2, built from u = r*R orbitals.
    values, r, wr = aux
    u = values(r)                                  # (nodes, norb)
    # same-ell blocks contribute to the spherically averaged radial density
    same = (ell[:, None] == ell)
    g = gamma * same
    D = np.einsum('ni,ij,nj->n', u, g, u)          # radial density in u-space: D(r)=sum g_ij u_i u_j
    norm = float(np.sum(wr * D))                    # should be ~ N = 2

    # Newton-theorem direct potential on a grid of r3.
    r3s = np.linspace(1.0, 12.0, 45)
    rows = []
    for r3 in r3s:
        inside = r <= r3
        Q_in = float(np.sum(wr[inside] * D[inside]))                 # 4pi int_0^{r3} n r^2 dr
        tail = float(np.sum(wr[~inside] * D[~inside] / r[~inside]))  # 4pi int_{r3}^inf n r dr
        V = (Q_in - 2.0) / r3 + tail
        rows.append(dict(r3=float(r3), Q_in=Q_in, V_direct=V,
                         polarization_minus_alpha_2r4=-1.383192 / (2 * r3**4)))

    out = dict(
        description="Monopole cancellation (Newton) for the He core seen by the outer electron.",
        box_R=R, rdm_trace=trace, radial_density_norm=norm,
        statement=("V_direct(r3) decays exponentially; |V_direct| falls below the "
                   "polarization scale alpha/(2 r3^4) only at small r3 because V_direct "
                   "vanishes super-polynomially while -alpha/(2r4) is the true tail."),
        table=rows,
    )
    (ROOT / "he_density_monopole.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"RDM trace={trace:.6f} (N=2)  radial-density norm={norm:.6f}")
    print(" r3    Q_in(r3)   V_direct      -alpha/2r4")
    for row in rows[::4]:
        print(f"{row['r3']:5.2f}  {row['Q_in']:.5f}  {row['V_direct']:+.3e}   "
              f"{row['polarization_minus_alpha_2r4']:+.3e}")


if __name__ == "__main__":
    main()
