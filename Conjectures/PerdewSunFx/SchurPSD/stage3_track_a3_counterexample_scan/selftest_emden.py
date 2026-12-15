"""Validate the Lane--Emden (n=3) droplet and the sharp constant C_1.

Checks
  1. first zero s1 of the Emden function;
  2. the Emden identity K/J4 = 3*pi on the dimensionless profile;
  3. C_1 = K/(J4 * J3^{2/3}) reproduces 1.0918171857861902 to < 1e-12;
  4. the mass-1 droplet has D(rho)/I(rho) == C_1 (1D exact quadrature);
  5. the exact cube test separates C_1 from C_PS.
"""
import math
import time

import numpy as np

import a3core as core


def main():
    t0 = time.monotonic()
    d = core.EmdenDroplet(beta=1.0, n_tab=12001)
    s, w, wp = d.s, d.w, d.wp

    # 1. support radius
    print(f"support radius R (beta=1)      = {d.R:.15f}   (expected {core.S1:.15f})")
    print(f"w at s1 (table end)            = {w[-1]:.3e}")

    # mass-1 droplet: exact 1D quantities
    D = d.coulomb_self()
    I = d.density_moment()
    ratio = D / I
    # mass check
    r = np.linspace(0, d.R, 200001)
    mass = 4 * math.pi * np.trapezoid(d.rho(r) * r**2, r)

    # dimensionless constants K, J3, J4 from the profile
    K = D * 2.0  # 2D = K * A^2 beta^{-5}
    # reconstruct K/J4*... directly:  ratio = K/J4 * A^{2/3} beta^{-2}
    # with A = beta^3/J3  ->  ratio = K/J4 * beta^2/J3^{2/3}/beta^2
    J3, J4 = d.J3, d.J4
    C1_analytic = K / (J4 * J3 ** (2.0 / 3.0))
    print(f"mass integral                  = {mass:.15f}")
    print(f"D/I (exact 1D quadrature)      = {ratio:.15f}")
    print(f"K/J4 (Emden identity, = 3pi)   = {2*D/(J4*d.A**2*d.beta**-5):.15f}"
          f"   vs 3pi = {3*math.pi:.15f}")
    print(f"C_1 from 1D constants          = {C1_analytic:.16f}")
    print(f"C_1 quoted in plan             = {core.C_1_PLAN:.16f}")
    print(f"|difference|                   = {abs(C1_analytic-core.C_1_PLAN):.3e}")

    # 5. threshold arithmetic
    print(f"C_Dirac                        = {core.C_DIRAC:.16f}")
    print(f"C_PS                           = {core.C_PS:.16f}")
    print(f"cube_test(C_PS)                = {core.cube_test(core.C_PS):+.6e}  (should be ~0)")
    print(f"cube_test(C_1)                 = {core.cube_test(ratio):+.6e}  (should be <0)")
    print(f"exceeds_ps(C_1)                = {core.exceeds_ps(ratio)}")
    print(f"C_PS - C_1                     = {core.ratio_margin(ratio):.6e}")
    print(f"elapsed {time.monotonic()-t0:.2f} s")


if __name__ == "__main__":
    main()
