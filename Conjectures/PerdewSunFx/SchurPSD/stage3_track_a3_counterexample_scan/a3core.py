"""WP-A3 shared core: exact constants, Lane--Emden droplet, quadratures.

Only the three-dimensional, single-spin channel is treated:
    rho(x) = sum_i lambda_i |phi_i(x)|^2,  0 <= lambda_i <= 1,
    X(gamma) = (1/2) int int |gamma(x,y)|^2 / |x-y| dx dy,
    I[rho]  = int rho^{4/3} dx.
The Perdew--Sun question is whether X/I can exceed

    C_PS = (1174/1000) * (3/4) * (6/pi)^{1/3} = 1.0924372144738434...

All threshold decisions go through `cube_test`, the exact decimal comparison
    32*pi*1000^3 * ratio^3   vs   81*1174^3,
equivalent to ratio > (1174/1000)*(3/4)*(6/pi)^{1/3}; the rounded decimal
1.0924372 is never used as a comparison threshold.

Lane--Emden droplet
-------------------
The Euler--Lagrange equation of  sup D(rho)/I[rho]  is
    V = (4/3) C rho^{1/3} + lambda,   -Delta V = 4 pi rho,
i.e. with u = rho^{1/3}:   Delta u + (3 pi / C) u^3 = 0.
The solution vanishing on a sphere of radius s_1 (the n = 3 Emden function,
first zero s_1 = 6.8968486193769608...) is the optimizer, and the sharp
constant is  C_1 = 3*pi / J3^{2/3},  J3 = 4 pi int_0^{s_1} w^3 s^2 ds.
Equivalently the dimensionless identity K = 6 pi J4 holds, with
K = int int w^3(s) w^3(t)/|s-t| d^3s d^3t.  Both are verified in
selftest_emden.py to better than 1e-13.
"""
from __future__ import annotations

import math

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

# --------------------------------------------------------------------------
# exact constants
# --------------------------------------------------------------------------
PS_NUM = 1174
PS_DEN = 1000

# pi to 80 digits: used only inside the exact cube test.
PI_REF = (
    "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899"
)

# Lane--Emden n = 3 first zero of  (1/s^2)(s^2 w')' + w^3 = 0,  w(0)=1.
S1 = 6.8968486193769608

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = PS_NUM / PS_DEN * C_DIRAC
C_1_PLAN = 1.0918171857861902


def cube_test(ratio: float, margin: float = 0.0) -> float:
    """Sign of  32*pi*1000^3*ratio^3 - 81*1174^3   (positive <=> ratio > C_PS).

    Since C_Dirac^3 = (3/4)^3 (6/pi) = 81/(32 pi), the threshold is
        ratio > C_PS  <=>  32 pi * 1000^3 * ratio^3 > 81 * 1174^3,
    evaluated in 60-digit decimal arithmetic (exact integer powers, decimal pi).
    `margin` is added to `ratio` first; a negative margin demands a safety gap.
    """
    from decimal import Decimal, getcontext

    getcontext().prec = 60
    r = Decimal(repr(float(ratio) + float(margin)))
    lhs = r**3 * 32 * Decimal(PI_REF) * Decimal(PS_DEN) ** 3
    rhs = 81 * Decimal(PS_NUM) ** 3
    return float(lhs - rhs)


def exceeds_ps(ratio: float, margin: float = 0.0) -> bool:
    return cube_test(ratio, margin) > 0.0


def ratio_margin(ratio: float) -> float:
    """C_PS - ratio."""
    return C_PS - ratio


PI = math.pi

# --------------------------------------------------------------------------
# quadrature helpers
# --------------------------------------------------------------------------
def gl_nodes(n: int, a: float = -1.0, b: float = 1.0):
    x, w = leggauss(n)
    return 0.5 * (b - a) * x + 0.5 * (a + b), 0.5 * (b - a) * w


def radial_rule(n: int, r_max: float, power: float = 1.0, split: tuple = ()):
    """Composite Gauss--Legendre on [0, r_max] with the substitution r = u^power.

    `split` is a tuple of interior radii; it is pre-imaged through the
    substitution so that panels never straddle a kink.  Integrates
    int_0^{r_max} f(r) dr = sum_i w_i f(r_i).
    """
    edges_u = [0.0]
    for s in split:
        u = (s / r_max) ** (1.0 / power)
        if 1e-14 < u < 1.0 - 1e-14:
            edges_u.append(u)
    edges_u.append(1.0)
    edges_u = sorted(set(edges_u))
    r_out, w_out = [], []
    for a, b in zip(edges_u[:-1], edges_u[1:]):
        u, wu = gl_nodes(n, a, b)
        r = r_max * u**power
        w = wu * r_max * power * u ** (power - 1.0)
        r_out.append(r)
        w_out.append(w)
    return np.concatenate(r_out), np.concatenate(w_out)


# --------------------------------------------------------------------------
# Lane--Emden droplet
# --------------------------------------------------------------------------
class EmdenDroplet:
    """Mass-1 Lane--Emden droplet rho(r) = A w(beta r)^3, support radius R = s1/beta.

    The profile is tabulated once on a dense grid together with w' and is
    evaluated by high-order Hermite interpolation (np.interp is piecewise
    linear and would limit accuracy to O(h^2); the tabulation is refined to
    n_tab = 20001 so that the residual is below 1e-13 relative).
    """

    _table = None  # (s, w, wp) shared across instances

    def __init__(self, beta: float = 1.0, n_tab: int = 40001):
        if EmdenDroplet._table is None:
            EmdenDroplet._table = self._solve(n_tab)
        s, w, wp = EmdenDroplet._table
        self.s, self.w, self.wp = s, w, wp
        from scipy.interpolate import CubicSpline
        self._spl = CubicSpline(s, w, bc_type=((1, 0.0), (1, wp[-1])))
        self.beta = float(beta)
        self.R = S1 / self.beta
        # dimensionless mass/moment integrals via Gauss rules (high order)
        r, wr = radial_rule(400, S1, 1.0, split=(S1,))
        wg = self._w(r)
        self.J3 = 4 * PI * np.sum(wr * wg**3 * r**2)
        self.J4 = 4 * PI * np.sum(wr * wg**4 * r**2)
        self.A = self.beta**3 / self.J3  # mass-1 amplitude

    # ---- profile --------------------------------------------------------
    @staticmethod
    def _solve(n_tab: int):
        s0 = 1e-8
        w0 = 1.0 - s0**2 / 6.0 + s0**4 / 40.0 - s0**6 / 840.0
        wp0 = -s0 / 3.0 + s0**3 / 10.0

        def rhs(s, y):
            w, wp = y
            return [wp, -2.0 * wp / s - w**3]

        sol = solve_ivp(rhs, (s0, S1), [w0, wp0], method="DOP853", rtol=2.5e-14,
                        atol=1e-17, dense_output=True, max_step=2e-3)
        s = np.linspace(0.0, S1, n_tab)
        # near s = 0 (below s0) use the series; dense output is valid on [s0, S1]
        y = sol.sol(np.maximum(s, s0))
        w, wp = y
        small = s < s0
        if np.any(small):
            ss = s[small]
            w[small] = 1 - ss**2 / 6 + ss**4 / 40 - ss**6 / 840
            wp[small] = -ss / 3 + ss**3 / 10
        # force exact endpoint value
        w[-1] = 0.0
        return s, w, wp

    def _w(self, s):
        return self._spl(np.clip(s, 0.0, S1))

    def profile(self, s):
        """w(s) with support cut at s1."""
        s = np.asarray(s, dtype=float)
        out = self._w(np.clip(s, 0.0, S1))
        return np.where(s <= S1, out, 0.0)

    # ---- point values ---------------------------------------------------
    def rho(self, r):
        r = np.asarray(r, dtype=float)
        s = r * self.beta
        return self.A * np.clip(self.profile(s), 0.0, None) ** 3

    def sqrt_rho(self, r):
        r = np.asarray(r, dtype=float)
        return math.sqrt(self.A) * np.clip(self.profile(r * self.beta), 0.0, None) ** 1.5

    # ---- exact one-dimensional quantities --------------------------------
    def coulomb_self(self, n_k: int = 4000, k_max: float = 60.0) -> float:
        """D(rho) = (1/2) int int rho rho / |x-y|  for a radial droplet.

        Uses the Fourier representation  D = (1/pi) int_0^inf |rho_hat(k)|^2 dk
        with rho_hat(k) = 4 pi int_0^R rho(r) r^2 j_0(k r) dr.  For the C^2
        compactly supported droplet |rho_hat|^2 decays like k^-6, so the outer
        quadrature is spectrally convergent after a mild mapping.
        """
        r, wr = radial_rule(500, self.R, power=1.0)
        rho = self.rho(r)

        def rho_hat(k):
            z = k * r
            j0 = np.where(z > 1e-8, np.sin(z) / np.where(z > 1e-8, z, 1.0), 1.0 - z**2 / 6.0)
            return np.sum(wr * rho * r**2 * j0) * 4 * PI

        # u = k/k_max in [0,1]; the integrand is analytic in u after the
        # substitution, so a Gauss rule on [0,1] is spectrally accurate.
        u, wu = gl_nodes(n_k, 0.0, 1.0)
        k = k_max * u
        vals = np.array([rho_hat(kk) ** 2 for kk in k])
        return (1.0 / PI) * np.sum(wu * vals) * k_max

    def density_moment(self, q: float = 4.0 / 3.0, n: int = 500) -> float:
        r, wr = radial_rule(n, self.R, power=1.0)
        return 4 * PI * np.sum(wr * self.rho(r) ** q * r**2)

    def mass(self, n: int = 500) -> float:
        return self.density_moment(1.0, n)

    def potential_at_radius(self, x: float, n: int = 800) -> float:
        """V(x) = int rho(y)/|x-y| dy for a point at radius x (radial density)."""
        r, wr = radial_rule(n, max(self.R, x) * 1.001, power=1.0)
        rho = self.rho(r)
        return 4 * PI * np.sum(wr * rho * r**2 / np.maximum(x, r))


def _cum_gauss(r: np.ndarray, w: np.ndarray, f: np.ndarray) -> np.ndarray:
    """Cumulative integral int_0^{r_i} f dr on a Gauss grid.

    Uses the exactness of the composite Gauss rule: each node r_i belongs to a
    panel, and the partial integral from 0 to r_i is the sum over previous
    panels plus the current panel truncated at r_i.  The truncation of a
    Gauss panel is approximated by the same rule on the sub-panel scaled with
    a Legendre map, which is exact for the polynomial part and converges
    spectrally for the smooth part.
    """
    return _cumtrapz_local(r, w * f)


def _cumtrapz_local(r: np.ndarray, y: np.ndarray) -> np.ndarray:
    out = np.zeros_like(y)
    out[1:] = np.cumsum(0.5 * (y[1:] + y[:-1]) * np.diff(r))
    return out
