#!/usr/bin/env python3
"""Stage 7. Numerical illustrations on radial grids, in atomic units.

Use OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B.
The interacting experiments use the s-s projection from exp11.helium.
Grid spectra, empirical slopes and sampled inequalities are numerical data.
"""
from fractions import Fraction
import json
from math import factorial, pi, sqrt
import os
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import perf_counter

START = perf_counter()
THREADS = {name: os.environ.get(name) for name in
           ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS")}

import mpmath as mp
import numpy as np
from numpy.linalg import norm
import scipy
from scipy.integrate import quad
from scipy.interpolate import RectBivariateSpline
from scipy.linalg import eigh_tridiagonal, solve_banded, svdvals
from scipy.optimize import brentq
from scipy.sparse import diags, eye, kronsum
from scipy.sparse.linalg import eigsh, splu
from scipy.special import eval_genlaguerre, expit, roots_jacobi, roots_legendre


def grid(n, radius, left=0.):
    """Dirichlet endpoints. Reduced wavefunction x_i=sqrt(h)*r_i*sqrt(4pi)*phi_i."""
    h = (radius-left)/(n+1)
    r = left+h*np.arange(1, n+1)
    return r, h, 4*pi*r*r*h


def orbital(v, h):
    d = 1/h**2+v
    off = np.full(len(d)-1, -.5/h**2)
    e, vec = eigh_tridiagonal(d, off, select="i", select_range=(0, 0), tol=1e-14)
    x = abs(vec[:, 0])
    res = (d-e[0])*x
    res[1:] += off*x[:-1]
    res[:-1] += off*x[1:]
    return e[0], x, norm(res)


def two_body(r, h, v):
    """exp11 uniform radial Hamiltonian, lambda=1. Index pair (i,j) -> i*n+j."""
    atom = diags([-.5/h**2, 1/h**2+v, -.5/h**2], [-1, 0, 1], shape=(len(r),)*2)
    return kronsum(atom, atom, format="csr")+diags(1/np.maximum.outer(r, r).ravel())


def lowest_pair(H, shift, start):
    # The shift is below the sector floor. Check the sign in the connected
    # coordinate domain as well as the residual of the original Hamiltonian.
    val, vec = eigsh(H, k=1, sigma=shift, v0=start, tol=1e-13, ncv=16)
    x = vec[:, 0]*np.sign(vec[:, 0].sum())
    if x.min() < -1e-12 or val[0] <= shift:
        raise ArithmeticError("Inconsistent sector ground state")
    return val[0], x, norm(H@x-val[0]*x)


def power_fit(eps, measure):
    x, y = np.log(eps), np.log(measure)
    a, b = np.polyfit(x, y, 1)
    return dict(alpha_emp=a, log_prefactor=b, epsilon_range=[eps[0], eps[-1]],
                R_squared=1-norm(y-a*x-b)**2/norm(y-y.mean())**2)


def frequency(center, radii, H, D, c4):
    raw = radii*D/H
    shifted = raw+1+c4*radii
    return dict(center=center, r=radii, H=H, D_boundary_flux=D, N=raw, C4=c4,
                N_tilde=shifted, min_shifted_increment=np.diff(shifted).min())


def hydrogen_2p():
    c = 1/(4*sqrt(2*pi))
    mu, w = roots_legendre(80)
    radii = np.geomspace(1e-4, 1., 25)
    freqs = []
    for a in (0., 2.):
        # mu is the cosine along x. Integrating omega_z^2 over azimuth
        # gives pi*(1-mu^2). The trace vanishes linearly at either center.
        s = radii[:, None]
        d = np.sqrt(a*a+s*s+2*a*s*mu)
        trace = pi*c*c*s**4*(1-mu**2)*np.exp(-d)
        H = trace@w
        D = (trace*(1/s-.5*(s+a*mu)/d))@w
        freqs.append(frequency([a, 0., 0.], radii, H, D, 2.))
    # At radius r the exact solid-angle fraction is min(1, eps*exp(r/2)/(c*r)).
    R = 4.
    eps = np.geomspace(1e-7, 1e-2, 21)
    measures = []
    for t in eps:
        s = brentq(lambda r: c*r*np.exp(-r/2)-t, 0., 2.)
        shell = quad(lambda r: r*np.exp(r/2), s, R)[0]
        measures.append(4*pi*(s**3/3+t*shell/c))
    return dict(state="hydrogen_2p_z", energy=-1/8, normalization=c, frequencies=freqs,
                origin_max_error_vs_1_minus_r_over_2=max(abs(freqs[0]["N"]-1+radii/2)),
                R=R, epsilon=eps, measure=measures, fit=power_fit(eps, measures))


def triplet_frequency(r, psi):
    """Flux on a genuine 5-sphere about (e_x,e_x) on the spatial node."""
    # For uniform omega on S^5, |omega_1|^2 ~ Beta(3/2,3/2). Conditional
    # directions are independent on S^2. Both polar cosines are uniform.
    t, wt = roots_jacobi(20, .5, .5)
    mu, wm = roots_legendre(20)
    weights = (wt[:, None, None]/wt.sum()*wm[None, :, None]*wm[None, None, :]/4).ravel()
    a, b = np.sqrt((1+t[:, None, None])/2), np.sqrt((1-t[:, None, None])/2)
    u, v = mu[None, :, None], mu[None, None, :]
    inside = r < 1.75
    interp = RectBivariateSpline(r[inside], r[inside], psi[inside, :][:, inside])
    radii = np.geomspace(.025, .35, 14)
    H, D = [], []
    for s in radii:
        x = np.sqrt(1+2*s*a*u+(s*a)**2)
        y = np.sqrt(1+2*s*b*v+(s*b)**2)
        f = interp.ev(x, y)
        df = (interp.ev(x, y, dx=1)*a*(u+s*a)/x +
              interp.ev(x, y, dy=1)*b*(v+s*b)/y)
        H.append(pi**3*s**5*(weights@(f*f).ravel()))
        D.append(pi**3*s**5*(weights@(f*df).ravel()))
    return frequency([1, 0, 0, 1, 0, 0], radii, np.array(H), np.array(D), 2.)


def triplet_measures(r, h, psi, eps, R):
    # Raw indicator counts with the specified 6-D weight on the open ball.
    m = round(R/h)
    w = 4*pi*r[:m-1]**2*h
    vol = np.outer(w, w)
    f = abs(psi[:m-1, :m-1])
    diagonal = w@w
    np.fill_diagonal(vol, 0.)
    off_diag = np.array([vol[f <= t].sum() for t in eps])

    # A separate subcell estimate has no diagonal floor. At fixed r1 use
    # piecewise-linear |Psi| in r2 (the zero is a mesh node), integrate
    # r2^2 exactly over each accepted interval, then trapezoid in r1.
    # The r1=0 term has zero weight. Extrapolate the signed r2=0 trace
    # before taking absolute values, since r1=h has a node at r2=h.
    signed = psi[:m, :m]
    f = abs(np.column_stack((2*signed[:, 0]-signed[:, 1], signed)))
    lo, hi = f[:, :-1], f[:, 1:]
    x = r[:m]-h
    w = 4*pi*r[:m]**2*h
    w[-1] *= .5
    subcell = []
    for t in eps:
        crossing = (lo <= t) != (hi <= t)
        s = np.divide(t-lo, hi-lo, out=np.zeros_like(lo), where=crossing)
        left = np.where(lo <= t, x, x+h*s)
        right = np.where(hi <= t, x+h, x+h*s)
        integral = np.where((lo <= t) | (hi <= t), right**3-left**3, 0.)
        subcell.append((4*pi/3)*(w@integral.sum(axis=1)))
    near = eps <= 1e-3
    wider = eps >= 1e-3
    return dict(measure_raw=off_diag+diagonal, diagonal_measure=diagonal, diagonal_over_h=diagonal/h,
                measure_off_diagonal=off_diag, measure_subcell=subcell,
                fit_subcell=power_fit(eps[near], np.array(subcell)[near]),
                fit_raw_wider=power_fit(eps[wider], (off_diag+diagonal)[wider]))


def triplet():
    R, box, Z = 1.5, 12., 3.
    eps = np.geomspace(1e-7, 1e-2, 21)
    rows = []
    for n in (191, 383):
        r, h, w = grid(n, box)
        H = two_body(r, h, -Z/r)
        i, j = np.triu_indices(n, 1)
        indices = i*n+j
        # Nearest-neighbor stencils reach the zero diagonal before the
        # other triangle. This restriction is the exact antisymmetric block.
        block = H[indices][:, indices]
        v0 = r[i]*r[j]*(r[j]-r[i])*np.exp(-Z*r[i]-r[j])
        energy, y, residual = lowest_pair(block, -5.7, v0)
        state = np.zeros((n, n))
        state[i, j] = y/sqrt(2)
        state -= state.T.copy()
        psi = state/np.sqrt(np.outer(w, w))
        rows.append(dict(n=n, h=h, E2=energy, sector_residual=residual,
                         eigen_residual=norm(H@state.ravel()-energy*state.ravel()),
                         antisymmetry_error=norm(psi+psi.T), norm_squared=norm(state)**2,
                         frequency=triplet_frequency(r, psi),
                         **triplet_measures(r, h, psi, eps, R)))
    ratio = rows[0]["diagonal_measure"]/rows[1]["diagonal_measure"]
    return dict(model="projected_s_wave_antisymmetric_triplet_model", S=1, N=2, Z=Z,
                coupling=1., interaction="1/max(r1,r2)", R_max=box, R=R, epsilon=eps,
                weight="16*pi^2*r1^2*r2^2*h^2, 0<r1,r2<R",
                fit_method="linear |Psi| subcell integration in r2, trapezoid in r1",
                fit_limit="below a cell width, the fitted slope reflects linear interpolation at the node",
                diagonal_asymptotic_coefficient=16*pi*pi*R**5/5,
                diagonal_coarse_over_fine=ratio, diagonal_order=np.log2(ratio), grids=rows)


def part_a1():
    return dict(frequency_definition="N=r*integral(u*d_nu u)/H, N_tilde=N+C4*r+1",
                shift_scope="C4=2 for these profiles and sampled radii only",
                fit_scope="empirical log-log slopes on the supplied epsilon grids",
                hydrogen=hydrogen_2p(), triplet=triplet())


def transport(r, h, p, q):
    """Exact quantile integration on the union of the two CDF partitions.

    Integrate from the tail to retain tiny probabilities. A constant radial
    mass rate within each mesh cell gives a linear quantile there. Also
    integrate the staircase quantiles of the original atomic grid masses.
    """
    def knots(mass):
        s = np.r_[0., np.cumsum(mass[::-1])]
        return s/s[-1]

    a, b = knots(p), knots(q)
    u = np.union1d(a, b)
    du = np.diff(u)
    edges = np.r_[r[::-1]+h/2, r[0]-h/2]
    dq = np.interp(u, a, edges)-np.interp(u, b, edges)
    # The squared difference of affine quantiles integrates exactly.
    w2 = sqrt(du@(dq[:-1]**2+dq[:-1]*dq[1:]+dq[1:]**2)/3)
    i, j = np.searchsorted(a, u[1:]), np.searchsorted(b, u[1:])
    delta = abs(r[-i]-r[-j])
    return dict(W2=w2, W2_atomic=sqrt(du@(delta**2)), W1_atomic=du@delta)


def stability_grid(n, box, R, amplitudes, eps):
    r, h, w = grid(n, box)
    v2 = -1/r
    e2, x2, res2 = orbital(v2, h)
    p2 = x2**2
    m = round(R/h)
    weights = w[:m].copy()
    weights[-1] *= .5
    psi2 = x2[:m]/np.sqrt(w[:m])
    volume = weights.sum()
    # Positive 1s on B_R. alpha=1 is one admissible exponent since the set
    # is empty below c0. Use common constants for the whole amplitude sweep.
    c0 = min(psi2.min(), np.exp(-R)/sqrt(pi))
    C_carl = max(volume, 4*pi*R**3/3)/c0
    sublevel = np.array([weights[psi2 <= t].sum() for t in eps])
    emax = max(amplitudes)
    B = emax*(1+sqrt(2/np.e))
    M1 = .5+emax  # v1 <= eta, E1 >= -1/2
    h1 = sqrt(1+norm(np.diff(np.r_[0., x2, 0.])/h)**2)
    K1 = (B+emax)*max(h1, sqrt(2))+B
    C_int, C_sub = K1*sqrt(M1), (B+emax)**2*C_carl
    rows = []
    for eta in amplitudes:
        dv = eta*np.exp(-r*r)
        e1, x1, res1 = orbital(v2+dv, h)
        p1 = x1**2
        gap = e1-e2
        dhk = dv@(p2-p1)
        ot = transport(r, h, p1, p2)
        lip = eta*sqrt(2/np.e)
        mean = weights@dv[:m]/volume
        centered_sq = weights@((dv[:m]-mean)**2)
        shifted_sq = (dv[:m]-gap)**2
        I = weights@shifted_sq
        J = weights@(shifted_sq*psi2**2)
        # Theorem 6B, N=1. The first bound uses the observed sublevel set,
        # the second uses the uniform alpha=1 majorant. Balance the latter.
        small = (B+emax)**2*sublevel
        large = J/eps**2
        direct = small+large
        majorant = C_int*sqrt(dhk)/eps**2+C_sub*eps
        prefactor = 2*C_int**(1/3)*C_sub**(2/3)
        hk_bound = prefactor*dhk**(1/6)
        w_bound = sqrt(prefactor*(lip*ot["W2"])**(1/6))
        rows.append(dict(eta=eta, E1=e1, E2=e2, eigen_residual_1=res1, eigen_residual_2=res2,
                         second_moment_1=p1@(r*r), second_moment_2=p2@(r*r),
                         D_HK=dhk, **ot, lipschitz=lip, D_HK_over_Lip_W2=dhk/(lip*ot["W2"]),
                         delta_v_mean=mean, centered_L2=sqrt(centered_sq),
                         L2_squared_over_D_HK_power=centered_sq/dhk**(1/6),
                         L2_over_W2_power=sqrt(centered_sq)/ot["W2"]**(1/12),
                         L2_over_W2_quarter_nonvanishing=sqrt(centered_sq)/ot["W2"]**.25,
                         L2_squared_HK_bound=hk_bound, L2_W2_bound=w_bound,
                         splitting=dict(I=I, J=J, pythagorean_defect=abs(I-centered_sq-volume*(mean-gap)**2),
                                        I_over_min_direct=I/direct.min(), J_over_interpolation=J/(C_int*sqrt(dhk)),
                                        sublevel_term=small, weighted_term=large, direct_bound=direct,
                                        min_direct_bound=direct.min(), epsilon_at_min=eps[direct.argmin()],
                                        holder_majorant=majorant,
                                        balanced_epsilon=(C_int*sqrt(dhk)/C_sub)**(1/3))))
    return dict(n=n, h=h, volume=volume, c0=c0, C_Carl=C_carl, B=B, E_max=emax,
                M1=M1, K1=K1, C_int=C_int, C_sub=C_sub, sublevel_measure=sublevel, sweep=rows)


def part_a2():
    R, box = 2., 24.
    eta = [.02, .05, .1, .2, .4, .8]
    eps = np.geomspace(.02, .6, 16)
    coarse, fine = [stability_grid(n, box, R, eta, eps) for n in (12287, 24575)]
    changes = []
    for x, y in zip(coarse["sweep"], fine["sweep"]):
        changes.append(dict(eta=x["eta"], **{key: abs(x[key]-y[key])
                            for key in ("W2", "W2_atomic", "D_HK", "centered_L2")}))
    return dict(N=1, Z=1, v2="-1/r", v1="-1/r+eta*exp(-r^2)", R_Omega=R, R_max=box,
                transport="4*pi*r^2*rho dr, exact merged quantiles of cell mass rates and atomic shells",
                alpha=1., alpha_basis="positive 1s minimum on B_R", D_HK_exponent_squared_L2=1/6,
                W2_exponent_L2=1/12, epsilon=eps,
                split_integrals="I=int_Omega (delta_v-delta_E)^2, J=int_Omega (delta_v-delta_E)^2*rho2",
                discrete_estimates=fine, absolute_grid_changes=changes, coarse_n=coarse["n"])


def p_density_factor(r):
    """rho = z^2 * factor(r). Hydrogen radial Laguerre functions times Y_10."""
    ans = 0.
    for n in (2, 3, 4):
        c = (2/n)**2.5*sqrt(3/(4*pi)*factorial(n-2)/(2*n*factorial(n+1)))
        ans += (c*np.exp(-r/n)*eval_genlaguerre(n-2, 3, 2*r/n))**2
    return ans


def p_density(x, y, z):
    return z*z*p_density_factor(sqrt(x*x+y*y+z*z))


def ball_masses(R, order):
    # Integrate z^2 on each spherical cap about the displacement direction
    # analytically. t=1-cos(theta_max) avoids cancellation for distant balls.
    x, w = roots_legendre(order)
    if R == 0:
        r, w, t = (x+1)/2, w/2, 2.
    else:  # all sampled noncentral balls have R >= 2
        r = R+x
        t = (1-x*x)/(2*r*R)
    g = pi*w*r**4*p_density_factor(r)
    return np.array([g@(t*t*(1-t/3)) if R else g.sum()*4/3,
                     g@(2*t*(1-t+t*t/3)) if R else g.sum()*4/3])


def high_precision_balls(radii):
    """50-digit quadrature with explicit Laguerre polynomials and cap moments."""
    records = {}
    with mp.workdps(50):
        nodes, weights = mp.gauss_quadrature(40, "legendre")
        constants = [mp.mpf(3)/4*(mp.mpf(2)/n)**5*factorial(n-2)/(2*n*factorial(n+1))
                     for n in (2, 3, 4)]
        for R in radii:
            plane, axis = mp.mpf(0), mp.mpf(0)
            for x, w in zip(nodes, weights):
                if R == 0:
                    r, w, mu = (1+x)/2, w/2, mp.mpf(-1)
                else:
                    r = R+x
                    mu = (r*r+R*R-1)/(2*r*R)
                # pi times rho/z^2. Angular integrals in terms of cos(theta_max).
                polynomials = [1, 4-2*r/3, 10-5*r/2+r*r/8]
                factor = sum(c*poly**2*mp.exp(-2*r/n) for n, c, poly in
                             zip((2, 3, 4), constants, polynomials))
                area = w*r**4*factor
                plane += area*(2-3*mu+mu**3)/3
                axis += 2*area*(1-mu**3)/3
            records[R] = [mp.nstr(plane, 32), mp.nstr(axis, 32)]
    return records


def part_b():
    sample = [0, 2, 4, 6, 8, 10, 12, 16, 20]
    far = [40, 80, 160, 320, 640, 960]
    reference = high_precision_balls(sample+far)
    rows = []
    for R in sample+far:
        a = ball_masses(R, 96)
        b = ball_masses(R, 48)
        ref = np.array(reference[R], dtype=float)
        rows.append(dict(R=R, rho_nodal_plane=p_density(R, 0., 0.),
                         rho_axis=p_density(0., 0., R), mass_nodal_plane=ref[0], mass_axis=ref[1],
                         high_precision_plane=reference[R][0], high_precision_axis=reference[R][1],
                         ratio_plane_over_axis=ref[0]/ref[1], max_relative_float64_error=max(abs(a/ref-1)),
                         max_relative_quadrature_change=max(abs(1-b/a))))
    # The slowest orbital is 4p. The z^2 factor grows like R^2 only on axis.
    rates = []
    for prev, row in zip(rows[len(sample)-1:-1], rows[len(sample):]):
        delta = row["R"]-prev["R"]
        record = dict(R_interval=[prev["R"], row["R"]])
        for name, power in [("nodal_plane", 4), ("axis", 6)]:
            key = "mass_"+name
            rate = (np.log(prev[key])-np.log(row[key]))/delta
            record[name+"_rate"] = rate
            record[name+"_rate_after_power_removal"] = rate+power*np.log(row["R"]/prev["R"])/delta
        rates.append(record)
    energy = sum(Fraction(-1, 2*n*n) for n in (2, 3, 4))
    return dict(state="square_integrable_embedded_eigenstate", N=3, coupling=0., Z=1,
                orbitals=["2p_z", "3p_z", "4p_z"], energy_exact=str(energy), energy=float(energy),
                spinless_two_electron_threshold=-5/8, above_threshold=float(energy)+5/8,
                scope="One-body density node, unit-ball persistence only. No sharpness claim for exponent 2 in (10B.2).",
                density_mass=quad(lambda r: 4*pi/3*r**4*p_density_factor(r), 0., np.inf)[0],
                quadrature="analytic cap angles, 40-point Gauss-Legendre at 50 decimal digits, float64 96 vs 48 points",
                samples=rows[:len(sample)], far_field=rows[len(sample):], decay_rates=rates,
                leading_powers=dict(nodal_plane=4, axis=6), asymptotic_exponential_rate=2/4)


def cutoff(r):
    """Flat on [0,1/4], zero beyond 9/4. Return chi, chi', chi''."""
    x = (np.asarray(r)-.25)/2
    mask = (x > 0) & (x < 1)
    t = np.where(mask, x, .5)
    z = 1/t-1/(1-t)
    dz = -.5*(1/t**2+1/(1-t)**2)
    d2z = .5*(1/t**3-1/(1-t)**3)
    chi = np.where(mask, expit(z), (x <= 0).astype(float))
    factor = np.where(mask, expit(z)*expit(-z), 0.)
    return chi, factor*dz, factor*(d2z+(1-2*chi)*dz**2)


def coulomb_profile(r, alpha):
    """Return log(phi) up to normalization, its derivative, and regular u.

    Write ell=log(phi). u=ell''/2+(ell'^2-alpha^2)/2+(ell'+Z)/r.
    Cancel the nuclear term locally and the 1/r terms algebraically at infinity.
    """
    r = np.asarray(r, dtype=float)
    s = np.hypot(1., r)
    beta = 1/alpha-1
    chi, dchi, d2chi = cutoff(r)
    g = .25*np.exp(-r*r)
    ell = beta*np.log(s)-alpha*s-r*chi+g
    smooth = beta/s**2-alpha/s-2*g-dchi
    dell = r*smooth-chi
    d2ell = (beta*(1-r*r)/s**4-alpha/s**3-2*dchi-r*d2chi+(4*r*r-2)*g)
    nonzero = np.where(r == 0, 1., r)
    core = smooth+(1-chi)/nonzero+.5*(dell**2-alpha**2)
    # Outside the cutoff, expand ell'=-alpha*r/s+beta*r/s^2-2rg.
    # 1/r-alpha/s-alpha*beta*r^2/s^3 = 1/(rs(s+r))+alpha*beta/s^3.
    tail = (1/(nonzero*s*(s+r))+alpha*beta/s**3+(beta-.5*alpha**2)/s**2
            -2*g+2*alpha*r*r*g/s+.5*(beta*r/s**2-2*r*g)**2)
    return ell, dell, d2ell/2+np.where(r <= 2.25, core, tail)


def profile_integral(alpha, lp=None, lower=0.):
    def integrand(r):
        ell, _, u = coulomb_profile(r, alpha)
        return 4*pi*r*r*(np.exp(2*ell) if lp is None else abs(u)**lp)

    limits = [lower]+[b for b in (.25, 2.25, 6., np.inf) if b > lower]
    pieces = [quad(integrand, a, b, epsabs=1e-32 if lower else 2e-11, epsrel=2e-11, limit=200)
              for a, b in zip(limits, limits[1:])]
    return np.sum(pieces, axis=0)


def forward_family(alpha):
    beta, p = 1/alpha-1, 2.5
    c = 1/profile_integral(alpha)[0]
    lp_integral, quad_error = profile_integral(alpha, lp=p)
    radii = np.array([3., 5., 10., 20., 50., 100., 1e3, 1e4, 1e6])
    _, _, u = coulomb_profile(radii, alpha)
    dr = 1e-5
    logs, derivatives, _ = coulomb_profile(np.arange(3)*dr, alpha)
    E = -.5*alpha**2
    # Same spacings for all three boxes, independent Dirichlet solves.
    boxes = (12., 24., 36.)
    missing_mass = {R: c*profile_integral(alpha, lower=R)[0] for R in boxes}
    runs, sensitivity, order, coarse_rho = [], [], [], {}
    for intervals in (2048, 4096):
        previous = None
        for R in boxes:
            n = round(intervals*R/24)-1
            r, h, w = grid(n, R)
            log_phi, _, regular = coulomb_profile(r, alpha)
            e, x, res = orbital(regular-1/r, h)
            rho, exact = x**2/w, c*np.exp(2*log_phi)
            err = rho-exact
            if intervals == 2048:
                coarse_rho[R] = rho
            else:
                delta = (coarse_rho[R]-rho[1::2])/3
                common_w = 2*w[1::2]
                coarse = next(a for a in runs if a["R_max"] == R)
                order.append(dict(R_max=R,
                    energy_order=np.log2(coarse["energy_abs_error"]/abs(e-E)),
                    density_L1_order=np.log2(coarse["density_L1_interior"]/(w@abs(err))),
                    density_L2_order=np.log2(coarse["density_L2_interior"]/sqrt(w@(err**2))),
                    fine_energy_discretization_estimate=abs(coarse["E0"]-e)/3,
                    fine_density_L1_discretization_estimate=common_w@abs(delta),
                    fine_density_L2_discretization_estimate=sqrt(common_w@(delta**2))))
            runs.append(dict(R_max=R, n=n, h=h, E0=e, eigen_residual=res,
                             energy_abs_error=abs(e-E), density_L1_interior=w@abs(err),
                             density_L2_interior=sqrt(w@(err**2)),
                             exact_mass_outside=missing_mass[R]))
            if previous is not None:
                old_R, old_e, old_rho = previous
                diff = rho.copy()
                diff[:len(old_rho)] -= old_rho
                sensitivity.append(dict(h=h, R_small=old_R, R_large=R,
                                        energy_abs_change=abs(e-old_e),
                                        density_L1_change=w@abs(diff),
                                        density_L2_change=sqrt(w@(diff**2))))
            previous = R, e, rho
    return dict(alpha=alpha, beta=beta, normalization_c=c, target_E0=E,
                cusp_log_rho=2*derivatives[0], one_sided_cusp=(-3*logs[0]+4*logs[1]-logs[2])/dr,
                cusp_step=dr, tail_r=radii, regular_u=u, r2_abs_u=radii**2*abs(u),
                signed_r2_u_limit=(beta*(1+beta)-alpha**2)/2, Lp=lp_integral**(1/p),
                integral_abs_u_power_p=lp_integral, quadrature_error_estimate=quad_error,
                forward=runs, fixed_h_box_sensitivity=sensitivity, fixed_box_refinement=order)


def part_c1():
    return dict(N=1, Z=1, g="0.25*exp(-r^2)", p=2.5, MY=0.,
                cutoff="t=(r-0.25)/2, expit(1/t-1/(1-t)) on (0,1), flat continuations 1 and 0",
                primary_R_max=24., primary_n=[2047, 4095],
                error_conventions=dict(forward="against normalized whole-space target on interior nodes",
                    box="absolute changes at fixed h, smaller solution extended by zero",
                    discretization="Richardson estimates on common nodes at fixed box",
                    residual="Euclidean norm of Hx-E0*x for normalized reduced x"),
                family=[forward_family(a) for a in (.8, 1., 1.25)])


def singular_summary(matrix):
    s = svdvals(matrix)
    cond = s[0]/s[-1] if s[-1] else None
    return dict(sigma_min=s[-1], sigma_max=s[0], condition_number=cond,
                numerical_nullity=np.count_nonzero(s <= len(s)*np.finfo(float).eps*s[0]))


def harmonic_block(n, C):
    # In each real l=1 component, work with y=r*delta_phi_l and k=r*h_l.
    # The decaying exterior solution is proportional to r*exp(-3(r-1)/2)
    # before radial reduction. Hence y'(1)=y(1)/2. For z=2*phi*y,
    # z'(1)=2*z(1). Eliminate the ghost point by the centered derivative.
    h = 1/n
    r = np.arange(1, n+1)*h
    phi = C*np.exp(.75*(r*r-1))
    u0 = 3/r+9/8*(1+r*r)
    E = -9/8
    d = 1/h**2+1/r**2
    off = np.full(n-1, -.5/h**2)
    A = np.zeros((3, n))
    A[0, 1:], A[2, :-1] = off, off
    A[2, -2] *= 2
    A[1] = d-3/r+u0-E
    A[1, -1] -= .5/h
    # (H-E)y=-phi*k, with zero first energy variation by angular oddness.
    T = 2*phi[:, None]*solve_banded((1, 1), A, -np.diag(phi))
    L = diags([off, d, off], [-1, 0, 1], format="lil")
    L[-1, -2] *= 2
    L[-1, -1] -= 2/h
    LT = L.tocsr()@T
    # The harmonic reduced density is r^2. The radial complement is spanned
    # by r^2 in the trapezoidal metric. Use the dual normalized boundary trace.
    B0T = np.outer(r**2, T[-1]/(2*C**2))
    weight = np.full(n, h)
    weight[-1] *= .5
    scaling = np.sqrt(weight[:, None]/weight[None, :])
    before = singular_summary(scaling*LT)
    after = singular_summary(scaling*(LT+B0T))

    # Explicit projection of the three Cartesian inputs against omega_i on
    # S^2. With normalized solid angle <omega_i omega_j> = delta_ij/3.
    mu, dmu = roots_legendre(8)
    azimuth = np.arange(16)*2*pi/16
    xy = np.sqrt(1-mu[:, None]**2)
    omega = np.stack(np.broadcast_arrays(xy*np.cos(azimuth), xy*np.sin(azimuth), mu[:, None]), -1)
    gram = 3*np.einsum("i,ijk,ijl->kl", dmu/32, omega, omega)
    k = -6*r**2*np.exp(-1.5*(r*r-1))
    exact = 2*C**2*r**2
    modes = []
    for j, name in enumerate("xyz"):
        source = k[:, None]*gram[:, j]
        target = exact[:, None]*np.eye(3)[j]
        response = T@source
        lap = LT@source
        scale = np.sqrt(4*pi/3*weight[:, None])
        modes.append(dict(axis=name, boundary_h=k[-1], boundary_Th=response[-1, j],
                          Th_relative_L2_error=norm(scale*(response-target))/norm(scale*target),
                          Th_max_abs_error=np.max(abs((response-target)/r[:, None])),
                          L_Th_L2=norm(scale*lap), L_Th_over_h_L2=norm(scale*lap)/norm(scale*source),
                          trace_functional=response[-1, j]/(2*C**2)))
    return dict(n=n, h=h, modes=modes, angular_gram=gram, before=before, after=after,
                discrete_harmonic_defect=norm(L@exact))


def harmonic_kernel():
    inner = quad(lambda r: r**2*np.exp(1.5*(r*r-1)), 0., 1.)[0]
    outer = quad(lambda r: r**2*(3*r-2)**2*np.exp(-3*(r-1)), 1., np.inf)[0]
    C = 1/sqrt(4*pi*(inner+outer))
    return dict(N=1, Z=3, E=-9/8, R_Omega=1., C=C, target_slope_Th=2*C*C,
                u0="3/r+(9/8)*(1+r^2) in B_1", h_j="-6*x_j*exp(-1.5*(r^2-1)) in B_1",
                Th_j="2*C^2*x_j in B_1", L_Th_j=0,
                full_kernel_dimension_lower_bound=3, full_after_rank_one_lower_bound=2,
                augmentation_scope="fixed (l=1,m=0) only",
                B0="boundary z-axis l=1 coefficient divided by 2*C^2, times x_3",
                singular_values="reduced radial L2 metric, Robin closure, pre-augmentation singular in exact arithmetic",
                refinement=[harmonic_block(n, C) for n in (128, 256, 512)])


def helium_forward(r, h, w, u):
    v = -2/r
    v[:len(u)] += u
    e1, x1, res1 = orbital(v, h)
    H = two_body(r, h, v)
    # Repulsion >= 0 gives the lower bound 2*E1 for choosing a shift.
    e2, x, res2 = lowest_pair(H, 2*e1-.05, np.outer(x1, x1).ravel())
    prob = x.reshape(len(r), -1)**2
    rho = (prob.sum(axis=0)+prob.sum(axis=1))/w
    data = dict(E1=e1, E2=e2, ionization_margin=e1-e2, eigen_residual_1=res1,
                eigen_residual_2=res2, density_mass=w@rho)
    return rho, data, H, x


def helium_response(H, x, e, w, m):
    """Exact derivative of the discrete density by the reduced resolvent."""
    n = len(w)
    # A_j=(1_{r1=j}+1_{r2=j})*x. Include the first outside row to
    # differentiate the regional Laplacian without imposing rho=0 there.
    indicator = np.eye(n, m+1)
    A = (indicator[:, None, :]+indicator[None, :, :]).reshape(n*n, m+1)*x[:, None]
    rhs = -A[:, :m]+np.outer(x, x@A[:, :m])
    # Pin one coordinate to solve the singular compatible system, then
    # restore the tangent gauge <x,dx>=0. No penalty on the potential.
    pin = np.argmax(abs(x))
    keep = np.arange(n*n) != pin
    shifted = H-e*eye(n*n, format="csr")
    lu = splu(shifted[keep][:, keep].tocsc(), permc_spec="MMD_AT_PLUS_A")
    dx = np.zeros_like(rhs)
    dx[keep] = lu.solve(rhs[keep])
    dx -= np.outer(x, x@dx)
    return 2*(A.T@dx)/w[:m+1, None], norm(shifted@dx-rhs)/norm(rhs)


def helium_newton():
    n, box, m, p = 119, 12., 15, 2.5
    r, h, w = grid(n, box)
    region = (m+.5)*h
    # Lf = -(rf)''/(2r). Zero at the left endpoint is for rf.
    L = -np.diff(np.vstack((np.zeros(m+1), np.eye(m+1))), n=2, axis=0)/(2*h*h)
    L *= r[None, :m+1]/r[:m, None]
    shape = np.exp(-r[:m]**2)*(1-(r[:m]/region)**2)**2

    def lp(f, exponent):
        return (w[:m]@(abs(f[:m])**exponent))**(1/exponent)

    runs = []
    for amplitude in (-.4, .1, .4, .8):
        truth = amplitude*shape
        target, reference, _, _ = helium_forward(r, h, w, truth)
        u = np.zeros(m)
        history = []
        for step in range(11):
            rho, spec, H, x = helium_forward(r, h, w, u)
            f = L@(rho[:m+1]-target[:m+1])
            record = dict(iteration=step, regional_Laplacian_Lp=lp(f, p),
                          density_L2=lp(rho-target, 2), density_Lp=lp(rho-target, p),
                          potential_Lp=lp(u-truth, p), **spec)
            history.append(record)
            if record["regional_Laplacian_Lp"] < 1e-11:
                break
            response, res = helium_response(H, x, spec["E2"], w, m)
            J = L@response
            delta = np.linalg.solve(J, -f)
            record.update(response_relative_residual=res, condition_number=np.linalg.cond(J),
                          step_Lp=lp(delta, p))
            u += delta
        else:
            raise ArithmeticError(f"Newton did not converge for amplitude {amplitude}")
        runs.append(dict(amplitude=amplitude, target_spectrum=reference, recovered_spectrum=spec,
                         iterations=step, history=history, final_density_L2=lp(rho-target, 2),
                         final_density_Lp=lp(rho-target, p), final_potential_Lp=lp(u-truth, p),
                         true_u=truth, recovered_u=u,
                         target_rho=target[:m+1], recovered_rho=rho[:m+1]))
    return dict(model="projected_s_wave_radial_model", N=2, Z=2, coupling=1., interaction="1/max(r1,r2)",
                MY=0., p=p, n=n, h=h, R_max=box, R_Omega=region, regional_r=r[:m],
                stencil_density_r=r[:m+1], collar_r=float(r[m]),
                method="undamped Newton on 3-point -Delta rho/2 using 16 density nodes (15 inside R_Omega=1.55 plus outer-ring collar node r=1.6), zero start, same-grid data",
                perturbation="amplitude*exp(-r^2)*(1-(r/R_Omega)^2)^2 inside, zero outside",
                runs=runs)


def moment(poly, rate):
    """Integral of sum_j poly[j]*s^j times exp(-rate*s) on the half-line."""
    return sum(Fraction(coef)*factorial(j)/rate**(j+1) for j, coef in enumerate(poly))


def square_poly(poly):
    return np.convolve(np.array(poly, dtype=object), np.array(poly, dtype=object))


def rational_data():
    # Reduced trial function (s+s^2)*exp(-3s/4). Divide its square by
    # (1+s) before evaluating the Coulomb integral.
    rate = Fraction(3, 2)
    mass = moment(square_poly([0, 1, 1]), rate)
    kinetic = moment(square_poly([1, Fraction(5, 4), Fraction(-3, 4)]), rate)/2
    potential = -moment([0, 0, 1, 1], rate)
    quotient = (kinetic+potential)/mass
    witness = dict(reduced_trial="s*(1+s)*exp(-3*s/4)", norm_squared=str(mass),
                   T=str(kinetic), V=str(potential), rayleigh_exact=str(quotient),
                   rayleigh=float(quotient), below_minus_0177=quotient < Fraction(-177, 1000))

    def exterior(label, formula, a, b, k):
        # phi=(a+b*s)*exp(-k*s). M_rad uses the square of (1+s)*phi.
        integral = moment(square_poly([a, a+b, b]), 2*k)
        slope = b-a*k
        return dict(label=label, phi=formula, boundary_value=float(a), slope=float(slope),
                    M_rad=float(integral), exact=dict(value=str(a), slope=str(slope), M_rad=str(integral)))

    examples = [exterior("2s", "(1-s)*exp(-s/2)", 1, -1, Fraction(1, 2)),
                exterior("1s", "exp(-s)", 1, 0, Fraction(1)),
                exterior("derivative_matched_boundary_value_mismatched_contrast",
                         "1.5*exp(-s)", Fraction(3, 2), 0, Fraction(1))]
    return witness, examples


def exterior_curve(r, h, energies):
    # u=r*phi, u(1)=1, u(Rmax)=0. On interior nodes solve
    # (H_D-E)u=e_1/(2h^2), then (H_D-E)du/dE=u independently of M_rad.
    ab = np.zeros((3, len(r)))
    ab[0, 1:] = ab[2, :-1] = -.5/h**2
    rhs = np.zeros_like(r)
    rhs[0] = .5/h**2
    data = []
    coeff = np.array([48., -36., 16., -3.])/(12*h)
    for energy in energies:
        ab[1] = 1/h**2-1/r-energy
        u = solve_banded((1, 1), ab, rhs)
        du = solve_banded((1, 1), ab, u)
        # Fourth order, outward from B_1. phi'(1)=u'(1)-u(1).
        D = coeff@(u[:4]-1)-1
        dD = coeff@du[:4]
        M = h*(u@u+.5)
        dM = 2*h*(u@du)
        data.append(dict(E=energy, D=D, M_rad=M, D_prime=dD, twice_M_rad=2*M,
                         M_rad_prime=dM, wronskian_relative_error=abs(dD/(2*M)-1),
                         min_interior_phi=(u/r).min()))
    return data


def dtn():
    witness, examples = rational_data()
    grids = []
    box = 49.
    for n in (24575, 49151):
        r, h, _ = grid(n, box, 1.)
        e, _, res = orbital(-1/r, h)
        grids.append(dict(n=n, h=h, E_ext_D=e, eigen_residual=res,
                          witness_minus_E_ext_D=witness["rayleigh"]-e))
    energies = np.r_[np.linspace(-.8, -.5, 13), e-np.geomspace(e+.5, .005, 26)[1:]]
    data = exterior_curve(r, h, energies)
    r0, h0, _ = grid(grids[0]["n"], box, 1.)
    coarse = exterior_curve(r0, h0, energies)
    ref = data[12]
    return dict(N=1, Z=1, R_Omega=1., R_max=box, s="r-1", variational_witness=witness,
                comparison=examples, E_2s=-1/8, E_1s=-1/2, discrete_thresholds=grids,
                threshold_grid_change=abs(grids[0]["E_ext_D"]-e),
                E_ext_D_below_witness=e <= witness["rayleigh"],
                energy_max_margin=e-energies[-1], phi_at_1=1., branch=data,
                derivative_method="differentiated radial solve and fourth-order one-sided boundary stencil",
                mass_convention="M_rad=int_1^infinity r^2*phi^2 dr, unit boundary, no angular factor",
                max_coarse_wronskian_error=max(a["wronskian_relative_error"] for a in coarse),
                max_relative_wronskian_error=max(a["wronskian_relative_error"] for a in data),
                min_D_prime=min(a["D_prime"] for a in data),
                min_M_rad_prime=min(a["M_rad_prime"] for a in data),
                min_D_increment=min(np.diff([a["D"] for a in data])),
                min_M_rad_increment=min(np.diff([a["M_rad"] for a in data])),
                at_1s=dict(D_abs_error=abs(ref["D"]+1), M_rad_abs_error=abs(ref["M_rad"]-1.25)),
                min_D_at_or_above_1s=min(a["D"] for a in data if a["E"] >= -.5),
                max_M_rad_below_1s=max(a["M_rad"] for a in data if a["E"] < -.5))


def part_c2():
    return dict(harmonic_kernel=harmonic_kernel(), helium=helium_newton(), positive_branch_DtN=dtn())


def print_summary(result):
    a1 = result["A1_Almgren"]
    hydrogen, triplet_data = a1["hydrogen"], a1["triplet"]
    trip = triplet_data["grids"][-1]
    print("A1 2p_z alpha={:.7f}, N(r_min)={}, min step N_tilde={:.3g}".format(
        hydrogen["fit"]["alpha_emp"], [round(a["N"][0], 7) for a in hydrogen["frequencies"]],
        min(a["min_shifted_increment"] for a in hydrogen["frequencies"])))
    print("A1 projected triplet E={:.9f}, residual={:.2g}, alpha(subcell)={:.6f}, diagonal={}, order={:.4f}".format(
        trip["E2"], trip["eigen_residual"], trip["fit_subcell"]["alpha_emp"],
        [round(a["diagonal_measure"], 6) for a in triplet_data["grids"]], triplet_data["diagonal_order"]))
    pairs = result["A2_stability"]["discrete_estimates"]["sweep"]
    print("A2 {} pairs, D_HK={:.6g}..{:.6g}, W2={:.6g}..{:.6g}, L2={:.6g}..{:.6g}, "
          "max D_HK/(Lip W2)={:.5g}, max I/min(split)={:.5g}".format(
              len(pairs), pairs[0]["D_HK"], pairs[-1]["D_HK"], pairs[0]["W2"], pairs[-1]["W2"],
              pairs[0]["centered_L2"], pairs[-1]["centered_L2"],
              max(a["D_HK_over_Lip_W2"] for a in pairs),
              max(a["splitting"]["I"]/a["splitting"]["min_direct_bound"] for a in pairs)))
    b = result["B_unit_ball"]
    end, rate = b["samples"][-1], b["decay_rates"][-1]
    print("B embedded E={}, R=20 plane rho={}, plane/axis masses={:.7g}/{:.7g}, "
          "far rates after power removal={:.6g}/{:.6g}".format(
              b["energy_exact"], end["rho_nodal_plane"], end["mass_nodal_plane"], end["mass_axis"],
              rate["nodal_plane_rate_after_power_removal"], rate["axis_rate_after_power_removal"]))
    for a in result["C1_Coulomb_family"]["family"]:
        order = a["fixed_box_refinement"][1]
        sens = a["fixed_h_box_sensitivity"][-1]
        print("C1 alpha={:.2f}, cusp={:.8f}, r^2|u|={:.6g}, Lp={:.6g}, E/rho(L1) orders={:.6g}/{:.6g}, "
              "box dE/dL1={:.2g}/{:.2g}, residual={:.2g}".format(
                  a["alpha"], a["one_sided_cusp"], a["r2_abs_u"][-1], a["Lp"],
                  order["energy_order"], order["density_L1_order"], sens["energy_abs_change"],
                  sens["density_L1_change"], a["forward"][-2]["eigen_residual"]))
    c2 = result["C2_open_vrep"]
    k = c2["harmonic_kernel"]["refinement"][-1]
    before_cond = k["before"]["condition_number"]
    print("C2 max Th relative error={:.3g}, max ||LTh||={:.3g}, m=0 sigma_min={:.3g}->{:.6g}, "
          "condition={}->{:.6g}".format(
              max(a["Th_relative_L2_error"] for a in k["modes"]), max(a["L_Th_L2"] for a in k["modes"]),
              k["before"]["sigma_min"], k["after"]["sigma_min"],
              "singular" if before_cond is None else f"{before_cond:.3g}", k["after"]["condition_number"]))
    he = c2["helium"]["runs"]
    print("C2 projected He steps={}, max errors rho(L2)/u(Lp)={:.3g}/{:.3g}, "
          "min E1-E2={:.6g}, max recovered residual={:.3g}".format(
              [a["iterations"] for a in he], max(a["final_density_L2"] for a in he),
              max(a["final_potential_Lp"] for a in he),
              min(a["recovered_spectrum"]["ionization_margin"] for a in he),
              max(a["recovered_spectrum"]["eigen_residual_2"] for a in he)))
    d = c2["positive_branch_DtN"]
    print("C2 DtN E_ext^D={:.10f}, witness={}, min D'/M'={:.6g}/{:.6g}, "
          "max relative Wronskian error={:.3g}, M_rad={}".format(
              d["discrete_thresholds"][-1]["E_ext_D"], d["variational_witness"]["rayleigh_exact"],
              d["min_D_prime"], d["min_M_rad_prime"], d["max_relative_wronskian_error"],
              [x["exact"]["M_rad"] for x in d["comparison"]]))


def main():
    if any(v != "1" for v in THREADS.values()):
        raise RuntimeError("Set OMP_NUM_THREADS=OPENBLAS_NUM_THREADS=MKL_NUM_THREADS=1")
    result = dict(experiment=Path(__file__).stem, units="atomic", cpu_threads=THREADS,
                  numpy_version=np.__version__, scipy_version=scipy.__version__, mpmath_version=mp.__version__,
                  A1_Almgren=part_a1(), A2_stability=part_a2(), B_unit_ball=part_b(),
                  C1_Coulomb_family=part_c1(), C2_open_vrep=part_c2())
    result.update(wall_seconds=perf_counter()-START, peak_RSS_KiB=getrusage(RUSAGE_SELF).ru_maxrss)
    path = Path(__file__).resolve().parents[1]/"logs"/(Path(__file__).stem+".json")
    payload = json.dumps(result, indent=2, allow_nan=False, default=lambda obj: obj.tolist())
    path.write_text(payload+"\n", encoding="utf-8")

    def finite(token):
        number = float(token)
        if not np.isfinite(number):
            raise ValueError(f"Nonfinite JSON number {token}")
        return number

    parsed = json.loads(path.read_text(encoding="utf-8"), parse_constant=finite, parse_float=finite)
    if parsed != json.loads(payload):
        raise ValueError("JSON round trip mismatch")
    print_summary(parsed)
    print(f"JSON verified, 0 NaN/Inf, {perf_counter()-START:.3f} s, {getrusage(RUSAGE_SELF).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
