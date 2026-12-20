"""Dense numerical continuum probes and fixed-kernel benchmark quadrature."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize
from scipy.special import gammaincinv, roots_legendre
from scipy.stats import qmc

from mellin_sdp import overlap_primitive


class Kernel:
    def __init__(self, candidate):
        scale = candidate.get("denominator", 1)
        self.alpha = candidate["alpha"] / scale
        self.edges = np.asarray(candidate["edges"]) / scale
        self.knots = np.asarray(candidate["knots"]) / scale
        self.values = np.asarray(candidate["h"]) / scale
        norms = np.asarray(candidate["norms"]) / scale
        factors = np.asarray(candidate["gram_factors"]).reshape(-1, len(norms)) / scale
        self.gaussian_widths = np.asarray(candidate.get("gaussian_widths", [])) / scale
        self.gram = factors.T @ factors
        factors = factors * norms
        self.matrix = factors.T @ factors
        self.widths = np.asarray(candidate.get("geometry_widths", []))
        self.geometry = np.asarray(candidate.get("geometry_weights", []))

    def h(self, u):
        return np.interp(u, self.knots, self.values, right=0.0)

    def endpoints(self, theta):
        edges = self.edges
        points = np.sort(np.concatenate((np.broadcast_to(edges, theta.shape + edges.shape),
                                         theta[..., None] * edges), axis=-1), axis=-1)
        middle = (points[..., 1:] + points[..., :-1]) / 2
        n = len(edges) - 1
        index_a = np.searchsorted(edges, middle, side="right") - 1
        index_b = np.searchsorted(edges, middle / theta[..., None], side="right") - 1
        matrix = np.pad(self.matrix, ((0, 1), (0, 1)))
        interval = matrix[np.where(index_a < 0, n, index_a), np.where(index_b < 0, n, index_b)]
        amplitudes = -np.diff(np.pad(interval, ((0, 0), (1, 1))), axis=-1)
        return points, amplitudes

    def spectrum(self, theta, u):
        theta, u = np.broadcast_arrays(theta, u)
        if len(self.gaussian_widths):
            widths = self.gaussian_widths
            p = widths[:, None]
            q = widths[None, :]
            t = theta[..., None, None]
            v = (p*q*t)**2 / (p*p+(q*t)**2)
            x = v*u[..., None, None]**2
            terms = ((2*v/(p*q))**2.5 / t**2) * (1-x/3) * np.exp(-x/2)
            return np.sum(self.gram*terms, axis=(-2,-1))
        points, amplitudes = self.endpoints(theta.reshape(-1))
        values = np.sum(amplitudes * overlap_primitive(points, u.reshape(-1, 1)), axis=-1)
        return (values / theta.ravel()).reshape(u.shape)

    def scan(self, tnodes, unodes):
        maxima = np.full_like(unodes, -np.inf)
        best_t = np.zeros_like(unodes)
        for theta in tnodes:
            if len(self.gaussian_widths):
                f = self.spectrum(theta, unodes)
            else:
                s, w = self.endpoints(np.array([theta]))
                f = (overlap_primitive(s.T, unodes) * w.T).sum(axis=0) / theta
            theta6 = theta**6
            raw = theta**3 * (1 + 2 * unodes * f - self.alpha * unodes * (1 + theta))
            if self.geometry.size:
                squared = (unodes[:, None] * self.widths)**2 * theta**2 / (1 + theta**2)
                raw = np.maximum(raw, 0) + (2 * unodes * theta6 * (2 / (1 + theta**2))**2.5
                      * ((1 - squared / 3) * np.exp(-squared / 2) @ self.geometry))
            value = raw - self.h(unodes) - theta6 * self.h(theta * unodes)
            best_t[value > maxima] = theta
            maxima = np.maximum(value, maxima)
        return maxima, best_t


def probe(candidate, args):
    kernel = Kernel(candidate)
    edges = kernel.edges
    ratios = edges[:, None] / edges
    theta = np.unique(np.r_[np.linspace(0.00025, 1, args.theta),
                            np.geomspace(1e-7, 0.1, 160), ratios[ratios < 1]])
    u = np.unique(np.r_[np.linspace(0, args.span, args.radial + 1), kernel.knots,
                        np.geomspace(1e-8, 0.05, 160)])
    if args.short:
        u = np.unique(np.r_[u, np.linspace(0, .18, args.short+1)])
    err, which_theta = kernel.scan(theta, u)
    k = np.argmax(err)
    print(f"{len(theta)} x {len(u)} points: max residual = {err[k]:.9g} "
          f"at theta={which_theta[k]:.9g}, u={u[k]:.9g}", flush=True)
    if not args.repair:
        return
    # This is a numerical proposal. The C++ verifier checks its continuum extension.
    new_h = kernel.values.copy()
    for j, node in enumerate(kernel.knots):
        left = kernel.knots[max(0, j - 1)]
        right = kernel.knots[min(len(new_h) - 1, j + 1)]
        region = (left <= u) & (u <= right)
        need = max(0.0, float(np.max(err[region])))
        new_h[j] += need + args.padding * max(0.0, min(1.0, (1.65 - node) / 0.2))
    new_h[-1] = 0.0
    repaired = dict(candidate, h=new_h.tolist())
    Path(args.repair).write_text(json.dumps(repaired, indent=2) + "\n")
    change = 4 * np.pi * np.trapezoid(kernel.knots * (new_h - kernel.values), kernel.knots)
    print(f"numerical h repair cost: {change:.9g}", flush=True)


def gaussian_density(mass):
    return lambda r: mass * (np.pi**-1.5) * np.exp(-r*r)


def ls_density(r):
    return np.exp(-2*r) / np.pi + (2-r)**2 * np.exp(-r) / (32*np.pi)


def le_density():
    def equation(r, y):
        return y[1], -y[0]**3 - 2*y[1]/r

    def zero(r, y):
        return y[0]

    zero.terminal = True
    sol = solve_ivp(equation, (1e-7, 10), (1, -1e-7/3), events=zero, dense_output=True,
                    rtol=1e-11, atol=1e-13)
    root = sol.t_events[0][0]
    mass = -4 * np.pi * root**2 * sol.sol(root)[1] / root**3

    def density(r):
        scaled = np.clip(r * root, 1e-7, root)
        return np.where(r < 1, np.maximum(sol.sol(scaled.ravel())[0].reshape(r.shape), 0)**3 / mass, 0)

    return density


def pair_defect(kernel, a, b, distance):
    big = np.maximum(a, b)
    small = np.minimum(a, b)
    raw = np.zeros_like(distance)
    good = small > 0
    theta = small[good] / big[good]
    u = big[good] * distance[good]
    f = kernel.spectrum(theta, u)
    raw[good] = np.maximum(0, 0.5 / distance[good] + big[good] * f
                           - 0.5 * kernel.alpha * (a[good] + b[good]))
    return raw


def radial_charge_scale(r, density, cutoff, charge):
    s = np.linspace(0, cutoff, 8193)
    rho = density(s)
    shells = 4 * np.pi * s**2 * rho
    primitive = np.r_[0., np.cumsum((shells[1:] + shells[:-1]) * np.diff(s) / 2)]
    if primitive[-1] <= charge:
        raise ValueError("Charge level outside radial support.")

    def sphere_mass(center, radius):
        # The partial solid angle is evaluated on fixed, fine radial shells.
        if center == 0:
            return np.interp(radius, s, primitive)
        fraction = np.clip((radius**2 - (s[1:] - center)**2)/(4*s[1:]*center), 0, 1)
        return np.trapezoid(np.r_[0., shells[1:] * fraction], s)

    radii = np.array([brentq(lambda u: sphere_mass(x, u) - charge, 0, x+cutoff) for x in r])
    return (3*charge/(4*np.pi))**(1/3) / radii


def radial_benchmark(kernel, density, cutoff, nr, nu, charge=None):
    # For radial points r,s, change the relative angle to distance d.
    # Its Jacobian d/(r*s) removes the Coulomb singularity directly.
    x, wx = roots_legendre(nr)
    z, wz = roots_legendre(nu)
    r = cutoff * (x + 1) / 2
    wr = cutoff * wx / 2
    rho = density(r)
    a = np.cbrt(rho)
    scale = a if charge is None else radial_charge_scale(r, density, cutoff, charge)
    norm = 4 * np.pi * np.dot(wr * r**2, rho**(4/3))
    mass = 4 * np.pi * np.dot(wr * r**2, rho)
    interaction = np.zeros((nr, nr, nu))
    measure = np.zeros_like(interaction)
    for j, (rj, aj) in enumerate(zip(r, scale)):
        low = np.abs(rj-r)
        high = rj+r
        d = low[:, None] + (high-low)[:, None] * (z+1) / 2
        weight = ((high-low)[:, None] * (wz/2)) * d
        big = np.maximum(aj, scale)
        small = np.minimum(aj, scale)
        valid = small > 0
        spec = np.zeros_like(d)
        spec[valid] = big[valid, None] * kernel.spectrum(
            (small[valid] / big[valid])[:, None], big[valid, None] * d[valid])
        interaction[j] = 0.5 / d + spec
        measure[j] = (8 * np.pi**2 / norm) * wr[j] * rho[j] * rj * (wr * rho * r)[:, None] * weight
    one_body = 4 * np.pi * wr * r**2 * rho / norm

    def objective(lam):
        excess = interaction - 0.5*(lam[:, None, None] + lam[None, :, None])
        energy = one_body @ lam + np.sum(measure * np.maximum(excess, 0))
        active = (measure * (excess > 0)).sum(axis=2)
        gradient = one_body - 0.5*(active.sum(axis=0) + active.sum(axis=1))
        return energy, gradient

    local = kernel.alpha*scale
    optimized = minimize(objective, local, jac=True, method="L-BFGS-B", bounds=[(0, None)]*nr,
                         options={"maxiter": 250, "ftol": 1e-12})
    return objective(local)[0], optimized.fun, mass


def normals(q):
    mu = 2*q[:, 0] - 1
    azimuth = 2 * np.pi*q[:, 1]
    xy = np.sqrt(np.maximum(0, 1 - mu**2))
    return np.column_stack((xy * np.cos(azimuth), xy * np.sin(azimuth), mu))


def radial_displacement(kernel, density, cutoff, nr, order):
    x, wx = roots_legendre(nr)
    z, wz = roots_legendre(order)
    mu, wmu = roots_legendre(36)
    r = cutoff * (x + 1) / 2
    weights = cutoff * wx / 2 * 4 * np.pi * r**2
    rho = density(r)
    norm = np.dot(weights, rho**(4/3))
    breaks = np.array([0, .002, .006, .012, .02, .035, .06, .1, .16, .24, .35, .5,
                       .65, .8, 1.05, 1.35, 1.65, 2, 3, 4])
    widths = np.diff(breaks) / 2
    u = (breaks[:-1, None] + widths[:, None]*(z+1)).ravel()
    wu = (widths[:, None]*wz).ravel()
    integral = 0.0
    for radius, value, weight in zip(r, rho, weights):
        if value == 0:
            continue
        ax = np.cbrt(value)
        d = u[:, None] / ax
        # By symmetry, integrate only pairs with the second radius at least
        # as large as the first, then double their contribution.
        lower_mu = np.maximum(-1, -d/(2*radius))
        half_angle = (1-lower_mu)/2
        cos_angle = lower_mu+half_angle*(mu+1)
        y_radius = np.sqrt(np.maximum(0, radius**2+d**2+2*radius*d*cos_angle))
        by = np.cbrt(density(y_radius))
        d = np.broadcast_to(d, by.shape)
        f = pair_defect(kernel, np.full_like(by, ax), by, d)
        integral += 4*np.pi*weight*np.sum((wu[:, None]*wmu)*half_angle*u[:, None]**2*by**3*f)
    return kernel.alpha + integral / norm


def nonradial_benchmark(kernel, density, sample_density, power, seed):
    # Draw x from rho/N and integrate the spherical displacement y-x.
    norm = defect = 0.0
    n = 2**power
    sample = qmc.Sobol(d=6, scramble=True, seed=seed).random_base2(power)
    for start in range(0, n, 8192):
        q = sample[start:start + 8192]
        x = sample_density(q[:, :3])
        ax = np.cbrt(density(x))
        norm += np.sum(ax)
        mask = ax > 0
        ax = ax[mask]
        span = 4.0 / ax
        radial_sample = q[mask, 3]
        d = radial_sample**2 * span
        jacobian = 2*span*radial_sample
        y = x[mask] + d[:, None] * normals(q[mask, 4:])
        ay = np.cbrt(density(y))
        order = (ax >= ay) & (d > 0)
        weight = 2.0 * order
        weight[ax == ay] = 1.0
        defect += np.sum(weight * 4*np.pi * jacobian * d**2 * ay**3 * pair_defect(kernel, ax, ay, d))
    return kernel.alpha + defect / norm


def benchmark(candidate, args):
    kernel = Kernel(candidate)
    le = le_density()
    radial = [
        ("Lane-Emden N=1", le, 1.0),
        ("Lane-Emden N=2", lambda r: 2*le(r), 1.0),
        ("uniform ball N=1", lambda r: np.where(r<1, 3/(4*np.pi), 0), 1.0),
        ("uniform ball N=2", lambda r: np.where(r<1, 6/(4*np.pi), 0), 1.0),
        ("uniform ball N=10", lambda r: np.where(r<1, 30/(4*np.pi), 0), 1.0),
        ("Gaussian N=1", gaussian_density(1), 6.0),
        ("Gaussian N=2", gaussian_density(2), 6.0),
        ("Gaussian N=10", gaussian_density(10), 6.0),
        ("Gaussian N=20", gaussian_density(20), 6.0),
        ("hydrogenic 1s+2s", ls_density, 33.0),
    ]
    for label, density, cutoff in radial:
        if args.displacement:
            value = radial_displacement(kernel, density, cutoff, args.nr, args.nu)
            print(f"{label:24s} displacement={value:.8f}", flush=True)
        else:
            value, weighted, mass = radial_benchmark(kernel, density, cutoff, args.nr, args.nu, args.charge)
            print(f"{label:24s} fixed={value:.8f} optimized_lambda={weighted:.8f} mass={mass:.8f}", flush=True)
    if args.charge is not None:
        return
    direction = np.array([0., 0., 1.2])
    mesh = np.linspace(0, 1, 5001)
    shell = 4 * np.pi * mesh**2 * le(mesh)
    cdf = np.r_[0., np.cumsum((shell[1:] + shell[:-1]) * np.diff(mesh) / 2)]
    cdf /= cdf[-1]

    def sample_droplets(q):
        prob = 2*q[:, 0]
        center = np.where(prob[:, None] < 1, direction, -direction)
        return center + normals(q[:, 1:]) * np.interp(prob % 1, cdf, mesh)[:, None]

    def sample_clusters(q):
        core = q[:, 0] < 2/3
        t = np.where(core, 1.5*q[:, 0], 3*q[:, 0]-2)
        center = np.where(core[:, None], direction, -direction)
        return center + normals(q[:, 1:]) * (np.where(core, 1, 0.5) * np.sqrt(gammaincinv(1.5, t)))[:, None]

    def sample_hydrogen(q):
        core = q[:, 0] < 0.5
        t = (2*q[:, 0]) % 1
        r = np.where(core, gammaincinv(3, t)/2, gammaincinv(5, t))
        mu = np.where(core, 2*q[:, 1]-1, np.cbrt(2*q[:, 1]-1))
        return r[:, None] * normals(np.column_stack(((mu+1)/2, q[:, 2])))

    nonradial = [
        ("double Lane-Emden droplets", lambda x: le(np.linalg.norm(x-direction, axis=1)) +
           le(np.linalg.norm(x+direction, axis=1)), sample_droplets),
        ("asymmetric Gaussian clusters", lambda x: gaussian_density(2)(np.linalg.norm(x-direction, axis=1)) +
           8 * gaussian_density(1)(2 * np.linalg.norm(x+direction, axis=1)), sample_clusters),
        ("hydrogenic 1s+2p_z", lambda x: np.exp(-2*np.linalg.norm(x, axis=1))/np.pi +
           x[:, 2]**2 * np.exp(-np.linalg.norm(x, axis=1))/(32*np.pi), sample_hydrogen),
    ]
    for label, density, sample in nonradial:
        estimates = [nonradial_benchmark(kernel, density, sample, args.power, seed) for seed in range(4)]
        print(f"{label:29s} {np.mean(estimates):.8f} spread={np.ptp(estimates):.5g}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate")
    parser.add_argument("--theta", type=int, default=450)
    parser.add_argument("--radial", type=int, default=1800)
    parser.add_argument("--span", type=float, default=4)
    parser.add_argument("--repair")
    parser.add_argument("--padding", type=float, default=0.00025)
    parser.add_argument("--short", type=int, default=0,
                        help="Add an independent finer grid below u=0.18.")
    parser.add_argument("--benchmark", action="store_true")
    parser.add_argument("--displacement", action="store_true",
                        help="Use split displacement quadrature for the radial benchmarks.")
    parser.add_argument("--charge", type=float,
                        help="Use the radial charge-level scale in the benchmark.")
    parser.add_argument("--nr", type=int, default=128)
    parser.add_argument("--nu", type=int, default=60)
    parser.add_argument("--power", type=int, default=17)
    args = parser.parse_args()
    candidate = json.loads(Path(args.candidate).read_text())
    if args.benchmark:
        benchmark(candidate, args)
    else:
        probe(candidate, args)


if __name__ == "__main__":
    main()
