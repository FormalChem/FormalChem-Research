from dataclasses import dataclass
from fractions import Fraction
from math import comb
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.integrate import cumulative_simpson, solve_ivp
from scipy.linalg import eigh
from scipy.optimize import linprog
from scipy.special import roots_legendre


POWER = 4 / 3
C1 = 1.0918171858
DIRAC = 0.75 * (6 / np.pi) ** (1 / 3)


def quadrature(order, lower=0, upper=1):
    nodes, weights = roots_legendre(order)
    return lower + (upper - lower) * (nodes + 1) / 2, weights * (upper - lower) / 2


def lane_emden_profile():
    def ode(radius, solution):
        value, derivative = solution
        return derivative, -2 * derivative / radius - value**3

    def first_zero(radius, solution):
        return solution[0]

    first_zero.terminal = True
    first_zero.direction = -1
    initial_radius = 1e-6
    solution = solve_ivp(
        ode,
        (initial_radius, 8),
        [1 - initial_radius**2 / 6, -initial_radius / 3],
        events=first_zero,
        dense_output=True,
        rtol=2e-13,
        atol=2e-15,
    )
    root = solution.t_events[0][0]
    boundary_slope = solution.y_events[0][0, 1]
    lane_emden_constant = 3 * np.pi / (-4 * np.pi * root**2 * boundary_slope) ** (2 / 3)
    nodes, weights = quadrature(256)
    normalization = 4 * np.pi * np.dot(weights, nodes**2 * solution.sol(root * nodes)[0] ** 3)

    def profile(radius):
        argument = root * np.clip(radius, 0, 1)
        return np.maximum(solution.sol(argument)[0], 0) ** 3 / normalization

    return root, lane_emden_constant, profile


@dataclass
class RadialQuadrature:
    order: int
    radius: float | None

    def __post_init__(self):
        nodes, weights = quadrature(self.order)
        if self.radius is None:
            angle = np.pi * nodes / 2
            self.r = np.tan(angle)
            self.weights = weights * (np.pi / 2) / np.cos(angle) ** 2
        else:
            self.r = self.radius * nodes
            self.weights = self.radius * weights
        self.volume = 4 * np.pi * self.weights * self.r**2
        first, second = self.r[:, None], self.r[None, :]
        low, high = np.minimum(first, second), np.maximum(first, second)
        self.kernel = 1 / (2 * high)
        self.dipole_kernel = self.kernel * low / (3 * high)

    def energy(self, density, *, dipole=False):
        charge = self.volume * density
        kernel = self.dipole_kernel if dipole else self.kernel
        return charge @ kernel @ charge

    def birman_schwinger(self, density):
        weight = np.sqrt(self.volume) * np.cbrt(density)
        block = np.outer(weight, weight)
        radial = block * self.kernel
        dipole = block * self.dipole_kernel
        largest = (self.order - 1, self.order - 1)
        top_values, top_vectors = eigh(radial, subset_by_index=largest)
        eigenvalue = top_values[0]
        trial_mass = abs(weight @ top_vectors[:, 0])
        unit = weight / np.linalg.norm(weight)
        image = radial @ unit
        compressed = radial - np.outer(unit, image) - np.outer(image, unit)
        compressed += (unit @ image) * np.outer(unit, unit)
        radial_value = eigh(compressed, eigvals_only=True, subset_by_index=largest)[0]
        dipole_value = eigh(dipole, eigvals_only=True, subset_by_index=largest)[0]
        return eigenvalue, trial_mass, max(radial_value, dipole_value)

    def ky_fan_top_two(self, density):
        weight = np.sqrt(self.volume * density)
        block = np.outer(weight, weight)
        radial = eigh(block * self.kernel, eigvals_only=True, subset_by_index=(self.order - 2, self.order - 1))
        dipole = eigh(
            block * self.dipole_kernel, eigvals_only=True, subset_by_index=(self.order - 1, self.order - 1)
        )[0]
        return radial[-1] + max(radial[-2], dipole)


def radial_cases(order, lane_emden):
    print(f"radial quadrature, order={order}")
    print("case                        mass       X/I hedgehog       compressed bound      old A2      Ky Fan")
    profiles = [
        ("uniform ball", 1, lambda r: np.full_like(r, 3 / (2 * np.pi))),
        ("Lane–Emden, mass 2", 1, lambda r: 2 * lane_emden(r)),
        ("Gaussian, mass 2", 10, lambda r: 2 * np.exp(-r**2) / np.pi**1.5),
        ("Aubin–Talenti", None, lambda r: (2 / (1 + r**2)) ** 3 / np.pi**2),
    ]
    hedgehog_a2 = C1 * (6 + 3 * 2 ** (-2 / 3)) / 7
    for name, radius, profile in profiles:
        grid = RadialQuadrature(order, radius)
        density = profile(grid.r)
        denominator = grid.volume @ density**POWER
        direct = grid.energy(density)
        dipole = grid.energy(density, dipole=True)
        _, _, compressed = grid.birman_schwinger(density)
        print(
            f"{name:26s} {grid.volume @ density:9.6f} {0.5 * (direct + dipole) / denominator:17.8f}"
            f" {0.5 * (direct / denominator + compressed):20.8f} {hedgehog_a2:13.8f}"
            f" {grid.ky_fan_top_two(density) / denominator:11.8f}"
        )

    grid = RadialQuadrature(order, 60)
    radius = grid.r
    orbital_1 = np.exp(-radius) / np.sqrt(np.pi)
    orbital_2 = (2 - radius) * np.exp(-radius / 2) / np.sqrt(32 * np.pi)
    a, b = orbital_1**2, orbital_2**2
    w = orbital_1 * orbital_2
    density = a + b
    denominator = grid.volume @ density**POWER
    diagonal = grid.energy(a) + grid.energy(b)
    overlap = grid.volume @ np.abs(w)
    local_sum = grid.volume @ (a**POWER + b**POWER)
    signed_upper = 2 * C1 * (overlap / 2) ** (2 / 3) * (grid.volume @ np.abs(w) ** POWER)
    _, _, compressed = grid.birman_schwinger(density)
    print(
        f"hydrogen 1s+2s, X/I={(diagonal + 2 * grid.energy(w)) / denominator:.8f}, "
        f"compressed={0.5 * (grid.energy(density) / denominator + compressed):.8f}, "
        f"A2 fixed axis={(C1 * local_sum + signed_upper) / denominator:.8f}, "
        f"A2 with diagonal deficit={(diagonal + signed_upper) / denominator:.8f}, overlap={overlap:.8f}"
    )


def affine_hedgehogs():
    nodes, weights = quadrature(96)
    density = 3 / (2 * np.pi)
    spherical = (np.pi / 2) * density ** (2 / 3)
    print("\nvolume-preserving affine images of the uniform-ball hedgehog")
    print("transverse factor     angular factor       X/I")
    for stretch in (0.65, 0.8, 1, 1.25, 1.5):
        radial_factor = 1 / np.sqrt(stretch**2 * (1 - nodes**2) + stretch**-4 * nodes**2)
        angular = weights @ radial_factor
        print(f"{stretch:17.2f} {angular:18.8f} {angular * spherical:12.8f}")


def sphere_intersection_charge(profile, order=4097):
    radii = np.linspace(0, 1, order)
    radial = 4 * np.pi * profile(radii)
    moments = {
        p: cumulative_simpson(radial * radii**p, x=radii, initial=0) for p in (1, 2, 3)
    }

    def mass(ball_radius, separation):
        partial_start = np.abs(ball_radius - separation)
        partial_stop = ball_radius + separation
        full = np.interp(ball_radius - separation, radii, moments[2], left=0)
        partial = {
            p: np.interp(partial_stop, radii, moments[p]) - np.interp(partial_start, radii, moments[p])
            for p in moments
        }
        cap = np.divide(
            partial[3] + (separation**2 - ball_radius**2) * partial[1],
            4 * separation,
            out=np.zeros_like(separation),
            where=separation > 0,
        )
        return np.clip((full + partial[2] / 2 - cap) / moments[2][-1], 0, 1)

    return mass


def fdl_gap(separation, mass, order):
    # Cylindrical coordinates about the line of centers, with transverse
    # coordinate squared. Reflection halves the axial range.
    nodes, weights = quadrature(order)
    radii = separation / 2 - 1 + nodes / (1 - nodes)
    radial_weights = weights / (1 - nodes) ** 2
    result = 0.0
    for radius, radial_weight in zip(radii, radial_weights, strict=True):
        width = radius + 1 - separation / 2
        height = width * nodes
        max_transverse_squared = (width - height) * (radius + 1 + height + separation / 2)
        transverse_squared = max_transverse_squared[:, None] * nodes[None, :]
        a = mass(radius, np.sqrt(transverse_squared + (height[:, None] - separation / 2) ** 2))
        b = mass(radius, np.sqrt(transverse_squared + (height[:, None] + separation / 2) ** 2))
        excess = np.where(a + b <= 1, 2 * a * b, 2 * (1 - a) * (1 - b))
        result += radial_weight * width * np.dot(weights * max_transverse_squared, excess @ weights) / radius**5
    return result


def disjoint_droplets(order, fdl_order, lane_emden):
    grid = RadialQuadrature(order, 1)
    density = lane_emden(grid.r)
    denominator = grid.volume @ density**POWER
    direct = grid.energy(density)
    dipole = grid.energy(density, dipole=True)
    top, trial_mass, _ = grid.birman_schwinger(density)
    mass = sphere_intersection_charge(lane_emden)
    print(f"\ntwo unit Lane–Emden droplets, radial order={order}, FdL order={fdl_order}")
    print(f"single-drop D/I={direct / denominator:.8f}, radial B trial={top:.8f}")
    print("distance/R  hedgehog X/I  spectral trial  old A2 hedgehog    FdL excess over C1")
    for separation in (2.4, 4, 8, 32):
        all_direct = 2 * direct + 1 / separation
        odd_trial = top - trial_mass**2 / (2 * separation)
        energy_hedgehog = (all_direct + 2 * dipole) / (4 * denominator)
        spectral_lower = (all_direct / (2 * denominator) + odd_trial) / 2
        trace_gap = fdl_gap(separation, mass, fdl_order) / (2 * denominator)
        hedgehog_a2 = C1 * (6 + 3 * 2 ** (-2 / 3)) / 7
        print(
            f"{separation:10.1f} {energy_hedgehog:13.8f}"
            f" {spectral_lower:14.8f} {hedgehog_a2:16.8f} {trace_gap:19.8f}"
        )


def finite_cell_bounds(centers, radii, bloch_vectors, unit_energy, unit_integral):
    size = len(centers)
    masses = np.full(size, 2 / size)
    distances = np.linalg.norm(centers[:, None, :] - centers[None, :, :], axis=2)
    off_diagonal = ~np.eye(size, dtype=bool)
    if np.any(distances[off_diagonal] < (radii[:, None] + radii[None, :])[off_diagonal]):
        raise ValueError("Cell supports must be disjoint")
    kernel = np.diag(unit_energy / radii)
    kernel[off_diagonal] = 1 / (2 * distances[off_diagonal])
    objective_matrix = np.outer(masses, masses) * kernel
    pairs = np.triu_indices(size)
    row, col = pairs
    factors = np.where(row == col, 1, 2)
    objective = factors * objective_matrix[pairs]
    rows = np.zeros((size, len(row)))
    rows[row, np.arange(len(row))] = masses[col]
    mask = row != col
    rows[col[mask], np.flatnonzero(mask)] = masses[row[mask]]
    cut_planes = []
    for iteration in range(1500):
        result = linprog(
            -objective,
            A_eq=rows,
            b_eq=np.ones(size),
            bounds=[(0, 1)] * len(row),
            A_ub=cut_planes or None,
            b_ub=np.zeros(len(cut_planes)) if cut_planes else None,
            method="highs",
        )
        if not result.success:
            raise RuntimeError(result.message)
        if iteration == 0:
            scalar = -result.fun
        matrix = np.zeros((size, size))
        matrix[pairs] = result.x
        matrix[col, row] = result.x
        eigenvalues, vectors = np.linalg.eigh(matrix)
        negative = eigenvalues < -2e-7
        if not np.any(negative):
            break
        for vector in vectors[:, negative].T:
            cut_planes.append(-factors * vector[row] * vector[col])
    else:
        raise RuntimeError("Schur-PSD cutting planes did not converge")

    if not np.allclose(masses @ bloch_vectors, 0) or not np.allclose(np.linalg.norm(bloch_vectors, axis=1), 1):
        raise ValueError("A Bloch witness must have unit lengths and zero weighted mean")
    witness = np.sum(objective_matrix * ((1 + bloch_vectors @ bloch_vectors.T) / 2))
    denominator = unit_integral * np.sum(masses**POWER / radii)
    return np.array([witness, scalar, -result.fun]) / denominator, np.linalg.eigvalsh(2 * matrix - 1)


def finite_cells(lane_emden):
    grid = RadialQuadrature(400, 1)
    profile = lane_emden(grid.r)
    energy = grid.energy(profile)
    integral = grid.volume @ profile**POWER
    def binary_witness(groups):
        return np.column_stack([np.zeros(len(groups)), np.zeros(len(groups)), 2 * np.asarray(groups) - 1])

    circle_angles = np.arange(6) * np.pi / 3
    circle = np.column_stack([np.cos(circle_angles), np.sin(circle_angles), np.zeros(6)])
    cases = {
        "separated pair": ([(0, 0, 0), (4, 0, 0)], [1, 1], binary_witness([0, 1])),
        "irregular four balls": (
            [(0, 0, 0), (2.05, 0, 0), (0.3, 2.15, 0.1), (1.05, 1.17, 1.88)],
            [1, 0.9, 1, 0.95],
            binary_witness([0, 0, 1, 1]),
        ),
        "regular hexagon": (2.05 * circle, np.ones(6), circle),
        "irregular six balls": (
            [(0, 0, 0), (2.02, 0, 0), (0, 2.05, 0), (2.1, 2.15, 0), (1.03, 1.05, 1.53), (0, 0, -2.05)],
            [1, 1, 0.9, 1, 0.8, 1],
            binary_witness([0, 0, 1, 1, 1, 0]),
        ),
    }
    print("\nfinite-cell restriction, exact off-diagonal Coulomb by Newton's theorem")
    print("case                      rank-two witness    scalar LP      Schur-PSD       centered Gram spectrum")
    for name, (centers, radii, bloch_vectors) in cases.items():
        values, spectrum = finite_cell_bounds(np.asarray(centers), np.asarray(radii), bloch_vectors, energy, integral)
        print(f"{name:25s} {values[0]:16.8f} {values[1]:14.8f} {values[2]:14.8f}   {np.round(spectrum, 6)}")


def scale_covariant_examples(lane_emden):
    phase_zero = run_path(str(Path(__file__).resolve().parents[1] / "tool_e_newtools.py"))
    alpha, modes, uniform_grid_value, kernel = phase_zero["get_optimal_ueg_psi"]()
    print(f"\nscale-covariant Phase 0 kernel: {len(modes)} active terms, UEG grid LP={uniform_grid_value:.8f}")
    profiles = [
        ("Lane–Emden (each separated droplet)", 1, lane_emden),
        ("Lane–Emden, mass 2", 1, lambda r: 2 * lane_emden(r)),
        ("uniform ball, mass 2", 1, lambda r: np.full_like(r, 3 / (2 * np.pi))),
        ("Gaussian, mass 2", 7, lambda r: 2 * np.exp(-r**2) / np.pi**1.5),
    ]
    print("case                                 radial order     dual objective   mass-corrected     <F,1⊗1>/I")
    for name, radius, profile in profiles:
        for order in (72, 144):
            grid = RadialQuadrature(order, radius)
            density = profile(grid.r)
            charge = density * grid.volume
            integral = grid.volume @ density**POWER
            density_scale = np.cbrt(density)
            a, b = density_scale[:, None], density_scale[None, :]
            price = alpha * (a + b) / 2
            radial_pair_weight = np.outer(charge, charge)
            first, second = grid.r[:, None], grid.r[None, :]
            angular_nodes, angular_weights = quadrature(order // 2)
            residual = 0.0
            gram_term = 0.0
            for node, weight in zip(angular_nodes, angular_weights, strict=True):
                distance = np.sqrt((first - second) ** 2 + 4 * first * second * node**2)
                multiplier = 2 * node * weight
                feature = sum(w * kernel(a, b, distance, power, scale) for power, scale, w in modes)
                residual += multiplier * np.sum(radial_pair_weight * np.maximum(0, 0.5 / distance + feature - price))
                gram_term += multiplier * np.sum(radial_pair_weight * feature)
            objective = alpha + residual / integral
            # For rank two, p = (1 + q)/2 with q positive semidefinite. For
            # two distant copies, both the integral and the pairings add.
            correction = 0.5 * gram_term / integral
            print(f"{name:36s} {order:10d} {objective:18.8f} {objective - correction:16.8f} {gram_term / integral:15.8f}")


def arithmetic_certificate():
    q = Fraction
    first_moment = q(1, 4) - (q(1, 2) - q(1, 4)) / 2
    second_moment = q(1, 5) - (q(1, 3) - q(1, 5)) / 2
    projective_coefficient = first_moment / second_moment
    local_moment_gain = 3 * projective_coefficient**2 * second_moment * q(3, 2)
    assert local_moment_gain == q(135, 256)
    multiplier = q(2163, 2000)
    covariance = q(1201, 2000)
    slope = q(20629, 100000)
    epsilon = multiplier - 1
    assert 2 * (1 - slope) ** 3 > 1
    # 16(epsilon + slope*y)^3(1/2-y) - (1-covariance-y)*y^2.
    polynomial = [
        8 * epsilon**3,
        24 * epsilon**2 * slope - 16 * epsilon**3,
        24 * epsilon * slope**2 - 48 * epsilon**2 * slope - (1 - covariance),
        8 * slope**3 - 48 * epsilon * slope**2 + 1,
        -16 * slope**3,
    ]
    nodes = [q(0), q(13, 50), q(27, 100), 1 - covariance]
    minima = []
    for start, stop in zip(nodes[:-1], nodes[1:], strict=True):
        ordinary = [
            sum(polynomial[i] * comb(i, j) * start ** (i - j) * (stop - start) ** j for i in range(j, 5))
            for j in range(5)
        ]
        bernstein = [sum(ordinary[j] * q(comb(i, j), comb(4, j)) for j in range(i + 1)) for i in range(5)]
        minima.append(min(bernstein))
    assert min(minima) > q(4, 100000)

    s = 3 * (multiplier - q(6, 7))
    d = 2 * multiplier - s
    lower = (s + d * (q(3, 4) + local_moment_gain * max(q(0), s / d - q(1, 3)) ** 2)) / 2
    upper_base = covariance + (1 - covariance) * 2 / q(314159, 100000)
    assert lower**3 > upper_base**2
    print("exact Bernstein minima=" + ", ".join(str(term) for term in minima))
    print(f"exact rational angular certificate margin={float(lower**3 - upper_base**2):.9g}")
    print(f"universal C={float(multiplier) * C1:.10f}, Fx={float(multiplier) * C1 / DIRAC:.10f}")
    a = 32 * np.sqrt(2) / (15 * np.pi)
    b = (56 - 32 * np.sqrt(2)) / (15 * np.pi)
    conformal = 8 / (3 * np.cbrt(np.pi)) * (1 / 5 + 2 * (a * a + b * b) / 5)
    print(f"Aubin–Talenti cap-aware upper C={conformal:.10f}")
    density = 3 / (2 * np.pi)
    ball_direct = (4 * np.pi / 5) * density ** (2 / 3)
    ball_l1 = (2 / np.pi) * density ** (2 / 3)
    ising_upper = (ball_direct + (11 / 12) * ball_l1) / 2
    hedgehog_exact = (ball_direct + (np.pi**2 / 10) * ball_l1) / 2
    print(f"uniform ball exact hedgehog={hedgehog_exact:.10f}, all balanced Ising upper={ising_upper:.10f}")


def main():
    arithmetic_certificate()
    root, lane_emden_constant, lane_emden = lane_emden_profile()
    print(f"Lane–Emden n=3 first root={root:.11f}, C1 from boundary slope={lane_emden_constant:.11f}")
    for order, fdl_order in [(220, 56), (440, 112)]:
        print()
        radial_cases(order, lane_emden)
        disjoint_droplets(order, fdl_order, lane_emden)
    affine_hedgehogs()
    finite_cells(lane_emden)
    scale_covariant_examples(lane_emden)


if __name__ == "__main__":
    main()
