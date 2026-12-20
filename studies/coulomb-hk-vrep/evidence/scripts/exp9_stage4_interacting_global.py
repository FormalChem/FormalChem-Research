#!/usr/bin/env python3
"""Finite-dimensional CPU checks of Stage 4 Theorems 8A, 8B, 8C and 4E."""

import json
import os
from pathlib import Path
from time import perf_counter

os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
from scipy.linalg import cho_factor, cho_solve, eigh, eigvalsh, null_space, solve

from exp5_interacting_3d_coulomb_hk import build_pw_sphere


VOLUME = (2 * np.pi) ** 3


class SingletBasis:
    """Spatially symmetric pairs with the normalized antisymmetric spin factor."""

    def __init__(self, n):
        self.n = n
        self.i, self.j = np.triu_indices(n)
        self.scale = np.where(self.i == self.j, 1.0, np.sqrt(2))
        factor = np.where(self.i == self.j, np.sqrt(2), 1.0)
        self.denominator = np.outer(factor, factor)

    def lift(self, h):
        i, j = self.i[:, None], self.j[:, None]
        k, l = self.i[None, :], self.j[None, :]
        return (
            h[i, k] * (j == l)
            + h[i, l] * (j == k)
            + h[j, k] * (i == l)
            + h[j, l] * (i == k)
        ) / self.denominator

    def unpack(self, state):
        coefficients = np.empty((self.n, self.n))
        coefficients[self.i, self.j] = state / self.scale
        coefficients[self.j, self.i] = state / self.scale
        return coefficients


def part_a_interacting_t3_thermal_and_global():
    modes, squared = build_pw_sphere(2)
    basis = SingletBasis(len(modes))
    i, j = basis.i, basis.j
    differences = modes[:, None, :] - modes[None, :, :]
    transfer_squared = np.sum(differences**2, axis=-1)
    coulomb = np.divide(
        4 * np.pi / VOLUME,
        transfer_squared,
        out=np.zeros_like(transfer_squared, dtype=float),
        where=transfer_squared != 0,
    )
    momenta = modes[i] + modes[j]
    same_momentum = np.all(momenta[:, None, :] == momenta[None, :, :], axis=-1)
    interaction = same_momentum * (coulomb[np.ix_(i, i)] + coulomb[np.ix_(i, j)])
    pair_squared = squared[i] + squared[j]
    h_base = np.diag(0.5 * pair_squared) + interaction / basis.denominator

    # All nonconstant Fourier products in the density sector even in each coordinate.
    # The potential and density share the same orthonormal real L2 basis.
    abs_differences = np.abs(differences)
    frequencies = np.unique(abs_differences.reshape(-1, 3), axis=0)[1:]
    factors = np.sqrt(2.0) ** np.count_nonzero(frequencies, axis=1)
    one_body = (
        (abs_differences[None, :, :, :] == frequencies[:, None, None, :]).all(axis=-1)
        / (factors[:, None, None] * np.sqrt(VOLUME))
    )
    operators = np.array([basis.lift(h) for h in one_body])
    flat_operators = operators.reshape(len(operators), -1)
    largest_eigh_time = 0.0

    def potential(axis_amplitudes, mixed_amplitude=0.0):
        coefficients = np.zeros(len(frequencies))
        for axis, amplitude in enumerate(axis_amplitudes):
            coefficients[(frequencies == np.eye(3, dtype=int)[axis]).all(axis=1)] = amplitude
        coefficients[(frequencies == [1, 0, 1]).all(axis=1)] = mixed_amplitude
        return coefficients * np.sqrt(VOLUME) / factors

    def spectrum(coefficients):
        nonlocal largest_eigh_time
        h = h_base + (coefficients @ flat_operators).reshape(h_base.shape)
        start = perf_counter()
        energies, states = eigh(h, driver="evd")
        largest_eigh_time = max(largest_eigh_time, perf_counter() - start)
        return energies, states

    def ground_density(state):
        return (operators @ state) @ state

    def response(energies, states, probabilities=None, beta=None):
        gaps = energies - energies[0]
        if probabilities is None:
            elements = (operators @ states[:, 0]) @ states[:, 1:]
            return (elements * (2 / gaps[1:])) @ elements.T

        # Divided differences of Gibbs populations, including degenerate levels.
        transformed = states.T @ (operators @ states)
        upper = np.triu_indices(len(energies), k=1)
        delta = gaps[upper[1]] - gaps[upper[0]]
        weights = np.divide(
            -np.expm1(-beta * delta), delta, out=np.full_like(delta, beta), where=delta != 0
        )
        weights *= 2 * probabilities[upper[0]]
        elements = transformed[:, upper[0], upper[1]]
        diagonal = transformed.diagonal(axis1=1, axis2=2)
        centered = diagonal - (diagonal @ probabilities)[:, None]
        return (elements * weights) @ elements.T + (centered * (beta * probabilities)) @ centered.T

    def invert(initial, evaluate, tolerance):
        coefficients = initial.copy()
        result = evaluate(coefficients)
        for iteration in range(40):
            energies, states, residual, probabilities, beta = result
            error = np.linalg.norm(residual)
            if error <= tolerance:
                return coefficients, iteration, error, result
            step = solve(response(energies, states, probabilities, beta), residual, assume_a="pos")
            for power in range(18):
                trial = coefficients + step * 2.0 ** (-power)
                candidate = evaluate(trial)
                if np.linalg.norm(candidate[2]) < error:
                    coefficients, result = trial, candidate
                    break
            else:
                raise RuntimeError(f"Density Newton line search failed at residual {error:.3e}")
        raise RuntimeError("Density Newton inversion exceeded 40 iterations")

    v_start = potential([-0.35, -0.55, -0.70])
    v_end = potential([-0.50, -0.78, -1.05], mixed_amplitude=-0.07)

    # Evaluate extrema on a periodic grid and certify strict positivity
    # separately using the least eigenvalue of the target 1-RDM.
    grid_size = 64
    x = 2 * np.pi * np.arange(grid_size) / grid_size
    cosines = np.cos(np.outer(x, np.arange(frequencies.max() + 1)))
    ix, iy, iz = frequencies.T

    def density_grid(density):
        return 2 / VOLUME + np.einsum(
            "xa,ya,za,a->xyz",
            cosines[:, ix],
            cosines[:, iy],
            cosines[:, iz],
            density * factors / np.sqrt(VOLUME),
            optimize=True,
        )

    def occupations(state):
        c = basis.unpack(state)
        return eigvalsh(2 * c @ c.T)

    coefficients = v_start
    path = []
    for step in range(6):
        t = step / 5
        # Generate target nodes on an anisotropic potential ramp. Between
        # nodes take convex interpolation of the density, preserving W_+.
        # Newton receives only the target density and the previous inverse.
        generating_v = (1 - t) * v_start + t * v_end
        generating_energies, generating_states = spectrum(generating_v)
        target_state = generating_states[:, 0]
        target = ground_density(target_state)
        positive_lower_bound = len(modes) * occupations(target_state)[0] / VOLUME
        assert positive_lower_bound > 0

        def evaluate_ground(trial):
            energies, states = spectrum(trial)
            return energies, states, ground_density(states[:, 0]) - target, None, None

        coefficients, iterations, residual, data = invert(coefficients, evaluate_ground, 5e-15)
        energies, states = data[:2]
        state = states[:, 0]
        rho = density_grid(ground_density(state))
        n_nat_max = occupations(state)[-1]
        assert rho.min() > 0 and energies[1] > energies[0] and n_nat_max < 2
        path.append({
            "t": t,
            "newton_iters": iterations,
            "L2_residual": residual,
            "gap": energies[1] - energies[0],
            "rho_min": rho.min(),
            "rho_max": rho.max(),
            "target_rho_positive_lower_bound": positive_lower_bound,
            "contrast": rho.max() / rho.min(),
            "norm_v_L2": np.linalg.norm(coefficients),
            "err_v_L2_against_target_generator": np.linalg.norm(coefficients - generating_v),
            "norm_Psi_H2": np.linalg.norm((1 + pair_squared) * state),
            "n_nat_max": n_nat_max,
            "v_L2_coefficients": coefficients.tolist(),
        })
        if step == 3:
            v_star = generating_v
            reference_energies, reference_states = generating_energies, generating_states

    assert path[-1]["contrast"] > 2 * path[0]["contrast"]
    assert all(b["contrast"] > a["contrast"] for a, b in zip(path, path[1:]))
    reference = reference_states[:, 0]
    reference_density = ground_density(reference)
    reference_excited = reference_states[:, 1:]
    thermal = []
    for beta in (2.0, 5.0, 10.0, 20.0, 40.0, 80.0):

        def evaluate_gibbs(offset):
            energies, states = spectrum(v_star + offset)
            state = states[:, 0]
            if state @ reference < 0:
                state = -state
            if beta >= 10 and reference_energies[1] > energies[0] and state @ reference > 0.8:
                # Resolve ground-density changes even when v_star + offset rounds
                # to v_star. Project the eigenvalue equation onto reference excitations.
                perturbation = offset @ (operators @ state)
                q = -(reference_excited.T @ perturbation) / (reference_energies[1:] - energies[0])
                q2 = q @ q
                difference = reference_excited @ q - (q2 / (1 + np.sqrt(1 - q2))) * reference
                ground_change = (operators @ (state + reference)) @ difference
            else:
                ground_change = ground_density(state) - reference_density

            gaps = energies - energies[0]
            boltzmann = np.exp(-beta * gaps)
            probabilities = boltzmann / boltzmann.sum()
            excited = states[:, 1:]
            excited_densities = np.sum((operators @ excited) * excited, axis=1)
            thermal_change = (excited_densities - ground_density(state)[:, None]) @ probabilities[1:]
            return energies, states, ground_change + thermal_change, probabilities, beta

        initial = np.zeros_like(v_star)
        data = evaluate_gibbs(initial)
        initial_error = np.linalg.norm(data[2])
        offset, iterations, residual, result = invert(initial, evaluate_gibbs, 2e-12 * initial_error)
        energies, states, _, probabilities, _ = result
        gaps = energies - energies[0]
        excess = gaps @ probabilities
        log_partition_shifted = np.log1p(np.exp(-beta * gaps[1:]).sum())
        entropy = beta * excess + log_partition_shifted
        direct_density = np.sum((operators @ states) * states, axis=1) @ probabilities
        direct_residual = np.linalg.norm(direct_density - reference_density)
        assert 0 <= excess <= entropy / beta
        assert direct_residual <= max(2 * residual, 5e-15)
        thermal.append({
            "beta": beta,
            "newton_iters": iterations,
            "density_res_L2": residual,
            "density_res_L2_direct": direct_residual,
            "err_v_L2": np.linalg.norm(offset),
            "norm_v_beta_L2": np.linalg.norm(v_star + offset),
            "entropy_S": entropy,
            "excess_energy": excess,
            "entropy_over_beta": entropy / beta,
            "v_beta_minus_v_star_L2_coefficients": offset.tolist(),
        })

    assert all(b["err_v_L2"] < a["err_v_L2"] for a, b in zip(thermal, thermal[1:]))
    return {
        "E_cut": 2,
        "lambda": 1.0,
        "n_pw": len(modes),
        "n_singlet_pairs": len(i),
        "fourier_frequencies": frequencies.tolist(),
        "fourier_basis": "Products of sqrt(2)*cos(k*x) for k>0, divided by sqrt((2*pi)^3)",
        "path": path,
        "extrema_grid_points_per_axis": grid_size,
        "path_construction": "Convex density interpolation between forward-solved nodes of an anisotropic potential ramp",
        "path_generator_endpoint_L2_coefficients": v_end.tolist(),
        "thermal_target_t": 0.6,
        "thermal_reference_v_L2_coefficients": v_star.tolist(),
        "thermal_parameterization": "Solve in offset coefficients from the reference potential to resolve low-temperature corrections",
        "thermal": thermal,
        "max_full_diagonalization_seconds": largest_eigh_time,
    }


def shell_transition_rdms(n_orbitals):
    """Spin-traced transition 1-RDMs from the fermionic creation/annihilation action."""
    determinants = [3 | (3 << (2 * k)) for k in range(1, n_orbitals)]
    index = {mask: i for i, mask in enumerate(determinants)}
    n_det = len(determinants)
    rdms = np.zeros((n_det, n_det, n_orbitals, n_orbitals))
    for ket, occupied in enumerate(determinants):
        for q in range(2 * n_orbitals):
            if not occupied & (1 << q):
                continue
            intermediate = occupied ^ (1 << q)
            removed = (occupied & ((1 << q) - 1)).bit_count()
            for p in range(q % 2, 2 * n_orbitals, 2):
                if intermediate & (1 << p):
                    continue
                bra = index.get(intermediate | (1 << p))
                if bra is not None:
                    added = (intermediate & ((1 << p) - 1)).bit_count()
                    rdms[bra, ket, p // 2, q // 2] += (-1) ** (removed + added)
    return rdms


def part_b_sixfold_shell_transversality():
    t = 1 / 32
    modes = np.arange(-15, 16)
    delta = modes[:, None] - modes[None, :]
    h = np.diag(0.5 * modes**2) + (t / 2) * (np.abs(delta) == 5)
    levels = []
    orbitals = {}
    sector_energies = {}
    # The +/- residue blocks use the same order under reflection, so the
    # conjugate eigenvalues can be compared without a full-matrix sorting error.
    for residue in (0, 1, -1, 2, -2):
        indices = np.flatnonzero((modes - residue) % 5 == 0)
        indices = indices[np.argsort(np.abs(modes[indices]))]
        energies, states = eigh(h[np.ix_(indices, indices)], driver="evd")
        levels.extend(energies)
        sector_energies[residue] = energies[0]
        orbitals[residue] = np.zeros(len(modes))
        orbitals[residue][indices] = states[:, 0]

    levels = np.sort(levels)
    e0, e1, e2, e3 = levels[:4]
    tensor_levels = np.sort((levels[:, None, None] + levels[None, :, None] + levels).ravel())
    shell = 2 * e0 + e1
    multiplicity = np.count_nonzero(np.abs(tensor_levels - shell) < 1e-14)
    assert e0 == sector_energies[0] and e1 == sector_energies[1]
    assert e1 > e0 and abs(e2 - e1) < 1e-14 and e3 > e2
    assert multiplicity == 6 and tensor_levels[7] > shell and abs(tensor_levels[0] - 3 * e0) < 1e-14

    # Fourier quadrature integrates all products of up to four orbitals exactly.
    grid_size = 64
    dx = 2 * np.pi / grid_size
    plane_waves = np.exp(1j * dx * np.outer(np.arange(grid_size), modes)) / np.sqrt(2 * np.pi)
    ground_coefficients = orbitals[0] * np.sign(orbitals[0][15])
    lower_bound = (2 * ground_coefficients[15] - np.abs(ground_coefficients).sum()) / np.sqrt(2 * np.pi)
    a = (plane_waves @ ground_coefficients).real
    bloch = plane_waves @ orbitals[1]
    b1, b2 = np.sqrt(2) * bloch.real, np.sqrt(2) * bloch.imag
    assert lower_bound > 0

    def product(x, y, z):
        return x[:, None, None] * y[None, :, None] * z[None, None, :]

    phi = np.stack(
        [product(a, a, a)]
        + [product(*[b if axis == active else a for axis in range(3)])
           for active in range(3) for b in (b1, b2)]
    ).reshape(7, -1)
    np.testing.assert_allclose(dx**3 * phi @ phi.T, np.eye(7), atol=1e-14)

    # Sym_0(6) has normalized off-diagonal matrices and Helmert diagonals.
    shell_phi = phi[1:]
    products = [
        np.sqrt(2) * shell_phi[row] * shell_phi[col]
        for col in range(6) for row in range(col)
    ]
    squares = shell_phi**2
    products += [
        (squares[:k].sum(axis=0) - k * squares[k]) / np.sqrt(k * (k + 1))
        for k in range(1, 6)
    ]
    products = np.array(products)
    products -= products.mean(axis=1, keepdims=True)
    gram = dx**3 * products @ products.T
    gram_eigenvalues = eigvalsh(gram)
    assert gram_eigenvalues[0] > 0

    rdms = shell_transition_rdms(7)
    offdiag = rdms[~np.eye(6, dtype=bool)]
    amplitudes = np.full(6, 1 / np.sqrt(6))
    pure_rdm = np.einsum("i,ijpq,j->pq", amplitudes, rdms, amplitudes)
    pure_rho = np.sum((pure_rdm @ phi) * phi, axis=0)
    ensemble_rho = 2 * phi[0] ** 2 + squares.sum(axis=0) / 3
    purification_error = np.max(np.abs(pure_rho - ensemble_rho))
    a_bound = np.abs(ground_coefficients).sum() / np.sqrt(2 * np.pi)
    b_bound = np.abs(orbitals[1]).sum() / np.sqrt(np.pi)
    orbital_bounds = np.array([a_bound**3] + [a_bound**2 * b_bound] * 6)
    ensemble_rdm = np.diag([2.0] + [1 / 3] * 6)
    purification_bound = orbital_bounds @ np.abs(pure_rdm - ensemble_rdm) @ orbital_bounds
    assert not np.any(offdiag) and max(purification_error, purification_bound) < 1e-14

    return {
        "t": t,
        "M_1D": len(modes),
        "e0": e0,
        "e1": e1,
        "e2": e2,
        "e3": e3,
        "ground_orbital_min_grid": a.min(),
        "ground_orbital_positive_lower_bound": lower_bound,
        "ground_gap_1D": e1 - e0,
        "doublet_splitting": abs(e2 - e1),
        "gap_above_doublet": e3 - e2,
        "E_ground": tensor_levels[0],
        "E_shell": shell,
        "shell_multiplicity": int(multiplicity),
        "shell_splitting": np.ptp(tensor_levels[1:7]),
        "E7": tensor_levels[7],
        "gap_above_shell": tensor_levels[7] - shell,
        "gram_eigenvalues": gram_eigenvalues.tolist(),
        "gram_min_eig": gram_eigenvalues[0],
        "gram_cond": gram_eigenvalues[-1] / gram_eigenvalues[0],
        "purification_norm_squared": amplitudes @ amplitudes,
        "transition_density_max_abs": np.max(np.abs(offdiag)),
        "purification_density_Linf": purification_error,
        "purification_density_Linf_fourier_bound": purification_bound,
        "pure_density_integral": dx**3 * pure_rho.sum(),
    }


def part_c_open_r3_unconditional_X12_and_omega():
    radius, n = 8.0, 36
    dr = radius / (n + 1)
    r = dr * np.arange(1, n + 1)
    measure = 4 * np.pi * r**2 * dr
    root_measure = np.sqrt(measure)
    basis = SingletBasis(n)
    i, j = basis.i, basis.j
    n_pairs = len(i)
    kinetic = (
        np.eye(n) - 0.5 * np.eye(n, k=1) - 0.5 * np.eye(n, k=-1)
    ) / dr**2
    pair_kinetic = basis.lift(kinetic)
    h_base = pair_kinetic + np.diag(1 / np.maximum(r[i], r[j]))
    v_metric = np.eye(n_pairs) + 2 * pair_kinetic
    h1_metric = np.eye(n) + 2 * kinetic
    factor_v = cho_factor(v_metric)
    factor_h1 = cho_factor(h1_metric)

    def diagonalize(potential):
        h = h_base + np.diag(potential[i] + potential[j])
        energies, states = eigh(h, subset_by_index=[0, 1], driver="evr")
        energy, state = energies[0], states[:, 0]
        shifted = h - energy * np.eye(n_pairs)
        # Sharp upper form constant in the discrete V inner product.
        m_upper = eigvalsh(shifted, v_metric, subset_by_index=[n_pairs - 1, n_pairs - 1])[0]
        coefficients = basis.unpack(state)
        density_weights = 2 * np.sum(coefficients**2, axis=1)
        return energy, energies[1] - energy, state, shifted, m_upper, density_weights

    energy2, gap2, psi2, shifted2, m2, density2 = diagonalize(-2 / r)
    if psi2[0] < 0:
        psi2 = -psi2

    # (4E.3): use the gauge h(r[-1])=0, with separate L2 and V* projections.
    values = np.eye(n)[:, :-1]
    sources = (values[i] + values[j]) * psi2[:, None]
    inverse_psi2 = cho_solve(factor_v, psi2)
    quotient = sources - np.outer(psi2, inverse_psi2 @ sources / (psi2 @ inverse_psi2))
    x_reference = quotient.T @ cho_solve(factor_v, quotient)
    l2_projected = sources - np.outer(psi2, psi2 @ sources)
    shifted_invertible = shifted2 + np.outer(psi2, psi2)
    response = 2 * l2_projected.T @ solve(shifted_invertible, l2_projected, assume_a="pos")
    response_eigenvalues = eigvalsh(response, x_reference)
    perpendicular = null_space(psi2[None, :])
    lower_form = eigvalsh(
        perpendicular.T @ shifted2 @ perpendicular,
        perpendicular.T @ v_metric @ perpendicular,
        subset_by_index=[0, 0],
    )[0]
    assert 0 < 2 / m2 <= response_eigenvalues[0]
    assert response_eigenvalues[-1] <= 2 / lower_form

    # p is the normalized spin-singlet state's real up-down spin component.
    p = basis.unpack(psi2) / (np.sqrt(2) * np.outer(root_measure, root_measure))
    assert np.min(p) > 0

    def bump(lo, hi):
        x = (2 * r - lo - hi) / (hi - lo)
        values = np.zeros_like(r)
        active = np.abs(x) < 1
        values[active] = np.exp(1 - 1 / (1 - x[active] ** 2))
        return values

    a = bump(0.25, 0.90)
    a /= measure @ a
    b = bump(1.10, 2.00)
    s = p / (1 + p**2)
    q = p * s
    omega = q @ (measure * b)
    rho2 = density2 / measure
    assert np.all((omega > 0) & (omega <= rho2 / 2))

    # Construct the lift in (4E.5) from pointwise radial quadrature. Use the
    # exact induced operator norm after projecting to the radial singlet space.
    k = np.outer(a, b) / p
    bh = q.T * root_measure
    lift = (s * b)[:, :, None] * (np.eye(n) / root_measure[:, None])[:, None, :]
    lift -= k[:, :, None] * bh[None, :, :]
    lift *= np.outer(root_measure, root_measure)[:, :, None]
    lift_singlet = (lift[i, j, :] + lift[j, i, :]) * basis.scale[:, None] / (2 * np.sqrt(2))
    c2 = np.sqrt(eigvalsh(lift_singlet.T @ v_metric @ lift_singlet, h1_metric)[-1])

    def theorem_form_constant(charge, epsilon, energy):
        # Split -Z/r at r=1 and place the smooth perturbation in d. For this
        # sweep d increases on r>1, so its sup is determined at 0 or 1.
        sobolev = (4 / np.pi**2) ** (1 / 3) / np.sqrt(3)
        norm_b = charge * (8 * np.pi / 3) ** (2 / 3)
        norm_d = max(1.25 * epsilon, charge - epsilon * (np.exp(-0.5) + 0.125))
        return max(1.5 + sobolev**2 * norm_b, 2 * norm_d + 1 + abs(energy))

    m2_theorem = theorem_form_constant(2, 0, energy2)
    u = np.exp(-r / 2) + 0.25 / (1 + r**2)
    sweep = []
    comparisons = [(2, amplitude) for amplitude in (1e-3, 1e-2, 0.05, 0.1, 0.2, 0.5)]
    comparisons.append((3, 0.0))
    for charge, epsilon in comparisons:
        w = -(charge - 2) / r + epsilon * u
        energy1, gap1, psi1, shifted1, m1, density1 = diagonalize(-2 / r + w)
        if psi1 @ psi2 < 0:
            psi1 = -psi1
        w_pair = w[i] + w[j]
        psi = np.column_stack((psi1, psi2))
        sources = w_pair[:, None] * psi
        inv_psi = cho_solve(factor_v, psi)
        gauge = np.sum(inv_psi * sources) / np.sum(inv_psi * psi)
        projected = sources - gauge * psi
        x12_squared = np.sum(projected * cho_solve(factor_v, projected))

        d_hk = w @ (density2 - density1)
        d_hk_forms = psi2 @ shifted1 @ psi2 + psi1 @ shifted2 @ psi1
        difference = psi1 - psi2
        v_norm = np.sqrt(difference @ v_metric @ difference)
        m = max(m1, m2)
        m1_theorem = theorem_form_constant(charge, epsilon, energy1)
        dual_ratio = x12_squared / (m * d_hk)
        polarization_ratio = d_hk / (np.sqrt(2 * x12_squared) * v_norm)

        mean_w = (measure * a) @ w
        weighted = root_measure * omega * (w - mean_w)
        omega_norm = np.sqrt(weighted @ cho_solve(factor_h1, weighted))
        weighted_bound = c2 * np.sqrt(m1 * d_hk)
        identity_error = np.linalg.norm(
            weighted - lift_singlet.T @ ((w_pair - (energy1 - energy2)) * psi2)
        )
        assert d_hk > 0 and abs(d_hk_forms - d_hk) < 1e-11
        assert m1 <= m1_theorem and m2 <= m2_theorem
        assert dual_ratio <= 1 and polarization_ratio <= 1 and omega_norm <= weighted_bound
        assert identity_error < 1e-14

        sweep.append({
            "epsilon": epsilon,
            "Z": charge,
            "E_1": energy1,
            "gap_1": gap1,
            "M_1": m1,
            "M_2": m2,
            "M": m,
            "M_1_theorem_formula": m1_theorem,
            "M_2_theorem_formula": m2_theorem,
            "X12": np.sqrt(x12_squared),
            "quotient_gauge_c": gauge,
            "D_HK": d_hk,
            "D_HK_from_forms": d_hk_forms,
            "norm_Psi1_V": np.sqrt(psi1 @ v_metric @ psi1),
            "norm_Psi1_minus_Psi2_V": v_norm,
            "dual_bound_ratio": dual_ratio,
            "polarization_ratio": polarization_ratio,
            "a_weighted_mean_w": mean_w,
            "omega_w_centered_Hminus1": omega_norm,
            "C2_sqrt_M1_D_HK": weighted_bound,
            "omega_bound_ratio": omega_norm / weighted_bound,
            "weight_lift_identity_residual": identity_error,
        })

    return {
        "lambda": 1.0,
        "R_max": radius,
        "N_r": n,
        "n_singlet_pairs": n_pairs,
        "radial_model": "s-wave finite differences, Coulomb monopole 1/max(r1,r2), Dirichlet endpoints",
        "M_convention": "Sharp discrete form norms; theorem formula also evaluated using discrete energies",
        "C2_convention": "Induced H1-to-V norm of the projected discrete reference lift (4E.5)",
        "E_2_reference": energy2,
        "gap_2_reference": gap2,
        "norm_Psi2_V": np.sqrt(psi2 @ v_metric @ psi2),
        "linear_response_4E3": {
            "m_reference": lower_form,
            "M_reference": m2,
            "lower_bound_2_over_M": 2 / m2,
            "min_response_over_X_squared": response_eigenvalues[0],
            "max_response_over_X_squared": response_eigenvalues[-1],
            "upper_bound_2_over_m": 2 / lower_form,
        },
        "C_2": c2,
        "r": r.tolist(),
        "a": a.tolist(),
        "b": b.tolist(),
        "omega": omega.tolist(),
        "rho_2": rho2.tolist(),
        "max_omega_over_rho2_half": np.max(2 * omega / rho2),
        "sweep": sweep,
    }


def main():
    start = perf_counter()
    result = {
        "part_a_interacting_t3_thermal_and_global": part_a_interacting_t3_thermal_and_global(),
        "part_b_sixfold_shell_transversality": part_b_sixfold_shell_transversality(),
        "part_c_open_r3_unconditional_X12_and_omega": part_c_open_r3_unconditional_X12_and_omega(),
        "runtime_seconds": perf_counter() - start,
    }
    assert result["runtime_seconds"] < 60
    path = Path(__file__).resolve().parent.parent / "logs" / "exp9_stage4_interacting_global.json"
    path.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(f"{path.name}: verified Parts A–C in {result['runtime_seconds']:.3f} s")


if __name__ == "__main__":
    main()
