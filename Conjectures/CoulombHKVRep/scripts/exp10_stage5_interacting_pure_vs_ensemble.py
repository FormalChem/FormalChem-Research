#!/usr/bin/env python3
"""Stage 5 checks in finite orbital spaces, with analytic Fourier integrals."""

import json
import os
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import perf_counter

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(variable, "1")

import numpy as np
from scipy.fft import fftn, ifftn
from scipy.linalg import eigh
from scipy.optimize import minimize
from scipy.sparse import csr_matrix
from scipy.special import ive

from exp9_stage4_interacting_global import VOLUME


PI2 = 2 * np.pi
AXES = np.eye(3, dtype=int)
ENERGY_TOL = 1e-13


def occupation_lists(m, n):
    return np.array(list(combinations(range(m), n)), dtype=int).reshape(comb(m, n), n)


def one_body_moves(m, occupations):
    """Signed matrix elements of a_p† a_q between ordered spin determinants."""
    indices = {tuple(row): i for i, row in enumerate(occupations)}
    destination, source, created, removed, signs = [], [], [], [], []
    for j, occupation in enumerate(occupations):
        for position, q in enumerate(occupation):
            remaining = tuple(np.delete(occupation, position))
            for p in range(m):
                if p in remaining:
                    continue
                row = tuple(sorted((*remaining, p)))
                destination.append(indices[row])
                source.append(j)
                created.append(p)
                removed.append(q)
                signs.append((-1) ** (position + row.index(p)))
    return tuple(np.array(column, dtype=int) for column in (destination, source, created, removed, signs))


def spin_squared(states, m, up, down):
    """Use S² = S_- S_+ + S_z(S_z+1) on the fixed-S_z basis."""
    raised = np.zeros((comb(m, up.shape[1] + 1), comb(m, down.shape[1] - 1), states.shape[-1]),
                      dtype=states.dtype)
    up_index = {tuple(row): i for i, row in enumerate(occupation_lists(m, up.shape[1] + 1))}
    down_index = {tuple(row): i for i, row in enumerate(occupation_lists(m, down.shape[1] - 1))}
    for i, occupied_up in enumerate(up):
        for j, occupied_down in enumerate(down):
            for position, p in enumerate(occupied_down):
                if p in occupied_up:
                    continue
                new_up = tuple(sorted((*occupied_up, p)))
                new_down = tuple(np.delete(occupied_down, position))
                sign = (-1) ** (len(occupied_up) + new_up.index(p) + position)
                raised[up_index[new_up], down_index[new_down]] += sign * states[i, j]
    sz = (up.shape[1] - down.shape[1]) / 2
    flat = raised.reshape(-1, states.shape[-1])
    return flat.conj().T @ flat + sz * (sz + 1) * np.eye(states.shape[-1])


def traceless_basis(d):
    basis = []
    for i in range(1, d):
        diag = np.zeros(d)
        diag[:i] = 1
        diag[i] = -i
        basis.append(np.diag(diag) / np.sqrt(i * (i + 1)))
    for i, j in combinations(range(d), 2):
        matrix = np.zeros((d, d))
        matrix[i, j] = matrix[j, i] = 1 / np.sqrt(2)
        basis.append(matrix)
    return np.array(basis)


def transition_rdms(states, m, up_moves, down_moves):
    dim = states.shape[-1]
    rdms = np.zeros((m, m, dim, dim), dtype=states.dtype)
    for vectors, moves in ((states, up_moves), (states.swapaxes(0, 1), down_moves)):
        left, right, p, q, signs = moves
        for i in range(m):
            for j in range(m):
                selected = (p == i) & (q == j)
                bra = vectors[left[selected]].reshape(-1, dim)
                ket = (vectors[right[selected]] * signs[selected, None, None]).reshape(-1, dim)
                rdms[i, j] += bra.conj().T @ ket
    return rdms


def grams(density, basis=None):
    """Density map in a Frobenius-orthonormal real traceless basis."""
    if basis is None:
        basis = traceless_basis(density.shape[0])
    columns = basis.reshape(len(basis), -1) @ density.reshape(len(basis[0])**2, -1)
    gram = (columns.conj() @ columns.T).real
    return basis, columns, gram, eigh(gram)


def exact_octahedron_second_order(site_interactions, up):
    # Columns are integer representatives of A1g, T1u and Eg site orbitals.
    orbitals = np.array([
        [1, 1, 0, 0, 1, 1], [1, -1, 0, 0, 1, 1],
        [1, 0, 1, 0, -1, 1], [1, 0, -1, 0, -1, 1],
        [1, 0, 0, 1, 0, -2], [1, 0, 0, -1, 0, -2],
    ])
    i, j = up.T
    wedge = orbitals[i[:, None], i] * orbitals[j[:, None], j]
    wedge -= orbitals[i[:, None], j] * orbitals[j[:, None], i]
    transform = np.kron(wedge, wedge)
    norms = np.sum(transform**2, axis=0)
    assert np.array_equal(transform.T @ transform, np.diag(norms))
    npair = len(up)
    orbital_energies = np.array([-4, 0, 0, 0, 2, 2])
    ground_energy = -8
    pair_energies = orbital_energies[up].sum(axis=1)
    denominators = (ground_energy - pair_energies[:, None] - pair_energies).ravel()
    ground = np.flatnonzero(denominators == 0)
    other = np.flatnonzero(denominators != 0)
    assert len(ground) == 9
    opposite = np.arange(6) ^ 1
    kinetic = -((np.arange(6)[:, None] != np.arange(6)) &
                (opposite[:, None] != np.arange(6))).astype(int)
    assert np.array_equal(kinetic @ orbitals, orbitals * orbital_energies)

    labels = ("U^2", "U V1", "U V2", "V1^2", "V1 V2", "V2^2")
    monomials = list(combinations(range(3), 2))
    monomials = sorted([(i, i) for i in range(3)] + monomials)
    matrix_elements = [transform[:, other].T @ (v[:, None] * transform[:, ground])
                       for v in site_interactions.T]
    matrices = []
    for p, q in monomials:
        matrix = []
        for i, j in product(range(len(ground)), repeat=2):
            matrix.append(sum(
                Fraction(864 * (int(matrix_elements[p][k, i]) * int(matrix_elements[q][k, j])
                                + (p != q) * int(matrix_elements[q][k, i])
                                * int(matrix_elements[p][k, j])),
                         int(denominators[a] * norms[a] * norms[ground[i]]))
                for k, a in enumerate(other)
            ))
        matrices.append(np.asarray(matrix, dtype=object).reshape(len(ground), -1))

    identity = np.eye(9, dtype=int).reshape(3, 3, 9)
    offdiag = list(combinations(range(3), 2))
    representatives = {
        "T1g": [identity[i, j] - identity[j, i] for i, j in offdiag],
        "T2g": [identity[i, j] + identity[j, i] for i, j in offdiag],
        "Eg": [identity[0, 0] - identity[1, 1],
               identity[0, 0] + identity[1, 1] - 2 * identity[2, 2]],
        "A1g": [sum(identity[i, i] for i in range(3))],
    }
    coeffs = {}
    for label, vectors in representatives.items():
        pivot = np.flatnonzero(vectors[0])[0]
        eigenvalues = []
        for matrix in matrices:
            eigenvalue = (matrix @ vectors[0])[pivot] / int(vectors[0][pivot])
            assert all(np.array_equal(matrix @ v, eigenvalue * v) for v in vectors)
            eigenvalues.append(eigenvalue)
        coeffs[label] = eigenvalues
    difference = [a - b for a, b in zip(coeffs["T1g"], coeffs["T2g"])]
    assert difference == [16, 0, -32, 0, 0, 16], difference
    # Independently compare the squared projected interaction in each
    # positive energy channel, before inserting the resolvent denominators.
    singlet = representatives["T2g"][0]
    triplet = representatives["T1g"][0]
    reference_norm = int((norms[ground] * singlet**2).sum())
    singlet_amplitude = [matrix @ singlet for matrix in matrix_elements]
    triplet_amplitude = [matrix @ triplet for matrix in matrix_elements]
    channel_differences = {}
    for gap in sorted(set(-denominators[other])):
        include = np.flatnonzero(-denominators[other] == gap)
        channel = [sum(
            Fraction((1+(i != j)) * (int(singlet_amplitude[i][k])*int(singlet_amplitude[j][k])
                                   - int(triplet_amplitude[i][k])*int(triplet_amplitude[j][k])),
                     reference_norm*int(norms[other[k]]))
            for k in include
        ) for i, j in monomials]
        expected = [Fraction(x, 9) if gap == 6 else Fraction(0) for x in (1, 0, -2, 0, 0, 1)]
        assert channel == expected
        channel_differences[str(gap)] = dict(zip(labels, map(str, channel)))
    return {
        "scaled_energy": "864 t E^(2)",
        "manifold_dimension_all_spin_sectors": 15,
        "manifold_dimension_sz0": len(ground),
        "polynomials": {label: dict(zip(labels, map(str, values))) for label, values in coeffs.items()},
        "T1g_minus_T2g_coefficients": dict(zip(labels, map(str, difference))),
        "T2g_minus_T1g_projected_interaction_norm_squared_by_channel": channel_differences,
    }


def permute_determinants(states, configurations_up, configurations_down, permutation):
    def flip(configurations):
        indices = {tuple(row): i for i, row in enumerate(configurations)}
        dst, signs = [], []
        for row in permutation[configurations]:
            dst.append(indices[tuple(sorted(row))])
            signs.append((-1)**sum(row[i] > row[j]
                                   for i, j in combinations(range(len(row)), 2)))
        return np.array(dst), np.array(signs)

    up, u_sign = flip(configurations_up)
    down, d_sign = flip(configurations_down)
    result = np.empty_like(states)
    result[np.ix_(up, down)] = states * u_sign[:, None, None] * d_sign[None, :, None]
    return result


def lattice_xy_character(states, up, down, expected):
    flat_states = states.reshape(-1, 3)

    def permute(permutation):
        transformed = permute_determinants(states, up, down, np.array(permutation))
        overlap = flat_states.T @ transformed.reshape(-1, 3)
        assert np.max(abs(overlap.T @ overlap - np.eye(3))) < 1e-11
        return overlap

    reflections = [permute([1, 0, 2, 3, 4, 5]), permute([0, 1, 3, 2, 4, 5]),
                   permute([0, 1, 2, 3, 5, 4])]
    identity = np.eye(3)
    projector = (identity-reflections[0]) @ (identity-reflections[1]) @ (identity+reflections[2])/8
    assert abs(np.trace(projector)-1) < 1e-11
    character = np.trace(projector @ permute([2, 3, 0, 1, 4, 5]))
    assert abs(character - expected) < 1e-11
    return character



def part_a_octahedron_hubbard_exact():
    m = 6
    up = occupation_lists(m, 2)
    opposite = np.arange(m) ^ 1
    edge = (np.arange(m)[:, None] != np.arange(m)) & (opposite[:, None] != np.arange(m))
    spin_sector = {}
    interactions = {}
    occupations = {}
    for n_up in (2, 3, 4):
        u = occupation_lists(m, n_up)
        d = occupation_lists(m, 4 - n_up)
        occupations[n_up] = u, d
        n_u = np.eye(m, dtype=int)[u].sum(axis=1)
        n_d = np.eye(m, dtype=int)[d].sum(axis=1)
        n = (n_u[:, None] + n_d).reshape(-1, m)
        onsite = (n_u @ n_d.T).ravel()
        nearest = ((n @ edge) * n).sum(axis=1) // 2
        opposed = (n[:, ::2] * n[:, 1::2]).sum(axis=1)
        interactions[n_up] = np.column_stack((onsite, nearest, opposed))
        hu = np.zeros((len(u), len(u)))
        hd = np.zeros((len(d), len(d)))
        for h, configurations in ((hu, u), (hd, d)):
            left, right, p, q, signs = one_body_moves(m, configurations)
            np.add.at(h, (left, right), -edge[p, q].astype(int) * signs)
        spin_sector[n_up] = np.kron(hu, np.eye(len(d))) + np.kron(np.eye(len(u)), hd)

    perturbation = exact_octahedron_second_order(interactions[2], up)
    moves = one_body_moves(m, up)
    rows = []
    for alpha, u_over_t in product((0., .5), (.1, .5, 1., 2., 5.)):
        interaction = u_over_t * np.array([1, alpha, alpha / np.sqrt(2)])
        spectra = {}
        for n_up, kinetic in spin_sector.items():
            h = kinetic + np.diag(interactions[n_up] @ interaction)
            spectra[n_up] = eigh(h) if n_up in (2, 3) else eigh(h, eigvals_only=True)

        energies, states = spectra[2]
        ground = states[:, :3].reshape(len(up), len(up), 3)
        spin = np.linalg.eigvalsh(spin_squared(ground, m, up, up))
        triplet_energies, triplet_vectors = spectra[3]
        gap = triplet_energies[0] - energies[0]
        u, d = occupations[3]
        triplets = triplet_vectors[:, :3].reshape(len(u), len(d), 3)
        triplet_spin = np.linalg.eigvalsh(spin_squared(triplets, m, u, d))
        assert np.max(abs(triplet_spin - 2)) < 1e-12
        characters = (lattice_xy_character(ground, up, up, 1),
                      lattice_xy_character(triplets, u, d, -1))
        assert gap > 0 and np.ptp(energies[:3]) < ENERGY_TOL and max(abs(spin)) < 1e-12
        full_energies = np.sort(np.r_[energies, np.tile(triplet_energies, 2), np.tile(spectra[4], 2)])
        assert len(full_energies) == 495 and full_energies[3] > energies[0]
        density = transition_rdms(ground, m, moves, moves).diagonal(axis1=0, axis2=1)
        basis, _, _, (gram, vectors) = grams(density)
        assert max(abs(gram[:3])) < 1e-12 and gram[3] > 0 and abs(gram[4] - gram[3]) < 1e-12

        # O_h-equivariance excludes the T2g channel from the six site densities.
        # For a traceless kernel direction, move until C first loses an eigenvalue.
        direction = np.einsum("i,iab->ab", vectors[:, 0], basis)
        witness = np.eye(3) / 3 - direction / (3 * np.linalg.eigvalsh(direction)[0])
        assert abs(np.linalg.eigvalsh(witness)[0]) < 1e-12
        witness_distance = np.linalg.norm(np.einsum("ab,abk->k", witness - np.eye(3)/3, density))
        assert witness_distance < 1e-12
        rows.append({
            "alpha": alpha, "U_over_t": u_over_t, "E_T2g_over_t": energies[0],
            "ground_splitting": np.ptp(energies[:3]), "ground_spin_squared": spin.tolist(),
            "triplet_spin_squared": triplet_spin.tolist(), "xy_reflection_T2g_T1g": characters,
            "gap_T1g_over_t": gap, "gap_to_first_excited_over_t": full_energies[3] - energies[0],
            "site_density_gram_eigenvalues": gram.tolist(),
            "site_density_gram_min_exact": 0,
            "pure_state_site_density_distance": 0.0,
            "pure_state_site_density_witness_residual": witness_distance,
        })
    return {"determinants_all_sz": 495, "determinants_sz0": 225,
            "rank_2_frobenius_distance": 1 / np.sqrt(6),
            "rank_2_frobenius_distance_exact": "1/sqrt(6)",
            "exact_second_order": perturbation, "sweep": rows}


class PairFourier:
    """Fourier coefficients of orbital products, scaled by the torus volume."""

    def __init__(self, m, groups, orbital_parity=None):
        self.m = m
        self.orbital_parity = orbital_parity
        self.groups = groups
        self.modes = np.concatenate([k for _, k, _ in groups])

    def coulomb_integrals(self):
        """W[p,q,r,s] = <p r|G|q s>, without pseudopotential smoothing."""
        if self.orbital_parity is not None:
            return self.reflection_symmetric_integrals()
        pair_count = self.m**2
        gram = np.zeros((pair_count, pair_count))
        for pairs, modes, coefficients in self.groups:
            squared = np.sum(modes**2, axis=1)
            weight = np.divide(4 * np.pi / VOLUME, squared,
                               out=np.zeros(len(squared)), where=squared != 0)
            weighted = coefficients * np.sqrt(weight)
            gram[np.ix_(pairs, pairs)] = (weighted.conj() @ weighted.T).real
        return gram.reshape((self.m,) * 4).swapaxes(0, 1)

    def reflection_symmetric_integrals(self):
        _, modes, coefficients = self.groups[0]
        squared = np.sum(modes**2, axis=1)
        sqrt_weight = np.sqrt(np.divide(4*np.pi / VOLUME, squared,
                                       out=np.zeros(len(squared)), where=squared != 0))
        p, q = np.triu_indices(self.m)
        parity = (self.orbital_parity[p] + self.orbital_parity[q]) % 2
        lookup = np.empty((self.m, self.m), dtype=int)
        lookup[p, q] = lookup[q, p] = np.arange(len(p))
        gram = np.zeros((len(p), len(p)))
        for label in np.unique(parity, axis=0):
            members = np.flatnonzero((parity == label).all(axis=1))
            f = coefficients[p[members]*self.m + q[members]]
            # Real orbitals imply F[p,q] = F[q,p]. Reflection characters
            # make all cross-sector integrals zero. Inversion fixes whether
            # the shared coefficient vector is real or purely imaginary.
            retained, omitted = (f.imag, f.real) if label.sum() % 2 else (f.real, f.imag)
            assert np.max(abs(omitted)) < 1e-12
            weighted = retained * sqrt_weight
            gram[np.ix_(members, members)] = weighted @ weighted.T
        return gram[lookup[:, :, None, None], lookup[None, None, :, :]]

    def density(self, rdms):
        flat = rdms.reshape(self.m**2, -1)
        # Scale by sqrt(volume) so that Parseval is a Euclidean norm.
        return np.concatenate([flat[pairs].T @ f for pairs, _, f in self.groups], axis=1) \
            .reshape(*rdms.shape[2:], -1) / np.sqrt(VOLUME)


def opposite_spin_interaction(integrals, moves_up, moves_down, n1, n2, labels, modulus):
    left_up, right_up, p, q, signs_up = moves_up
    left_down, right_down, r, s, signs_down = moves_down
    transfers_up = (labels[p] - labels[q]) % modulus
    transfers_down = (labels[s] - labels[r]) % modulus
    rows, columns, values = [], [], []
    for transfer in np.unique(transfers_up, axis=0):
        u = (transfers_up == transfer).all(axis=1)
        d = (transfers_down == transfer).all(axis=1)
        rows.append((left_up[u, None]*n2 + left_down[d]).ravel())
        columns.append((right_up[u, None]*n2 + right_down[d]).ravel())
        values.append((integrals[p[u, None], q[u, None], r[d], s[d]] *
                       signs_up[u, None] * signs_down[d]).ravel())
    interaction = csr_matrix((np.concatenate(values), (np.concatenate(rows), np.concatenate(columns))),
                             shape=(n1*n2, n1*n2))
    interaction.eliminate_zeros()
    return interaction


class FullCI:
    def __init__(self, energies, integrals, n_up, n_down, block_labels, modulus=None):
        self.m = len(energies)
        self.up = occupation_lists(self.m, n_up)
        self.down = occupation_lists(self.m, n_down)
        self.up_moves = one_body_moves(self.m, self.up)
        self.down_moves = one_body_moves(self.m, self.down)
        n1, n2 = len(self.up), len(self.down)
        self.shape = (n1, n2)
        one_body = energies[self.up].sum(axis=1)[:, None] + energies[self.down].sum(axis=1)
        modulus = 2 if modulus is None else modulus
        opposite_spin = opposite_spin_interaction(
            integrals, self.up_moves, self.down_moves, n1, n2, block_labels, modulus)

        def within_spin(configurations):
            if configurations.shape[1] == 1:
                return np.zeros((len(configurations),) * 2)
            i, j = configurations.T
            return (integrals[i[:, None], i, j[:, None], j]
                    - integrals[i[:, None], j, j[:, None], i])

        same_up = within_spin(self.up)
        same_down = within_spin(self.down)
        labels = (block_labels[self.up].sum(axis=1)[:, None]
                  + block_labels[self.down].sum(axis=1)).reshape(n1 * n2, -1)
        labels %= modulus
        unique, group = np.unique(labels, axis=0, return_inverse=True)
        self.blocks = {}
        self.spin_blocks = {}
        for index, label in enumerate(unique):
            indices = np.flatnonzero(group == index)
            u, d = np.unravel_index(indices, self.shape)
            block = opposite_spin[indices][:, indices].toarray()
            block += same_up[u[:, None], u] * (d[:, None] == d)
            block += same_down[d[:, None], d] * (u[:, None] == u)
            assert np.max(abs(block - block.T)) < 1e-12
            label = tuple(label)
            diagonal = one_body[u, d]
            block = (block + block.T) / 2
            self.blocks[label] = u, d, diagonal, block
            if n_up == n_down:
                exchanged = np.searchsorted(indices, d*n2 + u)
                assert np.max(abs(block - block[exchanged[:, None], exchanged])) < 1e-12
                assert np.max(abs(diagonal - diagonal[exchanged])) < 1e-12
                self.spin_blocks[label] = []
                for sign in (1, -1):
                    keep = np.flatnonzero((u < d) | ((u == d) & (sign == 1)))
                    if not len(keep):
                        continue
                    partner = exchanged[keep]
                    normalization = np.where(keep == partner, 2., np.sqrt(2))
                    interaction = 2*(block[keep[:, None], keep] + sign*block[keep[:, None], partner])
                    interaction /= normalization[:, None] * normalization
                    self.spin_blocks[label].append((diagonal[keep], interaction, keep,
                                                    partner, sign, normalization))
        assert sum(len(entry[0]) for entry in self.blocks.values()) == n1 * n2

    def solve(self, coupling, levels_per_block, *, split_spin=True):
        levels = []
        for label, (u, _, diagonal, interaction) in self.blocks.items():
            subblocks = self.spin_blocks.get(label) if split_spin else None
            sectors = subblocks if subblocks else [(diagonal, interaction)]
            for diagonal, interaction, *lift in sectors:
                h = coupling * interaction
                h.flat[::len(h) + 1] += diagonal
                energies, states = eigh(h, subset_by_index=[0, min(levels_per_block, len(h)) - 1],
                                        driver="evr", overwrite_a=False, check_finite=False)
                # Rayleigh quotients resolve exact degeneracies.
                action = h @ states
                rayleigh = np.sum(states * action, axis=0)
                residuals = np.linalg.norm(action - states * rayleigh, axis=0)
                assert np.max(residuals) < 1e-11 and np.max(abs(energies-rayleigh)) < 1e-11
                if lift:
                    keep, partner, sign, normalization = lift
                    lifted = np.zeros((len(u), states.shape[1]))
                    lifted[keep] = states / normalization[:, None]
                    lifted[partner] += sign * states / normalization[:, None]
                    states = lifted
                levels.extend((e, label, v, res) for e, v, res in zip(rayleigh, states.T, residuals))
        return sorted(levels, key=lambda level: level[0])

    def expand(self, levels):
        states = np.zeros((*self.shape, len(levels)))
        for i, (_, label, coefficients, _) in enumerate(levels):
            u, d, _, _ = self.blocks[label]
            states[u, d, i] = coefficients
        return states

    def density(self, states, pair_fourier, *, return_rdms=False):
        rdms = transition_rdms(states, self.m, self.up_moves, self.down_moves)
        density = pair_fourier.density(rdms)
        constant = (pair_fourier.modes == 0).all(axis=1)
        assert np.max(abs(density[:, :, constant].sum(axis=2)
                          - np.eye(states.shape[-1]) * (self.up.shape[1] + self.down.shape[1])
                          / np.sqrt(VOLUME))) < 1e-12
        return (density, rdms) if return_rdms else density


def cosine_orbitals(kmax):
    frequencies = np.arange(-kmax, kmax + 1)
    bloch = {}
    energies = {}
    for residue in (-1, 0, 1):
        keep = np.flatnonzero(frequencies % 5 == residue % 5)
        k = frequencies[keep]
        h = np.diag(0.5 * k**2) + (abs(k[:, None] - k) == 5) / 64
        e, c = eigh(h, subset_by_index=[0, 0])
        bloch[residue] = np.zeros(len(frequencies))
        bloch[residue][keep] = c[:, 0] * np.sign(c[np.argmax(abs(c[:, 0])), 0])
        energies[residue] = e[0]
    assert np.max(abs(bloch[-1] - bloch[1][::-1])) < 1e-13
    labels = np.array([r for r in product((-1, 0, 1), repeat=3) if sum(map(abs, r)) <= 2])
    one_body = np.array([sum(energies[r] for r in row) for row in labels])
    frequency = np.arange(-2*kmax, 2*kmax + 1)
    products_1d = {(p, q): np.convolve(bloch[p][::-1], bloch[q])
                   for p, q in product((-1, 0, 1), repeat=2)}
    group = {}
    m = len(labels)
    for p, q in product(range(m), repeat=2):
        group.setdefault(tuple(labels[q] - labels[p]), []).append((p, q))
    groups = []
    for transfer, pairs in group.items():
        axes = [frequency[frequency % 5 == r % 5] for r in transfer]
        modes = np.array(list(product(*axes)))
        coefficients = np.array([
            np.prod([products_1d[(a, b)][k + 2*kmax] for a, b, k in
                     zip(labels[p], labels[q], modes.T)], axis=0)
            for p, q in pairs
        ])
        groups.append((np.array([p*m + q for p, q in pairs]), modes, coefficients))
    return labels, one_body, PairFourier(m, groups)


def conjugate_bloch_determinants(states, configurations_up, configurations_down, labels):
    opposite = np.array([np.flatnonzero((labels == -row).all(axis=1))[0] for row in labels])
    return permute_determinants(states.conj(), configurations_up, configurations_down, opposite)


def grid_values(modes, coeffs, size):
    """Inverse Fourier series with exact mode placement, including repeated modes."""
    spectrum = np.zeros((size,) * 3, dtype=complex)
    np.add.at(spectrum, tuple(modes.T % size), coeffs)
    values = ifftn(spectrum, norm="forward")
    assert np.max(abs(values.imag)) < 1e-12
    return values.real


def min_density_bound(modes, coeffs, size=64):
    values = grid_values(modes, coeffs, size)
    # Multilinear interpolation is a convex combination of corner samples.
    # The error is bounded by h²/8 times the sum of pure second derivative bounds.
    squared = np.sum(modes**2, axis=1)
    interpolation_error = (PI2 / size)**2 / 8 * (abs(coeffs) @ squared)
    return values.min(), values.min() - interpolation_error


def check_l2_attainment(density, columns, basis, gram, witness):
    d = len(witness)
    spectrum = np.linalg.eigvalsh(witness)
    rank = np.count_nonzero(spectrum > 1e-12)
    assert spectrum[0] > -1e-12 and abs(np.trace(witness) - 1) < 1e-12
    delta = witness - np.eye(d) / d
    frobenius = np.linalg.norm(delta)
    assert abs(frobenius - np.sqrt(1/rank - 1/d)) < 1e-14
    bound = np.sqrt(max(0., gram[0])) * frobenius
    coefficients = np.einsum("iab,ab->i", basis, delta)
    direct_delta = np.einsum("ab,abk->k", delta, density)
    assert np.linalg.norm(coefficients @ columns - direct_delta) < 1e-14
    actual = np.linalg.norm(direct_delta)
    assert abs(actual - bound) < 1e-14, (actual, bound)
    return {"distance_L2": bound, "witness_distance_L2": actual,
            "witness_attainment_error": abs(actual - bound),
            "witness_rank": int(rank), "witness_eigenvalues": spectrum.tolist()}


def cosine_gram_basis():
    # Translations by 2π/5 act as rotations on each ordered cosine/sine pair.
    # Only the diagonal pair-scalar differences have the trivial character.
    scalar_pairs = [np.kron(b, np.eye(2)/np.sqrt(2)) for b in traceless_basis(3)[:2]]
    pair_differences = [np.diag(np.roll([1., -1., 0., 0., 0., 0.], 2*i))/np.sqrt(2)
                        for i in range(3)]
    basis = np.array([*scalar_pairs, *pair_differences, *traceless_basis(6)[5:]])
    flat = basis.reshape(20, -1)
    assert np.max(abs(flat @ flat.T - np.eye(20))) < 1e-14
    return basis


def part_b_continuum_n3_cosine_coulomb():
    labels, energies, pair_fourier = cosine_orbitals(15)
    ci = FullCI(energies, pair_fourier.coulomb_integrals(), 2, 1, labels, modulus=5)
    assert ci.m == 19 and np.prod(ci.shape) == 3249
    ground_labels = {tuple(a % 5) for a in np.r_[AXES, -AXES]}
    # One-body transition densities carry the difference of the two
    # many-body translation characters. All other pair groups vanish.
    transfers = {tuple((np.array(p) - q) % 5) for p, q in product(ground_labels, repeat=2)}
    density_fourier = PairFourier(ci.m, [group for group in pair_fourier.groups
                                       if tuple(group[1][0] % 5) in transfers])
    basis = cosine_gram_basis()
    rows = []
    for coupling in (0., .01, .1, .5, 1.):
        levels = ci.solve(coupling, 2)
        assert {level[1] for level in levels[:6]} == ground_labels
        positive = [next(level for level in levels[:6] if level[1] == tuple(a)) for a in AXES]
        ket = ci.expand(positive)
        reflected = conjugate_bloch_determinants(ket, ci.up, ci.down, labels)
        negative = ci.expand([next(level for level in levels[:6] if level[1] == tuple(a % 5))
                              for a in -AXES])
        overlap = negative.reshape(-1, 3).T @ reflected.reshape(-1, 3)
        assert np.max(abs(abs(overlap) - np.eye(3))) < 1e-12
        states = np.stack(((ket + reflected) / np.sqrt(2), (ket - reflected) / (1j*np.sqrt(2))),
                          axis=-1).reshape(*ci.shape, 6)
        density = ci.density(states, density_fourier)
        assert np.max(abs(density - density.swapaxes(0, 1))) < 1e-12
        spin = np.linalg.eigvalsh(spin_squared(states, ci.m, ci.up, ci.down))
        assert np.max(abs(spin - .75)) < 1e-12
        low = np.array([level[0] for level in levels[:7]])
        assert np.ptp(low[:6]) < ENERGY_TOL and low[6] > low[5]
        _, columns, matrix, (dense_gram, _) = grams(density, basis)
        assert np.max(abs(matrix[:2, 2:])) < 1e-15
        gram = np.sort(np.r_[np.linalg.eigvalsh(matrix[:2, :2]), np.linalg.eigvalsh(matrix[2:, 2:])])
        assert np.max(abs(gram - dense_gram)) < 1e-15
        assert gram[0] > 0
        minima, lower = min_density_bound(density_fourier.modes,
                                         np.trace(density) / (6 * np.sqrt(VOLUME)))
        assert lower > 0
        witness = np.diag([.25, .25, .25, .25, 0., 0.])
        rows.append({
            "lambda": coupling, "E0": low[0], "ground_splitting": np.ptp(low[:6]),
            "ground_spin_squared": spin.tolist(), "gap_to_7th_spatial_state": low[6] - low[0],
            "eigenpair_residual_max": max(level[3] for level in levels[:7]),
            "rho_grid_min": minima, "rho_pointwise_lower_bound": lower,
            "gram_eigenvalues": gram.tolist(), "gram_min": gram[0], "gram_max": gram[-1],
            **check_l2_attainment(density, columns, basis, gram, witness),
        })
    return {"orbitals": ci.m, "determinants_sz_half": int(np.prod(ci.shape)),
            "plane_wave_axis_cutoff": 15, "sweep": rows}


OCTAHEDRON_RADIUS = 1.5
WELL_WIDTH = .55


def octahedron_potential_fourier(modes, depth):
    # exp[-(1-cos(x))/sigma²] has Fourier coefficient e^(-z) I_k(z).
    coefficient = -2 * depth * np.prod(ive(abs(modes), WELL_WIDTH**-2), axis=1)
    coefficient *= np.cos(OCTAHEDRON_RADIUS * modes).sum(axis=1)
    coefficient[(modes == 0).all(axis=1)] = 0
    return coefficient


def octahedron_one_body(kmax):
    modes = np.arange(-kmax, kmax+1)
    transfers = modes[:, None] - modes
    bare = ive(abs(transfers), WELL_WIDTH**-2)
    shifted = 2 * np.cos(OCTAHEDRON_RADIUS * transfers) * bare
    k = np.arange(1, kmax+1)
    parity_basis = np.zeros((len(modes), kmax+1), dtype=complex)
    parity_basis[kmax, 0] = 1
    parity_basis[kmax+k, k] = parity_basis[kmax-k, k] = 1/np.sqrt(2)
    sine_basis = parity_basis[:, 1:].copy()
    sine_basis[kmax+k, k-1] *= -1j
    sine_basis[kmax-k, k-1] *= 1j
    representations = (parity_basis, sine_basis)
    center = [(basis.conj().T @ bare @ basis).real.copy() for basis in representations]
    pair = [(basis.conj().T @ shifted @ basis).real.copy() for basis in representations]
    shift = 6 * ive(0, WELL_WIDTH**-2)**3
    sectors = []
    for odd_count in range(4):
        parity = np.arange(3) < odd_count
        parity = parity.astype(int)
        factors = [center[i] for i in parity]
        shape = tuple(len(f) for f in factors)
        kinetic = sum(np.arange(i, kmax+1).reshape(
            tuple(-1 if j == a else 1 for j in range(3)))**2 / 2 for a, i in enumerate(parity))
        potential = np.zeros((np.prod(shape),) * 2)
        for a in range(3):
            parts = [pair[parity[i]] if i == a else factor for i, factor in enumerate(factors)]
            potential -= np.kron(np.kron(parts[0], parts[1]), parts[2])
        potential.flat[::len(potential)+1] += shift
        sectors.append((parity, shape, kinetic.ravel(), potential))
    return sectors


def two_particle_lift(matrix, configurations):
    i, j = configurations.T
    return matrix[i[:, None], i]*matrix[j[:, None], j] - matrix[i[:, None], j]*matrix[j[:, None], i]


def octahedron_orbitals(sectors, kmax, depth, active):
    candidates = []
    for parity, shape, kinetic, potential in sectors:
        h = depth * potential
        h.flat[::len(h)+1] += kinetic
        values, vectors = eigh(h, subset_by_index=[0, active], check_finite=False, overwrite_a=True)
        permutations = {}
        for axis_order in ((0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1)):
            permutations.setdefault(tuple(parity[list(axis_order)]), axis_order)
        assert len(permutations) == comb(3, sum(parity))
        for label, axis_order in permutations.items():
            for level, vector in zip(values, vectors.T):
                candidates.append((level, label, vector.reshape(shape).transpose(axis_order)))
    candidates.sort(key=lambda item: item[0])
    gap = candidates[active][0] - candidates[active-1][0]
    assert gap > 1e-8, (depth, kmax, active, gap)
    selected = candidates[:active]
    energies = np.array([entry[0] for entry in selected])
    labels = np.array([entry[1] for entry in selected])

    size = 4*kmax+1
    x = PI2 * np.arange(size) / size
    angles = np.outer(x, np.arange(1, kmax+1))
    axis_values = (np.column_stack((np.ones(size), np.sqrt(2)*np.cos(angles))),
                   np.sqrt(2)*np.sin(angles))
    samples = np.array([
        np.einsum("xi,yj,zk,ijk->xyz", *(axis_values[p] for p in label), tensor, optimize=True)
        for _, label, tensor in selected
    ])
    flat = samples.reshape(active, -1)
    assert np.max(abs(flat @ flat.T / size**3 - np.eye(active))) < 1e-12

    frequencies = np.arange(-2*kmax, 2*kmax+1)
    modes = np.array(list(product(frequencies, repeat=3)))
    indices = tuple(modes.T % size)
    f = np.empty((active, active, len(modes)), dtype=complex)
    for p in range(active):
        for q in range(p, active):
            f[p, q] = f[q, p] = fftn(samples[p]*samples[q], norm="forward")[indices]
    rotation = flat @ samples.swapaxes(1, 2).reshape(active, -1).T / size**3
    assert np.max(abs(rotation @ rotation - np.eye(active))) < 1e-12
    single_fourier = fftn(samples, axes=(1, 2, 3), norm="forward")
    grid_modes = np.fft.fftfreq(size) * size
    kinetic = (grid_modes[:, None, None]**2 + grid_modes[None, :, None]**2
               + grid_modes[None, None, :]**2).reshape(-1) / 2
    single_fourier = single_fourier.reshape(active, -1)
    projected_h = ((single_fourier.conj() * kinetic) @ single_fourier.T).real
    projected_h += (f @ octahedron_potential_fourier(modes, depth)).real
    assert np.max(abs(projected_h - np.diag(energies))) < 1e-11
    groups = [(np.arange(active**2), modes, f.reshape(active**2, -1))]
    core_modes = np.array(list(product(range(-kmax, kmax+1), repeat=3)))
    core_fourier = fftn(samples[0], norm="forward")[tuple(core_modes.T % size)]
    core_fourier *= np.sign(core_fourier[(len(core_fourier)-1)//2].real) / np.sqrt(VOLUME)
    core_lower, _ = even_fourier_bernstein_min(core_modes, core_fourier)
    return energies, labels, PairFourier(active, groups, labels), gap, core_lower, rotation


def bernstein_elevation(coefficients):
    """Elevate a Bernstein polynomial by one degree."""
    degree = len(coefficients)
    k = np.arange(degree+1) / degree
    return k * np.r_[0., coefficients] + (1-k) * np.r_[coefficients, 0.]


def chebyshev_to_bernstein(degree, segments):
    """Map cos(n*x) = T_n(cos(x)) to local Bernstein coefficients."""
    nodes = np.linspace(-1, 1, segments+1)
    matrix = []
    for left, right in zip(nodes[:-1], nodes[1:]):
        chebyshev = [np.ones(1), np.array([left, right])]
        for n in range(2, degree+1):
            k = np.arange(n+1) / n
            prev = chebyshev[-1]
            times_x = left * (1-k) * np.r_[prev, 0.] + right * k * np.r_[0., prev]
            chebyshev.append(2*times_x - bernstein_elevation(bernstein_elevation(chebyshev[-2])))
        for n, coefficients in enumerate(chebyshev):
            for _ in range(degree-n):
                coefficients = bernstein_elevation(coefficients)
            chebyshev[n] = coefficients
        matrix.append(np.array(chebyshev).T)
    return np.concatenate(matrix)


def even_fourier_bernstein_min(modes, coefficients, maximum_segments=8):
    frequencies = abs(modes)
    degree = frequencies.max()
    chebyshev = np.zeros((degree+1,) * 3)
    np.add.at(chebyshev, tuple(frequencies.T), coefficients.real)
    # Even projection via reflection averaging. Bound any residual in the
    # input trigonometric polynomial by the Fourier triangle inequality.
    counts = 2**np.count_nonzero(frequencies, axis=1)
    reflection_error = abs(coefficients - chebyshev[tuple(frequencies.T)]/counts).sum()
    for segments in (2, 4, 8, 16):
        if segments > maximum_segments:
            break
        transform = chebyshev_to_bernstein(degree, segments)
        bounds = np.tensordot(transform, chebyshev, axes=(1, 0))
        bounds = np.tensordot(transform, bounds, axes=(1, 1))
        bounds = np.tensordot(transform, bounds, axes=(1, 2))
        # Allow for roundoff in the Chebyshev recurrence and the contractions.
        rounding = (64 * np.finfo(float).eps * (1 + np.sqrt(2))**degree
                    * abs(chebyshev).sum() * max(1., abs(transform).max())**2)
        lower = bounds.min() - reflection_error - rounding
        if lower > 0:
            break
    return lower, segments



def octahedron_ci_result(ci, pair_fourier, coupling, core_lower, rotation):
    levels = ci.solve(coupling, 4)
    count = 9 if coupling == 0 else 3
    low = np.array([level[0] for level in levels])
    splitting = np.ptp(low[:count])
    gap = low[count] - low[0]
    states = ci.expand(levels[:count])
    spin = np.linalg.eigvalsh(spin_squared(states, ci.m, ci.up, ci.down))
    density, rdms = ci.density(states, pair_fourier, return_rdms=True)
    rho = np.trace(density) / (count * np.sqrt(VOLUME))
    minimum = grid_values(pair_fourier.modes, rho, 64).min()
    if coupling == 0:
        # Every determinant in T1u² includes the doubly occupied core orbital.
        weight = 2.
    else:
        gamma = np.trace(rdms, axis1=2, axis2=3) / count
        occupations, orbitals = eigh(gamma)
        assert occupations[0] > 1e-12
        # Half the maximal weight from the Schur complement provides slack.
        weight = .5 / ((orbitals[0]**2 / occupations).sum())
        subtracted = gamma.copy()
        subtracted[0, 0] -= weight
        assert np.linalg.eigvalsh(subtracted)[0] > 0
    assert core_lower > 0, (coupling, core_lower)
    lower = weight * core_lower**2
    row = {
        "lambda": coupling, "E0": low[0], "ground_dimension_sz0": count,
        "ground_splitting": splitting, "spectral_gap": gap,
        "ground_spin_squared": spin.tolist(),
        "eigenpair_residual_max": max(level[3] for level in levels[:count+1]),
        "rho_grid_min": minimum, "rho_pointwise_lower_bound": lower,
        "core_orbital_pointwise_lower_bound": core_lower, "core_density_lower_bound_weight": weight,
    }
    assert splitting < ENERGY_TOL and gap > 1e-10, (coupling, low[:14], spin)
    assert lower > 0, (coupling, minimum, lower)
    if coupling == 0:
        assert np.max(abs(spin - np.repeat([0, 2], [6, 3]))) < 1e-12
        # The unique core is doubly occupied. Pair the shell electron twice in
        # each of the three T1u orbitals and superpose the three determinants.
        paired = np.zeros((*ci.shape, 1))
        for j in (1, 2, 3):
            i = np.flatnonzero((ci.up == [0, j]).all(axis=1))[0]
            paired[i, i, 0] = 1/np.sqrt(3)
        overlap = states.reshape(-1, count).T @ paired.ravel()
        assert abs(overlap @ overlap - 1) < 1e-12
        difference = ci.density(paired, pair_fourier)[0, 0] - np.trace(density) / count
        residual = np.linalg.norm(difference)
        assert residual < 1e-14
        row.update(ground_irrep="T1u^2 (15-fold)", ground_spin_S=None,
                   ground_dimension_all_spin_sectors=15, distance_L2=0.,
                   E_T1g_minus_E_T2g=0.,
                   paired_determinant_purification_residual_L2=residual)
        return row, rho, None

    ground_labels = [entry[1] for entry in levels[:3]]
    assert set(ground_labels) == {(1, 1, 0), (1, 0, 1), (0, 1, 1)}
    swap_xy = two_particle_lift(rotation, ci.up)

    if max(abs(spin - 2.)) < 1e-10:
        # Ground state is the 3-fold spatial (9-fold total) T1g spin triplet (S=1, h=3, d=3 <= 2h=6).
        singlets = []
        for label in ground_labels:
            for entry in (level for level in levels[3:] if level[1] == label):
                if abs(spin_squared(ci.expand([entry]), ci.m, ci.up, ci.down)[0, 0]) < 1e-10:
                    singlets.append(entry)
                    break
        singlet_energies = [entry[0] for entry in singlets]
        assert len(singlet_energies) == 3 and np.ptp(singlet_energies) < ENERGY_TOL
        characters = []
        for cluster, expected in ((singlets, 1), (levels[:3], -1)):
            entry = next(level for level in cluster if level[1] == (1, 1, 0))
            state = ci.expand([entry])[:, :, 0]
            character = np.sum(state * (swap_xy @ state @ swap_xy.T))
            assert abs(character - expected) < 1e-12
            characters.append(character)
        e_t1g = low[0]
        e_t2g = min(singlet_energies)
        signed_diff = e_t1g - e_t2g
        assert signed_diff < 0 and abs(gap - (-signed_diff)) < ENERGY_TOL
        basis, columns, _, (gram, _) = grams(density)
        assert gram[0] > 0 and np.ptp(gram[:3]) < 1e-12 and np.ptp(gram[3:]) < 1e-12
        # For S=1 (h=3, d=3 <= 2h=6), the isotropic ensemble is exactly realized by the pure state
        # (u_1 |1,+1> + u_2 |1,0> + u_3 |1,-1>)/sqrt(3) in T1g x V_1, so pure-state L2 distance = 0.
        row.update(
            ground_irrep="T1g", ground_spin_S=1, spin_multiplicity_h=3,
            spatial_multiplicity_d=3, pure_state_max_rank=6,
            ground_dimension_all_spin_sectors=9,
            E_T1g=e_t1g, E_T2g=e_t2g, E_T1g_minus_E_T2g=signed_diff,
            xy_reflection_T2g_T1g=characters,
            gram_eigenvalues=gram.tolist(), gram_min=gram[0], gram_max=gram[-1],
            distance_L2=0.,
        )
        return row, rho, columns

    assert max(abs(spin)) < 1e-10, (coupling, low[:12], spin)
    # Ground state is the 3-fold spatial (3-fold total) T2g spin singlet (S=0, h=1, d=3 > 2h=2).
    # For T1g, inversion is even and each component is odd in two axes.
    # Check S² before assigning triplet energies.
    triplets = []
    for label in ground_labels:
        for entry in (level for level in levels[3:] if level[1] == label):
            if abs(spin_squared(ci.expand([entry]), ci.m, ci.up, ci.down)[0, 0] - 2) < 1e-10:
                triplets.append(entry)
                break
    triplet_energies = [entry[0] for entry in triplets]
    assert len(triplet_energies) == 3 and np.ptp(triplet_energies) < ENERGY_TOL
    # The x↔y mirror distinguishes T2g (xy is even) from T1g (axial z is odd).
    characters = []
    for cluster, expected in ((levels[:3], 1), (triplets, -1)):
        entry = next(level for level in cluster if level[1] == (1, 1, 0))
        state = ci.expand([entry])[:, :, 0]
        character = np.sum(state * (swap_xy @ state @ swap_xy.T))
        assert abs(character - expected) < 1e-12
        characters.append(character)
    gap_triplet = min(triplet_energies) - low[0]
    assert gap_triplet > 0 and abs(gap - gap_triplet) < ENERGY_TOL

    basis, columns, _, (gram, _) = grams(density)
    assert gram[0] > 0 and np.ptp(gram[:3]) < 1e-12 and np.ptp(gram[3:]) < 1e-12
    assert gram[3] > gram[2], gram
    witness = (np.eye(3) - np.ones((3, 3))/3)/2
    row.update(
        ground_irrep="T2g", ground_spin_S=0, spin_multiplicity_h=1,
        spatial_multiplicity_d=3, pure_state_max_rank=2,
        ground_dimension_all_spin_sectors=3,
        E_T1g=min(triplet_energies), E_T2g=low[0], gap_T1g=gap_triplet,
        E_T1g_minus_E_T2g=gap_triplet,
        xy_reflection_T2g_T1g=characters,
        gram_eigenvalues=gram.tolist(), gram_min=gram[0], gram_max=gram[-1],
        **check_l2_attainment(density, columns, basis, gram, witness),
    )
    return row, rho, columns


def part_c_continuum_n4_octahedron_coulomb():
    c1, c2 = [], []
    crossing_info = {}
    bases = {cutoff: octahedron_one_body(cutoff) for cutoff in (8, 9)}
    for depth, cutoff, active in ((7, 8, 13), (8, 8, 13), (9, 8, 13), (10, 8, 13), (10, 9, 10)):
        energies, labels, pair_fourier, orbital_gap, core_lower, rotation = octahedron_orbitals(
            bases[cutoff], cutoff, depth, active)
        ci = FullCI(energies, pair_fourier.coulomb_integrals(), 2, 2, labels)
        assert np.prod(ci.shape) == comb(active, 2)**2
        couplings = (0., .02, .05, .08, .095, .10, .12, .15, .25, .50, .75, 1.) if depth == 9 else (1.,)
        for coupling in couplings:
            row, rho, columns = octahedron_ci_result(ci, pair_fourier, coupling, core_lower, rotation)
            row.update(A=depth, K=cutoff, M=active, determinants_sz0=int(np.prod(ci.shape)),
                       active_orbital_gap=orbital_gap, active_orbital_energies=energies.tolist())
            if depth == 9:
                c1.append(row)
                if coupling == 1.:
                    unsplit = ci.solve(coupling, 2, split_spin=False)
                    assert abs(unsplit[0][0] - row["E0"]) < ENERGY_TOL
                    assert abs(unsplit[3][0] - row["E0"] - row["spectral_gap"]) < ENERGY_TOL
                    row["unsplit_spin_cross_check_E0_error"] = abs(unsplit[0][0] - row["E0"])
                    reference = row, pair_fourier.modes, rho, columns
            if coupling == 1.:
                c2.append(row)
        if depth == 9:
            # Locate the T1g <-> T2g ground-state crossing on the fixed A=9, K=8, M=13 potential
            # via bracketed secant steps inside [0.095, 0.10], reading the two spin blocks directly.
            r_lo = next(r for r in c1 if r["lambda"] == .095)
            r_hi = next(r for r in c1 if r["lambda"] == .10)
            x0, f0 = r_lo["lambda"], r_lo["E_T1g_minus_E_T2g"]
            x1, f1 = r_hi["lambda"], r_hi["E_T1g_minus_E_T2g"]
            assert f0 < 0 < f1
            for _ in range(4):
                xm = x0 - f0 * (x1 - x0) / (f1 - f0)
                if not (x0 < xm < x1):
                    xm = 0.5 * (x0 + x1)
                lv = ci.solve(xm, 4)
                e_t1g_list, e_t2g_list = [], []
                for entry in lv[:6]:
                    if entry[1] in {(1, 1, 0), (1, 0, 1), (0, 1, 1)}:
                        s2 = spin_squared(ci.expand([entry]), ci.m, ci.up, ci.down)[0, 0]
                        if abs(s2 - 2.) < 1e-10:
                            e_t1g_list.append(entry[0])
                        elif abs(s2) < 1e-10:
                            e_t2g_list.append(entry[0])
                assert len(e_t1g_list) == 3 and len(e_t2g_list) == 3
                fm = min(e_t1g_list) - min(e_t2g_list)
                est_x, est_f = xm, fm
                if fm < 0.:
                    x0, f0 = xm, fm
                elif fm > 0.:
                    x1, f1 = xm, fm
                else:
                    # Exact floating-point zero: preserve previous strict opposite-sign bracket
                    break
                if abs(fm) < 1e-12:
                    break
            assert x0 < x1 and f0 < 0. < f1
            crossing_info = {
                "bracket": [x0, x1],
                "E_T1g_minus_E_T2g_at_bracket": [f0, f1],
                "lambda_c_estimate": est_x,
                "E_T1g_minus_E_T2g_at_estimate": est_f,
                "exact_zero_hit": bool(est_f == 0.),
            }
    return {"sigma": WELL_WIDTH, "a": OCTAHEDRON_RADIUS, "plane_wave_cutoff": "max_i |k_i| <= K",
            "fixed_potential_T1g_T2g_crossing": crossing_info,
            "lambda_sweep": c1, "well_depth_cutoff_cross_check": c2}, reference


def octahedron_v_infinity(depth):
    z = WELL_WIDTH**-2
    shift = 6 * depth * ive(0, z)**3
    corners = np.array(list(product((0, 1), repeat=3)))

    def wells(x):
        center = np.exp(z * (np.cos(x) - 1))
        pair = (np.exp(z * (np.cos(x - OCTAHEDRON_RADIUS) - 1))
                + np.exp(z * (np.cos(x + OCTAHEDRON_RADIUS) - 1)))
        return sum(pair[..., i] * center[..., (i+1) % 3] * center[..., (i+2) % 3]
                   for i in range(3))

    # Reflection symmetry reduces the periodic cube to [0, pi]^3.
    subdivisions = 16
    h = np.pi / subdivisions
    origins = np.array(list(product(range(subdivisions), repeat=3))) * h
    lower = 0.
    max_second_derivative = 6 * (z + z**2)
    while True:
        corner_max = wells(origins[:, None, :] + h*corners).max(axis=1)
        lower = max(lower, corner_max.max())
        remainder = 3 * h*h/8 * max_second_derivative
        upper = corner_max.max() + remainder
        if depth*(upper - lower) < 2e-10:
            break
        origins = origins[corner_max + remainder >= lower]
        h /= 2
        origins = (origins[:, None, :] + h*corners).reshape(-1, 3)
    lower, upper = depth*lower-shift, depth*upper-shift
    assert lower > shift  # Positive values of v are bounded by the zero-mean shift.
    return {"estimate": lower, "lower_bound": lower, "upper_bound": upper,
            "zero_mean_shift": shift}


def l1_grid_bounds(sampled, modes, coeffs):
    estimate = VOLUME * abs(sampled).mean()
    h = PI2 / sampled.shape[0]
    # The lower bound uses the reverse triangle inequality. The upper bound
    # integrates the convex combination of the corner absolute values.
    squared = modes**2
    error = VOLUME * h*h/8 * (abs(coeffs) @ squared.sum(axis=1))
    if sampled.shape[0] > 2*abs(modes).max():
        # For periodic f, TV((|f|)') <= 2 integral |f''|, including simple
        # zero crossings. The periodic trapezoid error kernel ranges from
        # 0 to h²/8 and can be centered because the second derivative has
        # total mass zero. Telescope over the three axes and use Parseval
        # for each mixed grid/integral L² norm.
        error = min(error, VOLUME * h*h/8 * np.linalg.norm(coeffs[:, None]*squared, axis=0).sum())
    return estimate, max(0., estimate - error), estimate + error


def optimize_rank_two_l1(modes, columns, size=32):
    basis = traceless_basis(3)
    grid = np.array([grid_values(modes, column, size).ravel() for column in columns]).T
    grid = np.ascontiguousarray(grid)

    def candidate(x):
        x = x.reshape(3, 2)
        return x @ x.T / np.sum(x**2)

    def objective(flat):
        c = candidate(flat)
        coordinates = np.einsum("iab,ab->i", basis, c)
        values = grid @ coordinates
        g_c = np.einsum("i,iab->ab", np.sign(values) @ grid / len(values), basis)
        x = flat.reshape(3, 2)
        gradient = 2*(g_c @ x - np.sum(g_c*c)*x) / np.sum(x**2)
        return abs(values).mean(), gradient.ravel()

    # Start with the L² minimizer, the three axis-aligned states and reproducible
    # generic states. Every returned value is an upper witness for the minimum.
    _, _, rotation = np.linalg.svd(np.ones((1, 3)), full_matrices=True)
    rng = np.random.default_rng(813)
    seeds = [rotation[1:].T, *[np.delete(np.eye(3), i, axis=1) for i in range(3)],
             *rng.normal(size=(8, 3, 2))]
    trials = [minimize(objective, seed.ravel(), method="L-BFGS-B", jac=True,
                       options={"ftol": 1e-13, "gtol": 1e-9, "maxiter": 90}) for seed in seeds]
    # Re-rank every returned witness and the seeds using the finer quadrature.
    fine = np.array([grid_values(modes, column, 64) for column in columns])
    candidates = []
    for coordinates in [*(result.x for result in trials), *(seed.ravel() for seed in seeds)]:
        c = candidate(coordinates)
        coefficients = np.einsum("iab,ab->i", basis, c)
        value = np.einsum("i,ixyz->xyz", coefficients, fine)
        candidates.append((abs(value).mean(), value, coefficients, c))
    _, sampled, coefficients, witness = min(candidates, key=lambda item: item[0])
    witness_coeffs = coefficients @ columns
    assert abs(np.trace(witness) - 1) < 1e-12
    assert abs(np.linalg.eigvalsh(witness)[0]) < 1e-12
    l1, _, _ = l1_grid_bounds(sampled, modes, witness_coeffs)
    finer_l1, _, upper = l1_grid_bounds(grid_values(modes, witness_coeffs, 128), modes, witness_coeffs)
    l2_upper = VOLUME * np.linalg.norm(witness_coeffs)
    return {
        "grid_optimized_distance_L1_estimate": l1,
        "global_distance_L1_upper_bound": min(upper, l2_upper),
        "numerical_optimization_starts": len(seeds),
        "optimizer_successes": sum(int(result.success) for result in trials),
        "optimizer_grid_points_per_axis": size,
        "witness_validation_grid_points_per_axis": 64,
        "witness_density_matrix": witness.tolist(),
        "witness_L1_check_grid128": finer_l1,
    }


def part_d_heat_kernel_variational_certificate(reference):
    row, modes, rho, columns = reference
    gap = row["spectral_gap"]
    assert abs(gap - row["gap_T1g"]) < ENERGY_TOL
    v_coeffs = octahedron_potential_fourier(modes, row["A"])
    squared = np.sum(modes**2, axis=1)
    d2 = row["distance_L2"]

    # Pointwise operator norm from the Euclidean norm of density-basis values.
    # Interpolate all components together and bound the vector remainder.
    samples = np.array([grid_values(modes, column / np.sqrt(VOLUME), 64) for column in columns])
    op_grid = np.linalg.norm(samples, axis=0).max()
    op_error = (PI2/64)**2/8 * (np.linalg.norm(columns, axis=0) @ squared) / np.sqrt(VOLUME)
    operator_upper = op_grid + op_error
    lower = d2**2 / operator_upper
    assert lower > 0
    l1 = optimize_rank_two_l1(modes, columns / np.sqrt(VOLUME))
    l2_witness_upper = np.sqrt(VOLUME) * d2
    l1["global_distance_L1_upper_bound"] = min(l1["global_distance_L1_upper_bound"], l2_witness_upper)
    assert lower <= l1["global_distance_L1_upper_bound"]

    potential_grid = grid_values(modes, v_coeffs, 64)

    def at_time(s):
        factor = np.exp(-s * squared)
        change = rho * np.expm1(-s * squared)
        rho_s = grid_values(modes, rho*factor, 64)
        difference = grid_values(modes, change, 64)
        l1_grid, _, l1_upper = l1_grid_bounds(difference, modes, change)
        l1_upper = min(l1_upper, VOLUME*np.linalg.norm(change))
        delta_energy = VOLUME * np.vdot(v_coeffs, change).real
        assert abs(delta_energy - VOLUME * np.mean(potential_grid*difference)) < 1e-13
        assert delta_energy > 0 and rho_s.min() > 0
        assert abs(rho_s.mean()*VOLUME - 4) < 1e-12
        # The nearest Gaussian image on the 2π torus has |x|² ≤ 3π².
        # Use logarithms to preserve strict positivity below floating-point range.
        log_floor = np.log(4) - 1.5*np.log(4*np.pi*s) - 3*np.pi**2/(4*s)
        spectral_term = 8*np.sqrt(delta_energy / gap)
        rhs_grid = l1_grid + spectral_term
        rhs_upper = l1_upper + spectral_term
        margin = lower - rhs_upper
        return {
            "s": s, "rho_s_grid_min": rho_s.min(),
            "rho_s_pointwise_lower_bound_from_rho0": row["rho_pointwise_lower_bound"],
            "log_N_heat_kernel_floor": log_floor, "rho_s_minus_rho0_L1_grid": l1_grid,
            "rho_s_minus_rho0_L1_upper_bound": l1_upper, "excess_energy_D_s": delta_energy,
            "RHS_grid": rhs_grid, "RHS_upper_bound": rhs_upper,
            "guaranteed_lower_margin": margin,
            "RHS_exceeds_rank_two_witness_upper_bound": bool(
                spectral_term > l1["global_distance_L1_upper_bound"]),
            "positive_margin_in_active_space_calculation": bool(margin > 0),
        }

    rows = [at_time(s) for s in (1e-6, 1e-5, 1e-4, 5e-4, 1e-3, 5e-3)]
    assert all(item["RHS_exceeds_rank_two_witness_upper_bound"] for item in rows)
    for exponent in range(7, 15):
        additional = at_time(10.**-exponent)
        if additional["positive_margin_in_active_space_calculation"]:
            break
    assert additional["positive_margin_in_active_space_calculation"]
    return {
        "reference": {"N": 4, "lambda": 1., "A": 9, "K": 8, "M": 13, "spectral_gap": gap},
        "v0_L_infinity": octahedron_v_infinity(row["A"]),
        "distance_L1_lower_bound": lower,
        "distance_L1_lower_bound_using_minimum_Frobenius_distance": lower*np.sqrt(6),
        "distance_L1_upper_bound_from_L2_witness": l2_witness_upper,
        "density_map_Frobenius_to_Linfinity_upper_bound": operator_upper,
        "distance_L1_optimization": l1,
        "heat_times": rows,
        "smaller_time_with_positive_margin": additional,
        "active_space_translation_noninvariance": (
            "The 13-orbital active space is not closed under continuous torus translations T_a, "
            "so these active-space numbers illustrate only the O(s) / O(s^(1/2)) scaling of "
            "Theorem 8D(2)'s continuum formula and do not constitute a finite-dimensional "
            "Rayleigh-Ritz variational certificate."
        ),
        "continuum_certificate": "not_run: the active-space calculation supplies no infinite-dimensional error bounds",
    }


def main():
    start = perf_counter()
    a = part_a_octahedron_hubbard_exact()
    part_a_seconds = perf_counter() - start
    print(f"A  {len(a['sweep'])} Hubbard spectra and six exact coefficients", flush=True)
    b = part_b_continuum_n3_cosine_coulomb()
    part_b_end = perf_counter()
    print(f"B  {len(b['sweep'])} N=3 Coulomb spectra and rank-4 witnesses", flush=True)
    c, reference = part_c_continuum_n4_octahedron_coulomb()
    part_c_end = perf_counter()
    print(f"C  {len(c['lambda_sweep'])} coupling points and "
          f"{len(c['well_depth_cutoff_cross_check'])} depth/cutoff points", flush=True)
    d = part_d_heat_kernel_variational_certificate(reference)
    print("D  margins " + " ".join(f"{item['guaranteed_lower_margin']:.9g}" for item in d["heat_times"]),
          flush=True)
    report = {
        "scope": "Exact lattice perturbation coefficients and finite active-space numerical data",
        "torus_volume": VOLUME,
        "coulomb_nonzero_fourier_prefactor": 4*np.pi / VOLUME,
        "coulomb_zero_mode": 0,
        "part_a_octahedron_hubbard_exact": a,
        "part_b_continuum_n3_cosine_coulomb": b,
        "part_c_continuum_n4_octahedron_coulomb": c,
        "part_d_heat_kernel_variational_certificate": d,
        "part_elapsed_seconds": {
            "a": part_a_seconds, "b": part_b_end - start - part_a_seconds,
            "c": part_c_end - part_b_end, "d": perf_counter() - part_c_end,
        },
        "elapsed_seconds": perf_counter() - start,
        "peak_rss_MiB": getrusage(RUSAGE_SELF).ru_maxrss / 1024,
    }
    output = Path(__file__).resolve().parents[1] / "logs" / (Path(__file__).stem + ".json")
    payload = json.dumps(report, indent=2, allow_nan=False)
    output.write_text(payload + "\n")
    assert json.loads(output.read_text()) == json.loads(payload)
    print(f"JSON re-parsed | {report['elapsed_seconds']:.6f} s | {report['peak_rss_MiB']:.1f} MiB")


if __name__ == "__main__":
    main()
