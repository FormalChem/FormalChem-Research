"""One-intermediate HMM transformation cycles from arXiv:2611.02523v1.

Reaction i turns X_i into X_{i+1}, with cyclic indices. Assignment 0 uses
an enzyme-free module with its own intermediate. Positive labels identify
enzymes and can repeat. Full states are ordered (x, e, c), with x and c in
reaction order and e in increasing enzyme-label order. Reduced states keep
(x_1, ..., x_{m-1}, c_1, ..., c_m), as in Section 7.
"""

from math import isfinite


# Appendix D representatives under cycle rotation and enzyme relabeling.
M4_NO_SHARING = (
    (0, 0, 0, 0),
    (1, 0, 0, 0),
    (1, 2, 0, 0),
    (1, 0, 2, 0),
    (1, 2, 3, 0),
    (1, 2, 3, 4),
)
M4_ONE_ENZYME = ((1, 1, 1, 1),)
M4_PARTIAL_SHARING = (
    (1, 1, 0, 0),
    (1, 0, 1, 0),
    (1, 1, 1, 0),
    (1, 1, 2, 0),
    (1, 1, 0, 2),
    (1, 2, 1, 0),
    (1, 1, 1, 2),
    (1, 1, 2, 2),
    (1, 1, 2, 3),
    (1, 2, 1, 2),
    (1, 2, 1, 3),
)
M4_ASSIGNMENTS = M4_NO_SHARING + M4_ONE_ENZYME + M4_PARTIAL_SHARING


def _enzyme_layout(assignment):
    if not assignment or any(type(label) is not int or label < 0 for label in assignment):
        raise ValueError("assignment must contain one or more nonnegative integer labels")
    labels = tuple(sorted(set(assignment) - {0}))
    slots = {label: index for index, label in enumerate(labels)}
    return labels, tuple(slots.get(label) for label in assignment)


def _vector(values, length, name, *, positive=False):
    values = tuple(values)
    if len(values) != length:
        raise ValueError(f"{name} must have length {length}")
    if positive and any(not isfinite(value) or value <= 0 for value in values):
        raise ValueError(f"{name} must contain finite, strictly positive values")
    return values


class CycleModel:
    """Mass-action vector field with positive binding, unbinding and catalytic rates."""

    def __init__(self, assignment, k_plus, k_minus, k_cat):
        self.assignment = tuple(assignment)
        self.enzyme_labels, self._enzyme_slots = _enzyme_layout(self.assignment)
        self.m = len(self.assignment)
        self.n_enzymes = len(self.enzyme_labels)
        self.n_species = 2 * self.m + self.n_enzymes
        self.k_plus = _vector(k_plus, self.m, "k_plus", positive=True)
        self.k_minus = _vector(k_minus, self.m, "k_minus", positive=True)
        self.k_cat = _vector(k_cat, self.m, "k_cat", positive=True)
        self._c_start = self.m + self.n_enzymes
        self._kept = tuple(range(self.m - 1)) + tuple(range(self._c_start, self.n_species))

    def totals(self, state):
        """Return the conserved substrate total and tuple of conserved enzyme totals."""
        state = _vector(state, self.n_species, "state")
        c = state[self._c_start:]
        enzyme_totals = list(state[self.m:self._c_start])
        for slot, c_i in zip(self._enzyme_slots, c):
            if slot is not None:
                enzyme_totals[slot] += c_i
        return sum(state[:self.m]) + sum(c), tuple(enzyme_totals)

    def rhs(self, state):
        """Evaluate the full vector field using net binding and catalytic fluxes."""
        state = _vector(state, self.n_species, "state")
        derivative = [0] * self.n_species
        for i, slot in enumerate(self._enzyme_slots):
            c_index = self._c_start + i
            e_i = 1 if slot is None else state[self.m + slot]
            c_i = state[c_index]
            binding = self.k_plus[i] * e_i * state[i] - self.k_minus[i] * c_i
            catalytic = self.k_cat[i] * c_i
            derivative[i] -= binding
            derivative[(i + 1) % self.m] += catalytic
            derivative[c_index] = binding - catalytic
            if slot is not None:
                derivative[self.m + slot] -= derivative[c_index]
        return tuple(derivative)

    def jacobian(self, state):
        """Return the full state Jacobian as a tuple of rows."""
        state = _vector(state, self.n_species, "state")
        matrix = [[0] * self.n_species for _ in range(self.n_species)]
        for i, slot in enumerate(self._enzyme_slots):
            c_index = self._c_start + i
            e_i = 1 if slot is None else state[self.m + slot]
            binding_dx = self.k_plus[i] * e_i
            complex_decay = self.k_minus[i] + self.k_cat[i]
            matrix[i][i] -= binding_dx
            matrix[i][c_index] += self.k_minus[i]
            matrix[(i + 1) % self.m][c_index] += self.k_cat[i]
            matrix[c_index][i] += binding_dx
            matrix[c_index][c_index] -= complex_decay
            if slot is not None:
                e_index = self.m + slot
                binding_de = self.k_plus[i] * state[i]
                matrix[i][e_index] -= binding_de
                matrix[c_index][e_index] += binding_de
                matrix[e_index][i] -= binding_dx
                matrix[e_index][e_index] -= binding_de
                matrix[e_index][c_index] += complex_decay
        return tuple(tuple(row) for row in matrix)

    def lift_state(self, reduced_state, substrate_total, enzyme_totals):
        """Recover x_m and the free enzymes from the compatibility-class totals."""
        reduced_state = _vector(reduced_state, 2 * self.m - 1, "reduced_state")
        enzymes = list(_vector(enzyme_totals, self.n_enzymes, "enzyme_totals"))
        substrates = reduced_state[:self.m - 1]
        intermediates = reduced_state[self.m - 1:]
        for slot, c_i in zip(self._enzyme_slots, intermediates):
            if slot is not None:
                enzymes[slot] -= c_i
        last_substrate = substrate_total - sum(substrates) - sum(intermediates)
        return substrates + (last_substrate,) + tuple(enzymes) + intermediates

    def reduced_rhs(self, reduced_state, substrate_total, enzyme_totals):
        """Evaluate the vector field on a fixed compatibility class."""
        state = self.lift_state(reduced_state, substrate_total, enzyme_totals)
        derivative = self.rhs(state)
        return tuple(derivative[i] for i in self._kept)

    def reduced_jacobian(self, reduced_state, substrate_total, enzyme_totals):
        """Return the Jacobian on a fixed compatibility class (dimension 2m-1)."""
        state = self.lift_state(reduced_state, substrate_total, enzyme_totals)
        matrix = self.jacobian(state)
        reduced = []
        for i in self._kept:
            row = matrix[i]
            last_substrate = row[self.m - 1]
            entries = [row[j] - last_substrate for j in range(self.m - 1)]
            for j, slot in enumerate(self._enzyme_slots):
                enzyme_term = 0 if slot is None else row[self.m + slot]
                entries.append(row[self._c_start + j] - last_substrate - enzyme_term)
            reduced.append(tuple(entries))
        return tuple(reduced)

    def equilibrium_from_flux(self, flux, enzyme_totals):
        """Parameterize positive equilibria for fixed rates and enzyme totals.

        The admissible fluxes are positive and leave every free enzyme positive.
        For a specified substrate total, the correct flux is the unique solution
        of sum(x) + sum(c) = substrate_total in that interval. The left-hand
        side is strictly increasing, from zero to infinity.
        """
        if not isfinite(flux) or flux <= 0:
            raise ValueError("flux must be finite and strictly positive")
        enzyme_totals = _vector(enzyme_totals, self.n_enzymes, "enzyme_totals", positive=True)
        c = tuple(flux / rate for rate in self.k_cat)
        bound = [0] * self.n_enzymes
        for slot, c_i in zip(self._enzyme_slots, c):
            if slot is not None:
                bound[slot] += c_i
        e = tuple(total - occupied for total, occupied in zip(enzyme_totals, bound))
        if any(e_i <= 0 for e_i in e):
            raise ValueError("flux must leave each free enzyme strictly positive")
        x = []
        for i, slot in enumerate(self._enzyme_slots):
            e_i = 1 if slot is None else e[slot]
            x.append((self.k_minus[i] + self.k_cat[i]) * c[i] / (self.k_plus[i] * e_i))
        return tuple(x) + e + c

    @classmethod
    def from_equilibrium(cls, assignment, substrates, enzymes, flux, k_minus, k_cat):
        """Build rates and a full equilibrium from x, e, common flux and k^-, k.

        Set c_i = flux / k_i, then solve the intermediate equations for k_i^+.
        Return (model, state), with the conserved totals available via totals().
        """
        assignment = tuple(assignment)
        labels, slots = _enzyme_layout(assignment)
        m = len(assignment)
        if not isfinite(flux) or flux <= 0:
            raise ValueError("flux must be finite and strictly positive")
        x = _vector(substrates, m, "substrates", positive=True)
        e = _vector(enzymes, len(labels), "enzymes", positive=True)
        k_minus = _vector(k_minus, m, "k_minus", positive=True)
        k_cat = _vector(k_cat, m, "k_cat", positive=True)
        c = tuple(flux / rate for rate in k_cat)
        k_plus = []
        for i, slot in enumerate(slots):
            e_i = 1 if slot is None else e[slot]
            k_plus.append((k_minus[i] + k_cat[i]) * c[i] / (x[i] * e_i))
        return cls(assignment, k_plus, k_minus, k_cat), x + e + c
