"""Cyclic Gram constraints and exact separating functionals for the cubic gaps.

For A=X^(2k), B=Y^(2k), the only balanced half-cuts of (X^(2k)Y^(2k))^3
occur k letters into an X or Y run. The two halves are mutual reverses.
The indicator of this cyclic class therefore has a two-entry diagonal Hankel matrix.

For a cyclic sum of squares, scaling X by t and taking the highest and lowest
powers forces each square factor to have X-degree 3k. At either extreme the
coefficient is a sum of squared Frobenius norms on all symmetric evaluations.
The same argument applies to Y. To detect a nonzero free polynomial, use the
endpoint entry of a path with successive symmetric edges labeled by any
longest word with nonzero coefficient.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb, sqrt

import numpy as np


AB_WORDS = ("AAABBB", "AABABB", "AABBAB", "ABABAB")
TARGETS = {
    "F": (1, 1, 1, -3),
    "lieb_thirring_gap": (1, 0, 0, -1),
    "mixed_gap": (0, 1, 1, -2),
    "commutator_square_control": (1, -1, -1, 1),
}


def words(per_letter):
    for x_positions in combinations(range(2 * per_letter), per_letter):
        letters = ["Y"] * (2 * per_letter)
        for position in x_positions:
            letters[position] = "X"
        yield "".join(letters)


def rotations(word):
    return {word[i:] + word[:i] for i in range(len(word))}


def necklace(word):
    return min(rotations(word))


def substitute(word, power):
    return "".join("X" * power if letter == "A" else "Y" * power for letter in word)


def alternating_certificate(power):
    # Half-length is 3*power. A cut of the alternating cycle is balanced
    # only at the midpoint of a run, and then the other half is its reverse.
    half = 3 * power
    alternating = substitute("ABABAB", power)
    support = sorted(
        (rotation[:half][::-1], rotation[half:])
        for rotation in rotations(alternating)
        if rotation[:half].count("X") == half // 2
    )
    k = power // 2
    xy = "X" * k + "Y" * power + "X" * power + "Y" * k
    yx = xy[::-1]
    assert support == sorted([(xy, xy), (yx, yx)])
    target_classes = [necklace(substitute(word, power)) for word in AB_WORDS]
    assert len(set(target_classes)) == len(AB_WORDS)
    return {
        "power": power,
        "basis_size": comb(half, half // 2),
        "ell_support_cyclic_class": necklace(alternating),
        "ell_value_on_support": 1,
        "hankel_nonzero_diagonal_words": [row for row, _ in support],
        "hankel_rank": 2,
        "targets": {name: coefs[-1] for name, coefs in TARGETS.items()},
    }


def project_psd(matrix):
    eigenvalues, eigenvectors = np.linalg.eigh(matrix)
    return (eigenvectors * np.maximum(eigenvalues, 0.0)) @ eigenvectors.T


def admm(group, counts, target, iterations):
    # Split between the cyclic coefficient affine space and the PSD cone.
    # Different cyclic coefficients sum disjoint sets of entries.
    def coefficients(matrix):
        return np.bincount(group.ravel(), matrix.ravel(), minlength=len(counts))

    psd = np.zeros(group.shape)
    dual = np.zeros_like(psd)
    for _ in range(iterations):
        affine = psd - dual
        correction = (target - coefficients(affine)) / counts
        affine += correction[group]
        psd = project_psd(affine + dual)
        dual += affine - psd

    return {
        "iterations": iterations,
        "affine_coefficient_residual_inf": float(np.max(np.abs(coefficients(affine) - target))),
        "affine_min_eigenvalue": float(np.linalg.eigvalsh(affine)[0]),
        "psd_coefficient_residual_inf": float(np.max(np.abs(coefficients(psd) - target))),
        "affine_psd_distance_frobenius": float(np.linalg.norm(affine - psd)),
    }


def direct_experiment(iterations):
    basis = list(words(3))
    necklaces = Counter(necklace(word) for word in words(6))
    cyclic_classes = sorted(necklaces)
    indices = {word: i for i, word in enumerate(cyclic_classes)}
    group = np.array([[indices[necklace(u[::-1] + v)] for v in basis] for u in basis])
    counts = np.bincount(group.ravel(), minlength=len(cyclic_classes))
    assert np.all(counts > 0)

    target_indices = [indices[necklace(substitute(word, 2))] for word in AB_WORDS]
    alt_hankel = (group == target_indices[-1]).astype(int)
    alt_expected = np.diag([int(word in ("XYYXXY", "YXXYYX")) for word in basis])
    assert np.array_equal(alt_hankel, alt_expected)

    # ||X(X^2Y^2-Y^2X^2)Y||_F^2 is an exact feasible positive control.
    factor = np.array([int(word == "XXXYYY") - int(word == "XYYXXY") for word in basis])
    control_gram = np.outer(factor, factor)
    reports = {}
    for name, coefs in TARGETS.items():
        target = np.zeros(len(cyclic_classes), dtype=int)
        target[target_indices] = coefs
        result = admm(group, counts, target, iterations)
        if name == "commutator_square_control":
            sums = np.zeros(len(cyclic_classes), dtype=int)
            np.add.at(sums, group, control_gram)
            assert np.array_equal(sums, target)
            result.update(exact_status="feasible", gram_rank_one_factor={"XXXYYY": 1, "XYYXXY": -1})
        else:
            result.update(
                exact_status="infeasible",
                ell_target=coefs[-1],
                affine_to_psd_distance_lower_bound=-coefs[-1] / sqrt(2),
            )
        reports[name] = result
    return {
        "basis": basis,
        "cyclic_classes": cyclic_classes,
        "coefficient_counts": counts.tolist(),
        "word_mean_orbit_multiplicities": [len(rotations(word)) for word in AB_WORDS],
        "targets": reports,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--iterations", type=int, default=1500)
    args = parser.parse_args()
    if args.iterations < 1:
        parser.error("--iterations must be positive")
    result = {
        "direct_gram": direct_experiment(args.iterations),
        "exact_even_power_certificates": [alternating_certificate(power) for power in (2, 4, 6, 8, 16)],
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
