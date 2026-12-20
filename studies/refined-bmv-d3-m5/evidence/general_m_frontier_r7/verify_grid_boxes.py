"""Exact relative sixth-root neighborhoods of all nine finite spectral Grams."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, prod

from verify import confirm, factor, path_identity, paths, powers, read, report


def laurent_moments(n, roots, word):
    # verify.grid uses 1+W = h_n(x_1^6,...,x_6^6)/(C prod_i x_i^n),
    # C = binom(n+5,5). Group the six slots by spectral label. For a label
    # visited a_i times, k_i units of degree can be distributed among those
    # slots in binom(k_i+a_i-1,k_i) ways. Its net exponent is 6*k_i-n*a_i.
    visits = Counter(word)
    C = comb(n+5, 5)
    mass = moment = count = 0
    for k in powers(n, len(visits)):
        e = [6*j - n*a for j, a in zip(k, visits.values())]
        # sum e = 0. When any e_i > 0, their sum is at most 6n-n:
        # sum k_i <= n on this subset and at least one slot is visited.
        # Thus ||e||_1 <= 10n, including repeated labels and every n.
        norm = sum(map(abs, e))
        assert sum(e) == 0 and norm <= 10*n
        multiplicity = prod(comb(j+a-1, j) for j, a in zip(k, visits.values()))
        c = multiplicity * prod(roots[i]**v for i, v in zip(visits, e)) / C
        count += multiplicity
        mass += c
        moment += c * norm
    assert count == C and mass > 1
    return mass - 1, moment


def check_box(d, n=6):
    rec = read(f'grid_{n}_{d}.json')
    roots = list(map(Q, rec['roots']))
    assert rec['n'] == n and rec['m'] == 6
    assert roots == [Q(10+i, 10) for i in range(d)]
    G = list(map(Q, rec['grams_packed']))
    blocks, words, _ = paths(6, d)
    assert len(G) == len(words)

    delta = Q(1, 10**6 if d == 3 else 10**7)
    h = delta / (1-delta)
    assert 10*n*h < 1
    # For |u_i| <= delta, both 1+u_i and its inverse differ from 1 by
    # at most h. A Laurent term with t=||e||_1 such factors therefore
    # changes by at most c_e ((1+h)^t-1) <= c_e*t*h/(1-10*n*h):
    # expand and bound binom(t,j) <= t^j by the geometric series.
    multiplier = h / (1-10*n*h)

    @cache
    def moments(word):
        return laurent_moments(n, roots, word)

    weights, errors = zip(*(moments(tuple(sorted(w))) for w in words))
    fractions = [g/w for g, w in zip(G, weights)]
    # The fractions sum to six over rotations of every nonconstant word.
    # Multiplication by its perturbed W therefore preserves the identity.
    count = path_identity(6, d, fractions, lambda w: 1)
    radii = [abs(f)*multiplier*s for f, s in zip(fractions, errors)]

    minima = []
    for block in blocks:
        lower = [[G[q] for q in row] for row in block]
        for i, row in enumerate(block):
            # A symmetric entry error is bounded below in quadratic form
            # by minus the diagonal of row sums (2|xy| <= x^2+y^2).
            # Round only upward, in Q, to limit the Bareiss common scale.
            bound = sum(radii[q] for q in row)
            lower[i][i] -= Q(ceil(10**13 * bound), 10**13)
        f = factor(lower)
        confirm(lower, f)
        # Recover actual LDL diagonal entries from the scaled minors.
        p = f['pivots']
        minima.append(min(Q(v, f['scale'] * prev) for v, prev in zip(p, [1] + p[:-1])))

    report(check='independent_sixth_root_box', n=n, levels=d, relative_radius=str(delta),
           labeled_nonconstant_words=count, positive_lower_pivots=sum(map(len, blocks)),
           cyclic_fraction_residual=0, matrix_residual=0,
           block_minimum_lower_pivots=list(map(str, minima)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('exact assertions required')
    for degree in (3, 4, 5, 6, 7, 8, 12):
        check_box(3, degree)
    for levels in (4, 5):
        check_box(levels)
