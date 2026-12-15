import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path

from grid_kernels import compositions, pentagonal
from polynomial_gram import exact_blocks, ldl_pivots


WORDS = tuple(product(range(3), repeat=5))
MULTISETS = tuple(combinations_with_replacement(range(3), 5))
PATHS = tuple(product(range(3), repeat=2))


def shift_polynomial(word, degree):
    # [s^(5-degree)] (h_5(s+x_1,...,s+x_5) - 126 prod(s+x_i)),
    # with x_i in (0,t,1). h_5(s+x) = sum_j C(9,5-j) s^(5-j) h_j(x).
    coefficients = [0] * (degree + 1)
    for powers in compositions(degree, 5):
        if not any(p for v, p in zip(word, powers) if v == 0):
            power = sum(p for v, p in zip(word, powers) if v == 1)
            coefficients[power] += comb(9, 5-degree)
    for indices in combinations(range(5), degree):
        if all(word[i] != 0 for i in indices):
            coefficients[sum(word[i] == 1 for i in indices)] -= 126
    return coefficients


def substitute(coefficients, offset, slope):
    return [sum(c * comb(j, i) * offset**(j-i) * slope**i
                for j, c in enumerate(coefficients) if j >= i)
            for i in range(len(coefficients))]


def relevant(vertices, endpoint, sector):
    if endpoint is None:
        return True
    return ((endpoint not in vertices) == (sector == "short"))


def polynomial(word, degree, endpoint, sector):
    raw = shift_polynomial(word, degree)
    if not relevant(word, endpoint, sector):
        return [0]
    if sector != "short":
        return raw
    if endpoint == 2:
        assert not any(raw[:-1])
        return raw[-1:]  # factor t^degree on the {0,1} sector
    assert endpoint == 0
    opposite = substitute(raw, 1, -1)
    assert opposite[:2] == [0, 0]
    return substitute(opposite[2:], 1, -1)  # factor (1-t)^2 on {1,2}


def bernstein_targets(degree, left, right, endpoint, sector):
    polys = {word: substitute(polynomial(word, degree, endpoint, sector), left, right-left)
             for word in MULTISETS}
    order = max(len(poly) for poly in polys.values()) - 1
    return [{word: sum(Fraction(comb(i, j), comb(order, j))*coeff
                       for j, coeff in enumerate(poly) if j <= i)
             for word, poly in polys.items()} for i in range(order+1)]


def paths_for(target, endpoint, sector):
    return [[(s, t) for s, t in PATHS if relevant((c, s, t), endpoint, sector)
             and target[tuple(sorted((c, s, t, t, s)))] > 0] for c in range(3)]


def recover(values, entries, candidate, sizes):
    groups = defaultdict(list)
    for i, (key, weight, scale) in enumerate(entries):
        groups[key].append((i, weight, scale))
    max_value = float(max(values.values()))
    for digits in (3, 4, 5, 6, 7, 8, 10, 12):
        denominator = max(1, round(10**digits/max_value))
        vector = [Fraction(round(float(x)*scale*denominator), denominator)
                  for x, (_, _, scale) in zip(candidate, entries)]
        for key, group in groups.items():
            i, weight, _ = max(group, key=lambda row: row[1]*row[2])
            vector[i] += (values[tuple(sorted(key))] -
                          sum(w*vector[j] for j, w, _ in group))/weight
        if all(ldl_pivots(m) is not None for m in exact_blocks(vector, sizes)):
            return list(map(str, vector))
    return None


def search_box(degree, left, right, endpoint=None):
    result = {"degree": degree, "interval": [str(left), str(right)],
              "endpoint_separator": endpoint, "sectors": {}}
    for sector in ("short", "long") if endpoint is not None else ("all",):
        blocks = []
        for target in bernstein_targets(degree, left, right, endpoint, sector):
            if min(target.values()) < 0:
                return None
            problem, _, entries = pentagonal(target, 3,
                                             lambda c, s, t: relevant((c, s, t), endpoint, sector))
            sizes = [len(paths) for paths in paths_for(target, endpoint, sector) if paths]
            _, point, evidence = problem.solve(1400, 1e-11)
            if evidence["affine_iterate_min_scaled_eigenvalue"] <= 0:
                return None
            certificate = recover(target, entries, point, sizes)
            if certificate is None:
                return None
            blocks.append(certificate)
        result["sectors"][sector] = blocks
    return result


def search(degree, left=Fraction(0), right=Fraction(1), depth=0):
    endpoint = 2 if left == 0 else 0 if right == 1 else None
    if depth > 0:
        proof = search_box(degree, left, right, endpoint)
        if proof is not None:
            print(f"degree={degree} interval=({left}, {right}) separator={endpoint}", flush=True)
            return [proof]
    if depth == 16:
        raise ArithmeticError(f"No certificate on [{left}, {right}] at degree {degree}")
    middle = (left+right)/2
    return (search(degree, left, middle, depth+1)
            + search(degree, middle, right, depth+1))


def verify_paths():
    # The multiplicity key fixes the b_i monomial, where b_i=B_ii.
    # Even exponents give |r_ij|^exponent after diagonal normalization.
    # Odd triples occur in reversal pairs and give Re(T) with an
    # additional |r_jk|^2 in the (2,2,1) alternating subfamily.
    edges = ((0, 1), (0, 2), (1, 2))
    actual = defaultdict(int)
    expected = defaultdict(int)
    orientations = defaultdict(lambda: [0, 0])
    for word in WORDS:
        counts = tuple(word.count(i) for i in range(3))
        transitions = [(word[i], word[(i+1) % 5]) for i in range(5)]
        powers = tuple(transitions.count(edge)+transitions.count(edge[::-1]) for edge in edges)
        flux = [transitions.count(edge)-transitions.count(edge[::-1])
                for edge in ((0, 1), (1, 2), (2, 0))]
        assert flux == [flux[0]]*3
        if powers[0] % 2:
            assert abs(flux[0]) == 1
            orientations[counts, powers][int(flux[0] == 1)] += 1
        else:
            assert flux[0] == 0
        actual[counts, powers] += 1
    for counts in compositions(5, 3):
        active = [i for i, count in enumerate(counts) if count]
        partition = sorted(counts, reverse=True)

        def powers(**edge_powers):
            return tuple(edge_powers.get(str(i)+str(j), 0) for i, j in edges)

        def edge(i, j):
            return "".join(map(str, sorted((i, j))))

        if partition[0] == 5:
            expected[counts, (0, 0, 0)] = 1
        elif not partition[2]:
            ij = edge(*active)
            expected[counts, powers(**{ij: 2})] = 5
            if partition[1] == 2:
                expected[counts, powers(**{ij: 4})] = 5
        elif partition[0] == 3:
            i = counts.index(3)
            incident = {edge(i, j): 2 for j in active if j != i}
            expected[counts, powers(**incident)] = 10
            expected[counts, (1, 1, 1)] = 10
        else:
            i = counts.index(1)
            j, k = (v for v in active if v != i)
            jk = edge(j, k)
            for contact in (j, k):
                expected[counts, powers(**{edge(i, contact): 2, jk: 2})] = 5
            triangle = {edge(*pair): 1 for pair in edges}
            expected[counts, powers(**triangle)] = 10
            triangle[jk] = 3
            expected[counts, powers(**triangle)] = 10
    assert actual == expected
    assert all(forward == backward == actual[key]//2
               for key, (forward, backward) in orientations.items())
    partitions = defaultdict(int)
    for (counts, _), number in actual.items():
        partition = "+".join(str(count) for count in sorted(counts, reverse=True) if count)
        partitions[partition] += number
    return {"path_count": len(WORDS), "path_edge_multiplicity_types": len(actual),
            "path_counts_by_partition": dict(partitions),
            "triangle_phase_path_count": sum(sum(pair) for pair in orientations.values())}


def verify_word_average():
    # Mark one B in each word and start reading immediately after it.
    # Every five-gap composition then has ten possible starting positions.
    counts = defaultdict(int)
    for positions in combinations(range(10), 5):
        for mark in positions:
            cyclic = sorted((i-mark-1) % 10 for i in positions)
            gaps = tuple(stop-start-1 for start, stop in zip((-1, *cyclic), cyclic))
            counts[gaps] += 1
    assert counts == {gaps: 10 for gaps in compositions(5, 5)}
    return comb(10, 5), len(counts)


def verify_defect_translation():
    # Both sides have degree at most five in each variable. The tensor
    # evaluations determine the polynomial identity at arbitrary s,t.
    powers = tuple(compositions(5, 5))
    for word in MULTISETS:
        polys = [shift_polynomial(word, k) for k in range(6)]
        for s, t in product(range(6), repeat=2):
            nodes = [(s, s+t, s+1)[i] for i in word]
            direct = sum(prod(x**e for x, e in zip(nodes, row)) for row in powers)-126*prod(nodes)
            translated = sum(s**(5-k)*sum(a*t**j for j, a in enumerate(poly))
                             for k, poly in enumerate(polys))
            assert direct == translated
    return len(MULTISETS)*36


def verify_endpoint(box, left, right):
    from endpoint_kernel_search import basis_functions

    degree, endpoint, order = (box[key] for key in ("degree", "endpoint", "order"))
    width = Fraction(box["width"])
    assert (left, right) == ((0, width) if endpoint == 0 else (1-width, 1))
    columns = [basis_functions(c, endpoint, degree, order, weight, width, box["tensor"],
                                box.get("independent", False), box.get("reduced", False),
                                box.get("refined", False))
               for c in range(3) for weight in (1, 0)]
    sizes = [len(block) for block in columns]
    assert sizes == box["block_sizes"]
    entries = list(map(Fraction, box["exact"]))
    assert len(entries) == sum(size*(size+1)//2 for size in sizes)
    matrices = list(exact_blocks(entries, sizes))
    assert all(ldl_pivots(matrix) is not None for matrix in matrices)
    bound = max(degree, 2*max(a+b+d for basis in columns for terms in basis
                              for _, a, b, d, _ in terms)+1)
    polynomials = {w: shift_polynomial(w, degree) for w in MULTISETS}
    for node in range(bound+1):
        r = Fraction(node, bound)
        kernels = [defaultdict(Fraction) for _ in range(3)]
        for index, (basis, matrix) in enumerate(zip(columns, matrices)):
            weight = r if index % 2 == 0 else 1-r
            c = index//2
            path_values = []
            for feature in basis:
                values = defaultdict(Fraction)
                for paths, a, b, d, comb_value in feature:
                    value = comb_value*r**(a+b)*(1-r)**d
                    for path in paths:
                        values[path] += value
                path_values.append(values)
            for i, values in enumerate(path_values):
                for j, other in enumerate(path_values):
                    term = weight*matrix[i][j]
                    if term:
                        for (p, v), (q, u) in product(values.items(), other.items()):
                            kernels[c][p, q] += term*v*u
        t = width*r if endpoint == 0 else 1-width*r
        targets = {w: sum(value*t**i for i, value in enumerate(poly))
                   for w, poly in polynomials.items()}
        for word in WORDS:
            cyclic = [word[i:]+word[:i] for i in range(5)]
            value = sum(kernels[c][(s, t), (u, v)] for c, s, t, v, u in cyclic)
            assert value == 5*targets[tuple(sorted(word))]
    return len(sizes), len(WORDS)*(bound+1)


def verify(certificate, *, partial=False):
    # Q at an arbitrary t is the sum of the sector kernels, evaluated by
    # nonnegative Bernstein weights and restored nonnegative factors.
    # A rotation contributes Q_c((s,t),(u,v)) B_cs B_st B_tv B_vu B_uc.
    # For fixed c the Gram quadratic form is PSD by the Schur product
    # with the matrix whose path-pair entries are B_tv.
    blocks_verified = terms_checked = 0
    domains = {}
    for degree in (3, 4, 5):
        pieces = [box for box in certificate if box["degree"] == degree]
        first = Fraction(pieces[0]["interval"][0])
        bound = first
        for box in pieces:
            left, right = map(Fraction, box["interval"])
            assert left == bound < right <= 1
            bound = right
            if "endpoint" in box:
                blocks, terms = verify_endpoint(box, left, right)
                blocks_verified += blocks
                terms_checked += terms
                continue
            endpoint = box["endpoint_separator"]
            expected_sectors = {"short", "long"} if endpoint is not None else {"all"}
            assert set(box["sectors"]) == expected_sectors
            for sector, lists in box["sectors"].items():
                targets = bernstein_targets(degree, left, right, endpoint, sector)
                assert len(targets) == len(lists)
                for target, vector in zip(targets, lists):
                    paths = paths_for(target, endpoint, sector)
                    sizes = [len(p) for p in paths]
                    assert len(vector) == sum(n*(n+1)//2 for n in sizes)
                    matrices = list(exact_blocks(list(map(Fraction, vector)), sizes))
                    assert all(ldl_pivots(matrix) is not None for matrix in matrices)
                    blocks_verified += sum(bool(size) for size in sizes)
                    dictionaries = [{(p, q): matrix[i][j]
                                     for i, p in enumerate(block) for j, q in enumerate(block)}
                                    for block, matrix in zip(paths, matrices)]
                    for w in WORDS:
                        cycles = [w[i:] + w[:i] for i in range(5)]
                        weight = sum(dictionaries[c].get(((s, t), (u, v)), 0)
                                     for c, s, t, v, u in cycles)
                        assert weight == 5*target[tuple(sorted(w))]
                        terms_checked += 1
        assert partial or (first == 0 and bound == 1)
        domains[degree] = [str(first), str(bound)]
    # Degrees 0 and 1 vanish. For degree 2 the average of the cyclic
    # outer products 210*(s-c)*(u-c) and 210*(t-c)*(v-c) is the defect.
    for w in WORDS:
        assert shift_polynomial(w, 0) == [0]
        assert shift_polynomial(w, 1) == [0, 0]
        for t in (0, 1, 2):
            x = tuple((0, t, 1)[i] for i in w)
            q = 0
            for i in range(5):
                c, s, z, v, u = x[i:] + x[:i]
                q += 210*((s-c)*(u-c) + (z-c)*(v-c))
            assert q == 5*sum(p*t**j for j, p in enumerate(shift_polynomial(w, 2)))
    word_count, composition_count = verify_word_average()
    return {"case": [5, 5], "distinct_eigenvalues_max": 3,
            "A": "positive_semidefinite", "B": "positive_semidefinite",
            "middle_spectrum_coordinate_domains": domains,
            "full_three_spectrum_result": all(v == ["0", "1"] for v in domains.values()),
            "arithmetic": "exact_rational", "exact_coefficient_residual": "0",
            "bernstein_intervals": {k: sum(box["degree"] == k for box in certificate) for k in (3, 4, 5)},
            "psd_blocks_verified": blocks_verified, "cyclic_equalities_verified": terms_checked,
            "balanced_word_count": word_count, "gap_composition_count": composition_count,
            "translation_identities_verified": verify_defect_translation(),
            **verify_paths()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--search", type=int, choices=(3, 4, 5))
    parser.add_argument("--interval", nargs=2, type=Fraction)
    parser.add_argument("--allow-partial-domain", action="store_true")
    parser.add_argument("--certificate", type=Path, default=Path(__file__).with_name("e55_certificate.json"))
    args = parser.parse_args()
    if args.search:
        pieces = search(args.search, *args.interval, depth=1) if args.interval else search(args.search)
        args.certificate.write_text(json.dumps(pieces, indent=2)+"\n")
    else:
        print(json.dumps(verify(json.loads(args.certificate.read_text()),
                                partial=args.allow_partial_domain), indent=2))
