"""Exact exterior-power and traceless-action certificates for Oeding Table 10.

Each input row gives the printed orbit number, the reported affine dimension
and the increasing, one-based four-subsets with coefficient +1.
Source: https://arxiv.org/pdf/2205.09741v3, pp. 20–22.
"""

import argparse
import json
from itertools import combinations
from pathlib import Path

from sympy import Matrix, zeros

TABLE_10 = """
1 17 1234
2 26 1234 1256
3 27 1234 1256 1278
4 27 1234 1256 3456
5 32 1235 1246 1347
6 33 1235 1246 1347 2348
7 35 1345 1236 1247 1258
8 35 1245 1346 2356 1237
9 33 1234 1567
10 38 1245 1367 1238
11 38 2345 1236 1457
12 38 1345 2346 1256 1237 1248
13 41 1246 1357 1238 1458
14 41 1245 1346 1357 2367
15 41 2345 1246 1357 1238
16 42 1246 1357 1238 1458 1678
17 42 1234 1256 1357 2367 4567
18 42 2345 1246 1357 1238 1458
19 42 1245 1346 1357 2367 1238
20 42 1256 1347 2348
21 50 2345 1347 1567 1268
22 54 2456 2347 1357 1348 1268
23 51 3456 1347 1257 2348 1268
24 51 1356 2456 1347 2348 1278
25 57 2456 2347 1457 1367 1358 1268
26 59 2456 2357 1457 1367 2348 1358 1268
27 42 1345 2346 1257 1268
28 49 2345 1347 1267 1258 1368
29 49 2346 1356 1347 2457 1258
30 56 3456 1247 1357 2358 1268 1368 2368
31 56 1346 2357 1267 1458 2458 1268 1278
32 53 2356 2347 1457 1367 1248 1358
33 50 1356 2456 1347 1257 2348 1268
34 43 1256 3456 1347 2348
35 43 1256 1347 2348 1278
36 46 1256 2347 1357 1348
37 52 2345 1357 1467 1348 1268
38 52 2356 2347 1357 1467 1248
39 55 2456 2347 1357 1467 1348 1268
40 54 2356 1456 2347 1357 1348 1278
41 54 3456 2347 1357 1267 1348 1258
42 55 1456 2347 1267 1358 2358 1268
43 45 2345 1356 1347 1267 1248
44 47 1246 1357 2348 2358
45 50 2345 1456 1347 1267 1258 1368
46 50 2346 1356 1347 2457 1267 1258
47 50 2345 1347 1267 1258 1368 2378
48 50 1236 1456 1347 2457 1258 3458
49 52 2356 1456 2347 1357 1267 1348 1258
50 48 1256 1357 1467 2348
51 56 2456 1357 1467 2348 1268
52 59 3456 2357 1457 1367 2348 1268
53 59 2456 1457 1367 2348 1358 1278
54 54 1356 2457 1267 1348 2348 1258
55 54 2356 1456 2347 1367 1258 1368
56 54 1356 2457 1267 3467 1348 2348
57 54 2346 1257 1367 1358 1468 1478
58 51 2356 1456 1257 1367 2348
59 51 1356 1457 1267 2348 1258
60 53 2356 1456 1357 1267 2348 1258
61 53 1356 2457 1267 1348 2348
62 53 1456 2347 1367 1258 1368
63 57 2356 1457 1367 2348 1358 1268
64 57 2456 2357 1457 1367 2348 1258
65 60 3456 1357 2467 1348 2348 1258 1268
66 60 2356 2347 1457 1458 1368 1468 1278
67 60 2456 2357 1457 1367 2348 1358 1278
68 60 3456 2357 1457 1367 2348 1358 1268
69 60 2456 2357 1467 2348 1358 1268
70 57 2456 1457 1367 2348 1258 1358
71 57 2356 1457 1367 2348 1268 1278
72 49 2346 1456 1357 1267 1248 1258
73 48 2346 1456 1257 1348 1358
74 48 1346 2357 1267 1248 1258
75 58 2456 2357 1457 1367 2348 1258 1358
76 58 2356 1457 1367 2348 1358 1268 1278
77 58 2456 1357 1267 2348 1458 1368 1468
78 58 2356 1457 1367 2467 2348 1268 1278
79 59 2456 2347 1567 1348 1358 1268
80 55 2456 2347 1367 1348 1258 1358
81 55 2346 2357 1457 1358 1268 1278
82 56 2456 2347 1457 1367 1348 1258 1358
83 62 2456 2357 1467 2348 1358 1368 1278
84 62 3456 2357 1467 2348 1358 1458 1268
85 56 2346 2357 1457 1367 1358 1268 1278
86 61 2356 2457 1367 2348 1458 1268 1278
87 61 2456 2357 1467 2348 1358 1268 1368
88 63 3456 2457 2367 1467 2348 1358 1268
89 63 2456 2357 1467 2348 1458 1368 1278
90 47 1356 2456 2347 1257 1248
91 47 2346 1356 1257 1348 1268
92 47 1256 2347 1357 1467 1348
93 48 2345 1356 1457 1267 1348 1258
94 48 2356 1456 2347 1257 1367 1238
"""

ROOT = Path(__file__).resolve().parents[1]
PRIME = 10007
LANE_BITS = 40
PAIRS = list(combinations(range(8), 2))
QUADS = list(combinations(range(8), 4))
QUAD_INDEX = {quad: index for index, quad in enumerate(QUADS)}
MAX_DIMS = [17, 17, 17, 17, 26, 26, 33, 33, 42, 42, 42, 42, 48, 48, 54, 54, 56, 57]


def sign(sequence):
    inversions = sum(x > y for x, y in combinations(sequence, 2))
    return (-1) ** inversions


def wedge_matrix(support):
    """Volume pairing (u, v) ↦ coefficient of u ∧ v ∧ α in e1 ∧ ... ∧ e8."""
    result = zeros(28, 28)
    for i, left in enumerate(PAIRS):
        for j, right in enumerate(PAIRS):
            available = set(range(8)).difference(left, right)
            if len(available) == 4:
                quad = tuple(sorted(available))
                if quad in support:
                    result[i, j] = sign(left + right + quad)
    return result


def action_matrix(support):
    """E_ab off-diagonal, E_aa − E_77 on the diagonal (last column zero)."""
    result = zeros(70, 64)
    for a in range(8):
        for b in range(8):
            column = 8 * a + b
            for quad in support:
                if a == b:
                    result[QUAD_INDEX[quad], column] += int(a in quad) - int(7 in quad)
                elif b in quad and a not in quad:
                    image = tuple(a if x == b else x for x in quad)
                    result[QUAD_INDEX[tuple(sorted(image))], column] += sign(image)
    return result


def sparse_columns(matrix):
    return [[[r, int(value)] for r, value in enumerate(matrix.col(j)) if value]
            for j in range(matrix.cols)]


def pivot_columns(matrix):
    return list(matrix.to_DM().rref()[1])


def kernel_basis(matrix):
    # Choose coordinate variables for which the projection of the integral
    # kernel is unimodular. An identity on the free rows certifies saturation.
    width = matrix.cols
    for stride in range(1, width, 2):
        order = [(stride * j) % width for j in range(width)]
        reduced, pivots = matrix[:, order].to_DM().rref()
        reduced = reduced.to_Matrix()
        if any(value.q != 1 for value in reduced):
            continue
        free = [j for j in range(width) if j not in pivots]
        kernel = zeros(width, len(free))
        for k, j in enumerate(free):
            kernel[order[j], k] = 1
            for i, pivot in enumerate(pivots):
                kernel[order[pivot], k] = -reduced[i, j]
        rows = [order[j] for j in free]
        assert matrix * kernel == zeros(matrix.rows, len(free))
        assert kernel[rows, :] == Matrix.eye(len(free))
        return kernel, rows
    raise ArithmeticError("No integral coordinate projection for the kernel")


def pack(row):
    return sum(int(value) << (LANE_BITS * j) for j, value in enumerate(row))


def minor_certificate(matrix, rows, columns):
    minor = matrix.extract(rows, columns)
    inverse = minor.inv_mod(PRIME)
    words = [pack(inverse.row(i)) for i in range(inverse.rows)]
    products = [sum(int(value % PRIME) * word for value, word in zip(minor.row(i), words))
                for i in range(minor.rows)]
    assert (minor * inverse).applyfunc(lambda x: x % PRIME) == Matrix.eye(len(rows))
    return dict(rows=rows, columns=columns, inverse=[hex(x) for x in words],
                product=[hex(x) for x in products])


def all_orbits():
    orbits = []
    for line in TABLE_10.strip().splitlines():
        label, dimension, *terms = line.split()
        support = [tuple(int(c) - 1 for c in term) for term in terms]
        wedge = wedge_matrix(support)
        action = action_matrix(support)
        cols = pivot_columns(wedge)
        rows = pivot_columns(wedge[:, cols].T)
        kernel, free = kernel_basis(action)
        dim = action.cols - len(free)
        assert dim == int(dimension), (label, dim, dimension)
        assert wedge == wedge.T
        orbits.append(dict(orbit=int(label), terms=terms, coordinates=[QUAD_INDEX[q] for q in support],
                           wedge_rank=len(rows), affine_dimension=dim,
                           wedge=sparse_columns(wedge), action=sparse_columns(action),
                           kernel=sparse_columns(kernel),
                           wedge_minor=minor_certificate(wedge, rows, cols),
                           kernel_minor=minor_certificate(kernel, free, list(range(len(free))))))
    assert [o['orbit'] for o in orbits] == list(range(1, 95))
    maxima = [max(o['affine_dimension'] for o in orbits if o['wedge_rank'] <= k)
              for k in range(6, 24)]
    assert maxima == MAX_DIMS, maxima
    assert [o['orbit'] for o in orbits if o['wedge_rank'] <= 14 and o['affine_dimension'] >= 42] == [17]
    return orbits


def write_json(orbits):
    header = dict(source='https://arxiv.org/pdf/2205.09741v3#page=20', table=10,
                  prime=PRIME, lane_bits=LANE_BITS, coordinate_order='lexicographic, zero-based',
                  matrix_encoding='columns of [zero-based row, integer] pairs; omitted entries are zero',
                  shapes={'wedge': [28, 28], 'action': [70, 64], 'kernel': [64, '64-affine_dimension']},
                  action_columns='8*a+b: E_ab if a!=b, E_aa-E_77 otherwise (zero-based)',
                  max_affine_dimensions_k6_through_23=MAX_DIMS)
    contents = json.dumps(header, indent=2)[:-2] + ',\n  "orbits": [\n'
    contents += ',\n'.join('    ' + json.dumps(orbit, separators=(',', ':')) for orbit in orbits)
    path = ROOT / 'data/stage5_z412_antonyan_certs.json'
    contents += '\n  ]\n}\n'
    if not path.exists() or path.read_text() != contents:
        path.write_text(contents)


def bit_fields(values, bits):
    assert all(0 <= int(x) < 1 << bits for x in values)
    return hex(sum(int(x) << (bits * i) for i, x in enumerate(values)))


def lean_list(values):
    return '[' + ','.join(map(str, values)) + ']'


def lean_array(values):
    return '#' + lean_list(values)


def signed_column(entries):
    positive = [i for i, x in entries if x > 0 for _ in range(x)]
    negative = [i for i, x in entries if x < 0 for _ in range(-x)]
    return '⟨' + lean_list(positive) + ',' + lean_list(negative) + '⟩'


def byte(target, coefficient):
    return 0 if not coefficient else 1 + target + (128 if coefficient < 0 else 0)


def basis_tables():
    wedges = []
    for left in PAIRS:
        row = []
        for right in PAIRS:
            rest = tuple(sorted(set(range(8)).difference(left, right)))
            row.append(byte(QUAD_INDEX[rest], sign(left + right + rest)) if len(rest) == 4 else 0)
        wedges.append(bit_fields(row, 8))
    actions = [[] for _ in range(64)]
    for quad in QUADS:
        for j, col in enumerate(sparse_columns(action_matrix([quad]))):
            actions[j].append(byte(*col[0]) if col else 0)
    rows, cols = [], []
    for quad in QUADS:
        complement = set(range(8)).difference(quad)
        pairs = [p for p in PAIRS if set(p) <= complement]
        rows.append(bit_fields([PAIRS.index(p) for p in pairs], 5))
        cols.append(bit_fields([PAIRS.index(tuple(sorted(complement.difference(p)))) for p in pairs], 5))
    tables = dict(wedgeWords=wedges, actionWords=[bit_fields(row, 8) for row in actions],
                  complementaryRows=rows, complementaryCols=cols)
    return '\n\n'.join('private def ' + key + ' : ℕ → ℕ :=\n  lookupTable%[' + ',\n    '.join(words) + ']'
                       for key, words in tables.items())


def orbit_tables(orbits):
    declarations = []
    for orbit in orbits:
        w, k = orbit['wedge_minor'], orbit['kernel_minor']
        # Code 0 leaves the row out, code j+1 selects the j-th free coordinate.
        projection = [0] * 64
        for j, row in enumerate(k['rows']):
            projection[row] = j + 1
        fields = [lean_list(orbit['coordinates']), hex(sum(1 << q for q in orbit['coordinates'])),
                  str(orbit['wedge_rank']), str(orbit['affine_dimension']),
                  bit_fields(w['rows'], 5), bit_fields(w['columns'], 5),
                  lean_array(w['inverse']), lean_array(w['product']),
                  lean_array(signed_column(col) for col in orbit['kernel']),
                  bit_fields(k['rows'], 6), bit_fields(projection, 7)]
        declarations.append('private def orbit' + str(orbit['orbit']) + ' : OrbitData :=\n  ⟨'
                            + ',\n   '.join(fields) + '⟩')
    return '\n\n'.join(declarations)


def orbit_checks(orbits, block):
    names = [f"orbit{o['orbit']}" for o in orbits]
    checks = [f'private theorem {name}_checked : orbitOK {name} = true := by decide +kernel'
              for name in names]
    # Store the proof beside the data, so lookup never compares distinct
    # certificate propositions by normalizing both large computations.
    entries = ',\n    '.join(f'⟨{name}, {name}_checked⟩' for name in names)
    checks.append(f'private def block{block} : ℕ → CheckedOrbit :=\n  lookupTable%[{entries}]')
    return '\n\n'.join(checks)


def orbit17_tables(orbit):
    """Opposite inequalities for the unique boundary case, including its wedge kernel."""
    support = [QUADS[q] for q in orbit['coordinates']]
    kernel, free = kernel_basis(wedge_matrix(support))
    action = action_matrix(support)
    cols = pivot_columns(action)
    rows = pivot_columns(action[:, cols].T)
    minor = minor_certificate(action, rows, cols)
    columns = lean_array(signed_column(col) for col in sparse_columns(kernel))
    return '\n\n'.join([
        f'private def wedgeKernel17 : Array (SignedColumn 28) :=\n  {columns}',
        f'private def wedgeFree17 : ℕ := {bit_fields(free, 5)}',
        f'private def actionRows17 : ℕ := {bit_fields(rows, 7)}',
        f'private def actionCols17 : ℕ := {bit_fields(cols, 6)}',
        'private def actionInverse17 : Array ℕ :=\n  #[' + ',\n    '.join(minor['inverse']) + ']',
        'private def actionProduct17 : Array ℕ :=\n  #[' + ',\n    '.join(minor['product']) + ']',
    ])


def update_sections(path, sections):
    source = path.read_text()
    for label, table in sections:
        begin, end = '/- Begin ' + label + ' -/', '/- End ' + label + ' -/'
        prefix, tail = source.split(begin)
        _, suffix = tail.split(end)
        source = prefix + begin + '\n' + table + '\n' + end + suffix
    if path.read_text() != source:
        path.write_text(source)


def update_lean(orbits):
    for block, group in [('A', orbits[:47]), ('B', orbits[47:])]:
        path = ROOT / f'CCZ412NilpotentOrbits{block}.lean'
        sections = [('orbit data', orbit_tables(group)), ('orbit checks', orbit_checks(group, block))]
        if block == 'A':
            sections.insert(0, ('coordinate tables', basis_tables()))
        update_sections(path, sections)
    update_sections(ROOT / 'CCZ412NilpotentOrbits.lean', [('orbit 17', orbit17_tables(orbits[16]))])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json-only', action='store_true')
    options = parser.parse_args()
    orbits = all_orbits()
    write_json(orbits)
    if not options.json_only:
        update_lean(orbits)
    print(f'{len(orbits)} representatives; 94 wedge minors and 94 independent kernel bases verified')
