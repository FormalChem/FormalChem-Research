"""Regenerate the integer data checked by CCZ412NullconeCerts.lean.

All characteristics below are 4h. Each minor uses the original Table 10
coordinates, with an extra row pairing against 4h for the 29 exclusions.
The stage 5 routines supply the basis order, signs and mod-10007 packing.
"""
from collections import Counter
from itertools import product
from math import lcm
from pathlib import Path
from random import Random
from sympy import Matrix, zeros
from stage5_z412_antonyan_certs import (QUADS, QUAD_INDEX, TABLE_10, action_matrix,
                                        minor_certificate, pivot_columns)

ROOT = Path(__file__).resolve().parents[1]
I = range(8)
J = range(7)
PAIRS = list(product(I, repeat=2))
COW = ((3, -1, -1, -1, -1, -1, -1, 3),
       (2, 2, -2, -2, -2, -2, -2, 6),
       (1, 1, 1, -3, -3, -3, -3, 9),
       (0, 0, 0, 0, -4, -4, -4, 12),
       (0, 0, 0, 0, 0, -4, -4, 8),
       (0, 0, 0, 0, 0, 0, -4, 4),
       (-1, -1, -1, -1, -1, -1, -1, 7))
ROOTS = [tuple(2 * ((i == j) - (i == j + 1)) for i in I) for j in range(6)]
ROOTS.append((-1, -1, -1, -1, 1, 1, 1, 1))


def pack(xs, width=12):
    value = 0
    for i, x in enumerate(xs):
        assert 0 <= x < 1 << width
        value += int(x) << (width * i)
    return value


def word(h):
    assert max(map(abs, h)) < 256
    return pack(x + 256 for x in h)


def cosets():
    # Rows are coordinates on the coweight basis, sorted in the dominant chamber.
    base = tuple(zip(*COW))
    cartan = [[sum(x*y for x, y in zip(a, b)) // 4 for a in ROOTS] for b in ROOTS]
    states, steps = [base], []
    for rows in states:
        for j in J:
            moved = [r[:j] + (r[j] - sum(r[k]*cartan[j][k] for k in J),) + r[j+1:]
                     for r in rows]
            target = tuple(sorted(moved, reverse=True))
            assert all(x >= y for a, b in zip(target, target[1:]) for x, y in zip(a, b))
            if target not in states:
                states.append(target)
            steps.append(states.index(target) + 128 * pack((target.index(r) for r in moved), 3))
    assert len(states) == 73
    return states, steps


def image(rows, d):
    return tuple(sum(a*b for a, b in zip(r, d)) for r in rows)


def weight2(h):
    return [q for q, s in enumerate(QUADS) if sum(h[i] for i in s) == 8]


def obstruction(h, graded):
    # Zero denotes a survivor, later replaced by an index. Small codes give
    # a failing weight and direction. Larger codes pack a trace witness.
    c0 = Counter(h[i] - h[j] for i, j in PAIRS)
    c0[0] -= 1
    c1 = Counter(sum(h[i] for i in s) for s in QUADS)
    for k in range(40):
        a, b = 4*k, 4*k + 8
        if graded:
            if c0[a] < c1[b]:
                return 128 + k
            if c1[a] < c0[b]:
                return 192 + k
        elif c0[a] + c1[a] < c0[b] + c1[b]:
            return 131 + k
    equations = [[1]*8] + [[int(i in QUADS[q]) for i in I] for q in weight2(h)]
    if not graded:
        equations += [[int(i == a)-int(i == b) for i in I]
                      for a, b in PAIRS if h[a] - h[b] == 8]
    for v in Matrix(equations).nullspace():
        if v.dot(h):
            scale = lcm(*(x.q for x in v))
            return word([int(scale*x) for x in v])
    return 0


def minor(h, supp=None):
    # Only the augmented cases need a search for a vector in the open orbit.
    # A nonzero residue of a square minor suffices over the complex numbers.
    rows = weight2(h)
    cols = [8*a + b for a, b in PAIRS if h[a] == h[b]]
    rng = Random(word(h))
    for _ in range(32):
        terms = supp if supp is not None else {q: rng.randrange(1, 16) for q in rows}
        if not terms.keys() <= set(rows):
            return None
        mat = sum((x*action_matrix({QUADS[q]}) for q, x in terms.items()), zeros(70, 64))
        mat = mat.extract(rows, cols)
        if supp is None:
            mat = mat.col_join(Matrix([[h[c//8]-h[7] if c % 9 == 0 else 0 for c in cols]]))
        piv = pivot_columns(mat)
        if len(piv) == mat.rows:
            proof = minor_certificate(mat, list(range(mat.rows)), piv)
            return (pack((terms.get(q, 0) for q in range(70)), 4), pack(rows, 7),
                    pack((cols[j] for j in piv), 6), proof)
        if supp is not None:
            return None
    raise ArithmeticError(h)


def final_cases(survivors):
    remaining = list(survivors)
    cases = []
    for row in TABLE_10.strip().splitlines():
        index, _, *terms = row.split()
        supp = {QUAD_INDEX[tuple(int(x)-1 for x in s)]: 1 for s in terms}
        for h in remaining:
            cert = minor(h, supp)
            if cert is not None:
                # Orthogonality rules out a spurious match in the open locus.
                if minor_trace_vanishes(h, supp):
                    cases.append((h, cert))
                    remaining.remove(h)
                    break
        else:
            raise ArithmeticError(index)
    for h in remaining:
        cases.append((h, minor(h)))
    return cases


def minor_trace_vanishes(h, supp):
    cols = [8*a + b for a, b in PAIRS if h[a] == h[b]]
    mat = action_matrix({QUADS[q] for q in supp}).extract(weight2(h), cols)
    return len(pivot_columns(mat.col_join(
        Matrix([[h[c//8]-h[7] if c % 9 == 0 else 0 for c in cols]])))) == mat.rows


def lookup(name, data):
    return 'def ' + name + ' : ℕ → ℕ :=\n  lookupTable%[' + ',\n    '.join(data) + ']\n'


def table(name, values, bits=96, size=32):
    words = [hex(pack(values[i:i+size], bits)) for i in range(0, len(values), size)]
    return lookup(name+'Block', words) + (
        f'def {name} (i : ℕ) := Nat.mod (Nat.shiftRight ({name}Block (Nat.div i {size})) '
        f'(Nat.mul {bits} (Nat.mod i {size}))) {1 << bits}\n')


def generate():
    states, steps = cosets()
    data = [table('transition', steps, 32), table('columns',
            [pack(x + 16 for x in col) for r in states for col in zip(*r)])]
    for name, sets in [('left', [(a,) for a, b in PAIRS]),
                       ('right', [(b,) for a, b in PAIRS]), ('quad', QUADS)]:
        data.append(lookup(name+'Bits', [hex(pack(int(i in s) for s in sets)) for i in I]))
    diagrams = [tuple(n//3**i % 3 for i in J) for n in range(2187)]
    first = [obstruction(image(states[0], d), False) for d in diagrams]
    good = [n for n in range(1, len(first)) if first[n] == 0]
    images = [[image(m, diagrams[n]) for m in states[1:]] for n in good]
    candidates = sorted(set(h for orbit in images for h in orbit), key=word)
    indices = {h:i for i, h in enumerate(candidates)}
    third = [obstruction(h, True) for h in candidates]
    survivors = [h for h, v in zip(candidates, third) if v == 0]
    stats = (sum(x >= 256 for x in first), len(good), len(candidates),
             sum(x >= 256 for x in third), len(survivors))
    print('Dominant trace exclusions, seeds, candidates, graded trace exclusions, survivors', stats)
    assert stats == (142, 131, 2711, 257, 123)
    cases = final_cases(survivors)
    print('Verified 94 representatives and 29 augmented minors, largest order',
          max(len(c[-1]['inverse']) for h, c in cases))
    for i, (h, _) in enumerate(cases):
        third[indices[h]] = i
    for i, n in enumerate(good):
        first[n] = i
    data.extend([table('firstCode', first), table('s8CandTable', list(map(word, candidates))),
                 table('candidateIndex', [indices[h] for orbit in images for h in orbit], 12, 72),
                 table('thirdCode', third), table('finalWord', [word(h) for h, _ in cases])])
    certs = []
    for _, (support, rows, cols, proof) in cases:
        inv = '#[' + ', '.join(proof['inverse']) + ']'
        prod = '#[' + ', '.join(proof['product']) + ']'
        certs.append(f'⟨{len(proof["inverse"])}, {hex(support)}, {hex(rows)}, {hex(cols)},\n'
                     f'    {inv},\n    {prod}⟩')
    data.append('def minorData : ℕ → Minor :=\n  lookupTable%[' + ',\n  '.join(certs) + ']')
    return '\n'.join(data)


if __name__ == '__main__':
    target = ROOT / 'CCZ412NullconeCerts.lean'
    left, right = '/- Begin integer tables -/', '/- End integer tables -/'
    body = generate()
    src = target.read_text()
    start, tail = src.split(left)
    _, end = tail.split(right)
    new = start + left + '\n' + body + '\n' + right + end
    if new != src:
        target.write_text(new)
