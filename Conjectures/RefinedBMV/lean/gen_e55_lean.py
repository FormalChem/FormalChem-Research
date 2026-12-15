"""Regenerate the marked data region of the adjacent Lean source.

Polynomials are integer coefficient lists in ascending powers of the local
interval variable. For each block, rational LDLᵀ gives positive rank-one
weights. Apply those factors to the supplied polynomial features, make the
resulting vectors primitive over the integers, and clear the weight
denominators. Lean checks the resulting Gram identity coefficient by
coefficient, then independently checks the cyclic identities of the box.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / 'frontier_beyond'), str(ROOT / 'kernel_general')]
from e55_three_spectrum import PATHS, bernstein_targets, paths_for
from endpoint_kernel_search import basis_functions
from polynomial_gram import exact_blocks


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def add(p, q):
    out = [0] * max(len(p), len(q))
    for poly in [p, q]:
        for i, x in enumerate(poly):
            out[i] += x
    return trim(out)


def scale(a, p):
    return trim([a*x for x in p])


def mul(p, q):
    result = [0] * (len(p)+len(q))
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i+j] += x*y
    return trim(result)


def bern(a, b, w):
    return [0]*a + [w*comb(b, i)*(-1)**i for i in range(b+1)]


def block_inputs(box):
    degree = box["degree"]
    left, right = map(Q, box["interval"])
    if "endpoint" in box:
        bases = [basis_functions(c, box["endpoint"], degree, box["order"], w, Q(box["width"]),
                                 box["tensor"], box.get("independent", False),
                                 box.get("reduced", False), box.get("refined", False))
                 for c in range(3) for w in (1, 0)]
        matrices = exact_blocks(list(map(Q, box["exact"])), list(map(len, bases)))
        for i, (basis, matrix) in enumerate(zip(bases, matrices)):
            vectors = []
            for feature in basis:
                vec = [[] for _ in PATHS]
                for paths, a, b, d, coefficient in feature:
                    for path in paths:
                        j = PATHS.index(path)
                        vec[j] = add(vec[j], bern(a+b, d, coefficient))
                vectors.append(vec)
            yield i//2, (1, 0) if i%2 == 0 else (0, 1), matrix, vectors
    else:
        assert box["endpoint_separator"] is None
        for i, (entry, target) in enumerate(zip(box["sectors"]["all"],
                bernstein_targets(degree, left, right, None, "all"))):
            paths = paths_for(target, None, "all")
            matrices = exact_blocks(list(map(Q, entry)), list(map(len, paths)))
            for c, (basis, matrix) in enumerate(zip(paths, matrices)):
                vectors = [[[int(p == q)] for q in PATHS] for p in basis]
                # Bernstein binomial is included in the positive matrix.
                matrix = [[v*comb(degree, i) for v in row] for row in matrix]
                yield c, (i, degree-i), matrix, vectors


def factor(matrix, vectors):
    """Exact symmetric elimination, pushing L columns into the polynomial basis."""
    rows = []
    for i in range(len(matrix)):
        pivot = matrix[i][i]
        assert pivot > 0
        polynomials = []
        for p in range(9):
            value = []
            for j in range(i, len(matrix)):
                value = add(value, scale(matrix[j][i]/pivot, vectors[j][p]))
            polynomials.append(value)
        denominator = lcm(*(Q(x).denominator for poly in polynomials for x in poly))
        numerators = [[int(x*denominator) for x in poly] for poly in polynomials]
        common = gcd(*(abs(x) for poly in numerators for x in poly))
        if common:
            rows.append((pivot * Q(common, denominator)**2,
                         [[x//common for x in poly] for poly in numerators]))
        for j in range(i+1, len(matrix)):
            for k in range(i+1, len(matrix)):
                matrix[j][k] -= matrix[j][i]*matrix[i][k]/pivot
    return rows


def certificates():
    boxes = json.loads((ROOT/'frontier_beyond/e55_certificate.json').read_text())
    for box in boxes:
        blocks = []
        for center, weight, matrix, vectors in block_inputs(box):
            rows = factor(matrix, vectors)
            div = lcm(*(w.denominator for w, _ in rows))
            integral = [(int(w*div), vec) for w, vec in rows]
            table = []
            for p, q in product(range(9), repeat=2):
                value = []
                for w, vec in integral:
                    value = add(value, scale(w, mul(vec[p], vec[q])))
                table.append([Q(x, div) for x in value])
            blocks.append((center, weight, div, integral, table))
        yield box, blocks

def ints(xs):
    return '[' + ','.join(map(str, xs)) + ']'


def array(xs):
    return '#[' + ','.join(ints(poly) for poly in xs) + ']'


def balanced(op, parts):
    if len(parts) == 1:
        return parts[0]
    middle = len(parts)//2
    return f"({op} {balanced(op, parts[:middle])} {balanced(op, parts[middle:])})"


def render():
    output = []
    emit = output.append
    for box, blocks in certificates():
        k = box['degree']
        left, right = map(Q, box['interval'])
        end = box.get('endpoint')
        # The three eigenvalue offsets are 0, 8*t and 8.
        coordinate = [0, 1] if end == 0 else [8, -1] if end == 1 else [1, 6]
        tag = f"b{k}{'L' if end == 0 else 'R' if end == 1 else 'M'}"
        denominator = lcm(*(x.denominator for *_, table in blocks for poly in table for x in poly))
        functions, proofs = [], []
        for n, (c, (a,b), div, rows, table) in enumerate(blocks):
            name = f'{tag}_{n}'
            # Homogeneity contributes 8**k when all offsets are scaled by 8.
            scaled = denominator * 8**k
            data = ',\n  '.join(f'({w},{array(v)})' for w, v in rows)
            emit(f'private def {name}rows : List Row := [\n  {data}]')
            mat = array([[int(x*scaled) for x in poly] for poly in table])
            emit(f'private def {name}tab : Array Coeffs := {mat}')
            emit(f'private theorem {name}check : ∀ p q : Fin 9,\n'
                 f'    ((gram p q {name}rows).timesInt {scaled}).agrees '
                 f'((table {name}tab p q).timesInt {div}) = true := by decide +kernel')
            weight = ints(bern(a,b,1))
            emit(f'private def {name} : PK := mulK {weight} (centered {c} (table {name}tab))')
            emit(f'private theorem {name}pos (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1) : '
                 f'Positive (evalK r {name}) := by\n'
                 f'  apply mulK_pos (w := {weight})\n'
                 f'  · have he : Coeffs.ev r {weight} = r^{a} * (1-r)^{b} := by simp only [Coeffs.ev]; ring\n'
                 f'    rw [he]; exact mul_nonneg (pow_nonneg hr _) (pow_nonneg (sub_nonneg.mpr hs) _)\n'
                 f'  · exact table_pos {c} r _ _ {scaled} {div} (by decide) {name}check')
            functions.append(name)
            proofs.append(f'({name}pos r hr hs)')
        emit(f'private def {tag} : PK := {balanced("addK", functions)}')
        emit(f'private theorem {tag}check : ∀ i j u v w, (cycP {tag} i j u v w).agrees\n'
             f'    (boxTarget {k} {ints(coordinate)} {denominator} i j u v w) = true := by decide +kernel')
        emit(f'private theorem {tag}rep (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1) :\n'
             f'    Represents {k} (fun z => Coeffs.ev r (![[], {ints(coordinate)}, [8]] z)) :=\n'
             f'  box_rep _ _ _ (by decide) _ {tag}check r {balanced("addK_pos", proofs)}')
    return '\n\n'.join(output)


START = '-- BEGIN generated exact certificates'
END = '-- END generated exact certificates'

if __name__ == '__main__':
    path = HERE/'E55ThreeSpectrum.lean'
    source = path.read_text()
    before, rest = source.split(START)
    _, after = rest.split(END)
    path.write_text(before + START + '\n' + render() + '\n' + END + after)
