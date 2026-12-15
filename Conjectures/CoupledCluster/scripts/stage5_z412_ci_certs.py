"""Reproduce the two data blocks of CCZ412CompleteIntersection.lean on stdout."""

import json
from itertools import combinations_with_replacement, product

from sympy import Matrix, zeros

from stage5_z412_antonyan_certs import (
    ROOT, QUADS, QUAD_INDEX, kernel_basis, minor_certificate,
    pivot_columns, signed_column, sparse_columns, wedge_matrix,
)


def cartan():
    # One-based indices, first term of each complementary pair.
    planes = [tuple(int(x) - 1 for x in s) for s in
              ('1234', '1256', '1278', '1357', '1368', '1458', '1467')]
    pairs = [(p, tuple(sorted(set(range(8)) - set(p)))) for p in planes]
    matrices = [wedge_matrix(p) for p in pairs]
    vectors, forms = [], []
    for i in range(7):
        block = [i] + [j for j in range(7, 28) if any(w[i, j] for w in matrices)]
        assert len(block) == 4
        for signs in product([1, -1], repeat=3):
            u = zeros(28, 1)
            for j, sign in zip(block, (1, *signs)):
                u[j] = sign
            eigen = [(w*u)[i] for w in matrices]
            if all(w*u == a*u for w, a in zip(matrices, eigen)):
                vectors.append(u)
                forms.append(eigen)
    change = Matrix.hstack(*vectors)
    gram = Matrix(forms) * Matrix(forms).T
    assert change.T * change == 4 * Matrix.eye(28)
    assert gram.multiply_elementwise(gram) == 8 * Matrix.eye(28) + Matrix.ones(28)
    print('private def firstQuad : Fin 7 → Fin 70 :=\n  !' +
          str([QUAD_INDEX[p] for p in planes]) + '\n')
    print('private def eigenColumn : ℕ → SignedColumn 28 :=\n  lookupTable%[' +
          ',\n    '.join(signed_column(c) for c in sparse_columns(change)) + ']\n')
    print('def cartanCoefficients : Matrix (Fin 28) (Fin 7) ℤ :=\n  !![' +
          ';\n    '.join(', '.join(map(str, row)) for row in forms) + ']\n')


def tangent():
    data = json.loads((ROOT / 'data/stage5_z412_antonyan_certs.json').read_text())
    orbit = data['orbits'][16]
    assert orbit['orbit'] == 17
    kernel, _ = kernel_basis(wedge_matrix([QUADS[i] for i in orbit['coordinates']]))
    assert sparse_columns(wedge_matrix([QUADS[i] for i in orbit['coordinates']])) == orbit['wedge']
    constraints = [kernel.T * wedge_matrix([q]) * kernel for q in QUADS]
    pairs = list(combinations_with_replacement(range(14), 2))
    matrix = Matrix([[c[i, j] for c in constraints] for i, j in pairs])
    rows = pivot_columns(matrix.T)
    cols = pivot_columns(matrix[rows, :])
    assert len(rows) == len(cols) == 28
    cert = minor_certificate(matrix, rows, cols)
    print('private def kernelColumn : ℕ → SignedColumn 28 :=\n  lookupTable%[' +
          ',\n    '.join(signed_column(c) for c in sparse_columns(kernel)) + ']\n')
    print('def orbit17TangentPairs (a : Fin 28) : Fin 14 × Fin 14 :=\n  (lookupTable%[' +
          ', '.join(str(pairs[r]) for r in rows) + ']) a.val\n')
    print('private def tangentCol : ℕ → Fin 70 :=\n  lookupTable%' + str(cols) + '\n')
    for k in ('inverse', 'product'):
        print(f'private def tangent{k.title()} : Array ℕ :=\n  #[' +
              ',\n    '.join(cert[k]) + ']\n')


if __name__ == '__main__':
    cartan()
    tangent()
