"""Find and replay a rational dihedral half-path Gram certificate for the wide grid."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys
from math import sqrt

import clarabel
import numpy as np
from scipy import sparse

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'general_m_frontier'))
import gauge
import replay


def solve():
    roots = [Q(6+i, 6) for i in range(5)]
    blocks, words, eqs = gauge.model(4, 5)
    target = [4*gauge.weight(tuple(roots[i] for i in w), 24, 4) for w, _ in eqs]
    row_of = {i: j for j, (_, counts) in enumerate(eqs) for i in counts}
    nvar = len(words)
    scales = np.zeros(nvar)
    shape = len(eqs) + nvar, nvar + 1
    matrix = sparse.lil_matrix(shape)
    rhs = np.zeros(shape[0])
    rhs[:len(eqs)] = 1
    pos = len(eqs)
    cones = [clarabel.ZeroConeT(len(eqs))]
    for block in blocks:
        diagonal = np.sqrt([float(target[row_of[i]])/4 for i in block.diagonal()])
        scales[block] = np.outer(diagonal, diagonal)
        for j in range(len(block)):
            for i in range(j+1):
                matrix[pos, block[i,j]] = -1 if i == j else -sqrt(2)
                if i == j:
                    matrix[pos,-1] = 1
                pos += 1
        cones.append(clarabel.PSDTriangleConeT(len(block)))
    for row, (_, counts) in enumerate(eqs):
        for idx, count in counts.items():
            matrix[row,idx] = count*scales[idx]/float(target[row])
    cost = np.zeros(nvar+1)
    cost[-1] = -1
    settings = clarabel.DefaultSettings()
    settings.max_threads = 1
    settings.verbose = False
    settings.tol_feas = settings.tol_gap_abs = settings.tol_gap_rel = 1e-10
    solution = clarabel.DefaultSolver(sparse.csc_matrix((nvar+1, nvar+1)), cost,
                                      matrix.tocsc(), rhs, cones, settings).solve()
    print(json.dumps(dict(solver=str(solution.status), steps=solution.iterations,
                          margin=solution.x[-1])), flush=True)
    grams = [Q(format(float(v*s), '.16g')) for v,s in zip(solution.x, scales)]
    for row, (_, counts) in enumerate(eqs):
        pivot = max(counts, key=lambda i: counts[i]*scales[i])
        residual = target[row] - sum(c*grams[i] for i,c in counts.items())
        grams[pivot] += residual/counts[pivot]
    pivots = []
    for b in blocks:
        p = gauge.ldl([[grams[i] for i in row] for row in b])
        if p is None:
            raise ArithmeticError("affine-rounded candidate is not positive definite")
        pivots.extend(p)
    certificate = dict(n=24, m=4, roots=list(map(str,roots)), grams_packed=list(map(str,grams)),
                       minimum_ldl_pivot=str(min(pivots)))
    verification = replay.check(certificate, True)
    print(json.dumps(dict(certificate=certificate, replay=verification)))


if __name__ == '__main__':
    solve()
