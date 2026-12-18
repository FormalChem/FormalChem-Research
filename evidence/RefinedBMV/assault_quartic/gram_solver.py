from itertools import combinations_with_replacement

import clarabel
import numpy as np
from scipy import linalg, sparse


def solve(sizes, equations, max_iterations, *, tolerance=1e-10, objective="margin"):
    equations = np.array(equations, dtype=float)
    matrix, rhs = equations[:, :-1], equations[:, -1]
    scale = np.maximum(np.max(abs(matrix), axis=1), abs(rhs))
    matrix, rhs = matrix/scale[:, None], rhs/scale
    _, triangular, order = linalg.qr(matrix.T, mode="economic", pivoting=True)
    diagonal = abs(triangular.diagonal())
    rank = int(sum(diagonal > 1e-12*diagonal[0]))
    active = order[:rank]
    matrix_active, rhs_active = matrix[active], rhs[active]
    width = matrix.shape[1]
    linear = sparse.hstack((sparse.csc_matrix(matrix_active), sparse.csc_matrix((rank, 1))))
    cones = [clarabel.ZeroConeT(rank)]
    entries = []
    col, row = 0, 0
    for size in sizes:
        cones.append(clarabel.PSDTriangleConeT(size))
        index = {pair: j+col for j, pair in enumerate(combinations_with_replacement(range(size), 2))}
        for j in range(size):
            for i in range(j+1):
                entries.append((row, index[i, j], -1 if i == j else -np.sqrt(2)))
                if i == j:
                    entries.append((row, width, 1))
                row += 1
        col += len(index)
    cones.append(clarabel.NonnegativeConeT(1))
    entries.append((row, width, 1))
    ri, ci, dat = zip(*entries)
    positive = sparse.csc_matrix((dat, (ri, ci)), shape=(row+1, width+1))
    lhs = sparse.vstack((linear, positive), format="csc")
    target = np.r_[rhs_active, np.zeros(row), 1.0]
    settings = clarabel.DefaultSettings()
    settings.max_threads = 1
    settings.max_iter = max_iterations
    settings.verbose = False
    settings.tol_gap_abs = tolerance
    settings.tol_gap_rel = tolerance
    settings.tol_feas = tolerance
    settings.tol_infeas_abs = tolerance
    settings.tol_infeas_rel = tolerance
    settings.chordal_decomposition_enable = False
    cost = np.zeros(width+1)
    quadratic = sparse.csc_matrix((width+1, width+1))
    if objective == "margin":
        cost[-1] = -1
    elif objective == "center":
        cost[-1] = -1e8
        quadratic = sparse.diags(np.r_[np.ones(width), 0.0], format="csc")
    else:
        raise ValueError(objective)
    result = clarabel.DefaultSolver(quadratic, cost, lhs, target, cones, settings).solve()
    point = np.array(result.x[:-1])
    dual = np.zeros(len(equations))
    dual[active] = np.array(result.z[:rank])/scale[active]
    return point, dual, {"status": str(result.status), "iterations": result.iterations,
                         "rank": rank, "scaled_minimum_eigenvalue": result.x[-1],
                         "scaled_residual": float(max(abs(matrix@point-rhs)))}
