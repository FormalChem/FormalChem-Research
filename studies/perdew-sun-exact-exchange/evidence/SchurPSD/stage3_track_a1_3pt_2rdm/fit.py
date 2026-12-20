"""Finite LP with spectral separation. Pair energies are the first n variables."""
import numpy as np
from scipy.optimize._highspy._core import _Highs
from scipy.sparse import csr_matrix, kron

from schur import M1, Schur, Spectrum, cartesian


def high_ok(value):
    if int(value) < 0:
        raise RuntimeError(str(value))


class Model:
    def __init__(self, scale):
        m = _Highs()
        for name, value in [("output_flag", False), ("threads", 1),
                            ("primal_feasibility_tolerance", 2.e-9),
                            ("dual_feasibility_tolerance", 1.e-9),
                            ("small_matrix_value", 1.e-12),
                            ("solver", "simplex"), ("parallel", "off")]:
            high_ok(m.setOptionValue(name, value))
        self.m = m
        self.n = len(scale)
        self.scale = scale
        self.extend(-scale, np.zeros_like(scale))

    def extend(self, cost, lo):
        n = len(cost)
        high_ok(self.m.addCols(n, cost, lo, np.full(n, np.inf), 0,
                               np.zeros(n+1, np.int32), np.zeros(0, np.int32), np.zeros(0)))

    def add(self, A, b, eq=False):
        """A @ physical_variable <= b or = b. HiGHS sees scaled columns."""
        A = csr_matrix(A, copy=True)
        ii = A.indices < self.n
        A.data[ii] *= self.scale[A.indices[ii]]
        low = b if eq else np.full(len(b), -np.inf)
        first = self.m.getNumRow()
        high_ok(self.m.addRows(len(b), low, b, A.nnz, A.indptr, A.indices, A.data))
        return slice(first, first+len(b))

    def solve(self):
        high_ok(self.m.run())
        if self.m.modelStatusToString(self.m.getModelStatus()) != "Optimal":
            raise RuntimeError(self.m.modelStatusToString(self.m.getModelStatus()))
        r = self.m.getSolution()
        x = np.array(r.col_value)
        x[:self.n] *= self.scale
        self.x = x
        self.e = x[:self.n]
        self.dual = -np.array(r.row_dual)
        self.value = float(self.e.sum())
        info = self.m.getInfo()
        self.errors = dict(primal=info.max_primal_infeasibility, dual=info.max_dual_infeasibility)
        return self.value


def setup(n, endpoint=True):
    z = np.load(M1 / "mellin_mod_converged.npz")
    schur = Schur()
    tt = z["theta_grid"]
    uu = np.unique(np.r_[schur.k, z["u_grid"]])
    if not endpoint:
        uu = uu[1:]
    t, u = cartesian(tt, uu)
    spec = Spectrum(t, u, n)
    if spec.project is not None:
        V = csr_matrix(spec.project)
        spec.compact = (spec.x @ kron(V, V, format="csr")).toarray()
    A = schur.rows(t, u)
    m = Model(t**2)
    # The first hat budgets are about 2e-8. Rescale both sides of these
    # constraints for the simplex basis, then unscale their prices in record.
    m.basal_scale = np.ones(len(A))
    if endpoint:
        m.basal_scale[1:10] = 100
    m.add(A[:1], schur.cost[:1], eq=True)
    m.add(A[1:]*m.basal_scale[1:, None], schur.cost[1:]*m.basal_scale[1:])
    basal = slice(0, len(A))
    return m, t, u, schur, spec, A, basal


def archived_basis(spec, t, u):
    """Recompute the entire 513-vector eigensystem, including the contact.
    All of its Rayleigh tests are kept, including initially positive modes.
    They are not equivalent to testing every mixture in 513 dimensions.
    """
    from schur import atoms
    th, r, e, _ = atoms()
    z = np.zeros(len(t))
    sites = {(x, y): i for i, (x, y) in enumerate(zip(t, u))}
    for x, y, energy in zip(th, r, e):
        z[sites[x, y]] += energy
    H = spec.matrix(z)
    w, v = np.linalg.eigh(H)
    print("archive", w[0], sum(w < -1.e-10), flush=True)
    assert abs(v[:, 0] @ spec.ref) > 1-1e-9
    # Only the radial shift diagonals touched by the common grid are needed.
    used = np.unique(spec.x.indices)
    i, j = divmod(used, len(v))
    x = spec.x[:, used]
    A = np.empty((len(w), len(t)))
    for first in range(0, len(w), 32):
        s = slice(first, first+32)
        A[s] = -(x @ (v[i, s]*v[j, s])).T
    b = v[0]**2
    assert np.max(abs(b-A@z-w)) < 1e-10
    return A, b, v.T


def separate(m, spec, archive, maxiter=275, tol=5e-8, refine=0):
    """Joint oracle for the full finite matrix and all archive eigenrays."""
    hist, rays = [], []
    n = spec.project.shape[1]
    AA, bb, VV = archive
    for it in range(maxiter+1):
        m.solve()
        H = (m.e @ spec.compact).reshape(n, n)
        H = (H+H.T)/2
        H[0, 0] += 1
        eig, V = np.linalg.eigh(H)
        residual = bb-AA@m.e
        hist.append([m.value, float(eig[0]), float(min(residual))])
        done = (it >= refine and eig[0] >= -tol and min(residual) >= -tol) or it == maxiter
        if it == 0 or it % 25 == 0 or done:
            print("spectrum", n, it, *hist[-1], m.m.getNumRow(), flush=True)
        if done:
            break
        if it < refine:
            ew, ev = np.linalg.eigh(spec.matrix(m.e))
            hist[-1].append(float(ew[0]))
            modes = ev[:, ew < -tol][:, :4].T
            if len(modes):
                cut = m.add(*spec.rays(modes))
                rays.append((cut, modes))
        U = V[:, eig < -tol].T
        if len(U):
            P = spec.lift(U.T).T
            A = -(U[:, :, None]*U[:, None, :]).reshape(len(U), -1) @ spec.compact.T
            sl = m.add(A, U[:, 0]**2)
            rays.append((sl, P))
        bad = np.argsort(residual)[:10]
        bad = bad[residual[bad] < -tol]
        if len(bad):
            sl = m.add(AA[bad], bb[bad])
            rays.append((sl, VV[bad]))
    return hist, rays
