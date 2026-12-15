"""Variational energies, nested-subspace residuals and projected Schur data."""
from orbitals import np
from pqg import exact_trial
from pyscf import fci, lib
from scipy import sparse
from scipy.linalg import eigh
from scipy.sparse.linalg import LinearOperator, cg

spin = fci.direct_spin1


class Hamiltonian:
    def __init__(self, basis, n):
        self.n, self.m = n, len(basis.h)
        self.ab = ((n+1)//2, n//2)
        self.h, self.v = basis.h, basis.v
        self.diag = spin.make_hdiag(self.h, self.v, self.m, self.ab)
        self.eri = spin.absorb_h1e(self.h, self.v, self.m, self.ab, .5)
        self.links = tuple(fci.cistring.gen_linkstr_index_trilidx(range(self.m), count)
                           for count in self.ab)

    def apply(self, x):
        return np.asarray(spin.contract_2e(self.eri, x, self.m, self.ab, self.links)).ravel()

    def lowest(self, exclude=()):
        idx = np.ones(len(self.diag), dtype=bool)
        if len(exclude):
            idx[exclude] = False
        diag = self.diag[idx]
        def lift(x):
            z = np.zeros(len(idx))
            z[idx] = x
            return z
        def hop(x):
            return self.apply(lift(x))[idx]
        # Random components retain overlap with all symmetry sectors.
        rng = np.random.default_rng(719+self.n)
        start = rng.normal(size=len(diag))/(diag-diag.min()+.05)**1.5
        start *= .03/np.linalg.norm(start)
        start[np.argmin(diag)] += 1.
        def precond(dx, e, *args):
            return dx/np.maximum(diag-e+.04, .04)
        ok, _, vec = lib.davidson1(lambda xs: [hop(x) for x in xs],
                                    start/np.linalg.norm(start), precond, tol=3e-13,
                                    tol_residual=1e-8, max_cycle=240, max_space=42,
                                    lindep=1e-19, verbose=0)
        x = vec[0]/np.linalg.norm(vec[0])
        y = hop(x)
        e = float(x@y)
        return dict(dimension=len(diag), converged=bool(ok[0]), E_Ha=e,
                    residual_Ha=float(np.linalg.norm(y-e*x))), lift(x)

    def core_columns(self):
        # H = H_up + H_down + sum (ij|kl) E_up(ij) E_down(kl).
        # Columns indexed by two doubly occupied s orbitals + one valence per spin.
        m = self.m
        strings = fci.cistring.make_strings(range(m), 3)
        rows = np.flatnonzero((strings & 3) == 3)
        n = len(strings)
        addr, same = spin.pspace(self.h, self.v, m, (3, 0), np=n)
        one = sparse.csr_matrix(same[np.ix_(np.argsort(addr), np.argsort(addr)[rows])])
        emb = sparse.eye(n, format='csr')[:, rows]
        links = fci.cistring.gen_linkstr_index(range(m), 3)[rows]
        a, b, row, sign = links.transpose(2, 0, 1)
        col = np.broadcast_to(np.arange(len(rows))[:, None], row.shape)
        exc = sparse.csr_matrix((sign.ravel(), ((row*len(rows)+col).ravel(),
                                               (a*m+b).ravel())), (n*len(rows), m*m))
        pair = exc@sparse.csr_matrix(self.v.reshape(m*m, -1))@exc.T
        pair = pair.tocoo()
        i, j = divmod(pair.row, len(rows))
        k, l = divmod(pair.col, len(rows))
        both = sparse.csr_matrix((pair.data, (i*n+k, j*len(rows)+l)), (n*n, len(rows)**2))
        cols = (sparse.kron(one, emb)+sparse.kron(emb, one)+both).tocsr()
        return (rows[:, None]*n+rows).ravel(), cols

    def audit(self, e5, e6, x):
        p, cols = self.core_columns()
        a = cols[p].toarray()
        q = np.ones(len(x), dtype=bool)
        q[p] = False
        b = cols[q]
        php = float(eigh(a, eigvals_only=True)[0])
        qhq, _ = self.lowest(p)
        gap = qhq['E_Ha']-e5
        b2 = float(eigh((b.T@b).toarray(), eigvals_only=True)[-1])
        z = x[p]/np.linalg.norm(x[p])
        t = b@z
        # On the actual eigenvector, F(E6) z = E6 z. No inversion required.
        correction = -(b.T@x[q])/np.linalg.norm(x[p])
        rec = dict(P_rank=len(p), P_probability=float(x[p]@x[p]),
                   E_PHP_Ha=php, E_PHP_minus_E5_Ha=php-e5,
                   E_PHP_minus_FCI6_Ha=php-e6, QHQ=qhq, Q_gap_at_E5_Ha=gap,
                   B_norm_Ha=b2**.5, B_norm_squared_over_gap_Ha=b2/gap if gap>0 else None,
                   schur_worst_norm_margin_at_E5_Ha=php-e5-b2/gap if gap>0 else None,
                   on_shell_correction_Ha=float(z@correction),
                   schur_equation_residual_Ha=float(np.linalg.norm(a@z-correction-e6*z)),
                   column_action_residual_Ha=float(np.linalg.norm(
                       cols@z-self.apply(np.bincount(p, weights=z, minlength=len(x))))))
        if gap > 0:
            def matvec(v):
                y = np.zeros(len(x))
                y[q] = v
                return self.apply(y)[q]-e5*v
            op = LinearOperator((q.sum(), q.sum()), matvec, dtype=float)
            precond = sparse.diags(1/np.maximum(self.diag[q]-e5, .001))
            sol, info = cg(op, t, M=precond, rtol=1e-8, maxiter=180)
            rec.update(resolvent_status=int(info),
                       resolvent_residual=float(np.linalg.norm(matvec(sol)-t)),
                       correction_on_z_at_E5_Ha=float(t@sol),
                       schur_trial_margin_at_E5_Ha=float(z@a@z-t@sol-e5))
        return rec


def solve_ci(basis, bigger=None, embed=None, project_trial=False):
    records = {}
    for n in (4, 5, 6):
        h = Hamiltonian(basis, n)
        rec, x = h.lowest()
        rec.update(exact_trial(basis,n,x))
        dm = spin.make_rdm1(x, h.m, h.ab)
        rec['sum_r_bohr'] = float(np.sum(dm*basis.r))
        rec['natural_occupations'] = np.linalg.eigvalsh(dm)[::-1].tolist()
        if bigger:
            ext = Hamiltonian(bigger, n)
            trial = fci.addons.transform_ci(x, h.ab, embed).ravel()
            if project_trial:
                rec['expanded_trial'] = exact_trial(bigger,n,trial)
            rec['expanded_residual_Ha'] = float(np.linalg.norm(ext.apply(trial)-rec['E_Ha']*trial))
        records[str(n)] = rec
    records['schur'] = h.audit(records['5']['E_Ha'], records['6']['E_Ha'], x)
    return records
