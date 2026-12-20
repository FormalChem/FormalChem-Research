"""Rotationally averaged two-particle SDP and a full-space integer dual repair."""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, sqrt
from fractions import Fraction

from orbitals import np
import cvxpy as cp
from scipy import sparse as sp
from sympy.physics.wigner import clebsch_gordan


@lru_cache(None)
def cg(l, p, L, m, q):
    return float(clebsch_gordan(l, p, L, m, q, m+q))


def couplings(ls, hole):
    # Spin index 0 is down. Time reversal identifies a hole with the dual irrep.
    d = 2*sum(2*l+1 for l in ls)
    offs = np.cumsum([0]+[2*(2*l+1) for l in ls])
    pair = np.zeros((d, d), dtype=int)
    pair[np.triu_indices(d, 1)] = np.arange(comb(d, 2))
    dims = d*d if hole else comb(d, 2)
    groups = defaultdict(list)
    for a, l in enumerate(ls):
        for b, p in enumerate(ls):
            if not hole and a>b:
                continue
            for L, S in product(range(abs(l-p), l+p+1), (0, 1)):
                if not hole and a == b and (L+S)%2:
                    continue
                groups[L, S, (l+p)%2].append((a, b))
    out = []
    for (L, S, parity), terms in groups.items():
        matrices = []
        for M, t in product(range(-L, L+1), range(-S, S+1)):
            c = np.zeros((len(terms), dims))
            for row, (a, b) in enumerate(terms):
                l, p = ls[a], ls[b]
                for m, u in product(range(-l, l+1), (0, 1)):
                    q, v = M-m, t+1-u
                    if abs(q)>p or v not in (0, 1):
                        continue
                    val = cg(l, p, L, m, q)
                    if t == 0:
                        val *= (1 if S or u else -1)/sqrt(2)
                    i = offs[a]+2*(m+l)+u
                    j = offs[b]+2*(q+p)+v
                    if hole:
                        j = offs[b]+2*(p-q)+1-v
                        c[row, i*d+j] = val*(-1)**(p+q+v)
                    elif i != j:
                        c[row, pair[min(i,j), max(i,j)]] += (
                            val*(1 if i<j else -1)/(sqrt(2) if a == b else 1))
            matrices.append(sp.csr_matrix(c))
        out.append(matrices)
    return out


def kron(a):
    return sp.kron(a, a, format="csr")


def wedge_map(d):
    # Vectorized one-body operator on the normalized wedge basis.
    i, j = np.triu_indices(d, 1)
    p = len(i)
    rows, cols, data = [], [], []
    for a, b, sign in [(i,j,1), (j,i,-1)]:
        for c, e, s in [(i,j,1), (j,i,-1)]:
            r, t = np.where(b[:, None] == e)
            rows.extend(r*p+t)
            cols.extend(a[r]*d+c[t])
            data.extend([sign*s]*len(r))
    return sp.csr_matrix((data, (rows, cols)), shape=(p*p,d*d))


def particle_hole(d, gamma, pair):
    # G_ij,kl = delta_jl gamma_ik - P_il,kj.
    r, c = np.triu_indices(d, 1)
    order = np.zeros((d, d), dtype=int)
    order[r, c] = order[c, r] = np.arange(len(r))
    i, j, k, l = np.indices((d,)*4, dtype=np.int32).reshape(4,-1)
    a = np.flatnonzero(j == l)
    b = np.flatnonzero((i != l) & (k != j))
    one = sp.csr_matrix((np.ones(len(a)), (a, i[a]*d+k[a])), (d**4, d*d))
    sign = np.sign((i[b]-l[b])*(k[b]-j[b]))
    two = sp.csr_matrix((sign, (b, order[i[b],l[b]]*len(r)+order[k[b],j[b]])),
                        (d**4, len(r)**2))
    return one@gamma-two@pair


def pair_energy(basis):
    d = 2*len(basis.h)
    i, j = np.triu_indices(d, 1)
    v = basis.complex_eri()
    def two(k, l):
        return (v[i[:,None]//2, k//2, j[:,None]//2, l//2] *
                (i[:,None]%2 == k%2) * (j[:,None]%2 == l%2))
    w = two(i,j)-two(j,i)
    h = np.kron(basis.h, np.eye(2))
    return (h+h.T)*.5, (w+w.T)*.5


class Relaxation:
    def __init__(self, ls, decomposition=couplings):
        self.ls = ls
        self.d = d = 2*sum(2*l+1 for l in ls)
        self.p = p = comb(d, 2)
        self.pp = decomposition(ls, False)
        self.ph = decomposition(ls, True)
        blocks = []
        for group in self.pp:
            n = group[0].shape[0]
            idx = np.zeros((n, n), dtype=int)
            idx[np.triu_indices(n)] = np.arange(n*(n+1)//2)
            idx[np.tril_indices(n,-1)] = idx.T[np.tril_indices(n,-1)]
            proj = sum(kron(c).T for c in group)
            blocks.append(proj@sp.csr_matrix((np.ones(n*n), (np.arange(n*n), idx.ravel())),
                                             (n*n,n*(n+1)//2)))
        self.pair = sp.hstack(blocks, format="csr")
        self.wedge = wedge_map(d)
        self.trace = np.asarray(self.pair[::p+1].sum(axis=0)).ravel()

    def solve(self, basis, n):
        p, d, pair = self.p, self.d, self.pair
        gamma = (self.wedge.T@pair)/(n-1)
        hole = pair-self.wedge@gamma
        ph = particle_hole(d, gamma, pair)
        x = cp.Variable(pair.shape[1])
        h, w = pair_energy(basis)
        cost = w.ravel()@pair+h.ravel()@gamma
        con = [self.trace@x == comb(n,2)]
        duals = []
        for label, groups, data in [('P', self.pp, pair), ('Q', self.pp, hole), ('G', self.ph, ph)]:
            for group in groups:
                c = group[len(group)//2]
                k = c.shape[0]
                a = (kron(c)@data).tocsr()
                mat = cp.reshape(a@x, (k,k), order="C")
                if label == 'Q':
                    mat += np.eye(k)
                con.append(mat >> 0)
                duals.append((label, group, mat))
        prob = cp.Problem(cp.Minimize(cost@x), con)
        prob.solve(solver='CLARABEL', max_threads=1, tol_gap_abs=2e-9, tol_gap_rel=2e-10,
                   tol_feas=2e-10, max_iter=240, chordal_decomposition_enable=False)
        minima = {k: min(float(np.linalg.eigvalsh(m.value)[0]) for l, _, m in duals if l == k)
                  for k in "PQG"}
        result = dict(solver=prob.solver_stats.solver_name, status=prob.status,
                      iterations=prob.solver_stats.num_iters, variables=x.size,
                      max_block=max(len(m.value) for _, _, m in duals), blocks=len(duals),
                      primal_Ha=prob.value, min_eig=minima,
                      trace_error=float(abs(self.trace@x.value-comb(n,2))))
        result.update(repair(n, h, w, zip(duals, con[1:]), float(con[0].dual_value)))
        return result


def repair(n, h, w, duals, y, extra=()):
    # Lift each dual to the full spin-orbital space. Quantize factors, never
    # eigenvalues of the final matrix. Positive semidefiniteness is algebraic.
    d, p = len(h), len(w)
    bits = 45
    scale = max(1 << (2*bits+1), y.as_integer_ratio()[1],
                max(x.as_integer_ratio()[1] for x in h.flat),
                max(x.as_integer_ratio()[1] for x in w.flat))
    factor = scale >> (2*bits)
    def exact(z):
        a, b = float(z).as_integer_ratio()
        return a*(scale//b)
    h = np.vectorize(exact, otypes=[object])(h)
    w = np.vectorize(exact, otypes=[object])(w)
    i, j = np.triu_indices(d, 1)
    order = np.zeros((d,d), dtype=int)
    order[i,j] = order[j,i] = np.arange(p)
    constant = -exact(y)*comb(n,2)
    w[np.diag_indices(p)] += exact(y)
    for (label, group, _), con in duals:
        val, vec = np.linalg.eigh(con.dual_value)
        root = vec*np.sqrt(np.maximum(val,0)/len(group))
        for c in group:
            ids = np.unique(c.indices)
            z = np.rint((c[:, ids].T@root)*(1 << bits)).astype(np.int64).astype(object)
            gram = (z@z.T)*factor
            if label in ('P','Q'):
                w[np.ix_(ids,ids)] -= gram
                if label == 'Q':
                    constant -= gram.trace()
                    for a,b,s in ((i,j,1),(j,i,-1)):
                        for k,l,t in ((i,j,1),(j,i,-1)):
                            r,v = np.where(b[ids,None] == l[ids])
                            np.add.at(h,(a[ids[r]], k[ids[v]]), (s*t)*gram[r,v])
            else:
                a,b = np.divmod(ids,d)
                r,v = np.where(b[:,None] == b)
                np.add.at(h, (a[r],a[v]), -gram[r,v])
                r,v = np.where((a[:,None] != b) & (b[:,None] != a))
                sign = np.sign((a[r]-b[v])*(a[v]-b[r])).astype(object)
                np.add.at(w,(order[a[r],b[v]],order[a[v],b[r]]), sign*gram[r,v])
    for t, con in extra:
        val, vec = np.linalg.eigh(con.dual_value)
        root = vec*np.sqrt(np.maximum(val,0))
        z = np.rint(root*(1 << bits)).astype(np.int64).astype(object)
        gram = ((z@z.T)*factor).ravel()
        # t contracts full P, gamma and constant after normal ordering.
        op = t.tocoo()
        coeff = np.zeros(t.shape[1], dtype=object)
        np.add.at(coeff, op.col, op.data.astype(object)*gram[op.row])
        constant -= coeff[0]
        hg = coeff[1:1+d*d].reshape(d,d)
        wg = coeff[1+d*d:].reshape(p,p)
        # Only one triangle of the CAR words was generated. Its symmetric
        # part suffices on real RDMs. Dual Gram symmetry makes sums even.
        h -= (hg+hg.T)//2
        w -= (wg+wg.T)//2
    w *= (n-1)
    for a,b,s in ((i,j,1),(j,i,-1)):
        for k,l,t in ((i,j,1),(j,i,-1)):
            r,v = np.where(b[:,None] == l)
            w[r,v] += (s*t)*h[a[r],k[v]]
    norm = max(np.abs(w).sum(axis=1))
    bound = Fraction(int(constant)*(n-1)-int(norm)*comb(n,2), scale*(n-1))
    return dict(dual_lower_exact=str(bound), dual_lower_Ha=float(bound),
                integer_residual_cost_Ha=float(Fraction(int(norm)*comb(n,2),scale*(n-1))),
                gram_factor_bits=bits)


def exact_trial(basis, n, x):
    """Rational upper for exactly the dyadic spin-orbital operator of repair()."""
    from pyscf import fci
    from orbitals import harmonics
    from itertools import combinations
    h, w = pair_energy(basis)
    m, d = len(basis.h), len(h)
    ab = ((n+1)//2, n//2)
    u = harmonics(basis.ls).T
    coeff = fci.addons.transform_ci(x.astype(complex), ab, u)
    # Select largest real or imaginary vector, then largest M, parity sector.
    c = max((coeff.real, coeff.imag), key=np.linalg.norm)
    qnums = np.array([ma+32*l for l in basis.ls for ma in range(-l,l+1)])
    occ = [fci.cistring.gen_occslst(range(m), count) for count in ab]
    qa, qb = [qnums[o].sum(axis=1) for o in occ]
    tags = (qa[:,None]+qb)%64
    tag = np.argmax(np.bincount(tags.ravel(), weights=c.ravel()**2))
    det = np.rint(c*(tags==tag)*(1<<36)).astype(np.int64)
    norm = sum(int(val)**2 for val in det[det!=0])
    pairs = np.zeros((d,d),dtype=int)
    pairs[np.triu_indices(d,1)] = np.arange(len(w))
    gram = defaultdict(list)
    # a_j a_i acts on alpha-then-beta determinants, with i<j.
    for ia, ib in zip(*np.nonzero(det)):
        state = tuple(2*int(k) for k in occ[0][ia])+tuple(2*int(k)+1 for k in occ[1][ib])
        for a, b in combinations(range(n),2):
            i,j = state[a], state[b]
            val = int(det[ia,ib])*(-1)**(a+b-1)
            if i>j:
                i,j,val = j,i,-val
            rem = state[:a]+state[a+1:b]+state[b+1:]
            gram[rem].append((int(pairs[i,j]), val))
    scale = max(x.as_integer_ratio()[1] for arr in (h,w) for x in arr.flat)
    def exact(z):
        a,b = float(z).as_integer_ratio()
        return a*(scale//b)
    h = np.vectorize(exact, otypes=[object])(h)
    w = np.vectorize(exact, otypes=[object])(w)*(n-1)
    i,j = np.triu_indices(d,1)
    for a,b,s in ((i,j,1),(j,i,-1)):
        for k,l,t in ((i,j,1),(j,i,-1)):
            r,v = np.where(b[:,None] == l)
            w[r,v] += (s*t)*h[a[r],k[v]]
    energy = 0
    for items in gram.values():
        for a,(i,vi) in enumerate(items):
            energy += vi*(w[i,i]*vi+2*sum(w[i,j]*vj for j,vj in items[:a]))
    upper = Fraction(int(energy), norm*scale*(n-1))
    return dict(trial_upper_exact=str(upper), trial_upper_Ha=float(upper),
                nonzero_determinants=int(np.count_nonzero(det)))
