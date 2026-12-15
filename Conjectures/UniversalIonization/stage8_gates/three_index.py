"""Optional small-space T1 and T2 anticommutators by CAR normal ordering."""
from collections import defaultdict
from itertools import combinations, product

from orbitals import gaussian, np
from pqg import Relaxation, cp, sp, pair_energy, particle_hole, kron, repair


def normal(word, coefficient, out):
    # Nonnegative index is creation, bitwise complement is annihilation.
    for i,(a,b) in enumerate(zip(word, word[1:])):
        if a<0<=b:
            if ~a==b:
                normal(word[:i]+word[i+2:],coefficient,out)
            normal(word[:i]+(b,a)+word[i+2:],-coefficient,out)
            return
    left, right = word[:len(word)//2], tuple(~i for i in word[len(word)//2:][::-1])
    if len(set(left))<len(left) or len(set(right))<len(right):
        return
    for side in [left,right]:
        for i,j in combinations(side,2):
            if i>j:
                coefficient *= -1
    out[tuple(sorted(left)),tuple(sorted(right))] += coefficient


def t_blocks(model, name):
    d, p = model.d, model.p
    orbitals = [(m,spin,l) for l in model.ls for m in range(-l,l+1) for spin in (-1,1)]
    pairs = {ij:k for k,ij in enumerate(combinations(range(d),2))}
    groups = defaultdict(list)
    words = (combinations(range(d),3) if name=='T1' else
             ((i,j,~k) for (i,j),k in product(pairs,range(d))))
    for word in words:
        q = np.sum([np.array(orbitals[i]) if i>=0 else -np.array(orbitals[~i]) for i in word],axis=0)
        groups[q[0],q[1],q[2]%2].append(word)
    for block in groups.values():
        rows, cols, data = [], [], []
        k = len(block)
        for i, a in enumerate(block):
            for j, b in enumerate(block[:i+1]):
                adj = tuple(~x for x in b[::-1])
                out = defaultdict(int)
                normal(a+adj,1,out)
                normal(adj+a,1,out)
                for (l,r), weight in out.items():
                    if not weight:
                        continue
                    col = {0: lambda: 0, 1: lambda: 1+l[0]*d+r[0],
                           2: lambda: 1+d*d+pairs[l]*p+pairs[r]}[len(l)]()
                    for row in {i*k+j, j*k+i}:
                        rows.append(row)
                        cols.append(col)
                        data.append(weight)
        yield k,sp.csr_matrix((data,(rows,cols)),(k*k,1+d*d+p*p))


def magnetic_blocks(ls,hole):
    # Match the conserved quantum numbers used for T. This avoids lifting
    # incomplete magnetic blocks as if they were rotationally invariant.
    labels = [(m,spin,l) for l in ls for m in range(-l,l+1) for spin in (-1,1)]
    d = len(labels)
    states = list(product(range(d),repeat=2) if hole else combinations(range(d),2))
    groups = defaultdict(list)
    for ix, (i,j) in enumerate(states):
        m,s,l = np.array(labels[i])+(-1 if hole else 1)*np.array(labels[j])
        groups[m,s,l%2].append(ix)
    eye = sp.eye(len(states), format='csr')
    return [[eye[indices]] for indices in groups.values()]


def run():
    b = gaussian('sto3g').rotate_core()[0]
    model = Relaxation(b.ls,magnetic_blocks)
    terms = {k:list(t_blocks(model,k)) for k in ('T1','T2')}
    h,w = pair_energy(b)
    pair = model.pair
    out = dict(scope="STO-3G. Integer full-space dual repair. Numerical primal may be infeasible.",
               definition="PSD <{A_i,A_j^dagger}>, T1 A=three creations, T2 A=two creations and one annihilation",
               blocks={k:[dim for dim,_ in blocks] for k,blocks in terms.items()})
    for n in (4,5,6):
        gamma = (model.wedge.T@pair)/(n-1)
        hole = pair-model.wedge@gamma
        ph = particle_hole(model.d,gamma,pair)
        x = cp.Variable(pair.shape[1])
        constraints = [model.trace@x == n*(n-1)//2]
        objective = cp.Minimize((h.ravel()@gamma+w.ravel()@pair)@x)
        duals, extra = [], []
        for label, groups, data in [('P',model.pp,pair),('Q',model.pp,hole),('G',model.ph,ph)]:
            for group in groups:
                c = group[len(group)//2]
                k = c.shape[0]
                a = cp.reshape((kron(c)@data)@x,(k,k),order='C')
                if data is hole:
                    a += np.eye(k)
                constraints.append(a >> 0)
                duals.append(((label,group,a),constraints[-1]))
        rdm = sp.vstack((gamma,pair),format='csr')
        out[str(n)] = {}
        for name in ('T1','T2'):
            for k,t in terms[name]:
                mat = (t[:,1:]@rdm)@x + t[:,0].toarray().ravel()
                constraints.append(cp.reshape(mat,(k,k),order="C") >> 0)
                extra.append((t,constraints[-1]))
            prob = cp.Problem(objective,constraints)
            prob.solve(solver="CLARABEL", max_threads=1, tol_gap_abs=1e-8,
                       tol_gap_rel=1e-9, tol_feas=1e-9, max_iter=150,
                       chordal_decomposition_enable=False)
            label = 'PQG+T1' if name=='T1' else 'PQG+T1+T2'
            out[str(n)][label] = dict(status=prob.status, primal_Ha=float(prob.value),
                                       iterations=prob.solver_stats.num_iters)
            lower = repair(n,h,w,duals,float(constraints[0].dual_value),extra)
            out[str(n)][label].update(lower)
            print(n,label,prob.status,prob.value,lower['dual_lower_Ha'],flush=True)
    return out


if __name__ == "__main__":
    run()
