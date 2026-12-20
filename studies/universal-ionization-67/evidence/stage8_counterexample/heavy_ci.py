"""Nonrelativistic point nucleus. Closed radial core plus exact active CI integrals."""
from functools import cache
from itertools import product
from math import gamma, pi
from atomic_ci import TemporaryDirectory, gto, lib, np, save, threshold_floor
from pyscf import fci
from scipy.linalg import eigh
from sympy.physics.wigner import real_gaunt, wigner_3j

# Numbers of doubly filled radial shells s,p,d,f. Partially occupied
# shells are included in the CI, never replaced by an effective potential.
def configuration(z):
    # A trial assignment, not a prediction of the ground term. Expose
    # the open subshell to the CI. Cu, Ag and Au use a filled d core.
    if z in (29,47,79):
        return {29:(3,2,1,0),47:(4,3,2,0),79:(5,4,3,1)}[z], 0
    core = [3,2,0,0]
    n = 18
    for l in (0,2,1, 0,2,1, 0,3,2,1, 0,3,2,1):
        n += 2*(2*l+1)
        if n>z:
            return tuple(core), l
        core[l] += 1
        if n==z:
            return tuple(core), 1
    raise ValueError(z)


CONFIG = {z: configuration(z) for z in range(19,119)}
DIFFUSE = (None, 0.001, 0.00001, 0.0000001)


def moment(n, a):
    return .5*gamma((n+1)/2)*a**(-(n+1)/2)


def density(a, b):
    # (l, exponent, radial normalization)
    l, x, u = a
    m, y, v = b
    return l+m, np.add.outer(x, y).ravel(), np.outer(u, v).ravel()


def coulomb(ab, cd, k):
    # Integral of r_<^k/r_>^(k+1). For r>s, the outer incomplete
    # gamma has integer order A=(l_a+l_b-k)/2+1.
    def triangle(a, b):
        l, x, u = a
        m, y, v = b
        A, B = (l-k)//2+1, (m+k+3)/2
        p = x[:, None]+y
        ratio = x[:, None]/p
        series = term = 1.
        for i in range(1, A):
            term = term*ratio*((B+i-1)/i)
            series = series+term
        return (gamma(A)*gamma(B)/4)*(u/x**A)[:, None]*v*series/p**B
    return triangle(ab, cd)+triangle(cd, ab).T


def radial_orbitals(z, core, valence, q):
    raw = gto.basis.load("dyall-v2z", gto.mole._std_symbol(z))
    shells, s, h = {}, {}, {}
    for l, count in enumerate(core):
        if count == 0 and l != valence and l != 1:
            continue
        a = np.array([row[-1][0] for row in raw if row[0]==l])
        if l in (0,1):
            a = np.r_[a, a[-1]/4, a[-1]/16]
        u = moment(2*l+2, 2*a)**-.5
        shells[l] = (l, a, u)
        p = np.add.outer(a,a)
        norm = np.outer(u,u)
        s[l] = norm*moment(2*l+2,p)
        h[l] = (2*l+3)*np.outer(a,a)/p*s[l]-z*norm*moment(2*l+1,p)
    def fock_kernel(aa, bb):
        a,b = aa[0],bb[0]
        j = coulomb(density(aa, aa), density(bb, bb), 0)
        ab = density(aa, bb)
        k = sum(float(wigner_3j(a,b,t,0,0,0))**2*coulomb(ab,ab,t)
                for t in range(abs(b-a),a+b+1,2))
        shape = (len(aa[1]), len(bb[1]))*2
        return j-.5*k.reshape(shape).transpose(0,2,1,3).reshape(j.shape)

    kernel = {}
    for a, b in product(shells, repeat=2):
        if a > b:
            kernel[a,b] = kernel[b,a].T
        else:
            kernel[a,b] = fock_kernel(shells[a],shells[b])

    def field(d):
        return {l:h[l]+sum((kernel[l,m]@d[m].ravel()).reshape(s[l].shape)
                           for m in shells) for l in shells}

    def dens(c, l, open_shell):
        x = c[:, :core[l]]
        v = 2*(2*l+1)*(x@x.T)
        if open_shell and l==valence:
            v += q*np.outer(c[:, core[l]], c[:, core[l]])
        return v

    # Fractional occupations serve only to propose a common spatial basis.
    # Re-evaluate energies with a closed core and integer-electron valence CI.
    d = {l:np.zeros_like(s[l]) for l in shells}
    for step in range(110):
        f = field(d)
        c = {l:eigh((f[l]+f[l].T)*.5, s[l])[1] for l in shells}
        delta = {l:dens(c[l],l,True)-d[l] for l in shells}
        change = max(abs(a).max() for a in delta.values())
        if change < 1e-8:
            break
        for l in shells:
            d[l] += .34*delta[l]
    d0 = {l:dens(c[l],l,False) for l in shells}
    f0 = field(d0)
    ec = .5*sum(np.sum(d0[l]*(h[l]+f0[l])) for l in shells)
    rc = 0.
    for l, (_,a,u) in shells.items():
        rc += np.sum(d0[l]*np.outer(u,u)*moment(2*l+3, np.add.outer(a,a)))
    # Append spectator s primitives only after determining the compact
    # core and valence orbitals. Thus step zero contains no such primitive.
    a = np.r_[shells[0][1], [x for e in DIFFUSE[1:] for x in (e,e/5)]]
    u = moment(2,2*a)**-.5
    extra_s = (0,a,u)
    p = np.add.outer(a,a)
    h_ext = np.outer(u,u)*(3*np.outer(a,a)*moment(2,p)/p-z*moment(1,p))
    f0[0] = h_ext+sum((fock_kernel(extra_s,shells[m])@d0[m].ravel()).reshape(p.shape)
                     for m in shells)
    shells[0] = extra_s
    c[0] = np.pad(c[0], ((0,6),(0,0)))
    return shells, c, f0, float(ec), float(rc), float(change)


@cache
def angular(a,b,k):
    return np.array([[[float(real_gaunt(a,b,k,i,j,t)) for t in range(-k,k+1)]
                      for j in range(-b,b+1)] for i in range(-a,a+1)])*np.sqrt(4*pi/(2*k+1))


def active(shells, c, f0, core, valence, alpha):
    # Keep two compact s functions and either two p shells or the open
    # d/f shell. Vary two exterior s functions together.
    counts = {0:2, valence:1}
    if valence <= 1:
        counts[0] = 2
        counts[1] = 2
    block, data = {}, {}
    n = 0
    for l, number in sorted(counts.items()):
        _, a, u = shells[l]
        b = c[l][:, core[l]:core[l]+number]
        if l==0 and alpha is not None:
            # Core Fock elements for new primitives require their integrals
            # with every filled shell. Included in the parent AO basis below.
            ext_idx = np.array([-6,-5,-4,-3,-2,-1])
            for j in ext_idx[2*DIFFUSE.index(alpha)-2:2*DIFFUSE.index(alpha)]:
                v = np.eye(len(a))[:,j]
                s = np.outer(u,u)*moment(2,np.add.outer(a,a))
                w = np.hstack([c[l][:,:core[l]], b])
                v -= w@(w.T@s@v)
                b = np.column_stack([b, v/np.sqrt(v@s@v)])
        size = b.shape[1]*(2*l+1)
        block[l] = slice(n,n+size)
        data[l] = b
        n += size
    h1, r = np.zeros((n,n)), np.zeros((n,n))
    pairs = {}
    for l,b in data.items():
        i = block[l]
        _,a,u = shells[l]
        h1[i,i] = np.kron(b.T@f0[l]@b,np.eye(2*l+1))
        rr = np.outer(u,u)*moment(2*l+3, np.add.outer(a,a))
        r[i,i] = np.kron(b.T@rr@b, np.eye(2*l+1))
        for m,v in data.items():
            pairs[l,m] = (density(shells[l],shells[m]),np.kron(b,v))
    eri = np.zeros((n,n,n,n))
    for (a,b),(d,e) in product(pairs,repeat=2):
        x, u = pairs[a,b]
        y, v = pairs[d,e]
        for k in range(abs(a-b),a+b+1,2):
            if k not in range(abs(d-e),d+e+1,2):
                continue
            rad = (u.T@coulomb(x,y,k)@v).reshape(*(data[l].shape[1] for l in (a,b,d,e)))
            ang = np.einsum('ijt,klt->ijkl', angular(a,b,k), angular(d,e,k))
            eri[block[a],block[b],block[d],block[e]] += np.kron(rad,ang)
    return h1, eri, r


def atom(z):
    core, valence = CONFIG[z]
    ncore = sum(2*(2*l+1)*k for l,k in enumerate(core))
    q = z-ncore
    shells, c, f0, ec, rc, change = radial_orbitals(z,core,valence,q)
    ms = min(q,2*(2*valence+1)-q)
    rows = []
    for alpha in DIFFUSE:
        h1, eri, r = active(shells,c,f0,core,valence,alpha)
        pair = []
        for added in (1,2):
            choices = []
            spins = {abs(ms-added), ms+added}
            if added == 2 and ms == 0:
                spins.add(0)
            for spin in sorted(spins):
                n = q+added
                occ = ((n+spin)//2,(n-spin)//2)
                if occ[0] > len(r):
                    continue
                solver = fci.direct_spin1.FCISolver()
                solver.verbose = 0
                solver.conv_tol = 1e-11
                solver.max_cycle = 100
                energy, v = solver.kernel(h1,eri,len(r),occ)
                prior = None
                if not solver.converged:
                    prior = float(energy + ec)
                    solver.max_cycle = 300
                    solver.max_space = 40
                    energy, v = solver.kernel(h1,eri,len(r),occ,ci0=v)
                dm = solver.make_rdm1(v,len(r),occ)
                choices.append(dict(two_Ms=spin, E_var_Ha=float(energy+ec),
                                    sum_r_bohr=float(np.sum(dm*r)+rc),
                                    dimension=int(v.size), converged_CI=bool(solver.converged)))
                if prior is not None:
                    choices[-1]["incomplete_first_pass_Ha"] = prior
            pair.append(sorted(choices, key=lambda x:x["E_var_Ha"]))
        a,b = (p[0] for p in pair)
        rows.append(dict(alpha=alpha, active_dim=len(r), monoanion=pair[0], dianion=pair[1],
                         gap_Ha=b['E_var_Ha']-a['E_var_Ha'],
                         difference_sum_r_bohr=b['sum_r_bohr']-a['sum_r_bohr']))
        print("Z",z,alpha, a['E_var_Ha'],rows[-1]['gap_Ha'], rows[-1]['difference_sum_r_bohr'], flush=True)
    u1 = min(t['monoanion'][0]['E_var_Ha'] for t in rows)
    u2 = min(t['dianion'][0]['E_var_Ha'] for t in rows)
    lower, source = threshold_floor(z)
    return dict(Z=z,symbol=gto.mole._std_symbol(z),closed_core_spdf=core, active_l=valence,
                E_core_Ha=ec, proposal_density_change=change, scan=rows, E_var_mono_Ha=u1,
                E_var_di_Ha=u2, best_trial_gap_Ha=u2-u1, E_lower_mono_Ha=str(lower),
                lower_bound_source=source, U_di_minus_L_mono_Ha=u2-float(lower))


def compute(z):
    with TemporaryDirectory() as tmp:
        lib.param.TMPDIR = tmp
        return atom(z)


if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=5) as pool:
        save("heavy_ci.json", list(pool.map(compute, CONFIG)))
