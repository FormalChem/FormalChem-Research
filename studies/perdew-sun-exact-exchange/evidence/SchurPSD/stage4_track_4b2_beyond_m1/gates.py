"""Finite orthonormal cell modes. Independent of dual prices and optimizers.

The coupled determinant test uses a common triple tensor, not independently
completed per-anchor moments. For fixed x put v_y=P_yx/sqrt(P_xx).
On projections R(f,g)=Re <fv,P gv> has R(f,1)=sum f |v|².
Thus 4R(f,g)=R(f+g,f+g)-R(f-g,f-g) <= sum (f+g)^2 |v|².
The exact loss consists of the left-hole norm and the occupied difference
norm. The same P and v occur across both windows and the entire complement.
The continuum uses multiplication by bounded windows in L² and integration
over anchors, directions and scales (see rings.py).

For gauge-invariant quasi-free occupation B in orthogonal modes, the Q
Gram is wedge²(I-B), the G Gram (up to transpose convention) is a tensor
of particles and holes plus the mean outer product. They rotate by exterior
and tensor unitaries, including after spatial phases. Regional compressions
have a common occupied space: sum B_i=diag(occ). Pair integrals are
Tr B_i B_j, including i!=j. Region indicators act on L² without pointwise
upper bounds on samples of the kernel. See contact.py for the dual.

For full occupations the same point projectors A_x give the product columns
and their global frame in cp.py. Gauge cancels entry by entry. The all-ones
resolution is checked before the centered compression is used.
"""
from fractions import Fraction as F
from pathlib import Path
import resource
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'stage3_track_a1_3pt_2rdm'))
# Never raise an inherited limit. cap total address space below the RSS budget.
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
limit = 5500 * 2**20
resource.setrlimit(resource.RLIMIT_AS, (min(soft, limit) if soft >= 0 else limit, hard))

import numpy as np
from scipy.spatial.distance import cdist
from physical import examples, gas
from lift import car, gram_slacks, block_slack

PS = 1.174 * .75 * (6/np.pi)**(1/3)
TOL = 2.e-9


def states():
    for name, x, u, dx, period in examples():
        yield name, x, u, np.ones(u.shape[1]), np.full(len(x), dx**3)
        if name == 'multi_droplet':
            yield 'two_droplet', x[:54], u[:54, :2], np.ones(2), np.ones(54)
    # Disjoint radial quadrature with paired antipodes. A sign mode of
    # squared mass 1/150 on the core and 149/150 on the halo is orthogonal
    # to the unit core orbital. The polynomial mass rule is exact here.
    t, w = np.polynomial.legendre.leggauss(16)
    r = (1+t)/2
    v = w*np.pi*r*r
    prob = v*252*(1-r)**6/(4*np.pi)
    m = np.sqrt(prob)
    z = np.r_[r, -r, 10002+10000*r, 10002-10000*r]
    u = np.stack([np.r_[m, m, 0*m, 0*m], np.r_[m, -m, np.sqrt(149)*m,
                  np.sqrt(149)*m]/np.sqrt(150)], axis=1)
    yield 'asymmetric_151_149', np.c_[z, z*0, z*0], u, np.ones(2), np.tile(v, 4)*np.repeat([1., 1.e12], 32)
    for name, a, b, c in [('gamma_A', F(3,4), F(1,4), F(3,4)),
                          ('gamma_B', F(4,5), F(3,10), F(2,5))]:
        lam, u = np.linalg.eigh(np.array([[a,b], [b,c]], dtype=float))
        yield name, np.eye(2, 3), u, lam, np.ones(2)


def capacity(m):
    k = np.floor(m)
    return k + (m-k)**2


def dual_triangle(A, B, C, p, r, L, delta):
    # Affine in each flag. At 111 combine D3 with (1-delta) Jordan.
    # Other corners use only p<=1 and J>=0.
    h = (1-delta)/(8*L)
    J = max(0., (1-delta)*(1+L)-1)
    return (A+h*(B+C)-A*(B*p[0]+C*p[1])+J*B*C*p[2]+2*delta*A*B*C*r)


def quick_car(B):
    # Natural-mode eigenbasis, omit the PSD mean outer product for G.
    lam = np.linalg.eigvalsh(B)
    pair = (1-lam[:, None])*(1-lam)
    return (np.min(pair[np.triu_indices(len(B), 1)], initial=1.),
            np.min(lam[:, None]*(1-lam)))


def physical_gate(name, x, U, occ, vol):
    proj = bool(np.all(occ == 1))
    Phi = U*np.sqrt(occ)
    P = Phi @ Phi.conj().T
    d = P.diagonal().real
    q = abs(P)**2
    n = len(d)
    unit = Phi/np.sqrt(d[:, None])
    a = np.cbrt(d/vol)
    dist = cdist(x, x)
    rng = np.random.default_rng(187)
    phase = np.exp(1j*307.25*np.sum((x+.071)**2, axis=1))
    alt = phase[:, None]*P*phase.conj()
    def err(m):
        return float(np.max(abs(m)))
    contractions = P@P
    hh = contractions.diagonal().real
    checks = dict(occ_min=float(min(occ)), hole_min=float(1-max(occ)),
                  operator_identity=-err(contractions-P+P@(np.eye(n)-P)),
                  cauchy=float(np.min(hh[:, None]*hh-abs(contractions)**2)),
                  orthogonality=-err(U.conj().T@U-np.eye(len(occ))),
                  gauge_pair=-err(q-abs(alt)**2), row=float(min(d-q.sum(1))))
    if not proj:
        target, square = {'gamma_A': (F(3,32), F(1,16)),
                          'gamma_B': (F(27,250), F(9,100))}[name]
        ring = float((P[0,1]*contractions[1,0]).real)
        if abs(ring-float(target))>TOL or abs(q[0,1]-float(square))>TOL or target == square:
            raise ArithmeticError('partial occupation guard')
        guard = dict(ring=str(target), hole=str(square), measured=[ring, float(q[0,1])],
                     projection_identity_used=False)
    # Common shells and unions. Orthogonal compressions, not values at points.
    shells = np.array_split(np.argsort(dist[0]), min(4, n))
    groups = shells + [np.concatenate(shells[:j]) for j in range(2, len(shells)+1)]
    pieces = [Phi[g].conj().T @ Phi[g] for g in groups]
    checks['shared_modes'] = -err(sum(pieces[:len(shells)])-np.diag(occ))
    checks['Q'] = checks['G'] = checks['number_cap'] = 1.
    for group, B in zip(groups, pieces):
        Q, G = quick_car(B)
        for key, val in [('Q', Q), ('G', G), ('number_cap', capacity(d[group].sum())-q[np.ix_(group,group)].sum())]:
            checks[key] = min(checks[key], float(val))
    checks['cross_trace'] = -max(abs(float(np.vdot(B,C).real)-float(q[np.ix_(i,j)].sum()))
               for i,B in zip(shells,pieces) for j,C in zip(shells,pieces))
    weights = np.exp(-(np.linspace(-1.25,.95,n)**8))
    B = Phi.conj().T@(weights[:,None]*Phi)
    checks['smooth_number_cap'] = float(capacity(weights@d)-weights@q@weights)
    checks['smooth_cross_trace'] = -float(abs(np.vdot(B,B).real-weights@q@weights))
    # Spatial mixing: Fourier modes on the entire support, transformed
    # covariantly under chirps. Direct 2-hole and particle-hole Grams.
    V = np.exp(2j*np.pi*np.outer(np.arange(n),np.arange(min(n,3)))/n)/np.sqrt(n)
    B = V.conj().T@P@V
    V2 = phase[:,None]*V
    checks['gauge_QG'] = -err(B - V2.conj().T@alt@V2)
    checks['Q_fourier'], checks['G_fourier'] = map(float,quick_car(B))
    if n >= 3:
        car_slack = car(B)
        checks['Q_modes'], checks['G_modes'] = car_slack['Q'], car_slack['G']
    # PSD screening and nonnegative price test. Any tested kernel may
    # have a signed remainder, charged against d tensor d.
    b = np.linspace(-1, 1, n)
    mu = .2*a
    K = .5/(1+dist)
    nonlocal_term = np.outer(b,b)
    residual = K+nonlocal_term-.5*(mu[:,None]+mu)
    checks['screen'] = float((b@q@b)/d.sum())
    checks['price'] = float((mu@d+d@np.maximum(residual,0)@d-(K*q).sum())/d.sum())
    out = dict(general_contraction=checks, cells=n, occupied_modes=len(occ))
    if not proj:
        out['boundary_guard'] = guard
    else:
        ring = ((P@P)*P.T).real
        pc = dict(projection=-err(contractions-P), ring=-err(ring-q))
        i,j,k = rng.integers(n, size=(3, 18000))
        g = P/np.sqrt(d[:,None]*d)
        pp = [abs(g[l,m])**2 for l,m in ((i,j),(i,k),(j,k))]
        r = (g[i,j]*g[j,k]*g[k,i]).real
        pc['D3'] = float(min(1-sum(pp)+2*r))
        pc['Jordan'] = float(min(pp[2]+np.sqrt(pp[2])-2*r))
        pc['flags'] = min(float(min(dual_triangle(A,B,C,pp,r,L,delta)))
                for A in (0,1) for B in (0,1) for C in (0,1)
                for L in (.32,.55,.65,.85,1.25,2.,3.,3.5,7.)
                for delta in (0.,L/(1+L),1.))
        pc['regional_D3'] = pc['regional_ring'] = 1.
        for w in (weights, *(np.isin(np.arange(n),g).astype(float) for g in groups)):
            M = w@d
            energy = w@q@w
            B = Phi.conj().T@(w[:,None]*Phi)
            cube = np.vdot(B,B@B).real
            pc['regional_D3'] = min(pc['regional_D3'],float(M**3-3*M*energy+2*cube))
            pc['regional_ring'] = min(pc['regional_ring'],float(energy-cube))
        pc['gauge_ring'] = -err(alt[i,j]*alt[j,k]*alt[k,i]-P[i,j]*P[j,k]*P[k,i])
        pc['window_margin'] = 1.
        pc['complement_identity'] = pc['ring_marginal'] = pc['window_gauge'] = 0.
        for i0 in np.linspace(0,n-1,min(n,7),dtype=int):
            y = (x-x[i0])*a[i0]
            f, h = [np.exp(-np.sum((y-c*np.array([1.,.1,.3]))**2,axis=1)/.5)
                    for c in (.8,-1.1)]
            v = P[:,i0]/np.sqrt(d[i0])
            w = alt[:,i0]/np.sqrt(d[i0])
            a1, a2 = f*v, h*v
            pair = np.vdot(a1,P@a2).real
            slack = np.vdot(a1+a2,a1+a2).real - 4*pair
            loss = np.linalg.norm((a1+a2)-P@(a1+a2))**2+np.linalg.norm(P@(a1-a2))**2
            pc['window_margin'] = min(pc['window_margin'],float(slack))
            pc['complement_identity'] = min(pc['complement_identity'],-float(abs(slack-loss)))
            pc['window_gauge'] = min(pc['window_gauge'],-float(abs(np.vdot(f*w,alt@(h*w)).real-pair)))
            pc['ring_marginal'] = min(pc['ring_marginal'],-float(abs(np.vdot(a1,P@v).real-f@(abs(v)**2))))
        # For high rank, evaluate the pair-product Gram via its kernel.
        rank = len(occ)
        gram = abs(unit@unit.conj().T)**2
        pc['cp_distance'] = -err(q-(d[:,None]*d)*(1-.5*(2-2*gram)))
        pc['cp_frame'] = -err(unit.conj().T@(d[:,None]*unit)-np.eye(rank))
        pc['cp_spectral_cap'] = float(1-np.linalg.eigvalsh(np.sqrt(d[:,None]*d)*gram)[-1])
        if rank>1:
            # Nonzero spectrum of the normalized traceless covariance.
            matrix = np.sqrt(d[:,None]*d)*(gram-1/rank)/(rank-1)
            ev = np.linalg.eigvalsh(matrix)
            pc['traceless_cap'] = float(1/(rank-1)-ev[-1])
            pc['traceless_trace'] = -float(abs(sum(ev)-1))
        if rank<=8:
            prods = (Phi[:,:,None]*Phi[:,None,:].conj()).reshape(n,-1)
            pc['product_operator'] = -err(np.vdot(prods,K@prods)-(K*q).sum())
            pc['centered'] = -err(prods.sum(0).reshape(rank,rank)-np.eye(rank))
        out['projection_only'] = pc
        out['signed_ring_min'] = float(min(r))
        if name=='asymmetric_151_149':
            out['cloud_mass'] = [float(sum(dd)) for dd in np.split(d,2)]
            pc['mass_error'] = -err(np.array(out['cloud_mass'])-np.array([151,149])/150)
        if name=='two_mode':
            T = np.eye(3,4).repeat(2,axis=1)
            mass, block = T@d, T@q@T.T
            lhs, rhs = np.triu(block,1).sum(), np.prod(mass)+np.prod(1-mass)
            out['two_mode'] = [float(lhs),float(rhs),float(block_slack(mass,block))]
            if out['two_mode'] != [.375,.25,.0625]:
                raise ArithmeticError(out)
    for tier in ('general_contraction','projection_only'):
        for key,value in out.get(tier,{}).items():
            if not np.isfinite(value) or value < -TOL:
                raise ArithmeticError((name, tier,key,value))
    return out


def separation():
    # Two disjoint regions for N=3.
    # A and B have masses 5/4 and 7/4. Constant p=1/m on each diagonal
    # block is Schur PSD, row-saturated, below the box and admits each
    # old local completion. No physical projection can realize the blocks.
    m = np.array([1.25,1.75])
    p = np.diag(1/m)
    old = np.array([.01,.06,.13,.8])
    C = np.outer(old,old)
    car0 = car(np.outer(old[:3],old[:3]))
    joint = gram_slacks(old,old,C,C)
    cap_margin = capacity(m)-m
    cubic_margin = m**3/(3*m-2)-m
    # A second rank obstruction independent of integral regional traces.
    # Ten equal cells of mass .3 have normalized pair-Gram rank 10,
    # exceeding N²=9 even if each cell has its own averaged projector.
    trial10 = (20*np.eye(10)+7)/27
    rank = int(np.linalg.matrix_rank(trial10))
    # Tr A^2 vs Tr A imposed by the common frame. For the old candidate
    # Tr A(I-A)=0 forces an integer rank, contrary to Tr A=5/4.
    # A separate signed-ring witness: three normalized edges .70,.70,0
    # pass the pair Gram but no cyclic product can meet D3.
    trial = np.array([[1.,.70,.70],[.70,1.,0.],[.70,0.,1.]])
    val = float(dual_triangle(1,1,1,[.70,.70,0],0.,1.25,.25))
    if (min([*joint.values(),*car0.values(),np.linalg.eigvalsh(trial)[0]]) < -TOL
            or max(cap_margin)>=0 or max(cubic_margin)>=0 or val>=0 or max(abs(p@m-1))>TOL
            or rank<=9 or np.linalg.eigvalsh(trial10)[0]<0 or max(abs(trial10.sum(1)*.3-1))>TOL):
        raise ArithmeticError('separation')
    return dict(local_car=car0, local_grams=joint, local_ring_row=abs(C.sum(1)-old).max(),
                region_masses=m.tolist(), old_row=(p@m).tolist(), QG_cap_minus_trial=cap_margin.tolist(),
                ring_cap_minus_trial=cubic_margin.tolist(),cp_trial_rank=rank,cp_max_rank=9,
                cp_trial_mass=.3,cp_trial_offdiag='7/27',
                edge_gram_min=float(np.linalg.eigvalsh(trial)[0]),
                determinant_window_before_ring_elimination=val)


def regression():
    data = {}
    for params in states():
        data[params[0]] = physical_gate(*params)
        print('physical',params[0],'pass',flush=True)
    analytic = gas()
    if min(v for k,v in analytic.items() if k!='signed_min') < -TOL:
        raise ArithmeticError(analytic)
    return dict(tolerance=TOL, violations=0, states=data, UEG_infinite_local_only=analytic,
                separation=separation())


if __name__=='__main__':
    print(regression()['separation'])
