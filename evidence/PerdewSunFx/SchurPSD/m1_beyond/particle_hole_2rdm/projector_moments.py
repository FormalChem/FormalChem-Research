"""Local block moments, gauge averaging, and Slater representability on four states."""
import itertools
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.spatial.distance import cdist
from sector_extrema import lane, uniform_weights

OUT = Path(__file__).resolve().parent


def fcap(t):
    return np.floor(t)+(t-np.floor(t))**2


def fock_grams(compression):
    # Slater reduction to the selected modes in its natural basis.
    d = np.clip(np.linalg.eigvalsh(compression),0,1)
    m = len(d)
    occ = ((np.arange(2**m)[:,None] >> np.arange(m)) & 1)
    probabilities = np.prod(np.where(occ,d,1-d),axis=1)
    aa = []
    for i in range(m):
        a = np.zeros((2**m,2**m))
        for j in range(2**m):
            if occ[j,i]:
                a[j^(1<<i),j] = (-1)**int(occ[j,:i].sum())
        aa.append(a)
    def gram(seq):
        v = np.array([s*np.sqrt(probabilities)[None,:] for s in seq]).reshape(len(seq),-1)
        return v@v.T
    pair = [aa[i]@aa[j] for i,j in itertools.combinations(range(m),2)]
    ph = [a.T@b for a in aa for b in aa]
    bare = [aa[i]@aa[j]@aa[k] for i,j,k in itertools.combinations(range(m),3)]
    mixed = [aa[i].T@aa[j].T@a for i,j in itertools.combinations(range(m),2) for a in aa]
    # For an anticommutator Gram with complex coefficients the conjugate ordering
    # is transposed. All matrices in this natural basis are real symmetric.
    ops = dict(P=gram(pair),Q=gram([a.T for a in pair]),G=gram(ph),
               T1=gram(bare)+gram([a.T for a in bare]),
               T2=gram(mixed)+gram([a.T for a in mixed]))
    return {k:float(np.linalg.eigvalsh(v)[0]) for k,v in ops.items()}


def covariance(p,B):
    return float(np.trace(B.conj().T@p@B@(np.eye(len(p))-p)).real)


def audit(coords,U,group,case):
    p = U@U.conj().T
    dsite = p.diagonal().real
    n = len(p)
    labels = sorted(set(group))
    # Include three disjoint subregions; the rest of space is traced out.
    chosen = [np.where(group==a)[0] for a in labels[:3]]
    effects = [U[idx].conj().T@U[idx] for idx in chosen]
    d = np.array([np.trace(a).real for a in effects])
    b = np.array([[np.trace(a@h).real for h in effects] for a in effects])
    q = d.sum()
    c = np.trace(effects[0]@effects[1]@effects[2])
    particle_three = np.prod(d)-d@b[[1,0,0],[2,2,1]]+2*c.real
    V = np.zeros((n,3),complex)
    for i,idx in enumerate(chosen):
        vals,valsvec = np.linalg.eigh(p[np.ix_(idx,idx)])
        V[idx,i] = valsvec[:,-1]
    G = V.conj().T@p@V
    lam = G.diagonal().real
    xx = abs(G)**2
    ed = np.triu_indices(3,1)
    defect = d*d-np.diag(b)
    k = np.array([[0,1],[1,2],[0,2]])
    x = xx[k[:,0],k[:,1]]
    h = 1-lam
    L = lam[[2,0,1]]@x-np.prod(lam)
    H = np.prod(h)-h[[2,0,1]]@x
    z = 2*np.sqrt(np.prod(x))
    # Fixed nonlocal regularized Riesz kernel and a state-dependent nonlocal test.
    dist = cdist(coords,coords)
    B = np.outer(dsite**.25,dsite**.25)/(1+dist**2)
    B /= np.linalg.norm(B,2)
    bstate = np.zeros_like(p)
    ij = np.ix_(chosen[0],chosen[1])
    bstate[ij] = p[ij]
    pair_exact = np.trace(effects[0]@effects[0]@(effects[1]-effects[1]@effects[1])).real
    # Use four sites for exact finite phase averaging. Third roots kill all
    # characters occurring in a quadratic product of two one-body kernels.
    ix = np.argsort(dsite)[-4:]
    small = np.zeros_like(p)
    small[np.ix_(ix,ix)] = B[np.ix_(ix,ix)]
    diag = small.diagonal()
    avg_rhs = np.dot(dsite,abs(diag)**2) - np.vdot(diag,(abs(p)**2)@diag).real
    off = small-np.diag(diag)
    avg_rhs += (abs(off)**2*np.outer(dsite,1-dsite)).sum()
    # Both entries of p in the quadratic term are confined to these four indices.
    p4=p[np.ix_(ix,ix)]
    b4=small[np.ix_(ix,ix)]
    avg_lhs = 0.
    for phases in itertools.product(np.exp(2j*np.pi*np.arange(3)/3),repeat=4):
        avg_lhs += covariance(p4,np.outer(phases,np.conj(phases))*b4)/81
    partial = fcap(q)-b.sum()
    data = dict(rank=U.shape[1],d=d.tolist(),leading_mode_occupations=lam.tolist(),
                projection_error=float(np.linalg.norm(p@p-p)),local_deficits=defect.tolist(),
                cluster_spectral_slack=partial,minimum_joint_phase_slack=min(H-L,z-L,H+z),
                particle_three_region_determinant=particle_three,
                multimode_phase_error_before_correction=float(b[ed].sum()-(np.prod(d)+np.prod(1-d))),
                lifted_edge_min_slack=float((np.outer(d,d)-np.outer(lam,lam)-b+xx)[ed].min()),
                leading_mode_lower_min_slack=float((b-xx)[ed].min()),
                fixed_nonlocal_G=covariance(p,B),
                fixed_nonlocal_norm_error=abs(covariance(p,B)-np.linalg.norm(p@B@(np.eye(n)-p))**2),
                state_dependent_G=covariance(p,bstate),state_dependent_formula_error=abs(covariance(p,bstate)-pair_exact),
                phase_average=avg_lhs,phase_average_formula_error=abs(avg_lhs-avg_rhs),
                fock_Gram_min_eigenvalues=fock_grams(p4))
    # A third-moment tensor for an exhaustive finest partition. Every coarser
    # region is a sum of these effects. Each middle-index slice is a Gram matrix.
    all_effects=np.array([U[group==lab].conj().T@U[group==lab] for lab in labels])
    gram2=np.einsum('iab,jba->ij',all_effects,all_effects)
    moment3=np.einsum('iab,jbc,kca->ijk',all_effects,all_effects,all_effects,optimize=True)
    coarse=all_effects[::2].sum(axis=0)
    data['joint_scale_moments']=dict(
        min_Gram_slice=float(min(np.linalg.eigvalsh(moment3[:,j,:])[0] for j in range(len(labels)))),
        sum_to_two_point_error=float(np.max(abs(moment3.sum(axis=1)-gram2))),
        cyclic_error=float(np.max(abs(moment3-moment3.transpose(1,2,0)))),
        coarse_parent_square_error=float(abs(np.trace(coarse@coarse)-gram2[::2,::2].sum())))
    if case != 'UEG_periodic':
        # Each occupied basis site is a uniform ball of radius a. All balls are disjoint.
        a=.20
        ds = dist.copy()
        np.fill_diagonal(ds,5*a/6)
        W = 1/ds
        X=.5*(W*abs(p)**2).sum()
        I=np.sum(dsite**(4/3))/(4*np.pi*a**3/3)**(1/3)
        left=coords[:,0]<0
        d2=np.array([dsite[left].sum(),dsite[~left].sum()])
        weights=np.array([[(W[np.ix_(i,j)]*np.outer(dsite[i],dsite[j])).sum()
                              for j in [left,~left]] for i in [left,~left]])
        edge_cap=max(0.,min(np.prod(d2),np.prod(1-d2)))
        one_mode=.5*np.trace(weights) + weights[0,1]*edge_cap/np.prod(d2)
        data['physical_uniform_ball_basis'] = dict(X_over_I=X/I,one_mode_surrogate_over_I=one_mode/I,
                                                   two_cell_masses=d2.tolist(),min_separation=dist[dist>0].min())
    return data


def states():
    rng = np.random.default_rng(49308)
    axis = np.arange(4)-1.5
    xyz = np.array(list(itertools.product(axis,repeat=3)))
    ranks = [(0,0,0),(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    U = np.exp(2j*np.pi*xyz@np.array(ranks).T/4)/8
    group = (xyz[:,0]>0).astype(int)+2*(xyz[:,1]>0)+4*(xyz[:,2]>0)
    yield 'UEG_periodic', xyz,U,group
    # Lane-Emden radial samples, with the exact continuum rank-one result separately.
    from scipy.integrate import solve_ivp
    r=np.linalg.norm(xyz,axis=1)
    ode=solve_ivp(lambda x,y:[y[1],-2*y[1]/x-y[0]**3],(1e-6,6.9),[1.,-1e-6/3],
                  method='DOP853',rtol=1e-12,atol=1e-14,dense_output=True)
    v=np.clip(ode.sol(2.1*r)[0],0,None)**1.5
    yield 'Lane_sample',xyz,(v/np.linalg.norm(v))[:,None],group
    U=np.zeros((len(xyz),2))
    for j,mask in enumerate([r<1.2,r>=1.2]):
        U[mask,j]=np.exp(-.3*r[mask]**2)
        U[:,j]/=np.linalg.norm(U[:,j])
    yield 'core_halo',xyz,U,group
    U=np.zeros((len(xyz),2),complex)
    for mask in [xyz[:,0]<0,xyz[:,0]>0]:
        z=(rng.normal(size=(mask.sum(),2))+1j*rng.normal(size=(mask.sum(),2)))
        z*=np.exp(-.37*cdist(xyz[mask],[[.4,.8,-.1],[-.8,-.5,1.1]])**2)
        U[mask]=np.linalg.qr(z)[0]/np.sqrt(2)
    yield 'random_3D',xyz,U,group


def main():
    records={name:audit(xyz,U,group,name) for name,xyz,U,group in states()}
    # Continuum UEG: mass 2 in a unit ball; two hemispheres of mass 1 force G=I.
    w,_=uniform_weights(2)
    records['UEG_two_hemispheres_mass2']={'one_mode_surrogate_over_I':w[0]/(2**(4/3)/(4*np.pi/3)**(1/3)),
                                          'physical_over_I': json.loads((OUT/'sector_extrema.json').read_text())['4']['actual_Fermi_gas_X_within_ball_over_I']}
    records['Lane_continuum_two_cells']={'physical_and_one_mode_over_I':lane()['ratio']}
    # Exact multimode witness: three half-mass cells in a rank-2 projection.
    # Take U=(I2,I2,I2,I2)^T/2, each I2 a spatial cell with two orthogonal modes.
    U=np.tile(np.eye(2),(4,1))/2
    coords=np.array([[i,j,0] for i in range(4) for j in range(2)],float)
    rec=audit(coords+[-1.5,0.,0.],U,np.repeat(np.arange(4),2),'witness')
    records['half_filled_three_cells_two_channels']=rec
    # Three rank-one cells in the Schur relaxation have saturated rows.
    # A_rest has zero pair overlaps, hence A_i A_rest=0; completeness then
    # forces Tr(A1 A2 A3)=(1-d1-d3)b13=0. The Slater three-particle Gram
    # determinant is negative. This is an obstruction to the relaxation,
    # not a negative determinant of any physical projection.
    dt=Fraction(1,2)
    edge=Fraction(1,8)
    cycle=(1-2*dt)*edge
    records['nonphysical_triangle_witness']=dict(
        diagonal=str(dt),unweighted_edge_square=str(edge),remaining_row=str(dt-dt**2-2*edge),
        three_cycle_forced_by_resolution=str(cycle),
        integrated_particle_determinant=str(dt**3-3*dt*edge+2*cycle))
    (OUT/'projector_moments.json').write_text(json.dumps(records,indent=2)+'\n')
    for name,d in records.items():
        print(name,d.get('fixed_nonlocal_G'),d.get('multimode_phase_error_before_correction'),
              d.get('physical_uniform_ball_basis',d.get('physical_over_I')))
if __name__=='__main__':
    main()
