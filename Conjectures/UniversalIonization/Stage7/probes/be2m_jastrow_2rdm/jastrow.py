"""Transport the physical core projection; provide uniform continuum Schur estimates."""
import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

ROOT=Path(__file__).resolve().parent
REF=ROOT.parent/'newtool_feshbach_be2m'
Z=F('-14.667356')


def run():
    core=json.loads((REF/'core_gap.json').read_text())
    glob=json.loads((REF/'continuum.json').read_text())
    rows=[]
    # P=N_up N_down, occupation of the two spin partners of the exact ball ground
    # orbital. n_sigma=sum_i p_sigma(i) is an orthogonal projection on wedge^N.
    # For each pair v=1/r_ij and each i in the pair, ||[v,p_sigma(i)]||<=||v p||.
    # Translated Hardy in x_i gives ||v p||<=2||grad u|| uniformly in x_j.
    # For t=||grad u||, -8+(t-4)^2/2 <= e_1 <= -335/42 (trial).
    # Hence t <= 4+sqrt(1/21)<17/4. Counting n_up,n_down gives 60 commutators.
    coupling=2 * 6 * 5 * 2 * F(17,4)
    for radius in (12,16,20,25):
        pick=lambda rr: next(x for x in rr if x['R']==radius and x['N']==6
                              and not x.get('core_hole_complement',False))
        cr=pick(core); assert F(cr['trial_nuclear_upper'])<=-F(335,42)
        qfloor=F(cr['complement_lower'])
        floor=F(pick(glob)['twice_spin_bounds']['0'])
        # Schur lower on P in the convention A-z-S(z). From H>=floor and
        # the spectral theorem for C>=qfloor, S(z)<=rho*(A-floor).
        rho=(qfloor-floor)/(qfloor-Z)
        norm_upper=coupling**2/(qfloor-Z)
        # uniform scalar lower via min_{a>=floor} a-z-min(B,rho*(a-floor)).
        schur_lower=floor-Z-norm_upper*(1-1/rho)
        # The spectral lower floor itself also implies Schur(floor)>=0.
        # Different projection: physical space J_beta Ran(P), beta=10000;
        # u_beta(r)=r/(2(1+beta*r)). If q perp J_beta Ran(P), P J_beta q=0.
        # ||Pq|| <= ||1-J_beta/s|| <= tanh(15/(4*beta)) < delta with s=(1+sup J)/2.
        # Block expansion uses a=P H P>=floor, C>=qfloor, ||QHP||<=coupling.
        beta=10000
        delta=F(15,4*beta)
        qnew=qfloor-(qfloor-floor)*delta**2-2*coupling*delta
        assert qnew>Z
        # For a tilted projection an energy-relative Schur estimate follows by
        # the variational definition of the inverse quadratic form at floor.
        # If C'>=qnew and H>=floor, S'(z)<=(qnew-floor)/(qnew-z)*(A'-floor).
        # This remains meaningful for a form coupling with no L2 norm estimate.
        # u_beta''(0)=-beta; pair effective value at coalescence is 3 beta-1/4.
        rows.append(dict(R=radius,correlated_core=dict(
                             physical_P="orthogonal projector onto J_beta Ran(P)",
                             weighted_P="orthogonal projector onto Ran(P) in J_beta^2 dx",
                             beta=beta,pair_limit=str(3*beta-F(1,4)),angle_sine_upper=str(delta),
                             QnewHQnew_lower=str(qnew),QnewHQnew_minus_z=str(qnew-Z),
                             Snew_z_upper_as_multiple_of_Anew_minus_L=str((qnew-floor)/(qnew-Z)),
                             norm_bound=None),
                         QHQ_lower=str(qfloor),QHQ_minus_z_lower=str(qfloor-Z),
                         QHP_operator_norm_upper=str(coupling),S_z_operator_norm_upper=str(norm_upper),
                         resolvent_ratio_upper=str(rho),schur_A_minus_z_minus_S_z_lower=str(schur_lower),
                         continuum_E_lower=str(floor),E_lower_minus_z=str(floor-Z)))
    result=dict(z=str(Z),J="exp(sum_{i<j} u(r_ij)), u(r)=r/(2*(1+r)); 1<=J<=exp(15/2)",
       domain="Dirichlet (B_R)^6 or full space; self-adjoint realization U^{-1}HU on U^{-1}Dom(H), U=J, from weighted L2 to ordinary L2.",
       log_gradient="b_i=sum_{j!=i} e_ij/(2*(1+r_ij)^2); drift=-sum b_i.grad_i",
       pair_effective="(r+2)/(1+r)^2+1/(1+r)^3-1/(4*(1+r)^4)",
       pair_limit_at_zero="11/4",pair_nonnegative_upper="11/4",
       triple_effective="-sum_i sum_{j<k; j,k!=i} u'(r_ij)u'(r_ik) e_ij.e_ik",
       triple_absolute_upper=str(6*comb(5,2)*F(1,4)), max_norm_gradient_each="5/2",
       projection="P_J=J^-1 P J; C, QHP, its norm and the entire Schur operator are unitarily conjugate, including on the ball. Drift reintroduces derivatives; pointwise V_eff alone does not control another projection.",
       boundedness="For this P, QHP was bounded already. V_ij p_i is bounded by translated Hardy. [V_ij,p_i] has norm <=||V_ij p_i|| by its off-diagonal self-adjoint block form up to sign. h commutes with occupations. On antisymmetric space ||[V,P]||<=||[V,n_up]||+||[V,n_down]||; single-pair bounds are taken before antisymmetric restriction.",
       cusp_scope="Removes the scalar potential pole at electron coalescence; same-spin antisymmetric leading l=1 wave has its own 1/4 radial cusp. No uniform small-variance estimate follows from the scalar cancellation.",
       alternative_projection="Orthogonal weighted projection onto an untransported core ansatz is different. For beta=10000 an angle estimate certifies a positive complement gap and a relative form bound, given below. At beta=1 the angle bound does not certify a complement gap for JP.",
       semiboundedness="At the imported global lower L the transported Feshbach form is nonnegative. At reference z the bound on S(z) is uniform but too large. E_lower is the imported unrestricted certificate, transported exactly, not a new Jastrow energy improvement.",
       continuum=rows)
    (ROOT/'jastrow_continuum.json').write_text(json.dumps(result,indent=2)+'\n')


def finite():
    sys.path.insert(0,str(REF))
    import numpy as np
    from scipy.sparse import eye
    from scipy.sparse.linalg import spsolve
    from sectors import angular_integrals,ci_matrix,lowest
    h,v,_,_,m=angular_integrals(25,True)
    mat,dets=ci_matrix(h,v,6,m)
    energy,x=lowest(mat,True)
    p=np.array([mask&3==3 for mask in dets])
    c=mat[~p][:,~p]; b=mat[~p][:,p]
    u=x[p]/np.linalg.norm(x[p]); residual=b@u
    gap=lowest(c)-float(Z)
    sub=float(residual@spsolve((c-float(Z)*eye(c.shape[0])).tocsc(),residual))
    var=float(residual@residual)
    row=dict(R=25,N=6,spin_orbitals=20,finite_projection="compressed nuclear 1s",
             finite_ground_energy=energy,variance_along_normalized_P_ground_component=var,
             finite_Q_gap=gap,finite_schur_directional=sub,finite_CS_directional=var/gap,
             finite_CS_to_Schur=(var/gap)/sub,status="floating Galerkin diagnostic; unchanged by joint unitary transport")
    (ROOT/'jastrow_finite_comparison.json').write_text(json.dumps(row,indent=2)+'\n')
    print(row,flush=True)


if __name__=='__main__':
    run()
    finite()
