from replay import *
import cvxpy,clarabel,os
def bad(s):raise ValueError(s)
def unique(x):
    if len(x)!=len(dict(x)):raise ValueError('duplicate key')
    return dict(x)
def read(name):return json.loads((ROOT/name).read_text(),parse_constant=bad,object_pairs_hook=unique)
def main():
    phy=read('physical.json')
    extra=read('finite_physical.json')
    for k,row in phy['states'].items():
        row['extended']=extra[k]
    phy['all_passed']=all(row['passed'] and row['extended']['pass_all'] for row in phy['states'].values())
    phy['test_scope']='gates.regression() with original separation and infinite gas checks. gates.physical_gate on two additional four-radius Slaters. New checks use all five screens, PSD trace normalization, contraction block P/Q/G, actual directional window traces, weighted row dual and core tangent. Finite gates use a regularized distance kernel or dominating finite self-cell for the tangent. Symmetry not assumed.'
    cases=[]
    for (f,N),diag,fine in zip(CASES,read('independent.json'),read('finer.json')):
        path=f+str(N)+'.json'
        R=read(path);rec=wider(f,N)
        a=R['combined']; q=R['combined_with_cap']
        cases.append(dict(profile=f,N=N,stage4=diag['diagnosis']['refit']['C'],worst_mode=diag['diagnosis']['worst'],
            dipole=diag['diagnosis']['dipole'],localized_gaussian=R['heat']['replay'][-1]['C'],
            angular_L14=R['angular']['replay'][-1]['C'],clarabel=a['replay'][-1]['C'],clarabel_status=a['status'],
            joint_at_72=a['replay'][1]['C'],joint_plus_QG_at_72=q['replay'][-1]['C'],QG_status=q['status'],
            QG_price_contribution=q['replay'][-1]['capacity'],weights_angular_gaussian=a['weights'],
            finite_angular=fine['C'],margin=PS-fine['C'],triangle_refinements=rec['replay']+[fine],square_replay=diag['independent'],
            highest_l=rec['L'],radial_basis_size=rec['J'],columns_per_l=rec['rank'],factor_status=rec['status'],
            joint_data=path,angular_data=(path+'#/angular' if f=='lane' else 'angular8.json' if N==8 else 'angular64wide.json')))
    asym=affine()
    asym['mu_only_quadrature']=[]
    for n in [96,192,384]:
        S=ShellDual('asymmetric',2,n)
        asym['mu_only_quadrature'].append(dict(n=n,C=S.solve('mu')[0]['C']))
    lean=dict(version='4.34.1',status='candidate_only',new_axioms_allowed=0,proof_run=False,
      core=dict(module='CoreTangent.lean',estimated_LOC=[220,380],
       hypotheses='FiniteRankRDM gamma on EuclideanSpace Real (Fin 3), measurable core A, R>0, u(x)=(R-|x|)/R^2, finite D(rho)=integral k rho rho, integrable 1_A |u| rho. m=integral_A rho.',
       statement='exchangeMagnitude gamma <= D(rho) - (m-1) integral_A u rho + integral_A max(-u,0) rho.',
       proof='Off the null diagonal, on A^2, 2k >= 1/(r+s) >= u(r)+u(s). Bound q by rho rho in the remainder, integrate the signed price by the row and q>=0.',
       reuse=['SchurPSDDuality.exchangeHole_le_density_mul (file qualifier)','integral_exchangeHole_le_density','exchangeHole_symm']),
      application=dict(module='TwoDropletUpper.lean',estimated_LOC=[380,720],
       hypotheses='gamma : FiniteRankRDM n, density gamma = a.e. TwoDroplet.cloudDensity. No projection, Wick, or cell condition.',
       statement='exchangeMagnitude gamma < (1092011/1000000) * TwoDroplet.Icloud and 1092011/1000000 < C_PS.',
       reuse=['TwoDropletMoments.lean: radialBall_integral, newton_outside, radial_energy, core_mass, core_energy, core_halo_disjoint'],
       missing=['translated halo energy and cross term','negative-part polynomial moment','lower bound on Icloud^3, existing upper bound has opposite direction','rational cube comparison']),
      shells=dict(module='LocalizedAngularDual.lean',estimated_LOC=[350,650],
       hypotheses='FiniteRankRDM gamma, bounded measurable real radial factors h_lj, finite continuous real sphere features Y_lm satisfying sum_m Y_lm(u) Y_lm(v)=P_l(u.v), measurable unit direction with specified origin, bounded measurable mu>=0, finite Hartree energy.',
       statement='For F=sum_lj h_lj(r)h_lj(s)P_l(u.v), exchangeMagnitude <= integral mu rho + integral integral [k+F-sym(mu)]_+ rho rho.',
       proof='First prove for arbitrary finite real spatial features via schur_psd_rank1_nonneg and schur_psd_exchange_dual. Supply Y for concrete l by proved coefficient identities or exact polynomial Gram factorizations. No assumed special-function identity for a concrete instance.',
       separate_work=['construct verified finite harmonic features for each used l','polar reduction of signed positive part','interval enclosure of quadrature and Lane-Emden profile','countable extension by spectral sections where applicable']))
    out=dict(probe='5B-0',PS=PS,scope='all_contractions',verdict=dict(
        all_five_numerical=all(max(c['clarabel'],c['finite_angular'],c['square_replay'][-1]['C'])<PS for c in cases),
        concentric_continuum_certificate=False,asymmetric_rational_upper=asym['strict_upper_check'] and asym['below_PS'],
        all_density='undecided',regression_pass=phy['all_passed']),cases=cases,asymmetric=asym,
        diagnosis=dict(data='independent.json',stage3='The p0 64 dipole lower 3.674564883584109 applied to prescribed radial T and diagonal domination, absent from the free positive-part dual.',
            stage4='The radial screen samples only ell=0. The formal maximizing box response p=1{cos(theta)>z} is not an RDM. z=(r^2+s^2-cut^2)/(2rs), cut clipped from 1/(2v). Negative eigenvalues disprove Schur positivity on this grid. No physical saturating rank follows.',
            eigenproblem='sqrt(m_i*m_j)/2 times integral_z^1 P_l(t)dt, l=0..32, 192 radial Gauss nodes, dipole constant vector sqrt(m/N).'),
        mechanism=dict(scope='all_contractions',objective='I^-1 [integral mu dm + integral integral [1/(2d)+F-(mu_x+mu_y)/2]_+ dm dm], dm=rho dx, I=integral rho^(4/3). Pair Gram q=|gamma|^2. Spatial screens pair nonnegatively with q.',
            angular='a=rho^(1/3), t=min(1,a/a_max), h_lj=sqrt(a) sum_i H[l,i,j] P_i(2t-1). F=sum_lj h_lj(x) h_lj(y) P_l(xhat.yhat). Addition theorem gives finite real Gram with 2l+1 features per column. Constant translation kernel 1. mu=a times degree-5 Bernstein polynomial of t with nonnegative coefficients. Every finite L is admissible, no cutoff on gamma.',
            Gaussian='G_p(x,z)=(p a_x^2/pi)^(3/2) exp(-p a_x^2 |x-z|^2)/a_x, zero at a=0. F=sum_j integral_z (sum_i B_ij G_pi(x,z))(sum_i B_ij G_pi(y,z)). Fourier decomposition into weighted plane waves. No delta contact.',
            numerical='Fixed PSD factors via L-BFGS-B, often stopped at iteration budget. Clarabel optimizes both nonnegative weights, an extra 2x2 PSD dipole block and nonnegative Bernstein prices. Replay uses Gram factors after clipping negative eigenvalues. Angular and Gaussian columns fixed before SDP. No global optimality claim.',
            quadrature='Triangle s in [0,1], r=st, d=s-r+2rx; Gauss orders n,n,h. Square replay uses two independent r,s nodes on [0,1], d=max(r,s)+min(r,s)z. The cusp at r=s slows square convergence. No interval error bound.',
            windows='Independent optional comparison. w=(a/a0)^j or (1-a/a0)^j times ((1+u.xhat)/2)^k. Rotation average, regional Tr(B^2)<=floor(M)+frac(M)^2 follows spectrally for all contractions. Wick interpretation only. No window in winning pure angular fit.'),
        restricted_1RDM=dict(scope='rotation_invariant_bandlimited_contractions_only',solver='CLARABEL',data=read('restricted.json'),p0_8_retry_n10=read('retry.json'),
            model='Radial quadrature matrices 0<=G_l<=I, sum (2l+1) diag G_l=m. X_lk=Re(G_l Schur conj G_k) relaxed by PSD entry moments, PSD X, squared row caps with independent nonnegative dual prices, and sampled box. Optional Q and connected G Schur products with I-G and angular window caps.',
            formula='Coulomb coefficient for X_lk is (2l+1)(2k+1)/(2 max(r,s)) times sum_p (l k p;0 0 0)^2 (min/max)^p. Gaunt coefficients rational. No angular Coulomb truncation for the specified gamma cutoff.',
            limit='Radial rho does not imply rotational gamma. Restricted estimates are mesh sensitive and include failed or inaccurate solves. No transfer to arbitrary contractions. No rotation-invariant decomposition for separated droplets.'),
        regression=phy,lean=lean,
        runtime=dict(python=sys.version.split()[0],numpy=np.__version__,scipy=scipy.__version__,cvxpy=cvxpy.__version__,clarabel=clarabel.__version__,
            threads={x:os.getenv(x) for x in ['OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS']},not_run=['Lean','GPU','Slurm','interval proof for shells']),
        discarded=['initial product-grid Gaussian pilot with inaccurate solver statuses','initial joint development evaluation multiplied the Gaussian by one extra d; corrected before recording all five cases','window threshold at unit mass stabilized before replay'])
    raw=json.dumps(out,ensure_ascii=False,allow_nan=False,indent=2)+'\n'
    json.loads(raw,parse_constant=bad,object_pairs_hook=unique)
    (ROOT/'PROBE_5B0_RESULT.json').write_text(raw)
    print(out['verdict'],len(phy['states']),asym['ratio_upper_float'],flush=True)
if __name__=='__main__':main()
