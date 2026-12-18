"""Assemble the checked evidence and all exact certificate payloads into the R6 result."""
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
NAME='FINDINGS_R6.json'

def records(name):
    return [json.loads(s) for s in (HERE/name).read_text().splitlines() if s.startswith('{') and s[1]=='"']

def main():
    old=HERE/NAME
    payloads=json.loads(old.read_text())['exact_payloads'] if old.exists() else {}
    payloads.update({p.name:json.loads(p.read_text()) for p in HERE.glob('*.json') if p.name!=NAME})
    qc=records('check_quartic.log')
    ac=records('check_affine_replay.log')
    grids=records('check_grid.log')
    assert [q['n'] for q in qc]==[1,2,3,5,6,7,9,10,13,14,15]
    assert len(ac)==13 and len(grids)==3 and len(payloads)==15
    assert len(records('check_quintic.log'))==25 and len(records('check_pivot_witness.log'))==2
    ordered=[5,6,7,9,10,13,14,15]
    out={
      'round':6,
      'status':{
        'all_dimension_quartic_requested_finite_degrees':'proved_exact',
        'all_dimension_quartic_unrestricted_all_n_and_C4':'open',
        'd3_quintic_arbitrary_PSD_all_spectra_n_1_through_5':'proved_using_prior_results_and_R6',
        'd3_quintic_arbitrary_PSD_all_spectra_n_6_and_7_and_infinity':'open',
        'd3_quintic_restricted_all_n_including_infinity':'proved_exact',
        'raw_quintic_coefficientwise_Newton_strategy':'exact_counterexamples_at_n_6_and_7',
        'Lean_R6':'not_run'
      },
      'normalization':{
        'finite':'For m gaps let W = h_n(a_word)/binom(n+m-1,m-1) - product(a_word)^(n/m). The defect is the sum of real cyclic B products times W over all labeled words. h_n is the complete homogeneous polynomial. Cyclic marking equates this normalization with the mean of all words with n A and m B.',
        'continuous':'Put A=exp(H/n). W_inf=E exp(S.h_word)-exp(mean(h_word)), S uniform Dirichlet(1,...,1); this gives m! [t^m] Tr exp(H+tB) minus the balanced trace. Jensen gives W>=0 in both models. Weight positivity alone does not control signed cycles.',
        'passage_to_limit':'Given S, draw n iid labels with probabilities S. Their empirical frequency T has uniform law on the m-component weak compositions of n, by the elementary Dirichlet integral. T converges to S, and exp(T.h) is bounded for fixed H. The sum over cycles is finite. A scalar shift of H multiplies the whole defect by the exponential of the shift.'
      },
      'track_A':{
        'theorem':'For every finite dimension, PSD A and arbitrary complex Hermitian B, E_(n,4) holds for every integer 1<=n<=16.',
        'missing_degrees_closed':ordered,'additional_small_directly_checked':[1,2,3],
        'prior_degrees':[4,8,11,12,16],
        'checks':qc,
        'proof':[
          'Use x,y,z,w in cyclic order. The exact target in physical variables is 2*(h_n-C_n*(xyzw)^(n/4)), C_n=binom(n+3,3). With n=4q+r, r=1 or 3, the intermediate reference is (xyzw)^q times the mean of the squarefree degree-r monomials. With r=2 the intermediate is (xyzw)^q*(xz+yw)/2. The n=2 certificate instead uses square roots directly.',
          'The main identity and root correction are sums of an opposite-vertex kernel and its one-step rotation. For fixed endpoints i,k the real path tensor is Re(v_j conjugate(v_l)), v_j=B_ij B_jk. Each outer product of real features therefore contributes an absolute square after summation. Positive LDL pivots supply an exact sum of those squares.',
          'Weights x, (x+z)/2 and xz are positive at positive anchors; middle-node weight yw is a separable multiplier. Where used, the reciprocal of (x+y+z+w)/4 is a positive kernel at fixed x,z by integrating 4 exp(-t*(x+z)) exp(-ty) exp(-tw) from 0 to infinity. Multiplication by such a kernel preserves PSD. Fourth-root substitution is nodewise and preserves this property. Singular A follows by A+epsilon I and continuity.',
          'The generator solves a facially reduced rational affine system. The independent checker reconstructs every lower triangular matrix, multiplies LDL^T, and expands all features, weights, rotations and the cleared polarizing identity in four independent indeterminates. Solver margins are excluded from the proof.'
        ],
        'consequence_for_swapped_PSD':'For 4<=n<=16, E_(4,n) follows for PSD inputs. With r=n/4>=1, ALT gives Tr((B^(1/r) A)^n)<=Tr((A^r B)^4), and the word average is symmetric. This also gives E_(4,5) used below.',
        'prior_evidence':['../lean/AllDimQuartic.lean','../lean/Main.lean','../assault_quartic/e114_certificate.json','../assault_quartic/quartic_search.py','../assault_quartic/verify_quartic.py'],
        'continuous_architecture':{
           'canonical_kernel':'At h_a=a, h_c=c, s=h_i,t=h_j, W=6*exp[a,s,c,t]-exp((a+s+c+t)/4), with confluent divided differences. A rotation-distributed certificate requires a PSD G for each anchor pair such that the four rotated values sum to 4W. The grid certificates give explicit G_entry=C_entry W using rational rotation fractions on the prescribed spectral sets.',
           'finite_rank_obstruction':[
             'Fix a=c=0. Before the balanced rank-one subtraction, the analytic kernel has Taylor coefficient H_pq=6/(p+q+3)!. The leading k-by-k determinant is (-1)^(k(k-1)/2) 6^k product(i!/(k+i+2)!, i=0..k-1). Multiply each row by (k+i+2)!/6 and reverse the columns; the resulting monic falling factorials have degrees 0..k-1 on consecutive integer arguments. Vandermonde gives the formula.',
             'Successive symmetric elimination pivots alternate in sign. Evaluation on 0,epsilon,...,(k-1)epsilon followed by scaled finite differences in each argument tends by congruence to the mixed derivative matrix, which differs from H only by positive factorial scalings. For small positive epsilon the evaluation has floor(k/2) negative directions. Subtracting the balanced rank-one PSD matrix preserves these directions. Thus a PSD G cannot differ from W by a kernel of uniformly bounded rank. This also rules out bounded-rank row/column centering as a repair.',
             'At finite n, both endpoint eigenvalues zero give h_n(0,s,0,t)=sum_(k=0)^n s^k t^(n-k). Evaluation at n+1 distinct positive nodes is Vandermonde-congruent to the reversal matrix, with floor((n+1)/2) negative eigenvalues. The normalization is positive; the balanced term vanishes. If the anchor is required to be an eigenvalue include an extra zero level. Strict negativity persists after a small positive movement of the anchors.',
             'The obstruction is to bounded-rank additive correction of the raw kernel. Unbounded-rank integral kernels, including denominators of the kind already used in the finite certificates, remain possible. No unrestricted rotation-averaged solution or dual obstruction to that entire cone is asserted.'
           ],
           'concrete_raw_kernel':records('check_obstruction.log'),
           'rotation_positive_grids':[z for z in grids if z['m']==4]
        }
      },
      'track_B':{
        'expansion_payload':'quintic_expansion.json',
        'expansion_readout':[
          'Write W_s for the normalized slot weight for visits s. Indices i,j,k below are distinct. For visit counts (4,1,0) with 4 at i the multiplier is 5 z_i^3 p_ij. For (3,2,0) at i,j it is 5(z_i^2 z_j p_ij + z_i p_ij^2).',
          'For (3,1,1) at i it is 10(z_i p_ij p_ik + z_i^2 tau). For (2,2,1) with i,j doubled it is 5(z_i p_ij p_jk + z_j p_ij p_ik) + 10(z_i z_j+p_ij) tau. Sum once for each distinct visit vector. Constant words have W=0. The formulas include the labeled multiplicities.',
          'Oriented flow on each of the three triangle edges has the same net winding. In five steps its absolute value is at most one. Reversal pairs the two orientations, so the only phase dependence is linear in tau, with nonnegative slope.'
        ],
        'PSD_boundary':'Require z_i>=0, 0<=p_ij<=z_i z_j and tau_min<=R, R=sqrt(p01 p02 p12). The attainable interval is [max(-R,(z0 p12+z1 p02+z2 p01-z0 z1 z2)/2),R], by the principal minors and a single free phase. This includes R=0. Positivity for every B is equivalent to positivity at the lower endpoint. The tau>=0 sector is termwise nonnegative.',
        'negative_phase_exact_reduction':[
          'At tau<0 put v=(|tau|/R)^(1/3). Construct C real symmetric with C_ii=z_i and C_ij=-v sqrt(p_ij). Its pair minors increase and det C=det B+(1-v^2) sum_i z_i p_jk>=0. Thus C is PSD.',
          'Write P4 for the sum of nonwinding terms having four off-diagonal steps, and L2 for the nonnegative coefficient multiplying tau from three off-diagonal steps (two diagonal loops). In identical W units, D(B)-D(C)/v^2=(1-v^2)P4+(v-v^3)R L2 >=0. The five-off-diagonal winding terms cancel exactly. Consequently the unrestricted PSD problem at d=3 is equivalent to real PSD matrices with nonpositive off-diagonal entries, up to the trivial nonnegative-phase case.'
        ],
        'unrestricted_finite':{'1,2':'Prior minimum-order results with ALT swap for PSD inputs.',
                               '3':'Use the prior d=3 E_(5,3) with ALT at r=5/3 and symmetry of the word mean.',
                               '4':'Use this round\'s all-dimensional E_(5,4) with ALT at r=5/4.',
                               '5':'Prior d=3 E_(5,5) in ../lean/Main.lean.',
                               '6,7,infinity':'General unrestricted positivity remains open.'},
        'new_all_n_results':{
            'spectral_box_all_PSD':next(z for z in grids if z['m']==5),
            'equimodular_edges':[
              'Index eigenvalues of A (or H) in ascending order. Suppose all off-diagonal magnitudes of B equal r and tau<0. Put rho=v*r by the negative-phase comparison. If z1>=2rho and z0,z2>=z1, positivity holds for all spectra, all n>=1 and infinity. In particular every PSD B with equal diagonals and equal off-diagonal magnitudes qualifies for all phases: its real comparison has eigenvalue z-2rho>=0.',
              'By homogeneity scale rho=1. The comparison matrix has off-diagonal -1 and diagonals (2+s+u,2+s,2+s+w) with s,u,w>=0. All unsigned chart rows are nonnegative by Jensen. For the ten signed rows in these three variables use the exact two-rate certificates. The case rho=0 is immediate.'
            ],
            'arbitrary_edge_magnitudes':[
              'For the outer pair 02 write T_ij=W_(4i,1j)+W_(1i,4j)+W_(3i,2j)+W_(2i,3j). Set U=sum_i W_(3i,1j,1k)+2 sum_{i<j} W_(2i,2j,1k). The scalar certificates establish U<=4 T_02 and U<=6(T_01+T_12) on every ordered spectrum.',
              'Put z_min=min z_i, z_max=max z_i, b=max |B_ij| over off-diagonal entries, and q=|tau|/R in the negative phase. Put S=sum_{i<j} p_ij T_ij. The positive two-off-diagonal terms give at least 5 z_min^3 S. The total adverse phase contribution is at most 10 z_max^2 |tau| U since p_ij<=z_max^2. With the first scalar bound alone, z_min^3 p_02 >= 8 z_max^2 |tau| suffices.',
              'Combining both bounds, U<=sqrt(24)*sqrt(T_02*(T_01+T_12)). Since R=|B_02 B_01 B_12|, R U <= sqrt(24) b sqrt(p_02 T_02)*sqrt(p_01 T_01+p_12 T_12) <= sqrt(24) b S/2. Thus z_min^3 >= sqrt(24) q b z_max^2 suffices, including genuinely negative phases and unequal edges/diagonals. These are sufficient conditions, not a characterization.'
            ],
            'affine_certificate_rows':records('diagonal_shifts.log'),
            'additional_scalar_certificates':[z for z in records('edge_control.log') if z['kind']=='outer' and z['c']==4]+[z for z in records('edge_sectors.log') if z['c']==6],
            'affine_independent_replay':ac
        },
        'two_rate_derivation':[
           'By homogeneity use fifth roots (1,x,xy), x,y>=1. For W use the unnormalized h_n-binom(n+4,4)*(product roots)^n. Multiply by positive powers of x^5-1, (xy)^5-1, y^5-1 clearing the poles. Continuity handles repeated or zero eigenvalues. Partial fractions give a finite sum with rates (a*n+p,b*n+q) and polynomials in n of degree <=4.',
           'At each ordered rate axis lambda define the Newton factor F_k(t)=product_{i<k}(t-lambda_i). The pivot for a pair of axes is sum c_ij F_k(lambda_i)F_l(mu_j). By Newton interpolation of t->x^t and its nonnegative divided differences for x>=1, nonnegative pivots suffice for positivity. Negative pivots alone do not imply a negative function value.',
           'For the ten diagonal rows and the outer comparison, n=1..40 are checked individually. For n=41+M the knots remain strictly ordered; 24 times each pivot is in Z[M]. For the adjacent comparison substitute (x,y)=(u,uv) or (uv,v) to cover the two orders of x,y; the finite bridge is n=1..70 and the tail starts at 71. Both variables in every chart range over [1,infinity).',
           'The generator uses divided differences of t^(n+4). The checker instead extracts [z^n] prod_i(1-t_i*z)^(-s_i) at each pole and compares every affine-key polynomial at n=0..4; degree <=4 makes this an identity. The independent Newton calculation checks every signed digit of the packed coefficient polynomials using an explicit coefficient majorant: at M=1 sum absolute source contributions, then multiply by the maximum knot span at M=1 to the number of possible Newton factors on each axis. All knot differences have nonnegative M coefficients. Choosing the radix above four times this bound prevents carries. Applying the finite results to A=exp(H/n) proves the same continuous families.'
        ],
        'failed_unrestricted_route':{
            'common_multiplier':'(x^5-1)^4 ((xy)^5-1)^4 (y^5-1)^4, fixed axes given by the union of the nonzero supports of the 18 cleared visit weights at that n, zero-based indices.',
            'counterexamples':records('simple_witness.log'),'independent_replay':records('check_pivot_witness.log'),
            'interpretation':'B=diag(sqrt(u)) L(g) diag(sqrt(u)), L the weighted triangle Laplacian in edge order 01,02,12. These PSD rank-two matrices realize the all-negative triangle endpoint. The indicated actual Newton coefficients of the cleared defect are negative. This rules out demanding every pivot be nonnegative for this unmodified full-defect chart; the trace inequality and other chart choices remain open.',
            'additional_search':'Ordering graph edges and vertex congruence parameters produced signed forms with negative values even on small grids. Fixed-pivot AM-GM and Gram searches are diagnostics. Successful individual rows of incomplete chart systems are not used as proofs; both all-edge-order searches in regions_1.log and regions_2.log had failures.'
        },
        'boundary_checks':records('check_quintic.log'),
        'prior_phase_expansion':'../frontier_beyond/e55_three_spectrum.py already classifies the path multiplicities at (5,5); the same combinatorics applies to every n and to the simplex limit.'
      },
      'spectral_box_certificate_method':[
         'The h in each grid record are the distinct levels of H=n log A or of the limiting H, after a common shift. Each level may move independently by the indicated radius. Arbitrary multiplicities and subsets of these levels are allowed in any dimension; points at different energies within one level are not covered by the multiplicity statement.',
         'For each fixed anchor pair (quartic), or fixed initial vertex and central PSD B edge (quintic), the half-path Gram is an entrywise rational fraction times its own W. The orbit sums of these fractions are exactly m for every nonconstant labeled walk. Constant words have W=0. At m=5 the contracted expression is a sum of f* B f with f_k=sum_j phi(j,k) B_kj B_ja.',
         'The conditional sample mean of n+1 draws is the mean of its n-draw leave-one-out means, hence the scalar exponential expectation decreases with n. Endpoint enclosures therefore bracket every n in the specified integer range. At finite n bound each exp(h_i/n) by a rational Taylor sum and positive tail and perform the h_n recurrence with outward-rounded fixed-point integers. At infinity use the complete homogeneous Taylor expansion from the Dirichlet moments. Varying each level by radius eps perturbs either exponential expectation by <=eps exp(max h+eps).',
         'The checker rebuilds rotations using literal labeled paths. For each interval matrix subtract from each midpoint diagonal the sum of its entrywise error radii. This matrix is exactly positive definite by fraction-free LDL and the interval error plus that diagonal majorant is PSD by diagonal dominance. These are rigorous enclosures of transcendental values and exact zero cyclic residuals.'
      ],
      'exact_payloads':payloads,
      'verification':{
        'combined_entrypoint':'verify_all.py',
        'combined_final_log':records('verification.log') if (HERE/'verification.log').exists() else [],
        'entrypoints':['check_quartic.py','check_quintic.py','check_affine.py','check_grid.py','check_obstruction.py','check_pivot_witness.py'],
        'run_from':'attempts/Conjectures/RefinedBMV/general_m_frontier_r6',
        'standard_library_replay':'ulimit -v 920000; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1; nice -n 10 python3 -B SCRIPT',
        'solver_only':'The finite Gram generators use python3 with NumPy, SciPy and Clarabel on CPU. The proof checkers use only the standard library.',
        'execution':'R6 ran CPU-only; no Lean build, GPU, Slurm, commit or push. The initial two exploratory HiGHS launches exited before producing a result. The retained runs explicitly set its threads option to one. No whole-host peak thread count was sampled for the aborted launches.',
        'log_files':sorted(p.name for p in HERE.glob('*.log'))
      }
    }
    assert all(q['polynomial_residual_terms']==q['ldl_residual']==0 for q in qc)
    assert all(q['negative']==q['pole_polynomial_residual']==0 for q in ac)
    assert len(out['track_B']['new_all_n_results']['additional_scalar_certificates'])==3
    old.write_text(json.dumps(out,ensure_ascii=False,indent=1,allow_nan=False)+'\n')
    print(json.dumps(dict(exact_payloads=len(payloads),quartic_cases=len(qc),affine_certificates=len(ac),grid_families=len(grids),
                          added_quartic_pivots=sum(q['positive_pivots'] for q in qc if q['n'] in ordered),
                          bytes=old.stat().st_size)))

if __name__=='__main__':
    main()
