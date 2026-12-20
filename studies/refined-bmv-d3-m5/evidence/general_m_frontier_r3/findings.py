"""Assemble proved statements and their replay evidence from the retained verification logs."""
import json
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

base=Path(__file__).resolve().parent
def rows(name):
    return [json.loads(line) for line in (base/name).read_text().splitlines()]


def assemble():
    degrees={r['n']:r for log in ('finite_gmp.log','finite_extension.log') for r in rows(log) if r['proved']}
    assert sorted(degrees)==list(range(1,17))
    assert len(rows('audit.log'))==16
    grid=rows('certified_landscape.log')
    assert len(grid)==384 and all(g['proved'] and Decimal(g['lower_bound_on_one_minus_sup_ratio'])>0 for g in grid)
    optim={k:rows('landscape_'+str(k if k!='infinity' else 'inf')+'.log') for k in (1,2,3,4,5,10,100,'infinity')}
    assert all(len(v)==48 for v in optim.values())
    detailed={}
    for n,results in optim.items():
        group=[r for r in grid if r['n']==n]
        assert {(r['alpha'],r['beta']) for r in group}=={(r['alpha'],r['beta']) for r in results}
        best=min(group,key=lambda r:Decimal(r['witness_deficit_upper']))
        point=next(r for r in results if (r['alpha'],r['beta'])==(best['alpha'],best['beta']))
        detailed[str(n)]=dict(sampled_sup_deficit_enclosure=[min((r['lower_bound_on_one_minus_sup_ratio'] for r in group),key=Decimal),best['witness_deficit_upper']],
                              best_witness={k:point[k] for k in ('alpha','beta','log_p12_over_p23','log_p13_over_p23')})
    shells=rows('uniform_region.log')
    assert len(shells)==6 and all(sum(Fraction(v,2**int(k)) for k,v in r['certified_by_bisection_depth'].items())==1 for r in shells)
    local=rows('local_operator.log')
    direct=rows('direct_traces.log')
    assert len(direct)==12 and len(local)==40 and len(rows('outer_intervals.log'))==12
    with localcontext() as ctx:
        ctx.prec=75
        bracket_width=max(1-Decimal(g['lower_bound_on_one_minus_sup_ratio'])/Decimal(g['witness_deficit_upper']) for g in grid)
    return {
      'scope':'Round 3. Finite-dimensional complex Hermitian matrices. Analytic proofs and exact computational certificates; no Lean verification in this round.',
      'status':{
        'general_m_dimension_free_local':'proved',
        'd3_quartic_unrestricted_all_n':'open',
        'd3_continuous_quartic_unrestricted':'open',
        'd3_quartic_unrestricted_finite_n_proved_here':list(degrees),
        'uniform_positive_margin_for_rho':'disproved for each n including infinity, also in the distinct-spectrum supremum',
        'd3_quartic_all_n_regions':'proved for the finite gap square, outer region and a neighborhood of each nontrivial binary spectrum described below',
        'counterexample_to_E':'none found',
      },
      'lean':'not_run',
      'conventions':{
        'finite':'H=n log A for positive A; D=average trace of words with n A and m B minus Tr((exp(H/m)B)^m). For fixed finite n, continuity extends global finite-order results to singular PSD A.',
        'infinity':'D=m! [t^m] Tr exp(H+tB)-Tr((exp(H/m)B)^m).',
        'kernel':'For a tuple of logits h, W=E exp(T.h)-exp(mean h). At infinity T is uniform Dirichlet on the (m-1)-simplex. For finite n it is C/n, where C conditional on the Dirichlet point has n multinomial trials. Its unconditional distribution is uniform on weak compositions. The cyclic trace expansion uses this W.',
        'quartic':'Use h=(0,-alpha,-alpha-beta), unless roots are explicitly sorted ascending. p=(p12,p13,p23) are squared edge moduli, v_i=W_iijk, M_ii=sum W_iiij p_ij, M_ij=W_iijj p_ij/2, c=sum W_iijj p_ij^2/2+sum v_i p_ij p_ik. Q=c det M, N=(prod p) v^T adj(M)v, P=Q-N. R=N/Q; rho=sup_p R at one spectrum. On positive distinct spectra, positive p, the binary edge blocks are PD by Round 1/2.',
        'source_correction':'Hägele v1 Theorem 2 and the concluding higher-dimension paragraph treat d=3,m=3,n in {3,4} and list d=3,(4,4) as open. The existing repository report separately records an all-dimensional (4,4) result for Hermitian B. The v1 paper is not the source for that quartic theorem.',
        'sources':['https://arxiv.org/abs/2611.00129v1','../paper/arXiv-2611.00129v1/bmv_lower.tex','../REPORT.md','../general_m_frontier_r2/FINDINGS_R2.json','../general_m_frontier/FINDINGS_GENERAL_M.json']
      },
      'general_m_local':{
        'theorem':'Let m>=3, B PSD for odd m and any Hermitian B for even m. For every finite dimension, every finite n>=1 and infinity, write H=cI+rK, c the spectral midpoint, r=diam(H)/2, ||K||op<=1. If r<=r0(m)=1/[559872 * 4^(m-2) * m^2*(m^2-1)], then D>=exp(c) r^2 S/[8m(m+1)]. Equality is impossible if H and B do not commute. When r=0 the defect is zero.',
        'energy':'In the B eigenbasis let C=[K,B], C_ij=(b_j-b_i)K_ij, S=sum_ij |C_ij|^2 max(|b_i|,|b_j|)^(m-2). S=0 iff C=0. All energies are unnormalized traces.',
        'quadratic':[
          'Put f=1+m/n, with 1/infinity=0. The coefficient after centering is f/(4m(m+1)) times sum_{j=1}^{m-1} -Tr([K,B^j][K,B^(m-j)]). Indeed the covariance entries for the uniform simplex are (m-1)/(m^2(m+1)) on the diagonal, -1/(m^2(m+1)) off it. For C/n they are multiplied by f by conditioning. A double insertion in one gap contributes Tr(K^2 B^m), and two different gaps at distance j contribute Tr(K B^j K B^(m-j)); the cyclic multiplicity and Taylor factor give the displayed formula.',
          'In the B eigenbasis this coefficient is f sum |K_ij|^2 D_m(b_i,b_j)/(2m(m+1)), D_m(a,b)=1/2 sum_j (a^j-b^j)(a^(m-j)-b^(m-j)). For PSD B the commutator trace sum equals sum_{u=0}^{m-2}(u+1)(m-1-u)||B^(u/2) C B^((m-2-u)/2)||_HS^2. Expand both differences of powers and count pairs of exponents with given sum u; there are (u+1)(m-1-u) choices across j.',
          'All summands defining D_m are nonnegative for PSD B, or for even m with real eigenvalues, since j and m-j then have the same parity. The distinct j=1,m-1 terms give (a-b)(a^(m-1)-b^(m-1)). For nonnegative arguments the divided difference is at least max(|a|,|b|)^(m-2). At even m the same holds for two negative arguments by reflection, while opposite signs give (|a|^(m-1)+|b|^(m-1))/(|a|+|b|)>=max(|a|,|b|)^(m-2)/2. Thus the quadratic coefficient is >=S/[4m(m+1)].'
        ],
        'operator_remainder':[
          'For each k, either trace coefficient is 1/k! times a convex combination of traces of words with k K and m B. This follows by multiplying the gap exponential series with nonnegative multinomial weights for any fixed vector T whose entries sum to one. Constant and linear terms cancel. The absolute difference of the real parts of two words bounds the difference of the means.',
          'At most mk adjacent B,K swaps transform one word into another (match ordered B positions). A swap produces ±Tr(CU). Since C*=-C, Re Tr(CU)=Re Tr(C(U-U*))/2. Reversing U uses at most (m-1)(k-1) swaps. Each resulting trace contains two distinct marked C, m-2 ordinary B and k-2 ordinary K. This creates the factor mk(m-1)(k-1)/2.',
          'In any such cyclic trace regard the k factors K or C as edges, and the intervening powers of B as k vertices with total exponent m-2. Use spectral projectors of |B|. Split into shells where the maximum vertex magnitude belongs to [R,2R), R=2^ell. Anchor at the first vertex of magnitude >=R in a fixed linear enumeration, projecting previous vertices below R and all vertices below 2R. The all-zero cycle contributes zero. Only finitely many shells can contribute for fixed finite B. This is an exact projector expansion; no matrix of entrywise absolute values of K is used.',
          'From the anchor follow the two cyclic directions to the first marked edge in each. The two arcs are edge-disjoint and reach different marks. On arc step t through an unmarked K, continue only on |B|>=R(1-t/(2k)); split off the first exit to its strict complement and stop testing that arc. If there is no exit, charge the terminal C. Its starting endpoint has magnitude >=R/2. If an exit occurs, charge the K across the exit. Its endpoint magnitudes differ by at least R/(2k), and the preceding one is >=R/2. Each arc has at most k alternatives, including no exit.',
          'Let E_R^2=sum_{R/2<=max(|b_i|,|b_j|)<2R}|C_ij|^2. A charged C block has HS norm <=E_R. A charged K between P,Q at an exit has ||PKQ||_HS <=(2k/R)||PCQ||_HS <=(2k/R)E_R by the eigenvalue gap. The original uncharged marked block on that arc has operator norm <=4R since ||P[K,B]Q||op<=||PKBQ||+||PBKQ|| and both endpoint magnitudes are <2R. For a reversed edge the same statement follows by adjoints. Thus each arc pays at most 8k E_R when using one HS factor, with its other marked factor accounted for if needed.',
          'Apply trace Hölder with the two charged blocks in HS and all other blocks in operator norm. The m-2 B factors cost at most (2R)^(m-2). For each shell there are at most k anchor choices and k^2 pairs of arc outcomes. For fixed t=max(|b_i|,|b_j|)>0 only R in (t/2,2t] contribute, at most three dyadic values, each R<=2t. Therefore sum_R R^(m-2)E_R^2 <=3*2^(m-2) S. Each marked trace is bounded by 192*4^(m-2) k^5 S, independently of d. This also answers the question for general placements of the m-2 B and k-2 K around two commutators.',
          'A difference of real word traces is bounded by L_m k^7 S with L_m=96*4^(m-2)*m*(m-1). For 0<=r<=1/4, sum_{k>=3} k^7 r^(k-2)/k! <=729r: the first term is (3^7/6)r and successive ratios are <=(4/3)^7/16<1/2. At r<=r0, 729r L_m<=1/[8m(m+1)]. Subtract from the quadratic lower bound and restore exp(c).'
        ],
        'checks':{'symbolic':'local_operator.py and local_operator.log: exact coefficient matching for m=3..32, rational scalar lower bounds and tail constants.',
                  'matrix_draws':33,'dimensions':[10,20,50],'degrees':[3,4,5,6,7,8,10],'word_pairs':sum(r.get('word_pairs',0) for r in local),
                  'maximum_relative_quadratic_error':max(r.get('max_second_relative_error',0) for r in local),
                  'direct_entry':'direct_traces.log contains 12 independent 92-decimal trace evaluations at r0, finite n=2 and the continuum for each dimension/domain pair. The continuum exponential is truncated after six K insertions with the stated norm tail; decimal measurements are numerical cross-checks.'}
      },
      'finite_global':{
        'theorem':'For each n listed in status, all d=3 PSD A and all Hermitian B satisfy E_(n,4) globally. For these n the supremum of rho over all distinct spectra is exactly one.',
        'certificate':[
          'Order the fourth roots of A increasingly, divide by the smallest positive root and put roots=(1,1+u,1+u+w). All u,w>0 occur. Multiplication of all eigenvalues by the same scalar preserves the sign. For a label tuple I use integer polynomial Wtilde=h_n((t_i^4)_{i in I})-C0(prod_{i in I}t_i)^n with C0=binom(n+3,3); this equals C0 W. The complete homogeneous polynomial is computed by multiplication of its four geometric generating factors.',
          'Take g_ij=(t_j-t_i)t_j^(2n-1) for i<j; introduce scaled edge coordinates q_e=g_e p_e. Multiply 16*C0^4*P(q_e/g_e) by prod_e g_e^4. Every edge exponent in P is at most four (the matrix from a single edge has rank two). This clears denominators and produces degree at most 30n in (u,w): four degree-4n weights and seven degree-2n factors. The factor 16 arises by doubling M,c,v simultaneously. For every one of the six q orderings write q_max=X+Y+Z, q_mid=Y+Z, q_min=Z. X,Y,Z range over the nonnegative orthant.',
          'finite_charts.py expands the resulting quintics and verifies that every coefficient in u,w,X,Y,Z is a nonnegative integer. For each p monomial k the chart multipliers follow by the binomial theorem. To check all spectral coefficients at once set u=T and w=T^(D+1), D>=30n. The maximum exponent of either variable is <=D, hence spectral monomials have distinct encodings.',
          'Take T=2^(8L) with T>2H, H=10^6*3^5*(2C0)^5*4^D. This is an a priori l1 coefficient bound: at (u,w)=(1,1) the largest root in the charts is <=4, each signed Wtilde has norm <=2C0*4^(4n), each doubled M entry <=4 such norms, c <=9, and each doubled v <=2. Bounding the six determinant and eighteen adjugate products gives a factor <10^6. The seven g factors add at most 4^(14n) and the p chart adds at most 3^5. Thus balanced base-T digits recover the actual signed coefficients. In bit-parallel mode the lowest negative coefficient would set its high bit, since all preceding digits are nonnegative. The all-zero sign-bit check is exact.',
          'Nonnegative coefficients imply P>=0 in all sectors. The exact Schur reduction then implies the original trace inequality. Continuity of the trace polynomial in the roots and entries of B handles coincident eigenvalues, vanishing edges and zero eigenvalues. The collision formula below gives sharpness of the uniform rho bound.',
        ],
        'per_order':{str(n):degrees[n]['positive'] for n in sorted(degrees)},
        'logs':['finite_charts.log','finite_gmp.log','finite_extension.log','audit.log'],
        'independent_replay':'audit.py reconstructs all 81 walking terms from ordinary weak compositions for 48 signed real matrices across n=1..16, checks the Schur identity, and independently evaluates the six chart substitutions at integer arguments. The initial pure-Python and GMP digit counts agree on their overlapping degrees.',
        'limitation':'The positive-coefficient calculation is finite for each specified n. No induction or all-n positivity argument for these coefficients is established.'
      },
      'sharpness_and_obstruction':{
        'collision':'Relabel to a singleton 0 and equal pair 1,2. Let x=p01,y=p02,z=p12, a=W0001,b=W0111,h=W0011/2. Then M=[[a(x+y),hx,hy],[hx,bx,0],[hy,0,by]], v=(2h,b,b), c=h(x+y)^2+b(x+y)z. Direct multiplication gives M^{-1}v=(0,1/x,1/y), so R=bz/[h(x+y)+bz]. For any fixed positive width on either collision wall, rho=1; send z/(x+y) to infinity. Continuity at each finite positive x,y,z yields the lower bound one even for the supremum over distinct spectra. At the scalar spectrum R itself is undefined.',
        'one_star':'Choose singleton index 0, put a_j=W000j,b_j=W0jjj,h_j=W00jj/2,s_j=a_j-h_j^2/b_j, j=1,2, and h3=W1122/2. Write L=v0-h1*v1/b1-h2*v2/b2. Remove the PSD 12 edge block to obtain Mstar<=M. Explicit Schur elimination gives xy*v^T Mstar^{-1}v=y*v1^2/b1+x*v2^2/b2+L^2 xy/(s1 x+s2 y). Meanwhile c/z>=v1*x+v2*y+2 sqrt(h3*(h1*x^2+h2*y^2+v0*x*y)) by AM-GM. These two expressions give a low-rank sufficient test involving the 12 weights and a single projective coordinate x:y.',
        'compact_collision_neighborhood':[
          'At a nontrivial collision b1=b2=v1=v2=b>0, h1=h2=h>0, s1=s2>0 and L=0. For a signed gap delta separating the pair while keeping the singleton fixed, the values b1,v1,v2,b2 have expansions b, b+d*delta, b+2d*delta, b+3d*delta to first order, by symmetry in the three equal arguments. Thus v2^2/b2-v1 and v1^2/b1-v2 both vanish to second order, while L=O(delta). All second derivatives are bounded on compact log sets uniformly in n by differentiating the simplex/count expectation; the balanced exponential has the same property.',
          'The positive collision values b,h,s have uniform positive lower bounds over any compact interval of nonzero singleton gaps and n in {1,2,...,infinity}. The parameter set 1/n together with 0 is compact, the expectations converge uniformly on compact log sets (bounded derivatives and Dirichlet-multinomial convergence), and the binary edge matrix is strictly PD at every point including infinity. Also h3 >= c delta^2 by the Jensen variance lower bound for the repeated-pair word, uniformly in n. The extra square-root term in c/z is at least c1 |delta|(x+y), while the residual in the Schur formula is at most c2 delta^2(x+y). This proves a uniform open neighborhood of each such compact collision arc. It also proves rho->1 there: the upper bound holds in this neighborhood and the collision witnesses provide liminf>=1. The radius in this compactness statement is existential.'
        ],
        'failure_of_diagonal_bounds':'For any positive diagonal D<=M, sign involution J=diag(-1,1,1) leaves D invariant. Hence v^T D^{-1}v=(Jv)^T D^{-1}(Jv)>=(Jv)^T M^{-1}(Jv). boundary.log gives an exact distinct-spectrum n=1 witness where the latter times xyz/c exceeds 3 while the true R<1. This excludes every positive diagonal lower bound at that point, even one allowed to depend nonlinearly on p.',
        'exact_cases':rows('boundary.log')[:3],
        'equal_gap_small_scale':rows('scalar_limit.log')[0],
        'equal_gap_explanation':'At h=(0,t,2t) the scaled weights W/t^2 approach a common multiple of sum_{i<j}(hhat_i-hhat_j)^2, hhat=(0,1,2) with positions in the word repeated as usual. The finite factor 1+4/n cancels in R. At the limiting weights each two-vertex block is gap^2 [[3,2],[2,3]] up to the same factor. Thus for all small t the scaled M uniformly dominates a positive constant times diag(incident edge sums), and scaled c dominates a constant times sum p_e^2. On the normalized p simplex this bounds R by a constant times sum_i prod(p)/(incident sum_i); the bound vanishes uniformly towards the boundary. Interior continuity gives convergence of the suprema. scalar_limit.py proves the exact sharp maximum using six charts centered at (1,(sqrt(1729)-15)/64,1), and checks the signs of all coefficients in the quadratic number field.',
      },
      'outer_region':outer_proof(),
      'uniform_gap_square':{
        'theorem':'For 1<=alpha,beta<=3/2 the unrestricted d=3 quartic holds for all n including infinity.',
        'method':[
          'The finite prefix through 12 already has a global certificate. uniform_region.py covers every n>=13 and infinity by six bands. For any fixed four logits, W_n decreases to W_infinity by the conditional power-mean representation from Round 2. This supplies both endpoints of each n band.',
          'For a fixed tuple, subtract its smallest logit and express its nonnegative gaps using nested groups. Let U,T be the simplex mass or count proportion on the larger and smaller nested label groups, of sizes s and t. Conditional on U the smaller group has mean t*U/s by exchangeability. For i,j>=0, conditional Jensen gives E U^i T^j >=(t/s)^j E U^(i+j)>=(EU)^i(ET)^j, also when a group is empty by direct inspection. Thus exp(-min h)*W has nonnegative power series coefficients in the two positive successive gaps. A rectangle of gaps can be enclosed using its two diagonal corners with the appropriate exp(min h) ratios. The code uses the first and last n too.',
          'Convert interval errors into a lower bound on the quadratic form before taking a determinant. For each off-diagonal h_ij use its midpoint and subtract its half-width from both incident diagonal coefficients. For v_i use its midpoint in the linear force. With eta_i its half-width, 2 eta_i sqrt(xyz)|z_i| <= eta_i [z_i^2(p_ij+p_ik)+p_jk(p_ij+p_ik)]/2. Use lower endpoints in the constant c and the original diagonals and subtract these charges. Check strict PD of every resulting edge block. Six projective charts of the resulting Schur quintic enclose all p. All arithmetic uses directed decimal rounding, with correctly rounded exp widened by one representable value on either side.',
          'Every bisection partitions the full parent rectangle exactly; depth counts give exact area fraction one for every band. The recorded 5001 accepted boxes cover the stated square.'
        ],
        'replay':shells,
        'failed_wider_attempt':'The same interval bands and row reserves left boxes unresolved in [1/2,2]^2. That larger square is not claimed.'
      },
      'landscape':{
        'coverage':'48 pairs of positive rational gaps per n for n=1,2,3,4,5,10,100,infinity. Includes gaps from 1e-24 to 1000, both imbalanced directions, twelve equal-gap scales, and the broad joint and one-gap separation regimes. Spectral collisions are treated analytically.',
        'projective_search':'Scale p23=1; log p12 and log p13 are free. Optimize log(P/Q) from four starts following a coarse log grid. Use adaptive multiple precision for coefficients, verify each candidate independently through a correlation-scaled direct Schur solve and quintic evaluation. At each spectrum, Newton refinement uses exponent means and covariance matrices to evaluate the log-polynomial gradient and Hessian in multiple precision. Machine precision estimates of 1-R are avoided in extreme tails.',
        'certification':'At each exact spectral node choose positive chart axes from the candidate log p. In each of six complete projective order sectors expand P and Q, and check all present Q coefficients are strictly positive. Take gamma as the minimum of the outward lower ratios of corresponding coefficients. Then P-gamma Q has nonnegative coefficients in every sector, so 1-rho>=gamma for every p. Directed evaluation at the single candidate gives the opposite enclosure. Thus every sampled (n,alpha,beta) has a rigorous enclosure of the global optimum over p. The worst relative width, measured on the deficit itself, is recorded below.',
        'certified_points':len(grid),'per_n_sampled_supremum':detailed,'max_relative_enclosure_width_on_deficit':str(bracket_width),'polished_stationary_points':sum(r['mp_stationary'] for group in optim.values() for r in group),
        'global_interpretation':'The unrestricted supremum over n,alpha,beta is >=1. Every certified finite degree has supremum exactly 1. All 384 positive spectral nodes have rho<1. A supremum larger than 1 at an unverified order and spectrum has not been excluded; no global upper bound 1 is claimed.',
        'logs':['landscape_1.log','landscape_2.log','landscape_3.log','landscape_4.log','landscape_5.log','landscape_10.log','landscape_100.log','landscape_inf.log','certified_landscape.log']
      },
      'reproduction':{
        'cwd':'Directory containing this file. Set OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 and use nice -n 10 with python3 -B. Commands below are the Python arguments following -B.',
        'packages':{'local_operator.py':['numpy'],'audit.py':['sympy','numpy (via ../general_m_frontier_r2/quartic.py)']},
        'commands':['local_operator.py','direct_traces.py','boundary.py','scalar_limit.py','outer.py','outer_intervals.py','audit.py','finite_charts.py 1 2 3 4 5','finite_charts.py 1 2 3 4 5 6 7 8 9 10 11 12 --gmp','finite_charts.py 5 13 14 15 16 --gmp','landscape.py N (N individually 1 2 3 4 5 10 100 inf)','certify.py --workers 3 landscape_*.log','uniform_region.py','findings.py'],
        'resource_use':'Single-thread CPU workers. The large finite certificate worker was capped at 1850000 KiB virtual memory; numerical workers used smaller individual limits. Logs contain scalar certificates, bounds and direct verification results.',
        'verification_scope':'Symbolic identities, coefficient signs, interval chart enclosures and numerical probes are distinguished above. No Lean build, formal proof audit, external reviewer, Git commit or Git push was run.'
      },
    }


def outer_proof():
    return {
      'theorem':'For every finite n>=1 and infinity, d=3 and arbitrary Hermitian B, E_(n,4) holds throughout alpha>=4096, 0<=beta<=exp(alpha/128). The singleton is the largest log eigenvalue 0, the other two are -alpha and -alpha-beta.',
      'proof':[
        'Use the one-star Schur bound in sharpness_and_obstruction. For finite n set F=1/binom(n+3,3), s=alpha or alpha+beta, x=exp(-s/n), u=1/(1-x), d=u-1. Subscripts 1,2 indicate the low roots. With t high roots and l=4-t low roots, the mean is F sum_{k=0}^n binom(n-k+t-1,t-1) h_k(x_low). Define its model by extending the sum to infinity using the same polynomial binomial in k. The balanced exponential is excluded from the model.',
        'For a single low type j, b_j^0=F u_j^3, h_j^0=F u_j^2(n+1-2d_j)/2, a_j^0=F u_j[(n+2)(n+1)-(2n+2)d_j+2d_j^2]/2. For the triangle, v_j^0=F u_j^2 u_k, v_0^0=F u_1u_2(n+1-d_1-d_2). These follow by summing geometric series and their first two moments. Then (v_k^0)^2/b_k^0=v_j^0, the model L is zero, and s_j^0=a_j^0-(h_j^0)^2/b_j^0=F u_j(n+1)(n+3)/4.',
        'For min(s_low)>=a>=8, also with real parts in place of s, the absolute tail after k=n is at most 480 exp(-7a/8). In fact the product of the two binomial factors bounding each term is <=(k+3)^2<=16k^2, F<=6/n^3, exp(-ak/n)<=exp(-7a/8) exp(-k/n), and sum k^2 exp(-k/n)<=integral_0^infinity (x+1)^2 exp(-x/n)dx<=5n^3. Subtracting the balanced term costs at most exp(-l a/4). This argument includes the division by two defining h. For real beta>=0 use a=alpha. Also allow complex beta in the disk |beta|<=2 and use a=alpha-2. In both cases take errors E_b=4096 exp(-3alpha/4) for b_j,v_j, E_h=4096 exp(-alpha/2) for h_j,v_0, E_a=4096 exp(-alpha/4) for a_j. Actual and model entries have modulus <=4: the true mean and balanced term each have modulus <=1 and the model error is <1.',
        'Let S=2 exp(alpha/128), which exceeds alpha+beta in the stated real region and |alpha+beta| on the disk. Indeed alpha<=exp(alpha/128) for alpha>=4096. From |1-exp(-s/n)|<=|s|/n on Re s>=0 and F>=1/(4n^3), |b_j^0|>=1/(4S^3). For real s, d_j<=n/s, so h_j^0>=1/(16S^2), and s_j^0>=1/(16S). The errors imply |b_j|>=1/(8S^3) even on the disk; for real s they give h_j>=1/(32S^2) and s_j>=1/(32S). For the latter bound, changing a-h^2/b costs <=577 S^6 E_a. All these smallness conditions follow from the final scalar bound below.',
        'For A_j=v_k^2/b_k-v_j, uniform quotient perturbation gives |A_j|<=577 S^6 E_b<=2^22 S^6 exp(-3alpha/4); for L it gives |L|<=1153 S^6 E_h<=2^23 S^6 exp(-alpha/2). Indeed each quotient of two numerator factors divided by b costs at most (8*8 S^3+16*32 S^6) times its largest input error, at most 576 S^6 times that error. Apply this to the exact model identities. On the disk these functions are holomorphic because the b_j have no zeros. At beta=0 each A_j has a double zero by the collision derivative calculation, and L has at least a simple zero. The maximum modulus principle applied to the divided functions on the disk of radius 2 therefore adds factors beta^2 and beta respectively for 0<=beta<=1.',
        'Set t=min(1,beta). The excess of the upper star numerator over v1*x+v2*y is at most 2^52 S^13 exp(-3alpha/4) t^2 (x+y). Here xy/(s1 x+s2 y)<=32S(x+y). For the missing edge use h3>=2^-60 S^-2 exp(-alpha) t^2. To verify this, W_n(0,0,-beta,-beta)>=W_infinity. At 0<=beta<=32 Jensen with second derivative >=exp(-beta) and Var(Beta(2,2))=1/20 gives W_infinity>=exp(-beta) beta^2/40. At beta>=32 integrate 6u(1-u)exp(-beta u) on 0<=u<=1/beta to get >=1/(2 beta^2); exp(-beta/2)<=1/(4 beta^2). Restore the factor exp(-alpha)/2. The elementary bounds e<3 and 80*3^32<2^60 suffice.',
        'Consequently the square-root reserve in c/z is at least 2^-32 S^-2 exp(-alpha/2) t (x+y). It exceeds the upper residual at beta>0 since 2^84 S^15 exp(-alpha/4)=2^99 exp(-17alpha/128)<1 for alpha>=4096. The same bound implies 2^27 S^7 exp(-alpha/4)<1 used for s_j and the other denominators. At beta=0 use the exact collision formula. Boundary p follow by continuity. The finite-n estimates are uniform, so the continuous comparison follows by the Dirichlet-multinomial limit at fixed H,B.'
      ],
      'rho_at_infinity':'For fixed finite n, as alpha->infinity both low fourth-root arguments exp(-s_j/n) tend uniformly to zero, for any beta>=0. The high-dependent b_j,v_j tend to F, h_j to F(n+1)/2, v0 to F(n+1), s_j to F(n+1)(n+3)/4. The one-star formula after dropping its nonnegative reserve yields limsup rho<=1 uniformly in beta by normalizing x+y=1. Conversely x=y=1,z=exp(alpha/2) makes the low block and h3*z negligible (all low weights are <=exp(-alpha)); it attains R->1. At infinity, for beta/alpha bounded, put l1=alpha, l2=alpha+beta: b_j~6/l_j^3, h_j~3/l_j^2, a_j~3/l_j, v_j~6/(l_j^2 l_k), v_0~6/(l1 l2). These follow by taking n->infinity in the explicit models, with the exponentially small remainder. Their leading terms give L cancellation and v_j^2/b_j~v_k. The same edge witness has R->1 since all inverse star scales grow only polynomially; the exterior theorem gives rho<=1 eventually. This includes fixed beta, equal large gaps and comparable large gaps.',
      'exact_algebra_log':rows('outer.log')[0],
      'interval_evaluations':rows('outer_intervals.log')
    }


if __name__=='__main__':
    data=assemble()
    (base/'FINDINGS_R3.json').write_text(json.dumps(data,indent=2,ensure_ascii=False,allow_nan=False)+'\n')
