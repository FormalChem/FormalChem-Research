"""Bundle Round 7 machine-readable statements, exact payloads, and run metadata."""
from pathlib import Path
import json
HERE=Path(__file__).resolve().parent

def records(f):
    return [json.loads(l) for l in (HERE/f).read_text().splitlines() if l.startswith('{"')]

def render():
    def pick(f,key):return [x for x in records(f) if x['check']==key]
    from verify import GRID5_LDL, read
    names = {p.name for p in HERE.glob('*.json') if p.name != 'FINDINGS_R7.json'}
    payloads = {name: read(name) for name in sorted(names | {GRID5_LDL})}
    pooled=sorted(x['total_sum_power'] for k,x in payloads.items() if k.startswith('pooled_dual_'))
    numerical=payloads['hermitian_search.json']
    data=dict(round=7,
      status=dict(all_dimension_E66_Hermitian='open',unrestricted_rotation_averaged_kernel='open',
          polynomial_half_path_cone_degree_six='infeasible_exact',single_total_sum_denominator_powers=[0,1,2,3],
          pooled_total_sum_denominators_ruled_out_through=max(pooled,default=0),all_dimension_binary_E66='proved_exact',
          all_dimension_three_spectrum_E66_arbitrary_positions='partial',all_dimension_four_five_spectrum_E66_arbitrary_positions='partial',
          unrestricted_d3_E65_E75_E85_C5='open',fixed_invariants_real_rank_two_minimizer='false_exact',
          unrestricted_sign_equivalence_to_real_rank_two='open',all_n_quintic_normalized_diagonal_sector='proved_exact',
          lean='not_run'),
      definitions=dict(finite='A is PSD. For a cyclic m-tuple of eigenvalues a, C=binom(n+m-1,m-1), W=h_n(a)/C-(prod a)^(n/m). D is the sum of W times the real cyclic product of B entries over all labeled closed walks. Equivalently subtract the balanced trace from the normalized word mean. h_n is complete homogeneous.',
          continuous='For a cycle of eigenvalues h of H, W_inf=E exp(S.h)-exp(mean h) with S uniform on the m-simplex of probability vectors (dimension m-1). Use A=exp(H/n) for the finite-to-continuum limit.',
          normalization='Some certificates multiply W by the positive C. The finite grids also divide out the positive product of sixth roots to the n-th power. Reinsert that product by diagonal congruence on B.'),
      track_A=dict(
        finite_spectrum=dict(orders=[3,4,5,6,7,8,12],sixth_roots='1+j/10 for j=0,...,d-1. The physical levels are the sixth powers; a common positive scale is arbitrary.',
          checks=pick('build_factors.log','finite_spectrum'),neighborhoods=records('grids_box.log'),
          neighborhood_argument=(
              'Group slots by label with multiplicities a_i and degree totals k_i. In 1+W the term with '
              'e_i=6k_i-n a_i has center value c_e=prod_i[binom(k_i+a_i-1,k_i) x_i^e_i]/binom(n+5,5). '
              'The exponents sum to zero and their positive part sums to at most 6n-n, so ||e||_1<=10n. '
              'For relative sixth-root radius delta put h=delta/(1-delta). Each direct or inverse factor '
              'differs from 1 by at most h. The binomial expansion and 10nh<1 give '
              '|Delta W| <= h/(1-10nh) sum_e c_e ||e||_1. Keep each rotation fraction G_j/W_j, '
              'multiply its absolute value by the word error bound, and subtract the row sums rounded '
              'up to multiples of 1/10^13 from the center diagonal. The resulting positive LDL covers '
              'all symmetric perturbations within those entry bounds and arbitrary spectral multiplicities. '
              'block_minimum_lower_pivots lists the exact minimum LDL diagonal per block in anchor order (a,c), c varying fastest.'),
          explicit_LDL='For each main grid block, scale*M=L diag(scale*d) L^T. In the payload let p[-1]=1; d[k]=p[k]/(scale*p[k-1]); the subdiagonal entries of unit-lower L in column k are stored column numerators divided by p[k]. Every entry of L diag(d) L^T is independently compared to the matrix.',
          orbit_contraction='Fix actual opposite endpoints a,c and index the Hilbert-Schmidt paths P_a B P_i B P_j B P_c by ordered interior spectral labels (i,j). The six-cycle is the inner product with a second path in reverse order. Cyclic allocation to the six rotations and a PSD matrix for each ordered anchor pair gives nonnegativity for any Hermitian B. A dropped constant row in a same-anchor block has zero entries.'),
        continuum_of_finite_spectra=dict(binary='All choices 0<=a<=b, all multiplicities.',three='For distinct a<b<c, all multiplicities, 1/16<=(b-a)/(c-a)<=15/16. This includes a=0 and has no restriction on c/a.',
          argument='By homogeneity write the physical levels as s+(0,t,1), s>=0. The coefficient of s^(6-k) in the unnormalized target is binom(11,6-k) h_k(g)-462 e_k(g) for g the six visited gaps. This follows by expanding prod(1-z(s+g_i))^-1 and prod(s+g_i). k=0,1 vanish. On each interval use a Bernstein matrix for each coefficient; nonnegative Bernstein weights preserve PSD. The checker independently tests the degree-k cyclic polynomial at k+1 rational points on every labeled word and checks every rational matrix. For two levels put g in {0,1}.',
          checks=pick('other_exact.log','three_level_sextic_band'),binary_checks=pick('examples_exact.log','arbitrary_binary_spectrum'),
          gaps='The open intervals (0,1/16) and (15/16,1) are unproved in general. The fixed-grid neighborhoods are separate sufficient conditions.'),
        polynomial_obstruction=dict(
          target='F=h_6(x0,...,x5)-462*x0*x1*x2*x3*x4*x5. Let S=sum x_i. For denominator S^j allow a homogeneous half-path polynomial f(x0,x1,x2,x3) paired with g(x0,x5,x4,x3), cyclically averaged. Nonnegative endpoint monomials reduce by squares to weights 1,x0*x3 for even 6+j and x0,x3 for odd 6+j. The full monomial degrees are (6+j-weight_degree)/2; each PSD Gram is arbitrary. Relative sums and scalar normalizations of these blocks are free.',
          denominator_positivity='At fixed anchors S=a+c+(x1+x2)+(x5+x4). For integer j>0 the Laplace integral with weight t^(j-1)/Gamma(j) splits S^(-j) into positive multiples of exp(-t*(x1+x2)) exp(-t*(x5+x4)). Hence this denominator preserves positive path kernels; singular levels pass by continuity wherever the cleared certificate represents the original target.',
          convention='For each monomial of cleared degree, its integer moment equals constant_evaluation_offset plus the tabulated value of its lexicographically least rotation/reflection; missing increments are zero. The constant is evaluation at the all-ones point, where the target is zero. For a pooled certificate with common power e, test moments of S^(e-j) times each numerator block, for every j from 0 through e.',
          scope='The exact moment matrices are positive definite on all monomials, including constant-evaluation directions, and the cleared target pairs strictly negatively. This proves infeasibility of the specified polynomial cones. A kernel using unrestricted spectral functions or other denominators, or positivity of the trace itself, requires separate arguments.',
          verification=records('full_dual.log'),pooled_orders=pooled,
          literature=dict(source='https://arxiv.org/abs/0905.0420',reference='Collins, Dykema, Torres-Ayala, J. Stat. Phys. 139 (2010), 779-799',
             implication='Their nonexistence result for S_(12,6)(X^2,Y^2) also excludes a denominator-free cyclic polynomial SOS for the balanced difference in free square roots of both PSD matrices. The balanced trace Tr((AB)^6) is the trace of the square of X B A B A B X, A=X^2. Adding its positive multiple to such a defect certificate would contradict their result. This implication is separate from the explicit moment tables.')),
        search=dict(starts=sum(r['starts'] for r in numerical),indefinite_starts=sum(r['indefinite_initial'] for r in numerical),domains='Real symmetric and complex Hermitian matrices of sizes 3,4,5,6. Unconstrained signed B with Frobenius normalization, jointly optimized diagonal A. All eight group minima were rounded and checked by direct exact matrix word recursion.',per_group=pick('examples_exact.log','rationalized_hermitian_candidate'),actual_counterexample='none_found',wide_spectrum_attempt='Nine additional d=3,4,5 spectra in wide_grid.log gave positive numerical margins only.'),
        all_n_near_scalar='See the common variance certificate, including the even continuous sextic.'),
      track_B=dict(
        phase_fiber=dict(exact_interval='Let R=sqrt(p01*p02*p12) and L=(z0*p12+z1*p02+z2*p01-z0*z1*z2)/2. Pair minors and L<=R are required. The attainable interval is [max(-R,L),R]. All phase dependence has nonnegative slope by reversal and Jensen. If z_i>0, the determinant bound is active at the lower endpoint iff sum rho^2+2 prod rho>=1; sum rho^2-2 prod rho<=1 instead tests feasibility.',
          first='Unit diagonal and all off-diagonal magnitudes 1/4 give a real minimizer at phase pi with determinant 25/32. Even the smallest determinant on this fiber is strictly positive.',
          second='Take Gram columns (1,0), (3/5,4/5), (3/5,4*(-3+4i)/25). The rank-two endpoint has tau=-27/3125<0 and |tau|<R. A real matrix with the same invariants has |tau|=R. For a nonconstant positive three-level spectrum at the requested n the triangle slope is strictly positive.',
          implication='These fibers refute the stated minimization argument. The sign-equivalence over varying diagonals and moduli to just real rank<=2 remains undecided. A rank-two real completion at fixed other entries can also have strictly larger defect after one moves to full rank; see boundary.json and the independently checked direct traces.',
          direct_checks=pick('examples_exact.log','real_schur_diagonal')),
        real_comparison='For tau<0 set v=(-tau/R)^(1/3). C has diagonal z and C_ij=-v*sqrt(p_ij). Its pair minors increase, and det C=det B+(1-v^2) sum_i z_i p_jk. At each nonconstant walk the real contribution to v^2 D(B)-D(C) is zero at 2 and 5 off-diagonal steps, nonnegative at 3 and 4: unsigned factors times v^3-v^5 or v^2-v^4 respectively. This is the R6 sign comparison. At tau>=0 every term is nonnegative.',
        cone_theorem='Order the three levels of A or H increasingly (indices 0,1,2). For tau<0 use the real comparison C. Define g_i^2=|C_ij C_ik/C_jk| and u_i=C_ii+g_i^2. If u_2>=u_1, the defect is nonnegative for every n>=1 and for C_5, for all ordered spectra. No restriction on u_0 or on the rank is needed. The nonnegative-phase case has no condition. At repeated levels use continuity or diagonalize the repeated block of B.',
        binary_B_corollary='In dimension three every PSD B with at most two distinct eigenvalues satisfies all finite quintic inequalities and C_5 for every A/H. For B=lambda I-gg*, diagonal unitary conjugation makes the off-diagonals nonpositive and all u_i=lambda. For B=lambda I+gg* the triangle is nonnegative. These cover both possible multiplicities and singular cases.',
        derivation=[
          'For a real C with strictly negative off-diagonals, C=diag(u)-gg^T, g_i>=0. After congruence t_i=g_i^2/u_i and t_3=1-sum t_i>=0 characterize PSD. Homogenize with T=t_0+t_1+t_2+t_3: the diagonal entries are u_i(T-t_i), off-diagonals are -sqrt(u_i u_j t_i t_j). A zero edge has tau=0.',
          'Every length-five cycle has a factor product u_i^s_i at its visit vector s. The remaining factors expand as integer homogeneous polynomials of degree 5 in four nonnegative t variables; every off-diagonal half-exponent combines to an integer on a closed walk. The 40 nonzero simplex monomials are recovered independently by directed walks.',
          'In each of the three total orders consistent with u_2>=u_1, expand u_low=w, u_mid=w+y, u_high=w+y+z. The union contains 302 distinct signed primitive rows at 18 nonconstant occupation slots. Unsigned rows use scalar Jensen. 162 signed rows are dominated by exact nonnegative conic combinations, checked in reverse elimination order.',
          'For each of the remaining 140 rows use fifth roots (1,x,xy) with x,y>=1. Partial fractions clear the positive powers of x^5-1, y^5-1, (xy)^5-1. The coefficient multiplying each pair of exponential rates (a*n+p,b*n+q) is polynomial of degree <=4 in n. The verifier independently expands the poles of prod(1-z*a_i)^(-s_i) and checks these polynomials against the generator.',
          'Newton interpolation of t -> x^t at increasing exponent knots has nonnegative divided differences. On both axes, all mixed Newton pivots suffice for positivity. Orders 1..40 are checked individually. For n=41+M every pivot times 24 is a polynomial in M with nonnegative integer coefficients. The independent checker uses radix packing and a coefficient-height bound. Zero eigenvalues and repeated levels follow by continuity.',
          'Take A=exp(H/n). A uniform weak composition divided by n is the empirical law of n iid draws conditional on uniform simplex S. It converges to S and the exponential is bounded on each fixed finite spectrum; the cone condition is independent of n.'
        ],verified=pick('cone_exact.log','quintic_psd_cone')[0],
        finite_near_equal_congruence=dict(statement='Without a condition on the ordering of u, the same conclusion for n=6,7,8 holds whenever (max u/min u)^5 is at most the displayed degree-specific ratio. For each signed simplex row, expand in x-1,y-1; compare positive and adverse parts coefficient by coefficient before inserting the u^s factors, bounded by min(u)^5 and max(u)^5.',checks=pick('cone_exact.log','ordered_root_coefficient_and_congruence')),
        coefficient_obstructions=dict(chart='Fifth roots (1,1+x,(1+x)(1+y)), unnormalized C D. Even raw polynomial coefficients, without any pole-clearing, can be negative on true rank-two PSD inputs. The negative examples coexist with positive trace values and preclude this coefficientwise proof.',
            small_B=[[2,-2,-1],[-2,8,-2],[-1,-2,2]],mixed_terms=pick('examples_exact.log','integer_PSD_root_coefficient'),higher_terms='root_coefficient_witnesses.json'),
        all_n_remaining='General PSD matrices with negative triangle and comparison u_2<u_1 remain open outside the stated sufficient subsets. Even rank two in that sector is open.'),
      relative_variance=dict(
          theorem='Let the at most three distinct log-energy levels be h0,h0+t H,h0+H with H<=1/25 and 1/3<=t<=2/3. For m=5 with PSD B, or m=6 with any Hermitian B, all n>=1 at A=exp(h/n) and the simplex limit hold in arbitrary dimension, allowing arbitrary multiplicities.',
          proof='Subtract h0 and let Z be the average of n draws conditional on a uniform simplex of m probabilities. The normalized finite Jensen gap is E exp(Z)-exp(E Z). For 0<=Z<=H, Taylor with integral remainder bounds it between Var(Z)/2 and exp(H) Var(Z)/2. Conditional variance gives Var(Z)=(n+m)/(n*(m+1)) times the population variance of the m visited energies; the continuum factor is 1/(m+1). After removing the common scale, the word weight lies between V=sum_(i<j)(t_i-t_j)^2 and V/(1-H) in unit-gap coordinates. Each rational rotation fraction multiplies the weight of its own word. Center minus the diagonal matrix of row sums of entry-error radii is positive definite by rational LDL for every tile. Odd m=5 uses a central B insertion, hence PSD B; even m uses opposite anchors. H=0 is equality.',
          checks=pick('other_exact.log','all_n_continuum_relative_variance')),
      reproducibility=dict(entry='verify_all.py',command='ulimit -v 1100000; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1; nice -n 10 python3 -B verify_all.py',verification='Exact replay uses the Python standard library and the sibling R6 partial-fraction/Newton checker. The verifier checks the consolidated payloads against their sources and reconstructs missing FINDINGS_R7.json and ldl_grid_6_5.json in memory. All searches and checks are CPU only.',
           generators={'polynomial':'sextic.py, dual.py, pooled_primal.py, optimize_dual.py','finite_spectrum':'spectral_grids.py, ordered_gram.py, band.py, binary.py, variance.py','PSD_cone':'simplex.py, cone_orders.py, sector_proof.py','examples':'hermitian_search.py, boundary.py, coefficient_witness.py'},
           diagnostics='Unrestricted Cholesky SOS, ordered-gap coefficient Grams and their failed numerical margins are exploratory. No fixed-spectrum infeasibility or Hermitian counterexample is inferred from a numerical margin. Additional finite congruence and radial tests produced no proof of the remaining sector.',
           guards='Files created inside R7 only; zero Lean invocations, GPU jobs, Slurm operations, commits or pushes.'),
      exact_payloads=payloads)
    payloads=data.pop('exact_payloads')
    doc=json.dumps(data,ensure_ascii=False,indent=2,allow_nan=False)[:-2]+',\n  "exact_payloads": {\n'
    doc+=',\n'.join('    '+json.dumps(name)+': '+json.dumps(v,separators=(',',':'),allow_nan=False) for name,v in payloads.items())
    return doc+'\n  }\n}\n'

def assemble():
    (HERE/'FINDINGS_R7.json').write_text(render())
if __name__=='__main__':assemble()
