"""Assemble validated proofs, exact tables and reproducible campaign evidence."""
from collections import Counter,defaultdict
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def read(file):
    return json.loads((HERE/file).read_text())


def lines(file):
    return [json.loads(s) for s in (HERE/file).read_text().splitlines()]


def numeric_table(rows):
    def stats(group):
        return dict(starts=len(group),evaluations=sum(r['evaluations'] for r in group),
                    min_raw=min(r['min_raw'] for r in group),
                    min_noncommuting=min((r['min_separated'] for r in group if r['min_separated'] is not None),default=None),
                    candidates=sum(len(r['triggers']) for r in group))
    table=defaultdict(list)
    for r in rows:
        key=tuple(r[k] for k in ('n','m','d','case','field'))
        table[key].append(r)
    assert all(len(g)==10 and len({tuple(r['seed']) for r in g})==10 for g in table.values())
    necessary={4:([5,6,7,9,10,13],[3,4,5,6]),5:([3,4,5,6,7,8,10],[5,6,8]),
               6:([3,4,5,6,7,9,12],[3,4,5,6]),7:([4,5,7],[3,4,5,6]),8:([8],[3,4,5,6])}
    assert all((n,m,d,case,f) in table for m,(ns,ds) in necessary.items() for n in ns for d in ds
               for case in ('E','L','H') if case!='H' or m%2==0 for f in ('real','complex'))
    return dict(**stats(rows),cases={k:stats([r for r in rows if r['case']==k]) for k in 'ELH'},
                strata=[dict(n=n,m=m,d=d,case=c,field=f,**stats(g))
                        for (n,m,d,c,f),g in sorted(table.items())])


def main():
    s=read('structure.log')
    a=read('asymptotic.log')
    local=read('local.log')
    gauge_files=['gauge.log','gauge_extended.log','gauge_conditioned.log','gauge_wide.log']
    gauges=[dict(source=f,**{k:v for k,v in row.items() if k!='grams_packed'})
            for f in gauge_files for row in lines(f)]
    checked=lines('replay.log')+lines('replay_boxes.log')+lines('replay_wide.log')
    checked=[r for r in checked if 'pd_blocks' in r]
    key=lambda r:(r['source'],r['n'],r['m'],tuple(r['roots']))
    assert Counter(map(key,checked))==Counter(key(r) for r in gauges if r['status']=='exact_grid_gram')
    search=numeric_table([r for i in range(4) for r in lines(f'search_{i}.log')])
    assert search['evaluations']==1115400 and search['candidates']==0
    data=dict(
      scope=dict(problem='normalized refined BMV lower bounds E and L',dimension='arbitrary finite complex dimension unless individually restricted',
                 date='2026-12-12',unrestricted_all_n_quartic='open_in_this_work',
                 unrestricted_E55='open_in_this_work',smallest_failing_even_Hermitian_pair='unknown',
                 counterexample_to_E_or_L=None,Lean='not_run',external_novelty='not_established'),
      definitions=dict(word_average='Re Tr [t^m](A+tB)^(n+m) / binom(n+m,m)',
                       E='D = word_average - Tr((A^(n/m)B)^m)',
                       L='A=exp(alpha), B=exp(beta), D_L=word_average-Tr exp(n alpha+m beta)',
                       kernel='W=h_n(a_1,...,a_m)/binom(n+m-1,m-1)-(product a_j)^(n/m); W>=0 by AM-GM over weak compositions. D is the sum of W times oriented B-cycle weights.',
                       implication='For PSD inputs, E applied to exponentials implies L by ALT and Lie-Trotter (Haegele, Lemma 2). Each spectral or conditioning restriction applies to A=exp(alpha), B=exp(beta).'),
      proofs={},obstructions={},sources={})
    proofs=data['proofs']
    proofs['eventual_positive_for_each_fixed_pair']=dict(
        quantifiers='For fixed m>=2 and fixed finite PSD A,B with [A,B]!=0 there exists N(A,B,m) such that D_n>0 for all n>=N. The same holds for arbitrary Hermitian B when m is even. Commuting inputs give zero identically.',
        argument=[
          'Remove reducing scalar eigenspaces of A starting from its largest until its top eigenspace is coupled by B. Each removed block has identically zero defect. Noncommutation ensures an active block remains. Divide A on that block by its positive top eigenvalue lambda; homogeneity contributes lambda^n.',
          'Let P be the resulting top projection, Q=I-P, T=PBP, C=PBQ, R=(I_Q-QAQ)^(-1) on Q for the rescaled A. The spectrum on Q is bounded by q<1.',
          'On a cycle with k top visits, 1<=k<m, the generating function for h_n is (1-z)^(-k) product_low(1-a_j z)^(-1). After division by binom(n+k-1,k-1), coefficient convolution converges to product_low(1-a_j)^(-1) by dominated convergence: the binomial ratio is <=1 and tends to one. Thus n^(m-k)W -> (m-1)!/(k-1)! times that product. The geometric term decays exponentially. For k=0 both terms are O(q^n); for k=m the defect is zero.',
          'Summing k=m-1 over cyclic positions yields lim n D_n/lambda^n = m(m-1) Tr(T^(m-2) C R C*). This trace is nonnegative for PSD B or even m. For PSD B, ker(T) lies in ker(C*) by block positivity, so C!=0 gives a positive trace. For m=2 the same conclusion holds without any definiteness.',
          'In the remaining even case m=2r>=4 a vanishing trace implies TC=0. The range of T is reducing for A and B and has zero defect. On its complement the active top compression is zero. Adjacent top visits have zero weight, so k<=r. For k=r only the two alternating top/lower patterns survive. Hence lim n^r D_n/lambda^n = 2(m-1)!/(r-1)! Tr((C R C*)^r)>0. This also covers singular A.',
          'Limits on the finite active block give eventual strict positivity. For independent fixed positive A=e^alpha,B=e^beta the same tail establishes L. There is no uniform cutoff across spectra and couplings in this argument.'],
        exact_prototype='asymptotic.py and asymptotic.log',
        method='Positive rational root spectra: the full coefficient generating function is Tr[((I-zA)^(-1)B)^m]. Partial fractions plus the geometric cycle term give binom(n+m-1,m-1)D_n=sum_base base^n sum_j c_base,j binom(n+j,j). At N, nonnegative forward differences make the leading-base polynomial increasing. The absolute bounds on every subunit-base term decrease if base*(N+j+1)<=N+1. An exact strict bound at N certifies every larger index; all positive smaller indices are checked directly. Word DP cross-checks n=1..12.',
        examples=[{k:v for k,v in r.items() if k!='expansion'} for r in a])
    proofs['two_A_all_even_Hermitian']=dict(
        statement='E_(2,2r) holds for all r>=1, all A>=0, and all Hermitian B.',
        argument=[
          'In the B eigenbasis, averaging the gaps around the two A factors gives lhs=sum_ij |A_ij|^2 g(s_i,s_j), g(s,t)=(sum_{k=0}^{2r} s^k t^(2r-k))/(2r+1).',
          'For st>0, g>=|st|^r by AM-GM of the magnitudes. For opposite signs or zeros use g=integral_0^1 ((1-u)s+ut)^(2r) du>=0. Thus lhs >= sum_sign Tr((A B_sign^r)^2) with B=B_plus-B_minus, both parts PSD.',
          'Set X_sign=A^(1/(2r)) B_sign A^(1/(2r)). ALT (power r, trace exponent 2) gives Tr X_sign^(2r)<=Tr((A B_sign^r)^2).',
          'X_plus-X_minus<=X_plus and its negative <=X_minus. Min-max bounds positive eigenvalues and absolute negative eigenvalues separately. Their 2r-th powers sum to at most Tr X_plus^(2r)+Tr X_minus^(2r). By cyclicity this is the required chain including singular A.'],
        exact_instances=s['two_A_all_even'])
    proofs['binary_A_all_orders_PSD']=dict(
        statement='At most two distinct eigenvalues of A, arbitrary multiplicities, any PSD B, any n,m>=1: E and consequently L on exponentials in this class.',
        argument=[
          'Write A=xQ+yP with P,Q complementary projections. W depends only on the number k of P visits. The sum of cycle weights with exactly k such visits equals [t^k]Tr((Q+tP)B)^m.',
          'Cyclicity identifies this coefficient with [t^k]Tr(X+tY)^m for X=B^(1/2)QB^(1/2), Y=B^(1/2)PB^(1/2), both PSD. Each coefficient is nonnegative by the Lieb-Seiringer formulation of Stahl. AM-GM supplies W_k>=0, including zero eigenvalues by continuity.'],
        exact_instances=s['binary_psd_bmv'])
    proofs['binary_A_all_n_quartic_Hermitian']=dict(
        statement='At most two distinct eigenvalues of A, all multiplicities, n>=1, all Hermitian B: E_(n,4).',
        argument=[
          'Scale positive low eigenvalue to 1, write the high eigenvalue as t>=1, and denote W with k high visits by w_k. Write B in blocks [P,C;C*,Q], where P,Q here are Hermitian diagonal blocks. Put X=PC, Y=CQ. The defect equals 4w1||X||_HS^2+4w3||Y||_HS^2+4w2 Re<X,Y>+2w2 Tr((C*C)^2). It suffices that M=[[w1,w2/2],[w2/2,w3]] is PSD. The zero low eigenvalue follows by continuity.',
          'Hermite-Genocchi in elementary Dirichlet-moment form gives h_n/binom(n+3,3)=E(1+(t-1)U)^n, U~Beta(k,4-k). Indeed the uniform simplex moment of (sum u_i a_i)^n has coefficient n!3!/(n+3)! on every weak composition. For k=1,2,3 the beta densities form the rank-one matrix 3v v^T with v=(1-u,u) when the middle one is divided by 2.',
          'Let L=n log t. Weighted AM-GM gives (1+(t-1)u)^n>=exp(Lu). Replacing the left integrand by exp(Lu) subtracts a PSD matrix. In the remaining matrix subtract the geometric entries exp(kL/4), halving the off-diagonal. Expand in L^j/j!, all nonnegative weights.',
          'For c=binom(j+3,3), the resulting coefficient matrix has diagonal a=1/c-4^(-j), d=binom(j+2,2)/c-(3/4)^j and off-diagonal b=((j+1)/c-2^(-j))/2. j=0,1 vanish; exact positive minors for 2..9 in the table.',
          'For j>=10 the relative diagonal subtractions c/4^j and (j+3)(3/4)^j/3 are <=1/4 at 10 and decrease (successive ratios (j+4)/(4(j+1)) and 3(j+4)/(4(j+3))). Hence ad >= (9/16)binom(j+2,2)/c^2. Jensen gives 0<=b<=(j+1)/(2c), whose square is at most (1/2)binom(j+2,2)/c^2. This proves positivity for all j, hence all n.'],
        exact_Taylor_rows=s['binary_quartic_gram_taylor'],matrix_identity=s['binary_quartic_matrix'])
    proofs['local_all_spectral_cardinalities']=dict(
        statement='All finite dimensions and m>=2, N=n*s>=2, s=m/gcd(n,m). Normalize A=(I+X)^s and B=I+Y by independent positive scalars, with I+X,I+Y positive. Put x=||X||op and y=||Y||op.',
        sufficient='N(N-1)m(m-1)*((1+x)^(N-2)*(1+y)^(m-2)-1) <= c, c=n(n+m)s^2(m-1)/24. The defect dominates (c minus the left side)*||[X,Y]||_HS^2. Strict margin gives strict E for noncommuting inputs.',
        argument=[
          'Both traces are polynomials in X,Y with N possible X slots and m Y slots. Within any residual bidegree (i,j) each side has total coefficient binom(N,i)binom(m,j), all nonnegative. A class with at most one factor of either kind cancels by cyclicity.',
          'The bidegree (2,2) contributes c||[X,Y]||_HS^2. For a derivation, set A=exp(tH). The covariance of uniform weak compositions of n into m parts is n(n+m)(m I-J)/(m^2(m+1)), from the simplex Dirichlet-multinomial second moments. The t^2 coefficient is n(n+m)/(2m^2(m+1)) times K=m^2 Tr H^2 B^m-m sum_{j=0}^{m-1}Tr H B^j H B^(m-j). The linear coefficient vanishes identically. For (I+tX)^s substitute H=sX to this order. At B=I+uY the u^2 term of K is (m/2)sum_j j(m-j)||[H,Y]||_HS^2, giving c.',
          'Swapping XY in a cyclic trace produces Re Tr([X,Y]U)=Re Tr([X,Y](U-U*))/2. Reversing U takes at most (i-1)(j-1) adjacent exchanges, each bounded in HS norm by x^(i-2)y^(j-2)||[X,Y]||_HS. The original word is at most ij swaps from a common ordered reference. Trace Cauchy-Schwarz gives the required dimension-free bound. Summing both sides over each bidegree and using differentiated binomial sums gives the displayed remainder.',
          'Sharper on n=m: enumerate cyclic/reversal trace classes with exact rational coefficients. For each swap use half the adjacent-swap distance from its remaining word to its reverse. This distance equals the sum of displacements of the ordered X positions. Shortest paths give valid upper bounds on trace differences; choose one reference per bidegree and sum the absolute residual coefficients times their distances. local.log contains references and all coefficients.',
          'Scaling each positive matrix about the midpoint of its extreme eigenvalues gives norm radius (kappa-1)/(kappa+1). For (5,5), x,y<=3/25 (both condition numbers <=14/11) leave the certified coefficient 44584747/205078125 multiplying ||[X,Y]||_HS^2. This bound places no restriction on spectral multiplicities or the number of distinct eigenvalues.'],
        one_sided='For fixed positive definite B with condition number kappa and arbitrary scale: a sufficient condition is N(N-1)m(m-1)*((1+x)^(N-2)-1)*kappa^(m-2)<=c. Keep B unexpanded and use the same swaps for i>=3 with j=m. In a B eigenbasis the Hessian kernel K equals (m/2) sum_ij |H_ij|^2 sum_jprime (u^jprime-v^jprime)(u^(m-jprime)-v^(m-jprime)); each product is >=jprime*(m-jprime)*lambda_min(B)^(m-2)*(u-v)^2. The leading term thus supplies at least c*lambda_min(B)^(m-2)||[X,B]||_HS^2.',
        local_hessian_samples=s['local_hessian'],symbolic_and_exact_checks=local)
    proofs['scalar_times_projection']=dict(statement='A=lambda P (any rank), all n,m for PSD B, also all even m for Hermitian B.',
      argument='The planar spectral pinching identity gives the normalized word average minus Tr(A^n E_A(B)^m) = m(m-1) integral a^n b^(m-2) d zeta for m>=2. The support lies in the joint numerical range. This is nonnegative for PSD inputs or for Hermitian B with m even. For A=lambda P the pinched term equals the balanced trace, by compression. m=1 is equality. This pinching comparison alone does not suffice on arbitrary spectra.')
    obs=data['obstructions']
    obs['literal_kernel']=dict(status='all_n_raw_and_null_gauge_excluded',argument=[
        'For distinct positive x,y, W(x,x,x,x)=W(y,y,y,y)=0, W(x,y,x,y)>0 by strict AM-GM. The two constant pairs therefore give a negative determinant for every n>=1. After log coordinates the same points disprove a positive Gram integral, Gram-Laplace or Schur-product representation of the raw pair kernel.',
        'A real symmetric pair kernel with any trace-null gauge still has zero constant-pair diagonals by testing single-coordinate diagonal B. Testing the Hermitian two-vertex matrix with just the off-diagonal edge forces the real cross entry to equal W(x,y,x,y). This excludes even an optimally chosen null gauge for the literal PSD pair-kernel claim. Vanishing on the PD cone implies the same quartic polynomial identity on all Hermitian matrices. A separately positive residual or a differently indexed Gram is a different question.',
        'At anchors both equal to x, the constant half-path has zero raw diagonal and a strictly positive off-diagonal to a half-path containing y. Its raw Gram minor also fails. The even-case half-path PSD certificates below use rotation averaging, which does preserve the trace. Analogous raw central-edge failures apply at m=5.'],
        exact_rows=s['raw_psd_obstructions'])
    obs['failed_analytic_strengthenings']=dict(
       wordwise='At n=m=4,5,6 individual PD word traces can be negative while the balanced traces are positive. Hence applying a three-lines/majorization lower bound to each word cannot prove the target. The matrices are the Hillar-Johnson pair, and the displayed traces are recomputed.',
       three_colour='Two-colour BMV positivity cannot be applied to individual multicolour coefficients. The supplied PSD Gram of (1,0),(1,3),(1,-3) gives coefficient of t0^(m-2)t1*t2 equal to m(m-1-18). Adjacent rare colours have cycle weight -8, all separated rare colours have weight 1. Values at m=4,5,6 are -60,-70,-78.',
       pinching='A pinched lower bound does not dominate the balanced trace on general spectra. Moreover the auxiliary inequality that pinching A across an arbitrary spectral cut of B decreases the mean is false at n=3. The listed PD and signed examples give exact negative differences for m=4,5,6,8. This pinching obstruction does not contradict the full spectral pinching theorem.',
       examples=s['auxiliary_counterexamples'])
    old=HERE.parent
    def prior(name):
        x=json.loads((old/name).read_text())
        return dict(file='../'+name,**{k:x[k] for k in ('status','blocks','negative_pairing','dual_psd_ranks','compressed_sizes','exact_face_rounds','coverage_in_1024_units','ldl_blocks') if k in x})
    obs['prior_fixed_Gram']=dict(evidence=[
       prior('assault_e55/rational_dual_degree_5.json'),
       prior('assault_e55_v2/edge2_s2_monomial_lifted_dual_verification.json'),
       prior('assault_e55_v2/separable_monomial_congruence_verification.json'),
       prior('assault_e55_4spec_corner/corner_summary.json')],
       degree5_dual_replay=read('legacy_dual.log'),
       interpretation='Recomputed the first degree-5 rational dual via the legacy read-only verifier, and inspected the remaining prior records. A rational dual PSD on every specified block has nonnegative pairing with their whole cone, yet its target pairing is negative. This excludes exactly that coefficient/denominator model. The unresolved numerical model supplies no infeasibility proof. A free odd half-path square without a PSD central edge cannot generally represent the odd trace: replacing B by -B negates it.')
    data['finite_gauges']=dict(rows=gauges,independent_checks=checked,
       counts=dict(attempts=len(gauges),certificates=len(checked),unresolved=len(gauges)-len(checked)),
       method=[
         'Use positive root labels xi, a=xi^m. Divide W by product xi^n; this is a positive diagonal congruence on B along each edge and preserves the matrix class. The packed Gram corresponds only to these specified root labels.',
         'Even m=2r: for each pair of actual endpoint indices (i,k), form the vector of products of B entries along length-r paths i->k. Index its Gram by internal spectral labels. The kernel for the cycle is the Gram entry for a path and the reverse of the other path. Positivity of each such block gives a squared norm for any Hermitian B.',
         'Odd m=2r+1: fix one actual anchor and take two r-edge paths leaving it. Multiply the Gram on their label sequences by B_{end1,end2}. This lifted matrix is PSD by the Schur product theorem when B is PSD. The path products and their conjugates then give the original odd cycle.',
         'Average the respective Gram entry over all m rotations. This is a trace-preserving gauge. A constant path at constant anchors has a forced zero row/column, removed prior to solving. Distinct free block entries belong to a single dihedral-word equation. Use affine and PSD projections for a feasible witness, round entries and repair one coordinate per equation exactly. The solver proves each accepted block positive by rational LDL. The separate replay visits every oriented label word and uses Newton power sums rather than the solver recurrence. A negative numerical margin is recorded as unresolved.',
         'For the five E55 boxes, all spectral multiplicities are allowed, with one common root value per label (or any subset), and arbitrary common scalar rescaling. Each free variable affects one orbit only. If xi changes multiplicatively by at most 1+eps in either direction, every normalized h_n monomial moves by a factor between (1+eps)^(-2n(m-1)) and its reciprocal. Thus a repaired Gram has operator-norm change <= size*m*max(h_n_normalized)*((1+eps)^(2n(m-1))-1). Replay certifies the original minimum eigenvalue exceeds delta and the perturbation bound is <delta. These are open spectral regions, not a covering of the full simplex.'],
       box_certificates=[r for r in checked if 'multiplicative_root_radius' in r])
    data['search']=dict(**search,algorithm='Elitist evolutionary optimization in log spectra and QR-retracted orthogonal/unitary eigenbases; normalization max(a)=max(abs(b))=1. Five seed families per stratum and two independent repetitions per family. Each start evaluates 1+14*12 states, including the retained incumbent. Counts denote evaluations and include repeated elites.',
       H_start_inertia={'mixed_signs':1705,'one_sign':55,'note':'All 1760 runs optimize over the Hermitian domain. The real Fourier sign-pairing gives a one-sign initial spectrum in 55 starts.'},
       seeds=['Haar','exact low rank for E/H, finite log-floor for L','near singular','Fourier/circulant (real Fourier pairs and complex DFT)','clusters at spectral extremes'],
       objective='relative gap (lhs-rhs)/(|lhs|+|rhs|) with quadratic penalty for Frobenius commutator norm below .04; every unpenalized raw defect screened at -1e-9',
       cases_description={'E':'PSD A,B', 'H':'PSD A, Hermitian B with signed spectrum', 'L':'alpha=log A, beta=log B from positive spectra; rhs evaluated by Hermitian eigensolver'},
       verification=read('check_search.log'),candidate_exact_rationalization='not_triggered',
       limitations='Finite, bounded seeded optimization, repeats included. Minima are sampled values. Semidefinite boundaries for L are approached using finite logarithms. The E/H search includes exact zeros. No global optimization claim.')
    data['sources']={
       'definitions_ALT':'https://arxiv.org/pdf/2611.00129 (composition formula and Lemma 2, local TeX also inspected)',
       'ALT':'https://doi.org/10.1007/BF01045887 (Araki, Theorem 1; inequality direction cross-checked in the local Haegele manuscript)',
       'coefficient_BMV':'https://arxiv.org/abs/1107.4875 and https://arxiv.org/abs/math-ph/0210027',
       'pinching_measure':'https://arxiv.org/html/2610.31851v1 (Sections 3-4, support and moments)',
       'ordinary_asymptotic_BMV':'https://arxiv.org/pdf/0811.0030 (Fleischhack-Friedland, Theorem 1.1 and Section 5.2, leading projector pole for the ordinary coefficient. The balanced term cancels this leading pole in the refined defect.)',
       'word_pair':'https://arxiv.org/pdf/math/0511411 (Hillar and Johnson)',
       'quartic_baseline':'../assault_quartic/verify_quartic.py and ../lean/AllDimQuartic.lean (read-only). ../lean/ExtremeWalk.lean contains the cubic extreme kernel.',
       'other_reported_quartic_cases':{
           'n=1..4 Hermitian':'https://airr.science/papers/ARR-2026-37N26CAS4X9N6TYD/ (Theorems 1-2, repository preprint, also states n=1 all even m)',
           'n=5':'https://www.trureturing.org/research/hagele-2026-refined-bmv-54-all-dimensions/',
           'n=6':'https://www.trureturing.org/research/hagele-2026-refined-bmv-64-all-dimensions/',
           'n=7':'https://www.trureturing.org/research/hagele-2026-refined-bmv-74-all-dimensions/',
           'n=9':'https://the-omega-institute.github.io/trureturing-mdbook/Problems/hagele-2026-refined-bmv-94-all-dimensions.html',
           'n=10':'https://www.trureturing.org/research/hagele-2026-refined-bmv-104-all-dimensions/',
           'status':'Existing author/repository claims, no external Lean verification in this task. In particular the n=6,10 descriptions include B-weighted blocks requiring PSD B.'}}
    data['remaining']=[
        'Unrestricted all-n quartic, unrestricted E55, and a universal even-order Hermitian inequality or its first failure remain unresolved.',
        'For quartics, seek estimates uniform when n times a log spectral gap stays bounded, or when the coupling to the top eigenspace tends to zero. The fixed-pair tail proof singles out both degenerations. The raw pair-kernel PSD route already fails at n=1.',
        'For E55, make the central-edge Gram depend on ordered spectral gaps. The rigorous 5/6/8-label boxes supply interior points; a full-domain argument also needs collisions, unbounded ratios and compatibility among arbitrary numbers of labels. Alternately improve the commutator remainder away from the condition-number neighborhood.',
        'The wide n=24 five-label grid has no recovered certificate in the recorded affine/PSD projection runs; a dual separation or a different representation is needed before interpreting this outcome.']
    data['reproduction']=dict(cwd='this directory',python='python3',
       versions={'numerical_python':'3.12.14','numpy':'2.5.5','mpmath':'1.3.0'},prefix='nice -n 10 env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1',python_flag='-B',
       commands=['search.py --shard i --shards 4 --repetitions 2 > search_i.log, i=0..3 (four concurrent single-thread processes, each ulimit -v 640000 KiB)',
                 'check_search.py > check_search.log','structure.py > structure.log','local.py > local.log','asymptotic.py > asymptotic.log',
                 'gauge.py > gauge.log','gauge.py --extended --iters 1800 > gauge_extended.log','gauge.py --conditioned --iters 2000 > gauge_conditioned.log','gauge.py --wide --iters 30000 > gauge_wide.log',
                 'replay.py gauge.log gauge_extended.log > replay.log','replay.py gauge_conditioned.log > replay_boxes.log','replay.py gauge_wide.log > replay_wide.log',
                 '../assault_e55/rational_obstruction.py --verify ../assault_e55/rational_dual_degree_5.json > legacy_dual.log',
                 'findings.py > FINDINGS_GENERAL_M.json'],
       arithmetic='Solver: rational LDL; independent replay: positive leading Schur pivots via exact Bareiss on initial run or outward-rounded 256-bit dyadic intervals, plus rational identities for every word.',
       operational_recoveries=['Initial unrecorded bulk run encountered only one nonzero eigenvalue in a d=3 indefinite start; revised its initialization to retain both signs, then reran all four shards.','An integer Bareiss replay of the 8-label grid was superseded by the directed dyadic Schur-complement replay, see replay_conditioned.log and replay_boxes.log.'],
       execution='Only CPU used, at most four numerical workers concurrently. No Lean, lake, build queue, GPU, Slurm, commits or pushes.')
    print(json.dumps(data,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
