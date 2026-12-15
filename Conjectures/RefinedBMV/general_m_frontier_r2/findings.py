"""Assemble all measured tables, exact witnesses, and proof reductions into one JSON file."""
from collections import defaultdict
from pathlib import Path
import gzip
import json
import math
import sys


def records(name):
    p=Path(name)
    with (gzip.open(p,'rt') if p.suffix=='.gz' else p.open()) as f:
        return [json.loads(s) for s in f if s.strip()]


def main():
    out = {
        'task':'Refined BMV, continuous scaling and quartic half paths, round 2',
        'status':{'general_C4':'open','unrestricted_all_n_d3_E4':'open',
                  'round1_wide_grid':'proved_positive_by_rational_Gram',
                  'dimension_free_local_quartic':'proved','general_m_local':'proved_dimension_dependent',
                  'uniform_scaling_boxes':'proved','counterexample':'none_verified'},
        'lean':'not_run',
        'definitions':{
            'change_of_scale':'H is Hermitian. At positive A, put H=n log A. Replacing H by H+cI multiplies each continuous or scaled-finite defect by exp(c). In the E comparison, B->rB scales it by r^m for r>0.',
            'finite':'D_{n,m}(H,B) = A_{n,m}(exp(H/n),B)-Tr((exp(H/m)B)^m).',
            'continuous':'C_m(H,B) = m! [t^m] Tr exp(H+tB) - Tr((exp(H/m)B)^m).',
            'L':'For B=exp(beta)>0, the L comparator is exactly Tr exp(H+m beta) for every n and at infinity. ALT plus Lie-Trotter gives Tr((exp(H/m) exp(beta))^m)>=Tr exp(H+m beta).',
            'conditional_law':'S uniform Dirichlet(1,...,1) on the (m-1)-simplex. Conditional on S, draw n independent labels with probabilities S, and put T=counts/n. The Dirichlet integral gives P(counts=c)=1/binom(n+m-1,m-1) for every weak composition.',
            'word_kernel':'For a cyclic word with node logits h_1,...,h_m, its scalar gap is W_n=E exp(T.h)-exp(mean h), W_inf=E exp(S.h)-exp(mean h)=(m-1)![h_1,...,h_m]exp-exp(mean h). For fixed logits W_n decreases to W_inf by conditional power mean monotonicity applied to (sum S_i exp(h_i/n))^n. Matrix cycle products can have either sign.',
            'trace_limit':'Finite cyclic composition formula and the conditional strong law give the simplex integral by dominated convergence on each word. It equals (m-1)! times the simplex integral in ordinary coordinate Lebesgue measure. The balanced term is independent of n. A strictly negative limiting defect would persist for all sufficiently large n for the same H,B under this scaling.',
            'rate':'If M=max h_i and R=max h_i-min h_i, Taylor about the conditional mean and Var(T.h|S)<=R^2/(4n) give 0<=W_n-W_inf<=exp(M) R^2/(8n). A trace error bound follows by summing absolute cyclic products. This is a scalar-weight monotonicity statement.',
            'block_identity':'Let J be the (m+1)-shift, M=I tensor H+J tensor B. The map t->J is evaluation in the algebra of matrix polynomials modulo t^(m+1). Matrix-power multiplication gives [M^k]_{0,j}=[t^j](H+tB)^k; sum the absolutely convergent exponential series. This is an exact coefficient extraction even at collisions. In trace form, the Duhamel m-simplex has m+1 gaps: merge the two end gaps and use the average of the resulting length factor over cyclic rotations, giving the (m-1)-simplex formula.',
            'numerics':'The block method avoids spectral-gap divisions and numerical t-derivatives. Shift H by its top eigenvalue for floating work. The final subtraction of two nearly equal traces still loses relative precision. Confluent divided differences of exp, including repeated-node derivatives, are an independent reference.'
        },
        'quartic_local':{
            'statement':'Every d, n>=1, Hermitian B, positive A with n log kappa(A)<=1/500 satisfies E_{n,4}. Every H with spectral diameter<=1/500 satisfies C_4(H,B)>=0. Off the commuting locus both are strict. The same proof covers the two limits of zero diameter.',
            'centering':'Subtract cI at the spectral midpoint and write H-cI=rK, ||K||op<=1, r<=1/1000. All bounds below are for the centered traces. Let C=[K,B], V=||BC||_HS^2.',
            'second_order':[
                'In the B eigenbasis, write its eigenvalues a,b and the entries K_ij. For general m the continuum r^2 coefficient is sum |K_ij|^2 D_m(a,b)/(2m(m+1)), with D_m=(m-1)(a^m+b^m)/2-sum_{j=1}^{m-1}a^j b^(m-j). The first trace uses the cyclic average of words containing two K and m B, with coefficient 1/(2(m+1)) on the sum over separations j=0,...,m. The balanced trace gives 1/(2m) on Tr(K^2 B^m) and on each interior separation.',
                'In the K eigenbasis, the quadratic word weight is half Var(S.h) for its tuple of K eigenvalues. Replacing S by T multiplies this variance by 1+m/n: conditional variance contributes E[sum S_i h_i^2-(S.h)^2]/n = (m/n) Var(S.h), using the Dirichlet covariance. Constant and linear terms cancel word by word.',
                'D_4=(a-b)^2[(a^2+b^2)/2+(a+b)^2]. Thus the continuum quadratic coefficient is (V+||[K,B^2]||_HS^2)/40. Its finite-n multiplier is 1+4/n.'
            ],
            'uniform_remainder':[
                'For either simplex law, the r^k coefficient is 1/k! times a convex combination of traces of words with k K and four B, because the exponential-gap multinomial weights sum to 1/k!. The balanced coefficient has the same property. Taking real parts is valid since the complete trace means are real.',
                'Two words with k K and four B differ by at most 4k adjacent unequal swaps, by matching ordered B positions. Each swap gives Tr C U up to sign. Since C*=-C, Re Tr C U=Re Tr C(U-U*)/2. Reversing U requires at most 3(k-1) adjacent unequal swaps. This produces traces with two C, two B and k-2 copies of K.',
                'C is normal and ||C||_4^4=Tr C^4. Substituting C=[K,B] into one factor and cycling the trace gives two terms bounded by ||BC||_HS ||K||op ||C^2||_HS each: split as (CB)(K C^2) or (BC)(C^2 K). Consequently ||C||_4^2<=2||BC||_HS for ||K||op<=1, also when C=0.',
                'For j>=0, commute B through K^j using [B,K^j]=sum K^u[B,K]K^(j-1-u). Schatten Holder gives ||B K^j C||_HS <= ||BC||_HS+j||C||_4^2 <=(1+2j)||BC||_HS. Taking adjoints gives the reversed version.',
                'Cut a cyclic product containing two B and two C into two arcs each containing one of each (both cyclic order types allow this). Exterior K factors are contractions. With j,l intermediate K and j+l<=k-2, Cauchy-Schwarz bounds the trace by (1+2j)(1+2l)V<=(k-1)^2 V. Therefore each pairwise real trace difference is <=6 k(k-1)^3 V.',
                'Sum the tail for k>=3. Dividing by r^2 V gives at most 6[(1+3r+r^2)exp(r)-1]. At r=1/1000, exp(r)<=1/(1-r) gives at most 4001/166500. Subtraction from 1/40 leaves 323/333000>0. BC=0 implies C=0 by its entries (a-b)K_ij and skew adjointness. This proves the stated strictness for noncommuting inputs.'
            ],
            'quantitative':'On centered H the defect is at least (323/333000) r^2 ||B[K,B]||_HS^2. Restore exp(c) for the original H.'
        },
        'general_m_local':{
            'statement':'For every integer m>=3, PSD B (also any Hermitian B for even m), any d and n>=1 or n=infinity, the defect is nonnegative when r sqrt(d)<=1/(2048*2^m*m^2*(m^2-1)), r=diam(H)/2. It is strictly positive for noncommuting inputs. This bound is weaker than the dimension-free quartic result for m=4.',
            'proof':[
                'Use H=cI+rK with ||K||op<=1, and diagonalize B with eigenvalues b_i. Put q=(m-2)/2, P_ij=|K_ij| and G_ij=P_ij |b_i-b_j| max(|b_i|,|b_j|)^q. In the quadratic formula above D_m=(1/2)sum_{j=1}^{m-1}(a^j-b^j)(a^(m-j)-b^(m-j)). All summands are nonnegative: for signed inputs j and m-j have the same parity. The j=1,m-1 pair contributes (a-b)(a^(m-1)-b^(m-1)), at least (a-b)^2 max(|a|,|b|)^(m-2)/2, by the difference of powers for equal signs, or by dividing |a|^(m-1)+|b|^(m-1) by |a|+|b| for unlike signs. Hence the r^2 coefficient is at least ||G||_HS^2/[4m(m+1)], also at finite n.',
                'The two adjacent-swap counts are at most mk and (m-1)(k-1), with the same factor 1/2 from real parts. In each resulting trace expand in the B basis. Its k K-edges include two distinct marked commutator edges e,f. The remaining m-2 powers of b are bounded by M^(2q), M=max |b| on that cycle. Each marked edge contributes an eigenvalue gap as well as its K entry.',
                'Starting at a vertex attaining M, go clockwise to the first marked edge and anticlockwise to the other. The two arcs have disjoint edges. On each arc ending at marked edge e, put g_uv=|b_u-b_v|max(|b_u|,|b_v|)^q. If a marked endpoint has absolute value >=M/2 then M^q |gap_e|<=2^q g_e. Otherwise the arc has crossed below M/2; before and including that crossing, some edge has gap >=M/(2k) and maximum endpoint >=M/2. Since |gap_e|<=2M, some edge a of the arc satisfies M^q |gap_e|<=2^(q+2) k g_a. For M=0 the contribution is zero.',
                'Charge the two marks to two distinct edges. The absolute cycle contribution is at most 2^(m+2) k^2 times the sum over unordered edge pairs of g_a g_b times the ordinary product of P entries. For each selected pair, summing cycles gives Tr(G P^u G P^(k-2-u))<=||G||_HS^2 ||P||op^(k-2). Here ||P||op<=||K||_HS<=sqrt(d). Combining counts bounds a word difference by 2^m m(m-1) k^6 d^((k-2)/2) ||G||_HS^2.',
                'With x=r sqrt(d)<=1/4, sum_{k>=3} k^6 x^(k-2)/k! <=243 x: the first term is (3^6/6)x and the ratio is at most (4/3)^6 x/4<1/2. The stated radius makes the normalized tail smaller than ||G||_HS^2/[8m(m+1)]. G=0 is equivalent to commutation. No lower bound on any nonzero singular value of B enters.'
            ]
        },
        'd3_quartic':{
            'notation':'Diagonalize A with three labels (or diagonalize H). Write W_iiij etc for the symmetric quartic gap, z_i=B_ii, p_ij=|B_ij|^2, tau=Re(B_12 B_23 B_31), v_i=W_iijk with {i,j,k}={1,2,3}. Scaling A to diag(1,x,y), 0<=y<=x<=1, only changes the common factor.',
            'count':'18 real linearly independent quartic B-monomials for a generic spectrum: nine z_i^2 p_ij, z_i z_j p_ij, z_j^2 p_ij on the three edges; three p_ij^2; three p_ij p_ik; three z_i tau. There are 12 label-multiset weight slots (6 of type 3+1, 3 of type 2+2, 3 of type 2+1+1), and seven generic real gauge parameters for complex Hermitian B (3 diagonals, 3 edge moduli, one cycle phase). The 18 monomials are polynomially distinct in these variables; individual weights may coincide. Constant walks have weight zero.',
            'identity':'D/4=z^T M z+2 tau v^T z+c. M_ii=sum_{j!=i} W_iiij p_ij, M_ij=W_iijj p_ij/2. c=sum_{i<j}W_iijj p_ij^2/2+sum_i v_i p_ij p_ik. Multiplicities follow from sorting 81 oriented walks: i^3j gives 4, adjacent i^2j^2 gives 4 and alternating gives 2, repeated adjacent i in i^2jk gives 8 and repeated opposite i gives 4.',
            'elimination':'For arbitrary Hermitian B the largest |tau| equals sqrt(p12 p13 p23) and is attained by real symmetric matrices. For positive distinct eigenvalues and p_ij>0, M is positive definite: each edge embeds the strict binary-A 2x2 matrix from Round 1; its continuous case follows from the same positive Taylor series for the beta integral. The worst diagonal is z=-tau M^{-1}v. The exact necessary and sufficient condition for all Hermitian B is P(p)=c det(M)-p12 p13 p23 v^T adj(M) v>=0 for all p>=0. This is a ternary homogeneous quintic. Taking limits handles edges, spectral collisions and zero eigenvalues. A universal statement can thus be checked on the strict interior. For a single degenerate input use the original quadratic identity or the binary theorem.',
            'PSD':'For PSD B use z_i>=0, p_ij<=z_i z_j and z1 z2 z3+2tau-z1 p23-z2 p13-z3 p12>=0 with |tau|<=sqrt(prod p). For fixed z,p the slope in tau is nonnegative since v,z>=0, so the minimum is at the lowest feasible tau. The unconstrained real-phase reduction above is for arbitrary Hermitian B.',
            'subfamily':'For arbitrary n or the continuous limit, tau*sum_i v_i z_i>=0 suffices for d=3: M is PSD by the binary result and c>=0 by Jensen. This includes zero diagonal, a missing edge, or purely imaginary cycle product. These conditions allow indefinite B and arbitrary spectral diameters.',
            'coefficient_obstruction':'For A with fourth roots (1,2,3) and n=3, the coefficient of p12^1 p13^3 p23^1 in P is -15205827421176743. Proving nonnegativity of every quintic coefficient would be too strong.',
            'mixed_gap_obstruction':'For H=diag(0,x,x+y) set U=sum of simplex coordinates on the upper two labels, V=sum on the top label. W has coefficient of x^k y^l divided by k!l! given by (s+l)_(k) (t)_(l)/(4)_(k+l) - (s/4)^k(t/4)^l, with rising factorials, s the number of upper labels in a word and t the number of top ones. This follows by conditioning the nested Dirichlet proportions V/U and U. The x*y coefficient of the trace defect is -9/20 for the integer positive definite B in local_bounds.log. The analogous finite-n mixed coefficient is multiplied by 1+4/n. Thus nonnegative mixed-gap coefficients fail, even for PSD B. Coupled or redistributed derivative criteria remain possible.',
            'raw_Gram':'The literal unredistributed fixed-endpoint kernel can have W(c,c,c,c)=0 on its diagonal and a strictly positive same-row off-diagonal by strict Jensen. Even the construction giving the full diagonal and half the off-diagonal to a distinct-endpoint block fails: endpoints (-10,-5), intermediates (-10,0) give a rigorously negative 2x2 minor of this explicit candidate, enclosed in local_bounds.log. This is not a dual separation of the rotation-averaged relaxation.',
            'global':'The unrestricted ternary copositivity problem is unresolved. The 528 bounded ratio optimizations and the explicit log-spectral neighborhoods address subregions only.'
        }
    }
    out['continuous_cubic']={
        'statement':'C_3(H,B)>=0 for every finite dimension, Hermitian H and PSD B.',
        'direct_kernel_proof':[
            'Write D=W_inf,3. For ordered c<s<=t define U(c;s,t)=D(c,s,t)-sqrt(D(c,c,t)D(s,s,t)) and F=exp(-(s+t)/2)U. With a=t-c,b=t-s, F=exp(b/2)[d(a,b)-sqrt(f(a)f(b))], d=2(L(b)-L(a))/(a-b)-exp(-(a+b)/3), f(a)=d(a,a), L(a)=(1-exp(-a))/a. Thus -F_st is exactly the positive curvature of the already certified continuous interior kernel, up to the positive exponential normalization of its certificate. The strict sign in the interior has been replayed via the existing integer Taylor tail verifier.',
            'F(c;t)=0 at s=c. For fixed c<s and t->infinity the leading term 2 exp(t)/((t-c)(t-s)) in D(c,s,t) cancels that of the square root. Indeed D(u,u,t)=2[exp(t)-(1+t-u)exp(u)]/(t-u)^2-exp((2u+t)/3). Remaining terms grow at most polynomially in t times exp(t/3), so F->0. Integrate -F_st over c<u<min(s,t) and max(s,t)<v<infinity, by first taking compact interior rectangles and then their limits. This represents the symmetric kernel F(min,max) by positive rank-one interval indicators 1_{u<=s<=v}1_{u<=t<=v}. Continuity handles equal s,t. Multiplication by exp(s/2)exp(t/2) preserves PSD.',
            'For each cycle split D into the upper slice U at the strictly smallest center and the rank-one slice sqrt(D(x,x,z)D(y,y,z)) at the strictly largest center z with x,y<z, summing over its rotations. This identity also holds at ties by D(u,u,u)=0. The trace of either slice is a sum of quadratic forms in a Schur product of PSD B and a PSD kernel. This proves positivity directly from the continuous kernel without passing the finite-n matrix inequalities to a limit. The scalar curvature input is an existing exact certificate; this argument does not supply a new elementary proof of its sign.'
        ],
        'alternative':'The finite-n Phase 4A cubic theorem plus the scaling formula also immediately yields the same conclusion.',
        'certificate_source':'../all_n_cubic_v2/analysis_report.json (triangular_positivity and interior_scaling_polynomial); ../all_n_cubic_v2/interior_limit.py:verify_interior; cyclic splitting ../lean/ExtremeWalk.lean read only.',
        'replay':Path('cubic.log').read_text().splitlines()
    }
    out['uniform_gram_proof']={
        'statement':'Each certified list of log labels specifies an all-n family: after a common shift the spectrum of n log A is drawn from one perturbed real number per listed label, each within its stated radius. Any subset, multiplicities and Hermitian B are allowed, including n=infinity for the H formulation. Distinct eigenvalues may not split independently inside a single label.',
        'steps':[
            'For centered labels h_i<=0 and a fixed dihedral word, W_hi<=W_n<=W_lo when lo<=n<=hi (hi=infinity allowed), by the conditional power mean. Under a componentwise perturbation of size eta the mean and balanced scalar weights each change by at most exp(eta)-1. Bound the four-rotation target in [4(W_hi-2(exp(eta)-1)),4(W_lo+2(exp(eta)-1))]. Both endpoints are rounded outwards.',
            'For finite n evaluate the mean by the order-three divided difference of x^(n+3) at exp(h_i/n), divided by binom(n+3,3). For infinity use 6 times the divided difference of exp at h_i. Repeated nodes use confluent derivatives. All endpoint bounds use 200-bit outward dyadic operations and rational Taylor upper/lower bounds of exp after halving its argument to at most 1.',
            'For each ordered endpoint pair (a,c), take intermediate paths (a,i,c). When a=c omit i=a and set that row and column to zero. After averaging over four rotations, each packed real Gram entry belongs to one dihedral word orbit. In a block G, let S_ij=s_i s_j with the stored positive dyadic axes. The exact midpoint equals the sum of the corresponding packed entries with rotation multiplicities.',
            'Given an admissible target shift delta, add delta*S_ij/(sum over the retained rotations of S) to each entry belonging to that orbit. Its normalized absolute uncertainty is bounded by the stored-target half-width divided by that sum. For each row subtract from the normalized midpoint diagonal the sum of entrywise uncertainties in that row. These penalized matrices are strictly PD by exact Schur elimination. Adding back the diagonal reserve plus any admissible perturbation gives a PSD matrix by symmetric diagonal dominance plus PD. All rotation identities therefore hold simultaneously for the actual target.',
            'Summing Hilbert-Schmidt quadratic forms on the matrix products P_a B P_i B P_c recovers the trace defect by the word equations. Positive blocks certify the claim for arbitrary multiplicity, phases and Hermitian B. audit.py reconstructs the path indices by enumeration, checks every ordered word, and rechecks the rational row reserves by independent outward Schur elimination.'
        ]
    }
    out['sources']=[
        {'original':'https://arxiv.org/html/2611.00129v1','locator':'Hägele, §§2–3, Lemmas 2–3, normalized word and cyclic composition definitions'},
        {'original':'../general_m_frontier/FINDINGS_GENERAL_M.json','locator':'binary_A_all_n_quartic_Hermitian, quartic_baseline, remaining'},
        {'original':'../general_m_frontier/gauge.py','locator':'model, dihedral paths and packing'},
        {'original':'../general_m_frontier/replay.py','locator':'check and positive, independent ordered-word and positive-definite replay'},
        {'original':'../all_n_cubic_v2/analysis_report.json','locator':'proved_lemmas: triangular_positivity and interior_scaling_polynomial'},
        {'original':'../all_n_cubic_complete/all_n_result.json','locator':'trace consequences for finite cubic orders'}
    ]
    out['round1_wide_grid']=dict(solver=records('wide.log')[0],**records('wide.log')[1])
    out['uniform_certificates']=records('uniform.log')+records('uniform_wide.log')
    out['uniform_coverage']=[r for r in records('audit.log') if 'brackets' in r]
    out['tables']={k:records(k+'.log') for k in
                   ('audit','identities','local_bounds','general_local','quartic','centered','reduced_search','recheck')}
    dims=[3,4,5,6,8]
    trials=out['tables']['random']=[r for d in dims for r in records('trials_%s.log.gz'%d)]
    opt=out['tables']['optimization']=[r for d in dims for r in records('optimize_%s.log'%d)]
    summary=defaultdict(list)
    for r in trials:
        for m,v in r['values'].items():
            key=(r['seed'][1],r['field'],r['case'],int(m))
            summary[key].append(v[2])
            if len(v)==6:
                summary[(key[0],r['field'],'L',int(m))].append(v[5])
    centered=out['tables']['centered']
    out['numerical_search']={
        'table_schema':'random.values[m]=[lhs_E,rhs_E,gap_E] plus [lhs_L,rhs_L,gap_L] for PSD. L recomputes both terms for the PD eigenvalue floor recorded per item. centered.scaled_gaps[m]=[E] or [E,L], multiplied by exp(common_factor_log) to recover the centered-input physical values. The random seeds reconstruct the matrices. optimization.minimum_unit_norm_gap is the smallest visited physical gap after normalizing ||B||op=1 at the stored H.',
        'main_matrices':len(trials),'main_comparisons':sum(map(len,summary.values())),
        'centered_matrices':len(centered),'centered_comparisons':sum(sum(map(len,r['scaled_gaps'].values())) for r in centered),
        'main_min':min(min(v) for v in summary.values()),
        'centered_physical_min':min(min(min(v) for v in r['scaled_gaps'].values())*math.exp(r['common_factor_log']) for r in centered),
        'optimization_runs':len(opt),'objective_gradient_calls':sum(r['calls'] for r in opt),
        'optimization_min':min(r['minimum_unit_norm_gap'] for r in opt),
        'reduced_spectra':len(out['tables']['reduced_search']),
        'reduced_rechecks':sum(r['check']=='near_unit_reduced' for r in out['tables']['recheck']),
        'adjudication':'No full E or L defect below -1e-9. Six worst raw case/field minima are positive on a 125-digit reconstruction. All reduced ratios within 1e-11 of one were checked at 240 digits using the analytic Schur complement. No confirmed negative full defect, so a rational counterexample and finite-n witness were not triggered.',
        'sampling':'Two fields, five dimensions, norm 0.1 to 50, additional centered diameters up to 100. Sampling includes Fourier phases, singular and graded spectra, repeated eigenvalues, zero top compression, sparse cycles and near commuting inputs. Bounds on L-BFGS-B, fixed spectra for those runs, and local Nelder-Mead for the d=3 ratios limit the search. These tables are sampled extrema.',
        'strata':[dict(d=k[0],field=k[1],case=k[2],m=k[3],count=len(v),minimum=min(v))
                  for k,v in sorted(summary.items())]
    }
    out['reproduce']={
        'directory':'Run from this directory. Commands below use python3 -B.',
        'interpreter':'python3',
        'env':['nice -n 10','ulimit -v 780000 (KiB), single-process cap',
               'OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1'],
        'packages':['numpy','scipy','mpmath','clarabel'],
        'commands':['wide.py > wide.log','uniform.py > uniform.log','uniform.py --large > uniform_wide.log',
                    'audit.py uniform.log uniform_wide.log > audit.log','identities.py > identities.log',
                    'local_bounds.py > local_bounds.log','general_local.py > general_local.log','quartic.py > quartic.log',
                    'search.py D --output trials_D.log.gz (D=3,4,5,6,8)','centered.py > centered.log',
                    'optimize.py D > optimize_D.log (same dimensions)','reduced_search.py > reduced_search.log',
                    'recheck.py > recheck.log',
                    '''-c "import sys;sys.path.insert(0,'../all_n_cubic_v2');import interior_limit;interior_limit.verify_interior()" > cubic.log''',
                    'findings.py > FINDINGS_R2.json'],
        'execution':'CPU only, no Lean invocation, Git commit or push. The initial five simultaneous numerical search workers piped to separate gzip helpers, so the total six-thread limit was not enforced on that preliminary launch. The full retained random search was rerun with in-process gzip and five single-threaded workers. The wide all-n collection resumed at n=131071 after an initial internal recursion cutoff, without skipping an integer; the independent audit checks contiguous coverage. An initial bounded search for the auxiliary mixed-gap example was replaced by the exact -1/20 and -9/20 integer examples.'
    }
    out['remaining']=['All-H C_4 for arbitrary Hermitian B or PSD B in dimension three and in general dimension remains open here.',
                      'The all-n d=3 quintic copositivity condition for all spectral ratios remains open. No counterexample to a full trace inequality was found.',
                      'No rigorous dual separation applies to the Round 1 wide grid; its positive primal certificate resolves that question.']
    # Keep conclusions navigable; put the complete raw records last, one record per line.
    long_keys = ('uniform_certificates','tables')
    print('{')
    for key,value in out.items():
        if key in long_keys:
            continue
        formatted=json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)
        print('  '+json.dumps(key)+': '+formatted.replace('\n','\n  ')+',')
    print('  "uniform_certificates": [')
    def emit_rows(rows):
        for i,row in enumerate(rows):
            print('    '+json.dumps(row,ensure_ascii=False,separators=(',',':'),allow_nan=False)+
                  (',' if i+1<len(rows) else ''))
    emit_rows(out['uniform_certificates'])
    print('  ],\n  "tables": {')
    for i,(key,rows) in enumerate(out['tables'].items()):
        print('   '+json.dumps(key)+': [')
        emit_rows(rows)
        print('   ]'+(',' if i+1<len(out['tables']) else ''))
    print('  }\n}')


if __name__=='__main__':
    main()
