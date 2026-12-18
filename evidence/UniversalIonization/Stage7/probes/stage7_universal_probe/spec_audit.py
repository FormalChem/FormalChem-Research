"""Consolidate the dependency graph, mathematical audit and the recorded kernel runs."""
import json
from graphlib import TopologicalSorter
from spec_kernel import HERE,save
from screening import run as arithmetic

# Each line lists a proposed Lean module, new LOC estimate, immediate dependencies and scope.
# Baseline imports are identified separately. Only temporary Lean declarations have been run.
B = """
Ground 160 - Normalized minimizer, Lieb cap and nuclear bound on that same state
RadialMass 580 Ground One-body marginal, radial pushforward, no atoms, cumulative continuity, attraction
SliceContraction 780 Ground Extend finite_slice_pauli from continuous states by strong approximation
SliceGradient 850 SliceContraction Density and weak gradient Parseval on graph slices
SpinFrame 650 SliceGradient Real and imaginary splitting, Pauli per spin and localization
FrameSpectral 880 SpinFrame Diagonalize finite real Gram matrices, discard null modes, preserve gradient trace
SlaterInteraction 630 Ground Direct and exchange integrability, diagonal cancellation and pair positivity
OccupationRounding 590 SlaterInteraction Affine last occupation, two-coordinate rounding, HVZ iteration
FiniteHartree 720 FrameSpectral,OccupationRounding Slater upper bound, total exchange square, trace at most N
RotationHaar 410 - Real orthogonal group, normalized Haar, L2 action, orbit law on spheres
RotationTrial 720 RotationHaar,SpinFrame Rotated weak derivatives and averaged contractions
RadialNewton 620 RadialMass,RotationHaar Shell representation and finite Coulomb energy
RadialHartree 940 FiniteHartree,RotationTrial,RadialNewton Haar product average, finite frame limit and added orbitals
GaussianPositive 350 - Laplace integral, Gaussian convolution and signed finite-energy positivity
HeatDual 1550 GaussianPositive Heat energy identity, differentiating pairings, compact Lipschitz approximation
SphereSmear 560 RadialNewton,GaussianPositive Smear points, self and cross energy, absolute integrability
Configuration 740 SphereSmear,RadialHartree Configuration discrepancy expectation and comparison with any trial
LayerCake 460 RadialNewton Truncated difference of radial deficits
ExteriorTest 950 Ground Bounded symmetric multiplier, deletion, removal limit in the form domain
ScreeningField 660 HeatDual,SphereSmear Lipschitz test field, charge error, exact Newton screen
ExteriorBound 630 ExteriorTest,ScreeningField,Configuration Symmetric pair sum, Cauchy and root estimate
RadialIMS 680 SpinFrame Cosine and sine partition, retained mass and kinetic cost
NearComparison 530 LayerCake,Configuration,RadialIMS Neutral crossing by continuous translation and tail bound
CubeOrbitals 950 - Zero-extended sine products, spin-up orthogonality, geometry and kinetic bound
FarComparison 620 LayerCake,Configuration,RadialIMS,CubeOrbitals Complementary cube filling and two-scale deficit
Dyadic 170 - Geometric remainder and scale-normalized scalar arithmetic
Cases 270 Dyadic,NearComparison,FarComparison,ExteriorBound Charge dichotomy and estimates for t = Z^(1/18)
Main 120 Cases,Ground Physical theorem including the small-charge and threshold cases
"""
A = """
ExactConvolution 170 - Pure Init scaled integer quotient identities and all 95 convolution signs
ShellEnvelope 170 - Recompute sharpNum dominance and positive polar rows
TranslatedShell 940 ShellEnvelope Arbitrary radial h on finitely many shells, admissibility and exact numerator
ConvolutionSound 380 ExactConvolution Rearrange the finite weighted sum and select a positive shift
RadialCeiling 400 ConvolutionSound,TranslatedShell Strict witness and positive finite denominator for each s
ConfigurationSampling 480 RadialCeiling IID transfer for each N at least two, distinct positions almost surely
"""
C = """
VirialLambda 110 - Variable filling parameter and full-to-cut estimates
BallPotential 520 - Uniform ball potential tangent, moments and self-energy
BallComparison 650 BallPotential Smearing and signed Coulomb positivity from GaussianPositive and SphereSmear
MomentLimit 660 VirialLambda,BallComparison Eventual second moment at every smaller scale, cutoff limit
VirialUniform 290 MomentLimit,Calibrated Lower bound on q in the contradiction regime and improved Input
FiniteWitnesses 390 - Rational witness replay, pair and ball
FiniteSound 510 MomentLimit,FiniteWitnesses,Calibrated Monotone propagation above each excluded charge
"""

def graph(src,prefix,measured=()):
    rows=list(measured)
    for line in src.strip().splitlines():
        name,loc,parents,scope=line.split(' ',3)
        rows.append(dict(module=name,loc=int(loc),depends=[] if parents=='-' else parents.split(','),
                         work=scope,loc_kind='estimate'))
    mapping={r['module']:r['depends'] for r in rows}
    order=list(TopologicalSorter(mapping).static_order())
    return dict(prefix=prefix,modules=len(rows),loc=sum(r['loc'] for r in rows),
                estimated_loc=sum(r['loc'] for r in rows if r['loc_kind']=='estimate'),
                topological_order=order,unresolved_internal_names=sorted(set(order)-mapping.keys()),
                nodes=rows)

def results():
    s=json.loads((HERE/'spec_summary.json').read_text())
    wave=s['wave']
    parts=[r['module'] for r in wave['modules'] if r['module'].startswith('WavePart')]
    measured=[]
    for r in wave['modules']+[s['calibrated']]:
        name=r['module']
        deps={'WaveBase':[],'WaveJoin':parts,'Calibrated':['WaveJoin']}.get(name,['WaveBase'])
        measured.append(dict(module=name,loc=r['lines'],depends=deps,loc_kind='temporary Lean lines'))
    scalar=arithmetic()
    return dict(
        status=dict(A='kernel convolution and physical envelopes passed, continuous shell and IID transfer open',
                    B='conditional reduction from Estimates passed, analytic estimates open',
                    C='unconditional calibrated and nonbinding passed, stronger ball bound conditional',
                    independent_review='not_run', baseline_rebuild='not_run', git_commit='not_run'),
        commands=['PYTHONDONTWRITEBYTECODE=1 python3 -B '+name+'.py' for name in
                  ['spec_radial','spec_interfaces','spec_continuous','spec_positive','spec_screening',
                   'spec_finite','spec_uniform','spec_kernel','spec_audit']],
        toolchain='Direct Lean -j2 -s65536, existing queue locks opened read-only. Same toolchain, manifest and Lake file as shared Mathlib build. No Lake writes. All generated Lean and olean files confined to /tmp TemporaryDirectory contexts.',
        scope='Only ExactConvolution and Virial use import Init alone. FourChannel.checkWaveCert_sound and the physical envelopes are Mathlib theorems. No new Lean source in the repository.',
        dag_semantics='Immediate dependencies between proposed new modules. Topological order is computed, not a build of the proposed files. Estimates are for planning. Only the entries with recorded Lean exit status and named declarations were elaborated or proved.',
        module_plan=dict(A=graph(A,'WP-7B2A'),B=graph(B,'WP-7B2B'),C=graph(C,'WP-7B2C',measured),
                         C_external={'BallComparison':['WP-7B2B.GaussianPositive','WP-7B2B.SphereSmear']}),
        wave_peaks_KiB={x:max(row[x] for row in wave['modules']) for x in ('VmHWM','RssAnon')},
        wave_lean_lines=sum(row['lines'] for row in wave['modules']),
        arithmetic_margins=scalar['constant_margins'],
        baseline_imports=dict(
           Ground=['RealHamiltonian.Lieb.real_lieb_bound','RealHamiltonian.Sector.real_hvz_mono',
                   'Unconditional.RealEigenstate.normalized_threshold_eigenstate',
                   'Unconditional.RealEigenstate.energy_eq_threshold_of_not_hasEigen',
                   'Unconditional.RealHPSGroundVirial.normalized_threshold_ground_state',
                   'Unconditional.RealHPSGroundVirial.ground_state_virial_filling',
                   'Unconditional.RealAtomicStability.real_ground_kinetic_Z73'],
           SliceContraction=['Unconditional.RealPauliOccupation (Occupation.finite_slice_pauli)',
                             'Unconditional.RealMollifier','Unconditional.RealHydrogenFilling'],
           FiniteHartree=['Unconditional.RealSlaterCondon (Slater.variational)'],
           RadialNewton=['Unconditional.RealHPSSphere (hpsSphere_newton, hpsSphere_overlap)',
                         'Universal.SphereProjection (sphereLaw_isometry)'],
           ExteriorTest=['Variational.BindingBase (weighted_core_coordinate)',
                         'Variational.WeightedMass (weightedFullDensity_delete)',
                         'Unconditional.RealEigenstate (WeakEigen.smooth_pairing)',
                         'Unconditional.RealHPSPowerRemoval (pattern only)'],
           Calibrated=['Universal.FourChannelArith','Universal.FourChannelLower','Universal.VariationalBridge',
                       'Unconditional.RealHPSKinetic','Unconditional.RealHPSMeanField','Unconditional.RealHPSMain'],
           ShellEnvelope=['Universal.CeilingSharpBridge','Universal.CeilingSharpDataAngular',
                          'Universal.CeilingSharpDataField','Obstructions.NonPowerWeightReduction']),
        evidence=dict(
           baseline='Ground kinetics is in RealAtomicStability, Lieb in RealHamiltonian/Lieb, HVZ monotonicity in Sector.',
           failures_resolved=['Worktree Mathlib build absent. Used an already-built workspace after comparing the three Lake/toolchain inputs.',
                              'Automatic CompactSpace failed for matrix O(3) and SO(3), IsTopologicalGroup also failed for matrix SO(3). Constructed a compact group of real orthogonal operators instead.',
                              'Intermediate Lean elaboration errors in scalar algebra and measure rewrites were corrected before successful reruns.'],
           proved=['ScreeningSpec.smallNat','ScreeningSpec.ground','ScreeningSpec.virialLambda',
                   'RotationSpec.strong','CoulombSpec.laplace','CoulombSpec.gaussian','CoulombSpec.positive',
                   'CoulombSpec.heatConstant','CoulombSpec.hfDiagonal','CoulombSpec.antisymmetric',
                   'CoulombSpec.endpoint','ScreeningSpec.iterate','ScreeningSpec.scalar',
                   'ExactConvolution.verified','PhysicalRows.massAndUpper','PhysicalRows.polarNonnegative',
                   'W4Ionization.Universal.Probe.check_s445','W4Ionization.Universal.Probe.beta3D_s445_ge',
                   'UniformSpec.calibrated','UniformSpec.nonbinding','Virial.fixed','Virial.pair','Virial.ball','Virial.targets'],
           conditional={'ScreeningSpec.fromAnalytic':'ScreeningSpec.Analytic → ScreeningSpec.Goal',
                        'ScreeningSpec.radialReduction':'ScreeningSpec.RadialWitness → ScreeningSpec.RadialGoal',
                        'UniformSpec.ball':'Input with improved kinetic constant in contradiction regime',
                        'ChargeSpec.charge73':'For every N>=98, the limiting BallInput at Z=73 with lambda=73/2 is impossible.',
                        'ChargeSpec.charge118':'For every N>=149, the limiting BallInput at Z=118 with lambda=59 is impossible.'},
           signature_only=['ScreeningSpec.Analytic','ScreeningSpec.RadialWitness','ScreeningSpec.InfGoal',
                           'ScreeningSpec.DiscreteGoal','CoulombSpec.Dual','CoulombSpec.OccupationRounding']),
        audit=AUDIT)

AUDIT={}
AUDIT['threshold'] = dict(
    normalization='formKinetic = (1/2) sum |grad|^2. formRepulsion sums i<j. D is half of the double integral.',
    statement='For positive integer Z and N > Z+180*Z^(8/9), E(Z,N)=E(Z,N-1) and no eigenvalue at or below E(Z,N-1). Equality at the cutoff is not excluded.',
    small_Z_inclusive=180**9,
    steps=[
    'HasEigenLeThreshold alone gives normalized_threshold_eigenstate at e <= threshold, which need not minimize. normalized_threshold_ground_state uses strict binding for E<threshold, and squeezes e at equality. Its single witness supplies graph membership, weak equation, mass and variational equality.',
    'real_lieb_bound excludes N >= 2Z+1. The integer complement is N <= 2Z. For Z^(1/9) <= 180 multiply by Z^(8/9), then N > 2Z implies the integer premise. For large Z, N>Z>=1 implies N>=2, sufficient for energy_eq_threshold_of_not_hasEigen.',
    'Z*A/3+Vee <= (8/9)*(11449/10000)*Z^2*N^(1/3), Vee>=0, 2^(1/3)<=13/10. Thus A<=4Z^(4/3). A second existential kinetic witness cannot be identified with the working state without proof.'])
AUDIT['frames'] = dict(
    analytic_status='finite_slice_pauli requires continuous values. SmoothState.slice_regular is also stronger than the target. Graph convergence of the finite projections remains open.',
    derivation=[
    'Take a fixed-coordinate contraction against finitely many tail basis vectors including spectator spins. Multiply by sqrt(N), split each spin block into real and imaginary parts. For any real unit test in that block, the sum of the two real squares equals the complex modulus squared. Pauli gives a contraction per spin, with no factor two.',
    'Use normalized truncation and mollification converging strongly in H1. Fixed finite contractions are bounded on L2 and on coordinate derivatives by Bessel. Pass weak derivative identities by pairing with compact smooth tests. Parseval a.e. and Tonelli give increasing density and convergence of kinetic sums also for chi times the orbitals. Radial charge is continuous since the marginal is absolutely continuous and spheres are volume-null.',
    'Finite real Gram diagonalization preserves density and kinetic sum pointwise a.e. under orthogonal mixing. Zero L2 modes have zero weak derivative. Nonzero eigenvalues are occupations <=1. Disjoint supports up to null sets give orthogonality to added cube modes.',
    'For regular real orbitals, translated Hardy and Cauchy give finite direct integrals. The exchange integrand is absolutely bounded by the two symmetrized direct integrands divided by two. Jii=Kii. Same spin Jij-Kij is the integral of (ui(x)uj(y)-uj(x)ui(y))^2/(2|x-y|). Opposite spin gives Jij alone.',
    'With unordered pairs and C=Jij-delta*Kij>=0, moving (wi+t,wj-t) gives Q+H*t-C*t^2. Endpoints max(-wi,wj-1)<0 and min(1-wi,wj)>0 give a nonincreasing choice by the sign of H. Each step removes a fraction. A last affine occupation costs at most ceil(trace)<=N. An integer trace leaves none. Apply Slater.variational for the resulting particle count and iterate real_hvz_mono.',
    'Only the original fractional HF energy needs domination by the direct functional. Sum exchange over both indices including the diagonal to get one square per spin, (sum wi ui(x)ui(y))^2. Individual pointwise exchange signs are not needed.',
    'For M>=1 orthogonal rotations average the entire finite trial including the additions before diagonalization. Trace, kinetic energy, Pauli and nuclear attraction are preserved. Integrate the resulting scalar bound over product Haar probability. No measurable choice of eigenbases or rounded states is required.',
    'The orbit law is uniform by O(3) transitivity and sphereLaw_isometry. By Tonelli the M diagonal contributions and M(M-1) independent off-diagonal contributions yield D(rho)/M+(1-1/M)D(radial rho). Pass M to infinity on the bound, not on a random sample. Then increase frame size with fixed additions chosen from the full trace deficit. D(radial rho)<=mass*A/2 handles the limit.',
    'Lean proves compactness, normalized Haar probability and L2 continuity in the equivalent group unitary (V →L[Real] V), V=EuclideanSpace Real (Fin 3). An orbit-law proof, gradient and frame pushforward and averaging the trial bound are still required.'])
AUDIT['coulomb'] = dict(
    kernel='CoulombSpec.positive proves D(mu-nu)>=0 when rho=mu+nu is finite, rho x rho avoids x=y a.e., and 1/|x-y| is integrable. Real division on the diagonal alone would be unsound.',
    off_diagonal='For r>0, 1/r = integral s^(-1/2) exp(-s*r^2) ds / sqrt(pi). Completing the square gives exp(-s|x-y|^2)=(4s/pi)^(3/2) integral exp(-2s|x-z|^2) exp(-2s|y-z|^2) dz. The suggested factor (2s/pi)^(3/2) loses 2^(-3/2). A t^(-1/2) integrand with exp(-r^2/(4t)) diverges at infinity.',
    heat_dual=[
    'For P_t(z)=(4*pi*t)^(-3/2)exp(-|z|^2/(4t)), integral P_t(z) dt=1/(4*pi*|z|) away from zero. For sigma=mu-nu, semigroup composition and t to 2t substitution give integral ||P_t sigma||_2^2 dt = (1/(8*pi)) integral integral d sigma d sigma/|x-y| = D(sigma)/(4*pi). Apply Tonelli separately to positive pairs with finite energy before subtraction.',
    'For smooth compact F, H(t)=integral P_(2t)F d sigma. H(0+)=integral F d sigma by uniform convergence and H(infinity)=0 by the L1-to-sup Gaussian bound. Differentiate on [epsilon,T] using uniform Gaussian derivative bounds there. H prime=2 inner(P_t sigma,Delta P_t F).',
    'Integration by parts at positive times has Gaussian tails. The derivative of ||grad P_t F||_2^2 is -2||Delta P_t F||_2^2. Integration and L2 contraction give integral ||Delta P_t F||_2^2 dt <= ||grad F||_2^2/2. Space-time Cauchy yields |integral F d sigma|^2 <= 4*(D/(4*pi))*(||grad F||_2^2/2). No endpoint exchange without these finite integral bounds.',
    'Mollify compact Lipschitz F, use uniform convergence for the measure pairing and L2 gradient contraction. For general H1 the pairing must be the continuous extension or a trace representative. Altering a volume-null sphere changes a bare representative. CoulombSpec.Dual is typed, only the scalar cancellation heatConstant is kernel-proved for this part.'],
    comparison=[
    'Spherical shells have no atoms and self energy 1/(2d). Distinct centers cost <=1/|xi-xj| by two Newton averages. Coincident centers are null for the state. For the radial n, U_n<=A and D(n)<=NA/2. Thus all positive pair energies of m_X+n are finite. Joint measurability follows by translation of the fixed shell and measurable parameter integration.',
    'If |x-y|<=d, subtract reciprocal maxima with the same shell radius s. The potential loss is <= d/(|x| s). Summing and averaging costs d*A^2. E sum U_n(x_i)=2D(n) by radial invariance. Expansion gives E_N>=T+V(n)+E D(m_X-n)-N/(2d)-d*A^2.',
    'The full trial gives E_N<=T+V(n), so E D(m_X-n)<=K. At d=Z^(-5/6)/4 the two errors are each <=4Z^(11/6). Any other trial gives V(n)-V(nprime)<=Tprime-T+K by dropping nonnegative discrepancy.',
    'Newton and 1/r = integral from r to infinity of dt/t^2 give D(n)=integral m^2/(2t^2), A=integral m/t^2. Subtract these finite terms before rewriting as ((Z-m)^2-(Z-mprime)^2)/(2t^2). Never integrate the two deficit squares separately at zero.'])
AUDIT['exterior'] = [
    'For |x|>=4u and |y|<=2u, |x|/|x-y|<=2 and its gradient in y has norm <=1/u. With xi=clip(2-|y|/u), the product has gradient <=3/u on the ball and vanishes at the boundary. Its zero extension is globally 3/u-Lipschitz. The squared gradient integral is <=(9/u^2)*(32*pi*u^3/3)=96*pi*u.',
    'The dual norm gives sqrt(48*u*K_X)<=7sqrt(u*K_X). Replacing each smeared shell by its point costs <=3d/u. Newton gives integral F_x n >=m(u), the self term vanishes, xi+theta^2<=1.',
    'Only the symmetric sum sum_i theta_i^2 min(|xi|,L) preserves fermionic symmetry. Apply the weak equation once. For each coordinate use the spectator inequality weighted_core_coordinate after weightedFullDensity_delete. Complete the i-gradient square with a smooth bounded approximation of theta sqrt(min(r,L)). One may convolve the root with a compact mollifier preserving its global Lipschitz bound, then pass products by dominated convergence at fixed L.',
    'On [4u,5u] the theta derivative costs <=sqrt(5/u), and the root derivative <=1/(4sqrt(u)) on the active region. Squared sum <7/u. The Hartree half yields 7N/(2u). At L to infinity use monotonicity for pair terms and domination by ZN for nuclear terms. This step needs no decay beyond normalizability.',
    'After the limit each unordered exterior pair yields theta_i^2 theta_j^2*(ri+rj)/rij >= theta_i^2 theta_j^2. Sum >=(M^2-M)/2. Thus S^2 <= (1+2q+6Nd/u) E M +14 sqrt(u) E[M sqrt(K_X)]+7N/u. Cauchy gives the displayed S bound since E M<=S and E K_X<=K. No division by S is needed. S<=linear coefficient+sqrt(7N/u), and N-E M<=m(5u).']
AUDIT['cases'] = [
    'Near crossing by continuity yields m(a)=Z with Z/a<=A and a<=5R. For w=lambda*a, lambda=2/Z^(2/9)<=1/2, the retained mass at b=a-w is <=Z and at b=a is >=Z. A cosine and complementary sine give total derivative square pi^2/(4w^2), hence trial kinetic excess <=pi^2*N/(8w^2) by dropping the complement.',
    'Below b charges agree. On [b,b+w] the trial deficit is <=Z and from b+w it is zero. The negative contribution is <=Z^2*w/(2b(b+w))<=lambda*Z^2/a. The actual tail past 5a gives (m(5a)-Z)^2/(10a). With u=a the mass, field and remaining terms cost <=33+140+1=174 times Z^(8/9).',
    'Far trial retains <=m(17r/16)<Z. Add Z spin-up modes each occupied by the trace deficit divided by Z. For side r/8, normalized Dirichlet products extended by zero lie in H1 and are orthogonal to the retained orbitals up to the null common face. Maximum squared radius 363*r^2/256 < (6r/5)^2. Ceil(Z^(1/3))^3>=Z, every index <=2Z^(1/3).',
    'The mode kinetic sum costs <=384*pi^2*Z^(5/3)/r^2, localization costs <=64*pi^2*Z/r^2. Since pi^2<10 these sum to <=4480*Z^(5/3)/r^2. The true deficit is >=q(2r) on [r,2r] and trial deficit <=q(r) on [r,6r/5]. Their integrals give 1/(4r) and 1/(12r).',
    'For u=2r, q(u)^2 <= 2uK+35840*Z^(5/3)/u+q(u/2)^2/3. Iteration gives ratios 1/6 and 2/3, coefficients 12/5 and 107520, and vanishing remainder (1/3)^j Z^2. At R=(5/2)/t, t=Z^(1/18)>13, the squared normalized deficit is <=48+43008/13<58^2. The field costs sqrt(3920)<63.',
    'Both scales obey 4*t^6*u>=1. Small terms <=1+12*t^9+8*t^12<=21*t^12<=t^16. Far cost <=2*58+63+1=180. ScreeningSpec.fromAnalytic proves the scalar implication including passage from t to Z, pending Estimates for the actual cumulative mass.']
AUDIT['arbitrary_radial'] = dict(
   convention='f is the removal weight. Use h(r)=f(r)/r in betaRadialWeight, which takes the denominator weight. Require f>=0 on r>0 and f(r0)>0 for some r0>0. No global measurability is needed on finite unions of spheres.',
   normalization='D in ExactConvolution is an integer mass scale independent of the Coulomb D. Deficits are multiplied by 10000*S*D, S=2^80. Quotients A and B are scaled further by L. The kernel checks both recurrences at z0=5613/6250, both remainders and every coefficient directly.',
   counts={'radial':27,'polar':70,'polar_degree':64,'radial_shifts':69,'polar_shifts':26,'total_shifts':95,'combined_coefficients':95},
   derivation=[
   'For normalized shell masses, put T h(r)=h(100r/103). For each row i in reverse radius order the contribution is h times its mass in the denominator and h times its angular interaction coefficient in the numerator. Scaling all radii preserves r_i/|x-y|. PhysicalRows verifies the mass equalities and num/S >= sharpNum/(sum row[0])^2 for every row. The test measures are bounded polynomial densities on finitely many positive-radius spheres.',
   'R and P are coefficientwise lower bounds on k*den-num. R=(z-z0)A+r0, P=(z0-z)B+p0*z^69. Thus BR+AP=r0*B+p0*z^69*A has 95 strictly positive coefficients. At r0 with h(r0)>0, its constant term alone forces a strictly positive weighted sum of translated deficits. At least one positive deficit has positive denominator. A zero denominator cannot be used as a witness.',
   'Still required in Lean: generalize the private sharp trial bridge from powers to arbitrary finite shell values and prove the finite reindexing implication. Finite support here refers to radii, not point charges. Use a Borel step profile on the shells for integration and a.e. transport. The power-domain Sobolev condition is unchanged by positive dilation.',
   'For N>=2 iid shell samples the expectation of geomNum is N(N-1)*num, and that of (N-1)*geomDen is N(N-1)*den. Strict inequality gives a distinct, positive-denominator configuration. Prove the bound for every N, which implies the requested inf_N and the asymptotic version. A bare inf_N alone is weak since N=2 with antipodal equal radii already gives 1/2.',
   'The reciprocal statement requires kappa>0. For f supported just at radius 1, put mass epsilon there and the remainder on a sphere of radius L>1. The quotient is epsilon+(1-epsilon)/L, tending to zero. At zero the Lean real reciprocal is zero. Use the direct kappa upper bound, or ENNReal inversion, or add strict positivity.'],
   status='convolution and envelope passed, continuous refutation and sampling transfer not proved')
AUDIT['four_channel'] = dict(
    unconditional='HasEigenLeThreshold implies N < (200000/189667) Z + (6285333/1000000) Z^(1/3) for integer Z>=1. At or above this bound both nonbinding conclusions hold. Full temporary proof via UniformSpec.calibrated and UniformSpec.nonbinding.',
    rounding='200000/189667 < 1.05448. The calibrated remainder 6.285333 cannot be rounded down to 6.285 at the exact slope by this proof. The separate ball candidate is 5.424495 < 5.4245.',
    checker='147 terms including two mixed damped cosines, 155 waves, 930 rotations, 2487 cells, 385485 transitions. Uses existing checkWavePath_append, checkWaveCert_sound and beta3D_ge_of_four_channel. No edits to RealWeightedRemoval, RealHPSMain or the fixed private HPS algebra.',
    derivation=[
    'Variable hydrogenic filling and the virial identity imply (2*l-Z)A+Vee <= 2*(11449/10000)*l^2*N^(1/3). This identity is kernel checked. At l>=Z/2 the two cut terms are bounded by the full terms.',
    'Given a cut RMS bound L, the nuclear tangent gives N/L per unit cut mass. The pair tangent at tL gives q=(3/(4t)-1/(2t^3))*N-3/(4t), t=10/7. The energy cost is N*q/L per unit mass.',
    'For the stronger bound smear points at d=L*N^(-1/3). Compare with a ball of total mass N and radius tL. Its potential is >=N*(3/(2tL)-r^2/(2(tL)^3)), by the exterior tangent inequality for r>=tL, and its self energy is 3N^2/(5tL). The averaged square radius gains d^2. Subtract N/(2d). Then q=cN-eN^(1/3), c=9/(10t)-1/(2t^3), e=1/2+1/(2t^3), t=129/100.',
    'For any L strictly below N^(2/3)*(2*l-Z+q)/(2*(11449/10000)*l^2), a small second moment would force a cut mass bounded strictly below one. Hence the reverse strict inequality eventually holds. Invoke hps_cutoff_with for that eventual event and arbitrary relative error, hps_moment_ratio_le, hps_power_removal and real_hps_meanfield. Pass error to zero, then L to the limit, at fixed smearing radius. The resulting inequality is weak.',
    'For N>=Z/k+B*Z^(1/3) use N<=2Z, c*B>1.3e and 1.3^3>2 to derive q>=cZ/k. Thus l=(1-c/k)Z>=Z/2 gives K=(7521/3200)*2*(11449/10000)*(1-c/k). In the finite witnesses keep l fixed at the first excluded n. For n>=1 the derivative of c*n-e*n^(1/3) is >=c-e/3>0. The denominator is increasing and n^(-2/3) decreasing. Validated margins at the witness propagate upwards.',
    'For y=Z^(1/3)>=2 and n=N^(1/3), squaring k*n^3>=y^3+k*B*y gives k^2*n^6 >=(y^2+5/2)^3. Choose d^3>=K^3*k^2. Then K/n^2<=d/(y^2+5/2). Taking r=(4809/8000)/y absorbs the lower-order diagonal term. The strict slack d+a*c_smear^2+1/c_smear<k*B permits the weak limiting Input. The small-charge alternative is handled by Lieb.'],
    finite_scope='Virial.pair and Virial.ball replay 118 rows each including Lieb fallbacks (10 pair and 9 ball). ChargeSpec proves propagation at fixed lambda=Z/2 and the same r using coarser outward cube roots. The two stronger physical bounds 97 at Z=73 and 148 at Z=118 still depend on the new ball comparison and cutoff passage. The older 105 and 157 use published HPS. The new dictionary plus optimized old inputs alone gives 101 and 153 by Python scalar optimization.',
    remaining='Prove the ball potential, smeared moment comparison and resulting limiting Input, plus generic monotone witness soundness for the full tables. Some intermediate RealHPSKinetic lemmas are private. Reprove locally or refactor later under separate authorization.')
if __name__=='__main__':
    obj=results()
    save('specification',obj)
    for key,g in obj['module_plan'].items():
        if 'modules' in g:
            print(key,g['modules'],g['loc'],g['estimated_loc'],g['unresolved_internal_names'])
