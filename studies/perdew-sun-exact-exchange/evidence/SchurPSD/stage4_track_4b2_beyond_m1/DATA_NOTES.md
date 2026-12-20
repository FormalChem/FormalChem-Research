```toml
package = "WP-4B-2"
entry = "run.py"
artifact = "summary.json"
working_directory = "stage4_track_4b2_beyond_m1"
command = 'PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 taskset -c 3-4 "$PYTHON" -B run.py'
python_environment = "lj8-sdp-venv"
python_version = "3.12.14"
dependencies = ["numpy==2.5.5", "scipy==1.18.1"]
temporary_output = ".work/"
read_seed_npz_from_other_packages = false
address_space_MiB = 5500
runtime_record = "runtime"
reference_PS = 1.0924372144738434
certified_all_density_ceiling_unchanged = 1.093694517702

[inputs]
physical = "../stage3_track_a1_3pt_2rdm/physical.py:examples,gas"
local_relaxation = "../stage3_track_a1_3pt_2rdm/lift.py:extension,car,gram_slacks"
constant_contact = "../stage3_track_a2b_operator_spectral/spectral.py:docstring(2)"
fixed_mu = "../stage3_track_a2c_variable_contact/summary.json#/two_cell_obstruction"
radial = "../stage3_track_a2_nonlocal_palsson/densities.py:lane_rho"
warm_blocks = "../stage3_track_b2_lean_cert/fine_12_13_trim.json"
training = "../stage4_probe_m1_infimum/dual_exchange.py:fit"
validation = "../stage4_probe_m1_infimum/holdout.py:evaluate,mesh"
rank_two_inputs = "../m3_n2/M3_ANALYSIS.md §4–5"
cp_identity = "../lean/PerdewSunSchurPSD/M3NonSphericalN2.lean:280"

[regression]
source = "gates.py:regression,physical_gate,separation"
results = "regression.states"
tolerance = 2e-9
slack_sign = ">= -tolerance"
equalities = "-abs(error)"
finite_projection_count = 10
finite_partial_count = 2
infinite_gas = "local D3/Jordan only"
full_gas = "finite periodic projection"
two_mode = ["3/8", "1/4", "1/16"]
gamma_A = ["3/32", "1/16"]
gamma_B = ["27/250", "9/100"]
guard_columns = ["Re(gamma_xy*(gamma^2)_yx)", "abs(gamma_xy)^2"]
partial_identity = "gamma^2 = gamma - gamma*(I-gamma)"
partial_estimate = "abs((gamma^2)_xy)^2 <= (gamma^2)_xx*(gamma^2)_yy"
rejected_versions = "rejected"

[separation]
results = "regression.separation"
old_completion = "C=m m*, K=C, local CAR rank<=1"
regional_trial = "N=3, M=(5/4,7/4), p_ii=1/M_i, p_ij=0 for i!=j"
regional_trial_status = "box+PSD+row feasible, fails integrated D3 and occupation cap"
cp_trial = "N=3, 10 cells, dm=.3, p_ii=1, p_ij=7/27 for i!=j"
cp_rank = "10 > 9"
status = "relaxation witnesses, no RDM or all-M1-optimizer claim"

[ring]
scope = "projection_only"
source = ["gates.py:dual_triangle", "rings.py:channels,combine,search", "coupling.py:Exchange,validate"]
results = "projection_ring"
common = "P, v_x=P(.,x)/sqrt(rho_x), same signed cyclic tensor R for both shells and complement"
gauge = "P_xy P_yz P_zx invariant"
continuum = "smooth Gaussian shifts + log-Gaussian density marks + s^4 dx dlog(s)/I"
identity = "integral Re(P_xy P_yz P_zx) dz = abs(P_xy)^2"
elimination = "4R(f,g) = norm((f+g)v)^2 - norm((I-P)(f+g)v)^2 - norm(P(f-g)v)^2"
allocations = ["Jordan", "mixed", "projection"]
training_levels_rounds = [[1,65],[2,55]]
joint_pricing = "16 rounds, both arms, shared pool, 11 complex 28x28 blocks + 7 archive coefficients"
holdout = "two offset meshes and third independent replay; corrections charged after each evaluation"
scope_limit = "finite grids only, negative pricing eigenvalues, no interval enclosure"
regional_variant = "contact.py:ShellDual, m=Tr B, b=Tr B^2, D3=m^3-3mb+2Tr B^3, Tr B^3<=b"
regional_upper = "m^3/(3m-2) for m>1"
fixed_density_vs_homogeneous = "regional trace retained only in free_contact"
finite_M1 = 1.0936308920303546
finite_augmented = 1.0936305036312923
ring_specific_activity = false
active_allocation = "Jordan"

[ring.lifting]
hypothesis = "same real C>0, every finite n and full-occupation P, Integrable rho^(4/3), exchangeMagnitude P <= C * integral rho^(4/3)"
finite_module = "StructuralObstructions.lean:1262"
finite = "PerdewSunSchurPSD.StructuralObstructions.projection_bound_all_contractions"
section = "traceSection gamma m for every m, ENNReal.ofReal C"
countable_module = "M1ContactBridge.lean:1773"
countable = "PerdewSunSchurPSD.countable_trace_fatou"
hypothesis_proved_by_fits = false

[contact]
scope = "general_contraction"
restriction = "gauge-invariant quasi-free Wick Q/G, including Slater"
source = "contact.py:exact_cloud,ShellDual"
results = "free_contact"
common = "B_w=sqrt(occ) Phi* w Phi sqrt(occ), 0<=w<=1, b=Tr B_w^2"
gauge = "multiplication weights commute with spatial phases, orthogonal compressions transform unitarily"
continuum = "regional multiplication in L2, trace continuity along spectral sections"
Q = "(1-lambda_i)(1-lambda_j), i<j"
G_connected = "lambda_i(1-lambda_j)"
upper = "floor(m)+frac(m)^2"
complement_caveat = "for N=2 saturated rows, the hard-region upper also follows from the complementary box"
mu = "independent nonnegative radial prices"
F = "nonnegative sums of separable nonlocal radial PSD screens"
angular = "exact same-cloud positive part, cross by Newton and positive remainder"
numerical_only = "48/96/192 radial Gauss nodes per cloud, overlapping hard and smooth windows"
ablation = ["mu", "mu+screen", "mu+screen+regional_ring (projection_only)", "mu+screen+QG"]
asymmetric_quadrature_192 = [1.0918363807,1.0917585821,1.0905509635,1.0905215136]
asymmetric_continuum = "free_contact.exact_asymmetric.prices.QG"
asymmetric_explicit = "mu=1/(1+r)-1/2 inside core, zero outside, lambda=1/4 on core square, F=0"
asymmetric_C_strict_upper = 1.092077
asymmetric_basis = "rational cube comparison with pi<355/113, disjoint polynomial balls only"
concentric_PS_uniform = false

[cp]
scope = "projection_only"
occupation = "gamma.occ = fun _ => 1"
source = "cp.py:rank_two,scalable,sample"
results = "cp_products"
common = "A_x=Phi(x) Phi(x)^*/rho(x), integral A_x dm=I_N, traceless covariance <= I/(N-1)"
gauge = "pair columns invariant, common HS basis rotates unitarily"
continuum = "W T=Tr(T A_x) on L2(dm), W*W<=I"
exchange = "sum_ij <phi_i conj(phi_j), K phi_i conj(phi_j)>"
controls = "single_orbital_trace_change in cp_products.maps is a negative control"
bare_and_screened = "exact cell-averaged bare Coulomb for disjoint balls + optional Gaussian Gram on centers"
conditional_rank_two = "5397/5000 C1, assuming the M3 scalar Lane-Emden and angular inputs"
scalar_check = "degree 7, 64 rational Bernstein subintervals, exact cube comparison"
C1_numeric_reference_only = 1.09181718578619
rank_two_C_approx = 1.1785074703376135
dimension_dependent_N3_N4_approx = [1.3830103678,1.4894029347]
rank_uniform_gain = false
lean_new_proof = false
```
