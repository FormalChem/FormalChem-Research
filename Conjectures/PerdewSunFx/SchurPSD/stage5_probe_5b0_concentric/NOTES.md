```toml
probe = "5B-0"
record = "PROBE_5B0_RESULT.json"
scope = "all_contractions"
order = ["lane 2", "lane 3", "lane 4", "p0 8", "p0 64"]

[diagnosis]
response = "p(r,s,t)=1[t>z(r,s)]"
operator = "sqrt(m_i m_j) integral_z^1 P_l(t) dt / 2"
minimum_channel = [2,4,3,6,7]
minimum_eigenvalue = [-0.088733,-0.077182,-0.092238,-0.088093,-0.088447]
physical_1RDM = false
cause = "radial_only_screen_missing_angular_schur_constraints"
stage3_dipole_bound_applicable = false

[dual]
kernel = "sum_lj h_lj(r) h_lj(s) P_l(xhat.yhat)"
feature_count_per_column = "2l+1"
price = "a sum_i z_i Bernstein(i,5,a/a_max), z_i >= 0, a = rho^(1/3)"
L = [14,14,14,20,46]
angular_128_238 = [1.075237468,1.071562078,1.079198627,1.076438123,1.088907593]
square_240_224 = [1.075293280,1.071634701,1.079285396,1.076574571,1.089472665]
clarabel_joint_96_148 = [1.075243416,1.071565249,1.079207242,1.090428133,1.080405252]
certificate = "numerical_only"
gamma_cutoff = false
wick_required = false
angular_QG_increment = "below quadrature resolution in joint fit"
restricted_Gaunt = "rotation_invariant_gamma_only"
regression = "14/14 at 2e-9"

[track_5B]
priority = ["CoreTangent", "TwoDropletUpper", "LocalizedAngularDual"]
spec = "PROBE_5B0_RESULT.json#/lean"
core = "D(rho) - (m-1) integral_A u rho + integral_A u_minus rho"
u = "(R-r)/R^2"
identity = "1/(r+s)-u(r)-u(s)=(r+s-R)^2/(R^2*(r+s))"
R = "3/4"
mean = "4/5"
negative_part_mean = "13/163840"
two_droplet_strict_upper = "1092011/1000000"
first_dependencies = ["SchurPSDDuality.lean", "TwoDropletMoments.lean"]
remaining = ["verified harmonic polynomial Gram", "polar positive part", "interval quadrature"]
lean_run = false

[replay]
interpreter = "math-cert-venv Python -B"
threads = 2
fit = ["fit_cases.py", "gaunt.py", "additional.py"]
frozen = ["regression.py", "finite_gate.py", "replay.py", "refine.py", "assemble.py"]
```
