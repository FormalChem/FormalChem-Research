"""Assemble the two atomic results from the saved numerical and interval calculations."""
from fractions import Fraction as Q
import platform
from atomic_ci import ALPHAS, HERE, json, np, pyscf, save
import flint
import scipy

STATS = "physical_fermion_spin_half"


def load(stem):
    return json.loads((HERE / (stem+".json")).read_text())


def critical():
    trials = load("continuum_trials")
    exclusions = load("nonbinding")
    records = []
    for n in range(2,7):
        fine = [a for a in load("finite_crossings") if a["N"]==n]
        windows = [a["sign_change_window"] for a in fine]
        bound = trials[str(n)]["certified_from"] if n in (2,4) else str(n-1)
        low = exclusions["bounds"].get(str(n),"1/2")
        cross = [sum(window)/2 for window in windows if window]
        near = [dict(Z=r["Z"],gap_Ha=r["gap_Ha"],delta_sum_r_bohr=r["difference_sum_r_bohr"])
                for a in fine for r in a["rows"] if abs(r["Z"]-(n-1-.001))<1.e-8]
        records.append(dict(N=n,exact_Z_crit=None,exact_status="unknown",
                            general_theorems=[str(Q(n-1,2)),str(n-1)],
                            with_new_analytic_reductions=[low,bound],
                            strict_binding_at_upper_endpoint={2:True,3:False,4:True}.get(n),
                            computed_model_windows=windows,
                            shift_between_model_crossings=abs(cross[0]-cross[1]) if len(cross)==2 else None,
                            near_integer_minus_0_001=near))
    examples = [dict(N=n,Z_interval=[trials[str(n)]["certified_from"],str(n-1)],
                     left_closed=True,right_closed=False,strict_binding=True,
                     N_minus_floor_Z=2,energy_bounds=trials[str(n)]["certified"])
                for n in [2,4]]
    save("critical_charges.json",dict(statistics=STATS,
        definition="inf {Z>0 : E(Z,N)<E(Z,N-1)}", monotonicity_assumed=False,
        theorem_bounds=dict(lower="Lieb",upper="Zhislin for all Z>N-1",
                             references=["https://arxiv.org/pdf/1301.5370#page=2",
                                         "https://collaborate.princeton.edu/en/publications/bound-on-the-maximum-negative-ionization-of-atoms-and-molecules/"]),
        lower_endpoint_analytic_input="nonbinding.json",upper_trial_input="continuum_trials.json",
        certified_integer_counterexample_found=False, real_charge_violations=examples,
        two_electron_shift_reference="https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.112.173001",
        interval_encoding="[lower numerator,upper numerator,common denominator] for Arb intervals. Rational strings elsewhere",
        verification=dict(arithmetic="rational and Arb",existing_Lean_rebuild="not_run",
                          new_continuum_reductions_formalized=False, independent_review="not_run"),
        finite_space=dict(source="finite_crossings.json", Hamiltonian="T-Z*rinv+W in a fixed common basis per sweep",
             core="doubly occupied neutral spherical HF 1s", orbitals="all other orbitals for N<=5, truncated spherical natural orbitals for N=6",
             sectors="([active n_alpha,n_beta],D2h irrep ID)", methods=["aug-cc-pvdz","aug-cc-pvtz"],
             interpretation="opposite signs of numerical variational differences. No rigorous physical root bracket",
             certified_root_error=None, basis_and_core_error=None, numerical_sign_error=None,
             implication_of_crossing_above_N_minus_one="finite basis confinement. Zhislin already gives binding for Z>N-1"),
        charges=records))


def summarize(row, bound, extra):
    z = row["Z"]
    for record in extra:
        if record["Z"] == z:
            step = next(step for step in row["scan"] if step["added_l_alpha"]==record["added_l_alpha"])
            step["monoanion" if record["charge"]==1 else "dianion"].append(record["trial"])
    scan = []
    products = []
    all_trials = []
    for alpha, step in zip((None,)+ALPHAS,row["scan"]):
        one,two = [min(step[k],key=lambda t:t["E_var_Ha"]) for k in ("monoanion","dianion")]
        all_trials.extend(step["monoanion"]+step["dianion"])
        for a in step["monoanion"]:
            products.extend(a["E_var_Ha"]+p["trial_increment_Ha"] for p in a.get("projected_s_attachment",[]))
        scan.append(dict(alpha=alpha,mono_Ha=one["E_var_Ha"],di_Ha=two["E_var_Ha"],
                         gap_Ha=two["E_var_Ha"]-one["E_var_Ha"],
                         delta_sum_r_bohr=two["sum_r_bohr"]-one["sum_r_bohr"],
                         two_Ms=[one["two_Ms"],two["two_Ms"]],
                         CI_converged=[one["converged_CI"],two["converged_CI"]]))
    u1 = min(x["mono_Ha"] for x in scan)
    u2 = min([x["di_Ha"] for x in scan]+products)
    floor = bound["monoanion"]["interval_Ha"][0]
    exact_margin = Q(bound["compact_di_minus_L_mono_Ha"])
    numerical_margin = u2-float(Q(floor))
    required = numerical_margin<0 or exact_margin<0
    return dict(Z=z,symbol=row["symbol"], N_mono=z+1,N_di=z+2,
                E_var_mono_Ha=u1,E_var_di_Ha=u2,best_variational_gap_Ha=u2-u1,
                E_lower_mono_Ha=floor,U_di_numeric_minus_L_mono_Ha=numerical_margin,
                compact_U_di_minus_L_mono_Ha=str(exact_margin),
                true_gap_interval_Ha=bound["gap_interval_Ha"],
                exact_gap_Ha=0 if z<=3 else None,
                numeric_integral_recertification_required=required,
                scan=scan,CI_trials=len(all_trials),
                CI_nonconverged=sum(not x["converged_CI"] for x in all_trials),
                best_projected_s_product_Ha=min(products) if products else None)


def integer():
    shell = load("shell_bounds")["rows"]
    extra = load("refined_ci")
    trials = {row["Z"]:row for row in load("light_ci")+load("heavy_ci")}
    results = [summarize(trials[bound["Z"]],bound,extra) for bound in shell]
    suspect = [row["Z"] for row in results if row["numeric_integral_recertification_required"]]
    neg = [row["Z"] for row in results if any(item["gap_Ha"]<0 for item in row["scan"])]
    selected_failed = [(row["Z"],s["alpha"]) for row in results for s in row["scan"] if not all(s["CI_converged"])]
    summary = dict(integer_charges=len(results),CI_trials=sum(r["CI_trials"] for r in results),
                   CI_nonconverged=sum(r["CI_nonconverged"] for r in results),
                   CI_nonconverged_selected=selected_failed,
                   negative_matched_basis_gaps_Z=neg,
                   negative_best_gaps_Z=[r["Z"] for r in results if r["best_variational_gap_Ha"]<0],
                   threshold_comparison_candidates_Z=suspect,
                   min_numeric_U_di_minus_L_mono_Ha=min(r["U_di_numeric_minus_L_mono_Ha"] for r in results),
                   min_compact_U_di_minus_L_mono_Ha=str(min(Q(r["compact_U_di_minus_L_mono_Ha"]) for r in results)),
                   max_refined_energy_discrepancy_Ha=max(abs(x["trial"]["E_var_Ha"]-x["trial"]["E_from_densities_Ha"]) for x in extra))
    summary["diffuse_limit_sample"] = dict(
        alpha=ALPHAS[-1],
        min_delta_sum_r_bohr=min(r["scan"][-1]["delta_sum_r_bohr"] for r in results),
        max_delta_sum_r_bohr=max(r["scan"][-1]["delta_sum_r_bohr"] for r in results),
        min_gap_Ha=min(r["scan"][-1]["gap_Ha"] for r in results),
        max_gap_Ha=max(r["scan"][-1]["gap_Ha"] for r in results))
    save("counterexample_scan.json",dict(
        CERTIFIED_COUNTEREXAMPLE_FOUND=False, status="partial",universal_integer_statement="unknown",
        statistics=STATS, excluded_statistics=["spinless_fermion","boson","Hartree"],
        summary=summary,
        target="N_c(Z)<=Z+1 for every positive integer Z",
        proof_method_limit="nonbinding.json#constant_screen_obstruction",
        criteria=dict(Nc="max {N : E(Z,N)<E(Z,N-1)}",
            sufficient_disproof="rigorous U(Z,Z+2)<L(Z,Z+1)",
            gap="E(Z,Z+2)-E(Z,Z+1)<=0. Positive variational differences cannot certify equality",
            proof_requirement="exclude strict binding at EVERY N>=Z+2. No convexity in N assumed",
            recertification="pending" if suspect else "not_triggered"),
        Hamiltonian=dict(form="sum_i(-Delta_i/2-Z/|x_i|)+sum_{i<j} 1/|x_i-x_j|",
            domain="normalized H^1, two spin values per electron, simultaneous position-spin antisymmetry",
            E="inf spectrum = inf form energy, E(Z,0)=0", units="Hartree, bohr, infinite nuclear mass",
            relativistic=False,ECP=False),
        Lean=dict(repository="lean-dev-workspace", revision="454d0a890f195e032f45cd3b3a8e66c5851b95cb",
            root="attempts/Conjectures/W4_IonizationSublinear/lean/W4Ionization",
            sources=["RealHamiltonian/Atom.lean:8-29","RealHamiltonian/Core/OAI/Analysis/CoulombIonization/Model.lean:12-49",
                     "RealHamiltonian/Lieb.lean:14","Unconditional/RealHe7Main.lean:8",
                     "Unconditional/RealLi7Main.lean:8","Unconditional/RealSublinearMain.lean:7"],
            charge_domain="H and E use Nat. Underlying variational model admits real Z",
            Nc_encoding="strict binding plus all larger N at threshold in He and Li main theorem statements",
            known_Nc={"1":2,"2":2,"3":4}, sublinear_exclusion="N>Z+180*Z^(8/9)",
            build="not_run", prior_audit="../../audit_w4_full.log",
            FormalChem_derivation="DERIVATION.md section 1 uses -Delta. Its energies are half the Lean Hartree values after dilation"),
        light=dict(data=["light_ci.json","refined_ci.json"],Z=[1,18],
            method="UHF/UCISD and ROHF-based UCISD retries. All electrons, Ne core frozen in CI from Na to Ar",
            spin="selected 2*Ms, no total spin projection", alpha="last appended s exponent in nested augmentation plus p=0.0025",
            attachment="compact CI plus orthogonal s spin orbital. Increment h+J-K from parent 1-RDM",
            s_gaussian_asymptote="mean r=sqrt(2/(pi*alpha)), kinetic=3*alpha/2, potential=sqrt(8*alpha/pi)",
            rejected="rejected_reference.json", remedy="occupied-first permutation for each spin, then AO 1- and 2-RDM energy contraction"),
        heavy=dict(data="heavy_ci.json",Z=[19,118],
            method="Dyall-v2z radial exponents, nonrelativistic closed core, active space CI in selected spin sectors",
            orbitals="neutral spherical HF proposal, integer determinant core, valence and virtual s, additional p for s/p sectors",
            alpha="replacement pair of s primitives alpha and alpha/5, orthogonalized against the compact orbitals"),
        accuracy=dict(CI="floating variational estimates, uncertified integrals", numeric_error_Ha=None,
                      basis_truncation_error_Ha=None, exact_bounds="shell_bounds.json, independent analytic continuum enclosures",
                      radius="difference of total one-particle radial means, not an identified outer electron",
                      escape="increasing radial moments are finite-basis diagnostics only"),
        environment=dict(python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,
                         pyscf=pyscf.__version__,flint=flint.__version__,gpu=False,slurm=False,
                         OMP_NUM_THREADS=1,OPENBLAS_NUM_THREADS=1,
                         method_reference="https://pyscf.org/user/ci.html"),
        replay_order=["atomic_ci.py","refine_ci.py","heavy_ci.py","certified_trials.py","nonbinding.py",
                      "crossings.py","shell_bounds.py","barrier.py","resonances.py","assemble.py"],
        results=results))
    print(json.dumps(summary))


if __name__=="__main__":
    critical()
    integer()
