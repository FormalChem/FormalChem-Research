from pathlib import Path
import json
import re

HERE=Path(__file__).resolve().parent
OBJ=HERE/".olean_bench"
TYPE_TIME=re.compile(r"^\s*type checking (\d+(?:\.\d+)?)(ms|s)$",re.MULTILINE)
TIMING=re.compile(r"wall=(\d+(?:\.\d+)?) rss_kib=(\d+) exit=(\d+)")
QUEUE=re.compile(r"\[build_queue\].*?wall=\d+s exit=(\d+)")


def bench(module):
    path=OBJ/f"{module}.log"
    log=path.read_text() if path.exists() else ""
    found=TIMING.findall(log)
    if not found:
        return dict(module=module,status="running_or_not_run" if log else "not_run")
    wall,rss,exit=found[-1]
    queued=QUEUE.findall(log)
    exit=int(queued[-1] if queued else exit)
    values=TYPE_TIME.findall(log)
    seconds=None if not values else sum(float(v)/(1000 if unit=="ms" else 1) for v,unit in values[-1:])
    peak=int(rss)
    if exit==0 and (OBJ/f"{module}.olean").exists():
        status="pass"
    elif "excessive memory" in log or "memory_exception" in log:
        status="memory_limit"
    elif "terminated by signal" in log:
        status="interrupted"
    else:
        status="failed"
    return dict(module=module,status=status,wall_s=float(wall),typecheck_s=seconds,
                rss_kib=peak,rss_gib=round(peak/2**20,4),exit_code=exit,
                evidence=f".olean_bench/{module}.log")


def summary(modules):
    records=[bench(m) for m in modules]
    passed=[r for r in records if r["status"]=="pass"]
    return dict(status="pass" if records and len(passed)==len(records) else "partial",
                passed=len(passed),count=len(records),
                wall_s=round(sum(r["wall_s"] for r in passed),3),
                typecheck_s=round(sum(r.get("typecheck_s") or 0 for r in passed),3),
                peak_rss_kib=max((r["rss_kib"] for r in passed),default=None),
                modules=records)


def module_list(name):
    return (OBJ/name).read_text().splitlines() if (OBJ/name).exists() else []


def chunks(lo,hi,step):
    return [[i,min(i+step,hi)-1] for i in range(lo,hi,step)]


def box_modules(certificate):
    d=certificate["box_ladder"]
    rows={int(k):set(v) for k,v in certificate["box_rows"].items()}
    modules=[]
    for profile in d:
        bad={int(k):set(v) for k,v in profile["unresolved"].items()}
        selected={k:sorted(ls-bad.get(k,set())) for k,ls in rows.items() if ls-bad.get(k,set())}
        orders=sorted(selected)
        block=[]
        count=0
        idx=0
        for k in orders:
            row=selected[k]
            if block and (len(block)==5 or count+len(row)>350):
                modules.append(dict(module=f"BoxD{profile['degree']}Part{idx}",order_rows=block,
                                    points=count,degree=profile["degree"],bits=profile["bits"]))
                block=[]
                count=0
                idx+=1
            block.append(k)
            count+=len(row)
        if block:
            modules.append(dict(module=f"BoxD{profile['degree']}Part{idx}",order_rows=block,
                                points=count,degree=profile["degree"],bits=profile["bits"]))
        rows=bad
    assert not rows
    assert sum(m["points"] for m in modules)==sum(map(len,certificate["box_rows"].values()))
    return modules


def main():
    first=json.loads((HERE/"certificate_exact.json").read_text())
    cert_path="certificate_tight_strips.json" if (HERE/"certificate_tight_strips.json").exists() else "certificate_exact.json"
    c=json.loads((HERE/cert_path).read_text())
    slices=["PackedIdentity","SlicedFactors","SlicedR0","SlicedR1","SlicedR2", *[
        p.stem for p in sorted(OBJ.glob("SlicedR*Part*.lean"))],"SlicedR7","SlicedR8","SlicedR9"]
    root=summary(slices)
    chart=summary([f"QChartPart{i}" for i in range(4)])
    f1=summary(module_list("DyadicStages_f1.txt"))
    f3=summary(module_list("DyadicStages_f3.txt"))
    ds=summary(["DyadicBoxData","DyadicBoxExpected",*module_list("DyadicStages_data.txt")])
    beta_m=module_list("BetaFactored_modules.txt")
    gap_m=module_list("GapFactored_modules.txt")
    f2b=summary([x for x in beta_m if x.endswith("Check")])
    f2q=summary([x for x in gap_m if x.endswith("Check")])
    f2d=summary([x for x in beta_m+gap_m if not x.endswith("Check")])
    merged_beta=summary([m for m in module_list("MergedBetaFactored_modules.txt") if m.endswith("Check")])
    merged_gap=summary(["MergedGapFactoredzzCheck","MergedGapFactoredpositiveCheck",
                        "MergedGapFactoredppDirectCheck","MergedGapFactorednegativeDirectCheck"])
    f2x=summary(["F2BoxPart0","F2BoxPart1"])
    high=summary(["F2HighBoxPart0","F2HighBoxPart1","F2HighBoxPart2"])
    shared=summary(["SharedAxisPart0","SharedAxisPart1"])
    box_n=sum(map(len,c["box_rows"].values()))
    beta_n,q_n=len(c["beta_strip"]),len(c["q_strip"])
    metrics={
        "sparse_factor_identity_integer_checks":root,
        "q_chart_r_zero_integer_checks":chart,
        "f1_exact_unstaged":bench("BoxPackedRows"),
        "f1_dyadic_unstaged":bench("DyadicBoxRows"),
        "f1_dyadic_staged":f1,
        "f3_exact_unstaged":bench("BoxHybrid"),
        "f3_dyadic_unstaged":bench("DyadicBoxHybrid"),
        "f3_dyadic_staged":f3,
        "f1_f3_dyadic_fixture_elaboration":ds,
        "f2_beta_symbolic_products":f2b,
        "f2_merged_beta_symbolic_products":merged_beta,
        "f2_merged_q_symbolic_products":merged_gap,
        "f2_q_symbolic_products":f2q,
        "f2_symbolic_fixture_elaboration":f2d,
        "f2_q_evaluation":f2x,
        "f2_high_order_low_q_evaluation":high,
        "f2_q_evaluation_fixture_elaboration":bench("F2BoxData"),
        "f1_merged_dyadic":bench("MergedBoxRows"),
        "f3_merged_dyadic":bench("MergedBoxHybrid"),
        "f1_merged_dyadic_degree36":bench("MergedD36BoxRows"),
        "f3_merged_dyadic_degree36":bench("MergedD36BoxHybrid"),
        "merged_dyadic_fixture_elaboration":summary(["MergedBoxData","MergedBoxExpected"]),
        "coupled_beta_strip_packed_charges":bench("CoupledStripBeta"),
        "coupled_q_strip_packed_charges":bench("CoupledStripGap"),
        "shared_beta_axis_literal_moments":shared,
        "shared_q_axis_literal_moments":summary(["SharedGapPart0","SharedGapPart1"]),
        "signed_digit_injectivity_lemma":bench("PackedSound"),
        "representative_kernel_axiom_audit":bench("AuditMicrobenches"),
    }
    projections={}
    for key,result in (("f1_box",f1),("f2_box",f2x),("f3_box",f3)):
        if result["status"]=="pass" and result["count"]:
            projections[key]={"serial_wall_s_same_rate":round(result["wall_s"]*box_n/699,2),
                              "sample_points":699,"full_box_points":box_n}
    for label,name in (("f1_merged_box","MergedBoxRows"),("f3_merged_box","MergedBoxHybrid")):
        stat=bench(name)
        if stat["status"]=="pass":
            projections[label]={"serial_wall_s_same_rate":round(stat["wall_s"]*box_n/699,2),
                                "sample_points":699,"full_box_points":box_n}
    for label,fixture_len,kmax,module in (("f1_merged_box_prefix",81,27,"MergedBoxRows"),
                                                    ("f1_merged_degree36_prefix",59,27,"MergedD36BoxRows")):
        stat=bench(module)
        if stat["status"]=="pass":
            q_max=0
            work=0
            r={int(k):v for k,v in c["box_rows"].items()}
            for k in range(max(r),-1,-1):
                q_max=max(q_max,max(r.get(k,[0])))
                work+=(k+1)*(q_max+1)
            tiles=fixture_len*(kmax+1)*(kmax+2)//2
            projections[label]={"serial_wall_s_linear_row_convolution_work":
                round(stat["wall_s"]*work/tiles,2),"sample_work":tiles,"full_work":work,
                "work_definition":"sum (k+1) times the suffix maximum required q-column count"}
    if f2x["status"]=="pass":
        dense_slots=sum(max(ls)+1 for ls in c["box_rows"].values())
        projections["f2_box_dense_columns"]={"serial_wall_s_same_dense_column_rate":
            round(f2x["wall_s"]*dense_slots/(10*81),2),"sample_dense_column_slots":810,
            "full_dense_column_slots":dense_slots}
    for key,result,count in (("f2_beta_strip_product",f2b,beta_n),("f2_q_strip_product",f2q,q_n),
                             ("shared_beta_strip_product",shared,beta_n)):
        if result["status"]=="pass" and result["count"]:
            projections[key]={"serial_wall_s_same_rate":round(result["wall_s"]*count/10,2),
                              "sample_rows":10,"full_rows":count}
    for name,stats,prefix,full in [
        ("f2_merged_beta_prefix",merged_beta,28,c["K0"]),
        ("f2_merged_q_prefix",merged_gap,15,c["L0"]),
    ]:
        if stats["status"]=="pass" and stats["count"]:
            projections[name]={"serial_wall_s_linear_prefix_length":
                round(stats["wall_s"]*full/prefix,2),"sample_prefix":prefix,"full_prefix":full}
    coupled_beta,coupled_gap=bench("CoupledStripBeta"),bench("CoupledStripGap")
    req=("f1_merged_box_prefix","f1_merged_degree36_prefix",
         "f2_merged_beta_prefix","f2_merged_q_prefix")
    if all(key in projections for key in req) and all(b["status"]=="pass" for b in (coupled_beta,coupled_gap)):
        strip_arithmetic=projections["f2_merged_beta_prefix"]["serial_wall_s_linear_prefix_length"]
        strip_arithmetic+=projections["f2_merged_q_prefix"]["serial_wall_s_linear_prefix_length"]
        strip_arithmetic+=coupled_beta["wall_s"]*beta_n/10 + coupled_gap["wall_s"]*q_n/10
        identity=root["wall_s"]+chart["wall_s"]
        modeled=[projections[k]["serial_wall_s_linear_row_convolution_work"] for k in req[:2]]
        projections["two_worker_measured_stage_model"]={
            "wall_s_estimate_at_degree16_and_36":[round(identity+max(x,strip_arithmetic),2) for x in modeled],
            "source_identity_serial_s":round(identity,2),
            "strip_arithmetic_second_worker_s":round(strip_arithmetic,2),
            "assumptions":["Identity finishes before both arithmetic streams.",
                           "Box and strips run concurrently within their combined measured memory.",
                           "Linear packed work cost transfers to high orders.",
                           "Physical factor initialization, complete axis-ratio replay, final theorem assembly and cold imports are outside this model."],
            "full_lean_wall_time_verified":False,
        }
    box=box_modules(c)
    for i,m in enumerate(box):
        m["worker"]="worker_one" if i%2==0 else "worker_two"
    plan={
        "phase":"4A","baseline":"885d3a45287c65c1bf67f0f855e7e987937c9c02",
        "toolchain":"Lean 4.34.1","toolchain_observed":"lean_version.log","build_queue":"scripts/build_queue.sh",
        "certificate":{
            "path":cert_path,"all_n_proved":c["all_n_proved"],
            "simpler_strip_certificate_path":"certificate_exact.json",
            "simpler_strip_box_pairs":sum(map(len,first["box_rows"].values())),
            "tight_strip_coupled_rows":{axis:sum(row[2]=="coupled_bernstein" for row in c[axis].values())
                                        for axis in ("beta_strip","q_strip")},
            "proof_system":"exact Python integers and rational arithmetic",
            "source_normalization_sample":"verify_source_normalization.log",
            "lean_global_theorem":"not_run",
            "N0":c["N0"],"A":c["A"],"B":c["B"],"K0":c["K0"],"L0":c["L0"],
            "series_domain_epsilon":["0","1/22"],
            "rectangle_maximum_charge":[c["rectangle"]["maximum_charge_numerator"],
                                        c["rectangle"]["maximum_charge_denominator"]],
            "negative_monomials":c["rectangle"]["negative_terms"],
            "box_pairs":box_n,"max_box_indices":c["max_box_indices"],
            "beta_strip_rows":beta_n,"q_strip_rows":q_n,
            "low_order_identities":c["vanishing"],
            "box_ladder":[{"degree":o["degree"],"precision_bits":o["bits"],"passed":o["passed"]}
                          for o in c["box_ladder"]],
            "strip_degree16_bits96_at_retained_cutoffs":{name:x["count"] for name,x in c["stripe_profiles"].items()},
            "remaining_finite_degrees":c["remaining_finite_degrees"],
            "tested_higher_shift_probes":"probe22.json",
            "lower_integer_shift_obstructions":"strip_leaders_exact.json",
            "cutoff_search":{
                "path":"cutoff_scan_a20_wide.json","box_set_kept":True,
                "criterion":"minimize K0 + L0 under exact fixed-assignment rectangle and unchanged finite box",
                "global_optimality_over_shifts_and_anchor_assignments":"not_established"}
        },
        "benchmarks":metrics,
        "benchmark_scope":{
            "full_exact_box_sample":{"K":[18,27],"maximum_L":80,"points":706,"degree":16,"radix_bits":1976},
            "dyadic_box_sample":{"K":[18,27],"maximum_L":80,"points":699,"degree":16,"input_bits":96,"radix_bits":800},
            "merged_dyadic_box_sample":{"K":[18,27],"maximum_L":80,"points":699,"degree":16,"input_bits":96,"radix_bits":504},
            "coupled_strip_charge_sample":{"beta_orders":[18,27],"q_orders":[5,14],"epsilon_controls_per_row":47,
                                           "input_axis_jet_degree":32,"input_axis_jet_bits":192,"rounded_axis_ratio_bits":96,
                                           "input_controls_and_axis_ratios_precomputed_python":True},
            "merged_dyadic_degree36_sample":{"K":[18,27],"maximum_L":58,"points":504,
                                             "degree":36,"input_bits":96,"radix_bits":464},
            "f2_high_order_low_q_sample":{"K":[275,279],"maximum_L":5,"points":5,
                                          "degree":16,"radix_bits":1768},
            "symbolic_beta":{"K_prefix":[0,27],"target_rows":[18,27],"degree":16,"radix_bits":744},
            "symbolic_q":{"L_prefix":[0,14],"target_columns":[5,14],"degree":16,"radix_bits":312},
            "merged_symbolic_beta":{"K_prefix":[0,27],"target_rows":[18,27],"degree":16,"radix_bits":432},
            "merged_symbolic_q":{"L_prefix":[0,14],"target_columns":[5,14],"degree":16,"radix_bits":200},
            "numeric_identity":{
                "scale":5184,"sparse_terms":149732,"q_chart_terms":146747,
                "inner_radices":[15,11,19,10,17],"signed_radix_bits":44,
                "outer_axes":["negative beta rate numerator","negative q rate numerator"],
                "q_chart_r_nonzero_unchanged":True},
            "benchmark_shift":{"main_samples":[21,4],"f2_high_order_sample":[20,4]},
            "high_order_and_high_q_joint_tile":"not_run",
            "full_box_sign_and_strip_tail_kernel_proof":"not_run",
            "setup_and_semantic_bridge_excluded_from_arithmetic_projections":True
        },
        "conditional_rate_projections":projections,
        "projection_constraints":{
            "same_rate_assumption":"Point-count estimates ignore the longer beta prefix. The row-convolution work estimate accounts for the beta prefix and adaptive q windows and assumes unchanged packed integer cost per unit. Higher orders, precision retries, semantic proof, data imports, and axis/tail replay need separate calibration.",
            "one_hour_and_six_gib_full_run_status":"not_established"
        },
        "production_plan":{
            "observed_semantic_interfaces":{
                "series":"../lean_alln_interior_core/FactoredSeriesSound.lean",
                "series_obligations":["jetCauchy_product","jet_pos_of_rounded_controls","partition_coverage"],
                "tails":"../lean_alln_interior_core/BivariateTailSound.lean",
                "tail_obligations":["axis_comparison_tail","rectangle_tail","beta_strip_tail","q_strip_tail"],
                "assembly":"../lean_alln_interior_core/AllNCubicMasterGlue.lean",
                "assembly_interface":"InteriorTaylorCertificate 22 20 4",
                "final_theorem":"all_n_of_taylor_certificate 22 20 4",
                "middle_degrees":"The middle-degree premise discharges by omega from 22 ≤ n and n < 22."
            },
            "source_identity":[
                "Normalize the four frozen real source factors using gapL_add and the real exponential addition identities.",
                "Verify packed factor products per signed (m,r) slice. Prove the unflattening preserves monomial addition using the support/radix bounds.",
                "Apply signed digit injectivity under an exact l1 carry bound and use the separate r=0 chart substitution (epsilon*Lq+V)^d.",
                "Connect the reconstructed sparse and chart coefficient tables to real evaluation, and verify the uniform rectangle charges at 392 and 53."
            ],
            "box_arithmetic_choice":"F1 with three merged factors per branch had the lowest wall time and RSS on the comparable 699-point slice. Keep F3 for batch-size experiments and F2 grouped q evaluation as a second option.",
            "box_and_strips":[
                "Reuse input factors and symbolic projected series across claims.",
                "Merge the q-flat Ub factors into G = Z4*Ub and H = Ua*Ub. The positive branch is G^2*H, so both sides have three input dyadic factors.",
                "Verify coupled Bernstein strip charges as signed packed comparisons, and verify each distinct analytic-axis ratio separately.",
                "Use grouped q Taylor evaluation and beta-symbolic series. Compare direct factor-product and shared sparse beta-axis contractions before fixing the high-order implementation. Swap axes for q strips, and use q chart only on the beta-strip side.",
                "Compute exact or dyadic epsilon coefficients with signed-bit slices and bounded intermediate truncation. Retain and certify the analytic rounding and tail error from nonnegative majorants.",
                "Use grouped proof replay for branching precision profiles. Check kernels at the high-order corner and with degree 48 before committing to a full build.",
                "Close the low-order vanishing zone and use the real entire Taylor expansion plus the union of rectangle, strips, and finite box.",
                "Combine trace_comparisons_of_uniform_interior for n >= 22 with the frozen finite all-d conclusions."
            ],
            "execution":{
                "worker_one":"worker_one",
                "worker_two":"worker_two",
                "shared_build_queue_jobs":1,"lean_threads_per_process":1,
                "combined_memory_cap_gib":8,"module_peak_target_gib":6,
                "when_parallel":"Only simultaneous measured modules whose sum of RSS ceilings fits the 8 GiB shared budget; run heavy identity or jet shards alone.",
                "parallel_numeric_replay":"Materialize factor planes once. At each product stage share verified inputs and assign disjoint output beta-row bands to the two workers. Certify only the required q-prefix envelope for an output band.",
                "degree36_primary_enclosure_sample":"dyadic_sample_enclosure_d36_merged.json",
                "dependency_layers":[
                    {"layer":"independent foundations","worker_one":["Phase4ASourceFactors","Phase4APackedSeries"],
                     "worker_two":["Phase4ATaylorSound","Phase4ATailBounds"]},
                    {"layer":"per-slice source identity and generic enclosure",
                     "worker_one":["Phase4ASparseR0","Phase4ASparseR2","Phase4ASparseR4","Phase4ASparseR6","Phase4ASparseR8"],
                     "worker_two":["Phase4ASparseR1","Phase4ASparseR3","Phase4ASparseR5","Phase4ASparseR7","Phase4ASparseR9"]},
                    {"layer":"independent certificate shards",
                     "worker_one":["box shards assigned to worker one","Phase4AUniformBetaRows"],
                     "worker_two":["box shards assigned to worker two","Phase4AQChart","Phase4AUniformQColumns","Phase4AUniformRectangle"]},
                    {"layer":"assembly","worker_one":["Phase4ACoverage","InteriorTaylorCertificate 22 20 4","all_n_of_taylor_certificate 22 20 4"],
                     "worker_two":["kernel axiom audit and final measured resource audit"]}
                ],
                "box_shards":box,
                "beta_strip_order_shards":chunks(18,c["K0"],10),
                "q_strip_order_shards":chunks(5,c["L0"],10)
            }
        }
    }
    sample=[]
    for path in sorted(HERE.glob("dyadic_sample_enclosure_d*.json")):
        record=json.loads(path.read_text())
        sample.append({"path":path.name,"degree":record["degree"],"bits":record["input_bits"],
                       "passed":record["passed"],"inconclusive":len(record["failures"])})
    plan["python_unexpanded_enclosure_samples"]=sample
    plan["reproduction"]={
        "exact_python":"bash reproduce_python.sh",
        "sparse_identity":"bash reproduce_lean.sh identity",
        "recommended_arithmetic":"bash reproduce_lean.sh merged",
        "complete_variant_arithmetic":"bash reproduce_lean.sh series",
        "recommended_strips_arithmetic":"bash reproduce_lean.sh strips",
    }
    plan["invalidated_early_probe"]={
        "path":"dyadic_sample_enclosure.log",
        "reason":"The earlier directional bound omitted the integer scaling denominators of the factors. Do not use its sign counts.",
    }
    (HERE/"PLAN_4A.json").write_text(json.dumps(plan,indent=2,ensure_ascii=False)+"\n")


if __name__=="__main__":
    main()
