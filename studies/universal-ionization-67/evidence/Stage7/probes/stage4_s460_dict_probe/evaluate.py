"""Evaluate LP candidates and record calibration, rational checks and the Stage 4 gate."""
from search import HERE, POWERS
from wave import path, replay_baseline
from finite_z import moment_ratio
from fractions import Fraction as F
import json
import math
import time

TARGET = F("0.9495")
SLOPE = F("1.053186")
GAP = F("0.003581")
OLD_K = F("0.94807")


def hps(s, kappa):
    # Same moment and kinetic majorants and finite-charge grid as finite_z.run.
    b = s/3
    p = s/2
    a = b+F(4,15)*(p-1)*(p*(1+(p-2)/9)+(p-2))
    k = F(2864,1000)*(s*s-1)/15
    degree = moment_ratio(s)
    d = k*(1+2*kappa)/3
    def requirements(y, c):
        small = (2-1/kappa)*y*y+1/y
        large = (d+a*c*c+1/c+(b*c+d*a*c*c)/(y*y))/kappa
        return small, large
    value, y, c = min((max(requirements(y,c)),y,c)
                      for y in (F(i,100) for i in range(200,291))
                      for c in (F(j,100) for j in range(45,81)) if 3*c<=y)
    B = F(math.ceil(value*100),100)
    small, large = requirements(y,c)
    return dict(input=f"HPSAtomInputS{int(100*s)}", a=str(a), b=str(b), k=str(k),
                moment_bernstein_degree=degree, y0=str(y), c=str(c), B=str(B),
                small_slack=str(B-small), large_slack=str(kappa*(B-large)),
                rational_conditions=bool(min(a,b,k,c,kappa,B)>0 and y>=1 and 3*c<=y
                                         and 2*(2-1/kappa)>=1 and max(small,large)<=B),
                original_B_34_over_5_at_original_split=max(requirements(F(13,5),F(51,100)))<=F(34,5),
                assumptions=[f"HPSAtomInputS{int(100*s)} Z N β A",f"(beta3D ({s})).toReal ≤ β", "1 ≤ Z"])


def timing_model(cert, times, base, n):
    m, length = cert["wave_terms"], cert["steps"]
    measured = times["CertS445Part1"]["wall_s"]
    unit = measured/(base["wave_terms"]*base["shard_steps"][0])
    parts = [length*(j+1)//n-length*j//n for j in range(n)]
    costs = [unit*m*t for t in parts]
    pre = times["CertS445Base"]["wall_s"]*max(1,m/base["wave_terms"])
    post = times["CertS445"]["wall_s"]*max(1,n/len(base["shard_steps"]))
    hps_s = times["HPSAlgebraS445"]["wall_s"]
    wall = hps_s+pre+max(costs)+post
    return dict(slots=8, shard_steps=parts, shard_wall_s=costs, hps_s=hps_s, base_s=pre,
                max_shard_s=max(costs), assembly_s=post, critical_path_s=wall,
                critical_path_h=wall/3600, fits_3h=wall<=10800)


def evaluate(data, base, times):
    s = F(data["s"])
    terms = data["terms"]
    start = time.monotonic()
    upper = math.floor(data["sampled_minimum"]*100000)
    # At 1e-5 resolution, take the first passing lower bound below the sample.
    # This is local to this rounded dictionary, not a global maximum.
    failures = []
    for num in range(upper,upper-200,-1):
        k = F(num,100000)
        cert = path(s,k,terms)
        if cert["pass_wave"]:
            break
        failures.append(dict(kappa=str(k), **cert))
    else:
        raise ArithmeticError((s, failures[-1]))
    elapsed = time.monotonic()-start
    est = timing_model(cert,times,base,8)
    share = (1/OLD_K-1/k)/GAP
    strength = k>=TARGET and 1/k<=SLOPE and share>=F("0.443")
    # At u=0, t=-1 the four bare Legendre channels cancel and all phases equal 1.
    cap = -sum((-1)**l*F(w) for l,r,f,w in terms)
    target_check = dict(u=0, t=-1, kappa=str(TARGET), residual=str(cap-TARGET),
                        fixed_dictionary_cap=str(cap), excludes_target=cap<TARGET)
    return dict(lp=data, wave=cert, exact_target_point=target_check,
                failed_wave_attempts=failures, wave_wall_s=elapsed, gap_reduction=float(share),
                timing=est, four_shard_layout=timing_model(cert,times,base,4),
                passes_strength=strength, verdict="GO" if strength and est["fits_3h"] else "NO-GO")


def main():
    times = json.loads((HERE/"timing.json").read_text())
    base = replay_baseline()
    part = times["CertS445Part1"]
    products = base["wave_terms"]*base["shard_steps"][0]
    base.update(measurements=times, measured_wave_term_steps=products,
                wall_s_per_wave_term_step=part["wall_s"]/products,
                cpu_s_per_wave_term_step=part["cpu_s"]/products)
    print("baseline",base["shard_steps"],base["matching_packed_rows"],flush=True)
    out = dict(baseline=base, threshold=dict(kappa=str(TARGET), slope_max=str(SLOPE),
               gap=str(GAP), minimum_gap_reduction="0.443", max_wall_s=10800),
               evidence="Python integer and Fraction replay of FourChannel.checkWaveCert. Candidate Lean compilation not_run.",
               lp_method="8193 radii, cubic angular minimization, HiGHS exchange. LP samples are not certified bounds.",
               kappa_resolution="1/100000",
               calibration_environment=dict(CRNT_BUILD_SLOTS=8, CRNT_LEAN_THREADS=2, CRNT_LAKE_JOBS=1),
               commands=["python3 -B calibrate.py", "taskset -c 52 python3 -B search.py", "taskset -c 52 python3 -B evaluate.py"],
               earlier_attempts=[dict(stage="calibration", status="failed", reason="worktree-local Mathlib absent", resolved="reused pinned lake_workspace() imports"),
                                 dict(stage="exchange", status="failed", reason="grid indices applied to constraint-row array", resolved="append the radial indices directly")],
               term_format=["degree","rate","frequency","coefficient"],
               timing_model="Warm Stage 3 imports. Include HPS serially. Base scales by max(1,waves/114), assembly by max(1,shards/4). Each of 8 slots runs one shard. Use max(shard_wall_s). Wall includes queue.",
               candidates=[])
    for power in POWERS:
        name = f"lp_{power}.json"
        lp = json.loads((HERE/name).read_text())
        variants = []
        for index, data in enumerate(lp):
            result = evaluate(data,base,times)
            result.update(source=name, source_index=index)
            variants.append(result)
            w = result["wave"]
            print(power,index,w["kappa"],w["wave_terms"],w["steps"],result["timing"]["critical_path_s"],flush=True)
        selected = max(variants,key=lambda v: (F(v["wave"]["kappa"]),-v["timing"]["critical_path_s"]))
        out["candidates"].append(dict(s=power, variants=variants, selected_index=selected["source_index"],
                                      hps=hps(F(power),F(selected["wave"]["kappa"]))))
    top = max(out["candidates"],key=lambda c: F(c["variants"][c["selected_index"]]["wave"]["kappa"]))
    choice = top["variants"][top["selected_index"]]
    w = choice["wave"]
    out.update(best_s=top["s"], best_kappa=w["kappa"], best_slope=w["slope"],
               best_hps=top["hps"], passes_strength=choice["passes_strength"],
               passes_time=choice["timing"]["fits_3h"],
               scope="This gate concerns the searched dictionaries only. The bounds remain conditional on the HPS and beta inputs for the ionization inequality.",
               best_critical_path_s=choice["timing"]["critical_path_s"], verdict=choice["verdict"])
    (HERE/"results.json").write_text(json.dumps(out,indent=2,ensure_ascii=False,allow_nan=False)+"\n")
    print(out["verdict"],top["s"],w["kappa"],top["hps"],flush=True)


if __name__ == "__main__":
    main()
