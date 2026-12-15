"""Aggregate saved trajectories. Keep all signs, and exact coordinates of extrema."""
from collections import Counter, defaultdict
from decimal import Decimal
import json
from fractions import Fraction
from multiprocessing import get_context
from argparse import ArgumentParser
from sys import version

from search import HERE, THRESHOLD, certify, np
from starts import regimes, jobs, PSD, INDEF
from deepen import group
from geometry import geometry,corner_ratio
from rational import exact
from stress import paths,samples
from shift import shifted
from wide import jobs as wide_jobs
import flint, mpmath, scipy


def write(name,data):
    def encode(v):
        return json.dumps(v,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False)
    def array(v):
        return "[\n"+",\n".join(encode(row) for row in v)+"\n]"
    if isinstance(data,dict):
        output = "{\n"+",\n".join(encode(k)+":"+(
            array(v) if isinstance(v,list) else encode(v)) for k,v in data.items())+"\n}"
    else:
        output = array(data)
    (HERE/name).write_text(output+'\n')


def lines(name):
    with (HERE/"build"/(name+".jsonl")).open() as f:
        yield from map(json.loads,f)


def counts(records):
    c = Counter()
    for g in records:
        c["observations"] += 1
        c["commuting"] += g["exact_commute"]
        c["relative_commutator_lt_1e-3"] += g["relative_commutator"]<1.e-3
        c["relative_commutator_ge_0.1"] += g["relative_commutator"]>=.1
        c["rank_one"] += g["rank"]==1
        c["effective_rank_one"] += g["effective_rank"]==1
        c["gauge_real"] += g["gauge_real"]
        c["phase_residual_lt_1e-7"] += g["phase_residual"]<1.e-7
        c["min_distinct_gap_lt_1e-3"] += g["min_gap"]<1.e-3
        c["top_row_norm_lt_1e-3"] += g["top_row_norm"]<1.e-3
        c["full_row_rank"] += g["full_row_rank"]
        c["complex_noncommuting"] += g["phase_residual"]>=1.e-7 and g["relative_commutator"]>=.1
    return dict(c)


def stats(rows):
    groups = defaultdict(list)
    for r in rows:
        groups[group(r)].append(r)
    return groups


def summary(rows):
    stage = Counter()
    for r in rows:
        stage.update(r["by_stage"])
    small = [q for r in rows for q in r["small"]]
    if any(q["check"]["sign"]!=1 for q in small):
        raise ArithmeticError("nonpositive high precision value")
    return dict(starts=len(rows),evaluations=sum(r["calls"] for r in rows),
                zero_gram_excluded=sum(r.get("zero_gram",0) for r in rows),
                methods=dict(Counter(r["method"] for r in rows)),stages=dict(stage),
                modes=dict(Counter(r["mode"] for r in rows)),
                stops=dict(Counter(r["status"][-1] for r in rows)),
                spectral_starts=dict(Counter(r["spectrum"] for r in rows)),
                matrix_starts=dict(Counter(r["pattern"] for r in rows)),
                factor_rows=dict(Counter(r["rank"] for r in rows)),
                below_threshold=len(small),mp_acb_positive=len(small),
                digits=dict(Counter(a["check"]["digits"] for a in small)),
                floating_negative=sum(a["value"]<0 for a in small),
                floating_zero=sum(a["value"]==0 for a in small),
                min_float=min(r["best"]["gap"]["value"] for r in rows))


def summarize_group(rows):
    data = summary(rows)
    data.update({k:rows[0][k] for k in ("domain","n","m","d","kind","shift")})
    checks,flags,negatives = [],[],[]
    best = None
    for r in rows:
        gap = r["best"]["gap"]
        if (gap["value"]<THRESHOLD)!=bool(r["small"]):
            raise ArithmeticError("small observation missing")
        for q in r["small"]:
            p = q.get("point",gap["point"])
            if p["step"]!=q["step"]:
                raise ArithmeticError("incorrect step")
            g = geometry(p)
            flags.append(g)
            v = Decimal(q["check"]["mp"])
            item = dict(point=p,verification=q["check"],geometry=g,
                        float_gap=q["value"],method=r["method"],mode=r["mode"])
            if best is None or v<Decimal(best["verification"]["mp"]):
                best = item
            checks.append([p["seed"],r["method"],r["mode"],p["step"],q["value"],
                           float(v),g["rank"],g["relative_commutator"],g["phase_residual"]])
            if q["value"]<0:
                if p["n"]:
                    val = exact(p)
                    if not val>0:
                        raise ArithmeticError("independent exact sign mismatch")
                    item["exact_unnormalized_Qi"] = [str(val.numerator),str(val.denominator)]
                negatives.append(item)
    if best is None:
        r = min(rows,key=lambda r:r["best"]["gap"]["value"])
        p = r["best"]["gap"]["point"]
        best = dict(point=p,verification=certify(p),geometry=geometry(p),
                    float_gap=r["best"]["gap"]["value"],method=r["method"],mode=r["mode"])
        data["extra_finalist_checks"] = 1
    data["near_structure"] = counts(flags)
    data["min_verified"] = float(best["verification"]["mp"])
    data["min_seed"] = best["point"]["seed"]
    data["min_step"] = best["point"]["step"]
    data["min_geometry"] = best["geometry"]
    for key in ("cycle","shift"):
        vals = [r["best"][key] for r in rows if key in r["best"]]
        if vals:
            c = min(vals,key=lambda v:v["value"])
            data[key+"_minimum_float"] = dict(value=c["value"],seed=c["point"]["seed"],
                                              step=c["point"]["step"],norm_gap=c["norm_gap"])
            if key=="shift":
                data["shift_at_dyadic_levels"] = shifted(c["point"])
    if data["kind"]!="general":
        # The entire spectrum is fixed within each corner descent.
        pts = [r["best"]["gap"]["point"] for r in rows]
        ratios = list(map(corner_ratio,pts))
        if not 0<=min(ratios)<=max(ratios)<Fraction(1,16):
            raise ArithmeticError("left corner violation")
        data["rho_range_exact"] = [str(min(ratios)),str(max(ratios))]
        data["distinct_levels"] = sorted(set(len(set(p["z"])) for p in pts))
    return data,best,negatives,checks


def stress_data():
    rows = sorted(lines("stress"),key=lambda r:r["seed"])
    if [r["seed"] for r in rows]!=[p["seed"] for p in paths()]:
        raise ArithmeticError("incomplete stress data")
    out = []
    for r in rows:
        job = {k:r[k] for k in ("domain","n","m","d","seed","kind")}
        smallest = min(r["series"],key=lambda a:Decimal(a["check"]["mp"]))
        if any(a["check"]["sign"]!=1 for a in r["series"]):
            raise ArithmeticError("nonpositive stress result")
        p = next(p for t,p in samples(job) if t==smallest["t"])
        out.append(dict(**job,samples=len(r["series"]),min_t=smallest["t"],
                        min_verified=float(smallest["check"]["mp"]),geometry=geometry(p),
                        powers=r["exponents"]))
    write("stress_results.json",rows)
    return out


def main():
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=16)
    args = parser.parse_args()
    main_rows = sorted(lines("campaign"), key=lambda r:r["seed"])
    if [r["seed"] for r in main_rows]!=[j["seed"] for j in jobs(130,64)]:
        raise ArithmeticError("incomplete campaign")
    deep = sorted(lines("deep"),key=lambda r:(r["seed"],r["mode"]))
    wide = sorted(lines("wide"),key=lambda r:r["seed"])
    if [r["seed"] for r in wide]!=[j["seed"] for j in wide_jobs()]:
        raise ArithmeticError("incomplete wide scan")
    retries = sorted([*lines("retry"),*lines("retry_wide")],key=lambda r:r["seed"])
    if [r["seed"] for r in retries]!=[r["seed"] for r in main_rows+wide if any(
            "ABNORMAL" in x for x in r["status"])]:
        raise ArithmeticError("incomplete abnormal stop retries")
    rows = main_rows+deep+retries+wide
    groups = stats(rows)
    if set(k[:4] for k in groups if k[4]=="general")!=set(regimes()):
        raise ArithmeticError("missing regime")
    with get_context("fork").Pool(args.workers) as pool:
        results = pool.map(summarize_group,[groups[k] for k in sorted(groups)])
    details,best,negatives,checks = zip(*results)
    negatives = [v for row in negatives for v in row]
    checks = [v for row in checks for v in row]
    write("extrema.json",best)
    write("float_negatives.json",negatives)
    # Raw trajectory logs and the full observation-level diagnostics remain
    # in build/. Reproduce them with the commands in search_results.json.
    write("build/checks.json",dict(columns=["seed","method","mode","step","float",
        "verified_to_binary64","rank","relative_commutator","phase_residual"],rows=checks))
    stress = stress_data()
    split = {}
    for domain in (PSD,INDEF):
        split[domain] = summary([r for r in rows if r["domain"]==domain])
        structure = Counter()
        for g in details:
            if g["domain"]==domain:
                structure.update(g["near_structure"])
        split[domain]["near_structure"] = dict(structure)
    result = dict(commands=[
        "python3 -B search.py --count 130 --corner-count 64 --limit 164 --workers 16",
        "python3 -B stress.py --workers 4","python3 -B deepen.py --workers 16",
        "python3 -B retry.py --workers 4",
        "python3 -B wide.py --workers 16",
        "python3 -B retry.py --wide --workers 4",
        "python3 -B summarize.py --workers 16","python3 -B rational.py extrema.json",
        "python3 -B replay.py --workers 16"],
        python=version.split()[0],numpy=np.__version__,scipy=scipy.__version__,
        mpmath=mpmath.__version__,flint=flint.__version__,blas_threads=1,
        definition=dict(n_zero="continuous",z_finite="A=diag(z^m)",z_continuous="H=diag(z)",
           B="V* diag(J) V, V_ij=[real,imag], dyadic inputs",
           denominator="||B||_F^m * (n == 0 ? Tr(exp(H)) : 1)",
           relative_commutator="||[h,B]||_F/(diam(h) ||B||_F), h=n log A or H",
           phase_residual="imaginary Frobenius fraction after maximum spanning forest gauge",
           gauge_real="exact diagonal unitary rephasing in this basis",
           effective_rank="singular values > 1e-7 times operator norm",
           shift="guide W_k divided by C(m,n-m) C(n+m-1,m-1) C(n,k), not E",
           cycle="float defect / defect of entrywise abs(B); auxiliary only",
           cutoff=THRESHOLD,min_verified="minimum over dual precision observations and finalists",
           distinct_corner_rho="(penultimate distinct A level - min)/(max - min)"),
        general_regimes=len(list(regimes())),groups=details,domains=split,
        campaign=summary(main_rows),continuations=summary(deep),retries=summary(retries),
        wide=summary(wide),total=summary(rows),
        stress=stress,stress_samples=sum(r["samples"] for r in stress),stress_paths=len(stress),
        extra_finalist_checks=sum(g.get("extra_finalist_checks",0) for g in details),
        certified_negative=0,lean="not_run",proof="not_established",external_review="not_run")
    write("search_results.json",result)
    print(json.dumps(result["total"],sort_keys=True))
    print("groups",len(details),"stress",result["stress_samples"],
          "negative floats",len(negatives),"certified negatives",result["certified_negative"])


if __name__=="__main__":
    main()
