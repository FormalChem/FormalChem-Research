"""Continue strong cycle cancellations beyond the first small-gap encounter."""
from argparse import ArgumentParser
from multiprocessing import get_context
import json

from search import HERE, np, minimize, Search, Restart


def group(row):
    return tuple(row[k] for k in ("domain","n","m","d","kind","shift"))


def select(path):
    by_group = {}
    with path.open() as stream:
        for line in stream:
            r = json.loads(line)
            if r["rank"]<2 or r["best"]["gap"]["value"]<1.e-13:
                continue
            for metric in ("cycle","gap"):
                key = (*group(r),metric)
                c = r["best"].get(metric)
                if c and c["value"]>0 and (key not in by_group or by_group[key]["value"]>c["value"]):
                    by_group[key] = dict(c,metric=metric)
    return [by_group[k] for k in sorted(by_group)]


def deepen(entry):
    p = entry["point"]
    job = {k:p[k] for k in ("domain","n","m","d","trial","seed","kind","shift")}
    engine = Search(job)
    # Cycle continuation keeps h mobile. For the gap continuation,
    # move only inside a small box around V; keep the whole spectrum fixed.
    engine.mode = "cycle" if entry["metric"]=="cycle" else "norm"
    engine.stage = "continuation"
    engine.small_limit = 18
    x = np.array(p["z"])
    h = (p["m"]*p["n"])*np.log(x) if p["n"] else x
    v = np.array(p["V"])
    start = np.r_[h,v[:,:,0].ravel(),v[:,:,1].ravel()]
    if engine.mode=="norm":
        width = np.r_[np.zeros(p["d"]),np.full(v.size,.015)]
        engine.bounds = list(zip(start-width,start+width))
    try:
        result = minimize(engine.evaluate,start,jac=True,bounds=engine.bounds,method="L-BFGS-B",
                          options=dict(maxiter=96,ftol=1.e-15,gtol=1.e-13,maxls=30))
        status = str(result.message)
    except Restart:
        status = "small_gap_budget_or_float_sign"
    return dict(job,method="continuation",metric=entry["metric"],source_step=p["step"],
                rank=len(engine.signs),pattern=engine.pattern,spectrum=engine.spectrum,
                mode=engine.mode,calls=engine.calls,by_stage=dict(engine.counter),status=[status],
                best=engine.best,small=engine.small,zero_gram=engine.zero_gram)


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=16)
    args = parser.parse_args()
    todo = select(HERE/"build/campaign.jsonl")
    print("continuations",len(todo),flush=True)
    with (HERE/"build/deep.jsonl").open("x") as out,get_context("fork").Pool(args.workers) as pool:
        for i,row in enumerate(pool.imap_unordered(deepen,todo),1):
            out.write(json.dumps(row,separators=(',',':'),allow_nan=False)+"\n")
            out.flush()
            if i%50==0:
                print(i,flush=True)
    print("completed",i)
