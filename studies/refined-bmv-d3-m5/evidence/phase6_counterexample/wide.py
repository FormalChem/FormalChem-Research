"""Finite E with the *unpowered* spectrum ranging down to exp(-50)."""
from argparse import ArgumentParser
from multiprocessing import get_context
import json

from search import Search, HERE, np
from starts import regimes


def jobs():
    seed = 62000000
    for domain,n,m,d in regimes():
        if not n:
            continue
        for width in (5,10,20,50):
            for trial in (1,2,3,4,6,9):
                yield dict(domain=domain,n=n,m=m,d=d,trial=trial,seed=seed,
                           kind="general",shift=0,log_width=width)
                seed += 1


def wide_search(job):
    engine = Search(job)
    width,n,d = job["log_width"],job["n"],job["d"]
    # Freeze log A, not n log A. Include near-colliding lower nodes
    # and an upper pair with separation of order one in n log A.
    a = np.linspace(-width,0.,d)
    if job["trial"] in (2,4):
        a[1] = -width+1.e-7
        engine.spectrum = "wide_lower_pair"
    elif job["trial"] in (3,9):
        a[-2] = -1/n
        engine.spectrum = "wide_upper_pair"
    else:
        engine.spectrum = "wide_geometric"
    h = n*a
    engine.x0[:d] = h
    engine.bounds[:d] = [(x,x) for x in h]
    engine.lo[:d] = h
    engine.hi[:d] = h
    return engine


def run(job):
    engine = wide_search(job)
    row = engine.solve(96)
    row["method"] = "wide_"+row["method"]
    return row


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=16)
    args = parser.parse_args()
    todo = list(jobs())
    np.random.default_rng(96).shuffle(todo)
    print("wide starts",len(todo),flush=True)
    with (HERE/"build/wide.jsonl").open("x") as out,get_context("fork").Pool(args.workers) as pool:
        for i,row in enumerate(pool.imap_unordered(run,todo),1):
            out.write(json.dumps(row,separators=(',',':'),allow_nan=False)+"\n")
            if i%500==0:
                out.flush()
                print(i,flush=True)
    print("completed",i)
