"""Repeat every abnormal local stop using a simplex, without line searches."""
from argparse import ArgumentParser
from multiprocessing import get_context
import json

from search import HERE, Search, Restart, minimize, np
from wide import wide_search


def retry(job):
    engine = wide_search(job) if "log_width" in job else Search(job)
    engine.stage = "simplex_retry"
    frame = np.linalg.qr(engine.rng.standard_normal((len(engine.x0),8)))[0]
    def fun(y):
        return engine.evaluate(np.clip(engine.x0+frame@y,engine.lo,engine.hi))[0]
    try:
        result = minimize(fun,np.zeros(8),method="Nelder-Mead",
                          options=dict(maxfev=700,initial_simplex=np.vstack([np.zeros(8),.07*np.eye(8)])))
        status = str(result.message)
    except Restart:
        status = "small_gap_restart"
    return dict(job,method="simplex_retry",mode=engine.mode,rank=len(engine.signs),
                pattern=engine.pattern,spectrum=engine.spectrum,calls=engine.calls,
                by_stage=dict(engine.counter),status=[status],best=engine.best,
                small=engine.small,zero_gram=engine.zero_gram)


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=4)
    parser.add_argument("--wide",action="store_true")
    args = parser.parse_args()
    todo = []
    source = "wide" if args.wide else "campaign"
    target = "retry_wide" if args.wide else "retry"
    with (HERE/"build"/(source+".jsonl")).open() as f:
        for line in f:
            if 'ABNORMAL' in line:
                r = json.loads(line)
                todo.append({k:r[k] for k in ("domain","n","m","d","trial","seed","kind","shift")})
                if args.wide:
                    todo[-1]["log_width"] = r["log_width"]
    print("retry starts",len(todo),flush=True)
    with (HERE/"build"/(target+".jsonl")).open('x') as out,get_context("fork").Pool(args.workers) as pool:
        for i,row in enumerate(pool.imap_unordered(retry,todo),1):
            out.write(json.dumps(row,separators=(',',':'),allow_nan=False)+"\n")
    print("completed",i)
