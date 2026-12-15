"""Independent high-precision paths. No float search or early stopping."""
from argparse import ArgumentParser
from multiprocessing import get_context
from math import log2
import json

from search import point, HERE, np, certify
from starts import INDEF, regimes, factors


def paths():
    seq = 61000000
    for domain,n,m,d in regimes():
        if n or m>8:
            continue
        # H=diag(0, R*alpha_2, ..., R). Each V and alpha is reused along
        # the path, except for the indicated explicit column scalings.
        for family in ("dense","ring","balanced","leakage","cluster"):
            yield dict(domain=domain,m=m,n=0,d=d,seed=seq,kind=family)
            seq += 1
    for domain,n,m,d in regimes():
        if d!=5:
            continue
        for family in ("near_diagonal","near_scalar","small_block"):
            yield dict(domain=domain,m=m,n=n,d=d,seed=seq,kind=family)
            seq += 1


def samples(job):
    d,n,m,f = (job[k] for k in ("d","n","m","kind"))
    rng = np.random.default_rng(job["seed"])
    alpha = np.r_[0,np.sort(rng.uniform(.02,.98,d-2)),1.]
    if f in ("near_diagonal","near_scalar","small_block"):
        # Finite z are mth roots of A. They stay positive along each path.
        z = .4+.6*alpha if n else 12*(alpha-1)
        signs = np.ones(d)
        if job["domain"]==INDEF:
            signs[1::2] = -1
        v = rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
        v /= np.linalg.norm(v)
        diag = np.diag(rng.uniform(.3,1.,d))
        for k in (4,8,12,16,20,24):
            eps = 2.**(-k)
            if f=="near_scalar":
                levels = 1-eps*(1-z) if n else eps*z
                w = v
            elif f=="near_diagonal":
                levels = z
                w = diag+eps*v
            else:
                # Keep a commuting summand of order one, and put a
                # noncommuting block of size eps in B.
                w = np.zeros_like(v)
                w[-1,-1] = 1
                w[:-1,:-1] = v[:-1,:-1]*np.sqrt(eps)
                levels = z
            yield eps,point(job,levels,w,signs,k)
    else:
        if f=="cluster":
            alpha[1] = 2.**-20
        v,signs,_ = factors(dict(job,trial=1 if f=="ring" else 6),rng)
        for r in (5,10,20,50):
            z = alpha*r
            w = v.copy()
            if f=="balanced":
                w *= np.exp(-z/(2*m))
            if f=="leakage":
                w[:,-1] *= np.exp(-r)
            yield r,point(job,z,w,signs,r)


def evaluate(job):
    rows = []
    for t,p in samples(job):
        check = certify(p)
        rows.append(dict(t=t,check=check))
    values = [float(a["check"]["mp"]) for a in rows]
    if rows[-1]["t"]<1:
        slopes = [log2(a/b)/4 for a,b in zip(values,values[1:])]
    else:
        slopes = None
    return dict(job,series=rows,exponents=slopes)


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=4)
    args = parser.parse_args()
    outpath = HERE/"build"/"stress.jsonl"
    outpath.parent.mkdir(exist_ok=True)
    with outpath.open('x') as out,get_context("fork").Pool(args.workers) as pool:
        for i,row in enumerate(pool.imap_unordered(evaluate,list(paths())),1):
            out.write(json.dumps(row,separators=(',',':'))+'\n')
            out.flush()
            if i%50==0:
                print(i,flush=True)
    print("paths",i)
