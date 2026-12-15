"""Independent verification of all selected extrema and negative floats.

For finite n, compute the unnormalized rational defect and enclose only
its normalization. For C_m, extract the top right block of a single matrix
exponential (the block shift multiplies as the truncated t indeterminate).
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import factorial
from multiprocessing import get_context
import json
from pathlib import Path

from flint import ctx, acb, acb_mat, arb, fmpq
from rational import exact, signed_gram

HERE = Path(__file__).resolve().parent


def diagonal(values):
    out = acb_mat(len(values),len(values))
    for i,v in enumerate(values):
        out[i,i] = v
    return out


def rational_ball(q):
    return arb(fmpq(q.numerator,q.denominator))


def verify(record):
    p = record["point"]
    m,n,d = p["m"],p["n"],p["d"]
    ctx.dps = 255
    gram,scale = signed_gram(p["V"],p["J"])
    frob2 = Fraction(sum(x*x+y*y for row in gram for x,y in row),scale*scale)
    norm = rational_ball(frob2).sqrt()**m
    if n:
        q = exact(p)
        if "exact_unnormalized_Qi" in record and q != Fraction(
                *map(int,record["exact_unnormalized_Qi"])):
            raise ArithmeticError("stored rational mismatch")
        result = rational_ball(q)/norm
    else:
        if p["domain"]=="original_psd" or m%2:
            if any(s!=1 for s in p["J"]):
                raise ValueError("missing PSD Gram factor")
        elif any(s not in (-1,1) for s in p["J"]):
            raise ValueError("invalid signature")
        h = list(map(arb,p["z"]))
        b = acb_mat([[acb(x,y)/scale for x,y in row] for row in gram])
        z = diagonal(h*(m+1))
        for k in range(m):
            for i in range(d):
                for j in range(d):
                    z[k*d+i,(k+1)*d+j] = b[i,j]
        e = z.exp()
        lhs = factorial(m)*sum(e[i,m*d+i].real for i in range(d))
        rhs = ((diagonal([(x/m).exp() for x in h])*b)**m).trace().real
        result = (lhs-rhs)/(norm*sum(x.exp() for x in h))
    if not (result>0 and result.overlaps(arb(record["verification"]["acb"]))):
        raise ArithmeticError((p,result))
    return dict(domain=p["domain"],n=n,m=m,d=d,seed=p["seed"],step=p["step"],
                normalized=result.str(208))


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=16)
    args = parser.parse_args()
    records = []
    for name in ("extrema.json","float_negatives.json"):
        records.extend(json.loads((HERE/name).read_text()))
    with get_context("fork").Pool(args.workers) as pool:
        checks = pool.map(verify,records,chunksize=1)
    (HERE/"replay_results.json").write_text(json.dumps(checks,indent=1,sort_keys=True)+"\n")
    finite = sum(bool(row["n"]) for row in checks)
    print("positive and overlapping",len(checks),"finite",finite,"continuous",len(checks)-finite)
