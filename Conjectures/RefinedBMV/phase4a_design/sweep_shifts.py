from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json
import multiprocessing
import sys

import check_certificate as c
from interior_taylor import rate_polynomials
from flint import fmpz_mat


def shifted_axis(expanded, n, a, b):
    rates=defaultdict(int)
    powers=[n**k for k in range(max(row[-1] for row in expanded)+1)]
    for (m,r,u,v,e),value in expanded.items():
        rates[(3*a+m)*n-3*u,(3*b+r)*n-3*v] += value*powers[e]
    return rates


def endpoint(n,a,b,selected):
    rates=shifted_axis(expanded,n,a,b)
    row_rates=sorted({r for r,s in rates})
    col_rates=sorted({s for r,s in rates})
    table=fmpz_mat([[rates.get((r,s),0) for s in col_rates] for r in row_rates])
    orders=sorted(selected)
    gap=sorted({l for columns in selected.values() for l in columns})
    col_idx={l:i for i,l in enumerate(gap)}
    result=(fmpz_mat([[r**k for r in row_rates] for k in orders])*table
            *fmpz_mat([[s**l for l in gap] for s in col_rates]))
    return [(k,l) for i,k in enumerate(orders) for l in selected[k] if result[i,col_idx[l]] <= 0]


def main():
    global expanded
    c.setup()
    c.poly=c.interior_square()
    c.chart=c.q_chart(c.poly)
    expanded=rate_polynomials(c.poly)
    baseline=next(iter(json.loads(Path(sys.argv[1]).read_text()).values()))
    selected={int(k):ls for k,ls in baseline["box_rows"].items()}
    pairs=[(a,b) for a in (8,10,12,14,16,18,19,20,21) for b in (4,)]
    pairs.extend([(21,5),(22,5),(24,5),(26,6),(28,6)])
    results={}
    with ProcessPoolExecutor(max_workers=2,mp_context=multiprocessing.get_context("fork"),
                             initializer=c.setup) as pool:
        jobs={p:pool.submit(endpoint,22,*p,selected) for p in pairs}
        for (a,b),job in jobs.items():
            bad=job.result()
            print(a,b,len(bad),bad[:20],flush=True)
            if not bad:
                results[a,b]=None
        for a,b in results:
            if a>21:
                continue
            rec=[]
            estimates=[(k,l) for k,l in ((360,90),(400,90),(420,105),(440,105),(460,115))]
            jobs=[(k,l,pool.submit(c.rectangle,22,a,b,k,l)) for k,l in estimates]
            for k,l,job in jobs:
                r=job.result()
                if "error" in r:
                    continue
                charge=r["maximum_charge_numerator"]/r["maximum_charge_denominator"]
                print("rectangle",a,b,k,l,charge,flush=True)
                rec.append([k,l,r])
            results[a,b]=rec
    Path(sys.argv[2]).write_text(json.dumps({str(p):r for p,r in results.items()},separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
