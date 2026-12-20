from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import islice
from pathlib import Path
import json
import multiprocessing

import check_certificate as check
import taylor_certificate as tc

HERE=Path(__file__).resolve().parent


def scan(reverse, orders, n, a, b, baseline, degree, bits):
    poly=check.poly if reverse else check.chart
    shift,other=(b,a) if reverse else (a,b)
    anchor=(-2,0,8) if reverse else (0,0,6)
    bases,targets,entries,power=tc.coefficient_table(poly,n,reverse)
    entry=max(sum(map(abs,v)) for v in entries.values())
    jets=tc.axis_jets(bases,shift,n,orders,degree,2**bits)
    bounds={}
    improvements={}
    for offset in range(0,len(orders),16):
        block=list(islice(jets,16))
        max_jet=max(j.mass for row in block for j in row)
        pack=tc.Packing(entry*max_jet*len(bases))
        row,_,error=tc.row_matrices(block,pack)
        table,mass=tc.table_matrices(bases,targets,entries,pack)
        contracted,errors=row*table,error*mass
        for i,k in enumerate(orders[offset:offset+len(block)]):
            old=baseline[k][0]
            lower=[pack.unpack(contracted[i,j],degree+power+1) for j in range(len(targets))]
            controls=[[c-int(errors[i,j]) for c in tc.bernstein_controls(cs)[0]]
                      for j,cs in enumerate(lower)]
            result=tc.strip_tail(controls,targets,anchor,other,n,old,old,bounds)
            if result is not None and result[0]<old:
                improvements[k]=[*result,"coupled_bernstein",degree,bits]
    print(reverse,orders[0],orders[-1],"improved",len(improvements),flush=True)
    return improvements


def main():
    base=json.loads((HERE/"certificate_exact.json").read_text())
    n,a,b,k0,l0=(base[k] for k in ("N0","A","B","K0","L0"))
    check.setup()
    check.poly=check.interior_square()
    check.chart=check.q_chart(check.poly)
    with ProcessPoolExecutor(max_workers=4,mp_context=multiprocessing.get_context("fork"),
                             initializer=check.setup) as pool:
        for key,rev in [("beta_strip",False),("q_strip",True)]:
            old={int(k):v for k,v in base[key].items()}
            orders=sorted(k for k,v in old.items() if k in map(int,base["box_rows"]) or rev)
            # Only spend work on coefficients that can reduce finite-box size.
            jobs=[pool.submit(scan,rev,orders[i:i+32],n,a,b,old,32,192)
                  for i in range(0,len(orders),32)]
            improved={k:v for f in jobs for k,v in f.result().items()}
            base[key].update({str(k):v for k,v in improved.items()})
    bs={int(k):v for k,v in base["beta_strip"].items()}
    qs={int(k):v for k,v in base["q_strip"].items()}
    kept=check.uncovered(k0,l0,bs,qs)
    old={int(k):set(v) for k,v in base["box_rows"].items()}
    assert all(set(ls)<=old[k] for k,ls in kept.items())
    all_pairs={(k,l) for k,ls in kept.items() for l in ls}
    ladder=[]
    for profile in base["box_ladder"]:
        unresolved={int(k):set(ls) for k,ls in profile["unresolved"].items()}
        record={k:sorted(l for l in ls if (k,l) in all_pairs) for k,ls in unresolved.items()}
        remaining={(k,l) for k,ls in record.items() for l in ls}
        ladder.append(dict(degree=profile["degree"],bits=profile["bits"],
                           passed=len(all_pairs)-len(remaining),unresolved={k:ls for k,ls in record.items() if ls}))
        all_pairs=remaining
    assert not all_pairs
    for name,profile in base["stripe_profiles"].items():
        rows={k:v for k,v in profile["rows"].items() if v[0]<=base[name][str(k)][0]}
        profile.update(rows=rows,count=len(rows))
    base["box_rows"]=kept
    base["box_ladder"]=ladder
    base["max_box_indices"]=[max(kept),max(map(max,kept.values()))]
    base["box"]={"pairs":sum(map(len,kept.values())),"sign_checks_reused":"subset of certificate_exact.json"}
    (HERE/"certificate_tight_strips.json").write_text(json.dumps(base,separators=(",",":"))+"\n")
    print("box",base["box"]["pairs"],base["max_box_indices"],flush=True)


if __name__=="__main__":
    main()
