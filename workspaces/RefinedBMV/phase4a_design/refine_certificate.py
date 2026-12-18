from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import lcm
from pathlib import Path
import argparse
import json
import multiprocessing

import check_certificate as check
from finite_form import boundary_square
from interior_taylor import rate_polynomials
from small_b import check_q_divisibility
from uniform_interior import check_beta_divisibility
import verify_v3


def box_ladder(pool, n, a, b, rows, profiles):
    stats = []
    unresolved = rows
    for degree, bits in profiles:
        orders = list(unresolved)
        jobs = [pool.submit(check.box,n,a,b,{o:unresolved[o] for o in orders[i:i+24]},degree,bits)
                for i in range(0,len(orders),24)]
        total, bad = Counter(), {}
        for job in jobs:
            counts, failures = job.result()
            total.update(counts)
            for k,l in failures:
                bad.setdefault(k,[]).append(l)
        stats.append(dict(degree=degree,bits=bits,checks=dict(total),
                          passed=sum(total[k] for k in ("power","bernstein")),
                          unresolved=bad))
        if not bad:
            break
        unresolved=bad
    return stats


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("baseline")
    parser.add_argument("output")
    parser.add_argument("--strips",action="store_true")
    parser.add_argument("--retry-only",action="store_true")
    args=parser.parse_args()
    record=next(iter(json.loads(Path(args.baseline).read_text()).values()))
    n,a,b,k0,l0=(record[k] for k in ("N0","A","B","K0","L0"))
    assert not record["strip_failures"]
    rect=record["rectangle"]
    assert Fraction(rect["maximum_charge_numerator"],rect["maximum_charge_denominator"]) < 1
    check.setup()
    check.poly=check.interior_square()
    check.chart=check.q_chart(check.poly)
    with ProcessPoolExecutor(max_workers=4,mp_context=multiprocessing.get_context("fork"),
                             initializer=check.setup) as pool:
        if args.retry_only:
            retry={}
            for k,l in record["box_unresolved"]:
                retry.setdefault(k,[]).append(l)
            profiles = [(48,256),(64,320),(80,384)]
        else:
            retry={int(k):v for k,v in record["box_rows"].items()}
            profiles = [(16,96),(20,128),(24,128),(32,192),(48,256),(64,320)]
        if args.strips:
            jobs=[(name,lo,pool.submit(check.strip,n,a,b,lo,min(lo+48,end),reverse,16,96))
                  for name,lower,end,reverse in [("beta_strip",18,k0,False),("q_strip",5,l0,True)]
                  for lo in range(lower,end,48)]
        exact_pairs={k:range(5,31-k) for k in range(18,26)}
        low_order=pool.submit(check.exact_box,check.poly,a,b,n,exact_pairs,truncation=30,
                              precision=(n*lcm(3*a-2,3*b))**30,zero=True)
        ladder=box_ladder(pool,n,a,b,retry,profiles)
        record["box_retry" if args.retry_only else "box_ladder"]=ladder
        stats, remaining=low_order.result()
        assert stats["pairs"]==36 and not remaining
        record["vanishing"]={"box":36,"beta_axial":18,"q_axial":5}
        expanded=rate_polynomials(check.poly)
        check_beta_divisibility(expanded)
        check_q_divisibility(expanded)
        verify_v3.verify_limits(boundary_square(),check.poly)
        record["all_n_proved"]=not ladder[-1]["unresolved"]
        record["lean_full_proof_status"]="not_run"
        if args.strips:
            strip_probe={}
            for name,lo,job in jobs:
                rows,failure=job.result()
                strip_probe.setdefault(name,[]).append([lo,rows,failure])
            record["strip_probe_degree16_bits96"]=strip_probe
        Path(args.output).write_text(json.dumps({str((a,b,k0,l0)):record},separators=(",",":"))+"\n")
        print("CERTIFICATE",record["all_n_proved"],"profiles",
              [(p["degree"],p["bits"],p["passed"]) for p in ladder],flush=True)


if __name__=="__main__":
    main()
