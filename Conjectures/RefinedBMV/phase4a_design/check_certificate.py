from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import json
import multiprocessing
import os
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import verify_all_n as baseline
from finite_form import interior_square
from taylor_certificate import exact_box, exact_rectangle, exact_strip, q_chart


def setup():
    baseline.worker_setup()


def strip(n, a, b, lo, hi, reverse, degree, bits):
    t = time.monotonic()
    try:
        if reverse:
            result = exact_strip(poly, b, a, n, range(lo, hi), (-2, 0, 8),
                                 reverse=True, truncation=degree, precision=2**bits)
        else:
            result = exact_strip(chart, a, b, n, range(lo, hi), (0, 0, 6),
                                 truncation=degree, precision=2**bits)
        return list(result.items()), None
    except ArithmeticError as e:
        return [], str(e)
    finally:
        print("strip seconds", n, a, b, reverse, lo, hi, time.monotonic() - t, flush=True)


def rectangle(n, a, b, k, l):
    t = time.monotonic()
    try:
        result = exact_rectangle(poly, a, b, n, k, l)
        return result
    except AssertionError as e:
        return dict(error=str(e))
    finally:
        print("rectangle seconds", n, a, b, k, l, time.monotonic() - t, flush=True)


def box(n, a, b, selected, degree, bits):
    return exact_box(poly, a, b, n, selected, truncation=degree, precision=2**bits)


def uncovered(k0, l0, beta, gap):
    return {k: columns for k in range(18, max(k0, *(row[0] for row in gap.values())))
            if (columns := [l for l in range(max(5, 31-k), max(l0, *(r[0] for r in beta.values())))
                            if (k >= k0 or l < beta[k][0])
                            and (l >= l0 or k < gap[l][0])
                            and (k < k0 or l < l0)])}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=22)
    parser.add_argument("--degree", type=int, default=32)
    parser.add_argument("--bits", type=int, default=192)
    parser.add_argument("--candidate", nargs=4, type=int, action="append", required=True)
    parser.add_argument("--probe", action="store_true")
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    global poly, chart
    setup()
    poly = interior_square()
    chart = q_chart(poly)
    print("terms", len(poly), len(chart), flush=True)
    result = {}
    with ProcessPoolExecutor(max_workers=4, mp_context=multiprocessing.get_context("fork"),
                             initializer=setup) as pool:
        if args.probe:
            jobs = {}
            for a, b, k, l in args.candidate:
                config = (a, b, k, l)
                jobs[config] = (pool.submit(rectangle, args.n, *config), [
                    pool.submit(strip, args.n, a, b, lo, hi, rev, args.degree, args.bits)
                    for rev, lo, hi in [(False,18,28),(True,5,15)]])
            for config, (rect, strips) in jobs.items():
                result[str(config)] = dict(rectangle=rect.result(), strips=[s.result() for s in strips])
        else:
            for a, b, k, l in args.candidate:
                n, d, bits = args.n, args.degree, args.bits
                rect_job = pool.submit(rectangle, n, a, b, k, l)
                jobs = [[pool.submit(strip, n, a, b, lo, min(lo+48,end), reverse,d,bits)
                         for lo in range(start,end,48)]
                        for reverse,start,end in [(False,18,k),(True,5,l)]]
                r = rect_job.result()
                strips = [[job.result() for job in row] for row in jobs]
                failures = [error for row in strips for _,error in row if error is not None]
                beta,gap = ({i:v for chunk,_ in row for i,v in chunk} for row in strips)
                record = dict(N0=n, A=a, B=b, K0=k, L0=l, jet_degree=d, jet_bits=bits,
                              rectangle=r,beta_strip=beta,q_strip=gap,strip_failures=failures,
                              all_n_proved=False)
                if not failures and "error" not in r and r["maximum_charge_numerator"] < r["maximum_charge_denominator"]:
                    selected = uncovered(k,l,beta,gap)
                    if not selected or 13 not in selected[18]:
                        raise AssertionError("positive witness missing")
                    orders = list(selected)
                    chunks = [{o:selected[o] for o in orders[i:i+24]} for i in range(0,len(orders),24)]
                    checks = Counter()
                    unresolved = []
                    print("valid rectangle and strips; box",sum(map(len,selected.values())),
                          max(selected), max(map(max,selected.values())),flush=True)
                    for job in [pool.submit(box,n,a,b,chunk,d,bits) for chunk in chunks]:
                        stats,bad = job.result()
                        checks.update(stats)
                        unresolved.extend(bad)
                    record.update(box=dict(checks), box_unresolved=unresolved,box_rows=selected,
                                  all_n_proved=not unresolved)
                result[str((a,b,k,l))] = record
                Path(args.output).write_text(json.dumps(result,separators=(",",":"))+"\n")
    Path(args.output).write_text(json.dumps(result,separators=(",",":"))+"\n")


if __name__ == "__main__":
    main()
