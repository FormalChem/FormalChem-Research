#!/usr/bin/env python3
"""Regenerate and check the all-degree cubic certificate using integer arithmetic."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
from math import lcm
import multiprocessing
import os
from pathlib import Path
import resource
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0,str(PROJECT/'all_n_cubic_v3'))
sys.path.append(str(PROJECT/'assault_e55_4spec_corner'/'.deps'))
sys.dont_write_bytecode = True
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['OPENBLAS_NUM_THREADS'] = '1'

import flint

import boundary_uniform
from finite_form import boundary_square, interior_square
from interior_taylor import rate_polynomials
from small_b import check_q_divisibility
from uniform_interior import check_beta_divisibility
import verify_v3

from taylor_certificate import ceil_div, exact_box, exact_rectangle, exact_strip, q_chart


N0 = 36
BETA_SHIFT = 21
GAP_SHIFT = 4
K0 = 480
L0 = 115
EPSILON_JET_DEGREE = 32
JET_PRECISION = 2**192


def ordered_degree(n):
    source = verify_v3.load_source('verify_ordered','../assault_cubic/verify_ordered.py')
    record = source.certificate(n,1 if n%3 == 0 else 3)
    coefficients = record['integer_polynomial_coefficients']
    assert all(row['negative_coefficients'] == 0 for row in coefficients.values())
    assert int(record['Q0_coefficient_of_v_to_full_degree']) > 0
    print('ordered degree',n,'square positives',
          coefficients['Z_squared_Q0_cubed_minus_P0_squared']['positive_coefficients'],flush=True)
    return record


def verify_boundary(boundary):
    n0 = boundary_uniform.N0
    order = boundary_uniform.TAIL_ORDER
    source = verify_v3.load_source('boundary_coefficients','../all_n_cubic/boundary_coefficients.py')
    # Also check the normalization connecting the geometric and ordered formulas.
    verify_v3.verify_boundary_finite()
    records = []
    for n in range(1,n0):
        coefficients = source.boundary_coefficients(n,1 if n%3 == 0 else 3)
        assert all(c >= 0 for c in coefficients) and any(c > 0 for c in coefficients)
        records.append({"n":n,"coefficient_slots":len(coefficients),
                        "positive_coefficients":sum(c>0 for c in coefficients)})
    failed,bernstein = boundary_uniform.prefix_certificate(order,n0,boundary)
    assert failed is None
    charge = 288*sum(boundary_uniform.tail_charges(boundary,n0,order).values())
    assert charge < 1 and boundary_uniform.tail_certificate(order,n0,boundary)
    record = {"all_n_proved":True,"uniform_N0":n0,"finite_degrees":[1,n0-1],
              "finite_certificates":records,"zero_orders":18,"prefix_orders":order,
              "power_checks":order-18-bernstein,"bernstein_checks":bernstein,
              "tail_charge_ceiling_per_million":ceil_div(10**6*charge.numerator,charge.denominator)}
    print('zero-center',json.dumps({key:value for key,value in record.items()
                                  if key != 'finite_certificates'}),flush=True)
    return record


def verify_identities(polynomial, boundary):
    verify_v3.verify_limits(boundary,polynomial)
    verify_v3.verify_interior_finite()
    expanded = rate_polynomials(polynomial)
    check_beta_divisibility(expanded)
    check_q_divisibility(expanded)
    pairs = {k:range(5,31-k) for k in range(18,26)}
    # Both normalized axes have denominators dividing this precision.
    exact_precision = (N0*lcm(3*BETA_SHIFT-2,3*GAP_SHIFT))**30
    stats,failures = exact_box(polynomial,BETA_SHIFT,GAP_SHIFT,N0,pairs,
                               truncation=30,precision=exact_precision,zero=True)
    assert not failures and stats['pairs'] == 36
    print('vanishing complete: beta orders <18, q orders <5, and',stats['pairs'],
          'additional total-order identities',flush=True)
    return {"beta_axial_orders":18,"q_axial_orders":5,"additional_total_order_pairs":stats['pairs'],
            "finite_rate_terms":len(expanded)}


def strip_part(reverse,first,last):
    if reverse:
        return exact_strip(POLYNOMIAL,GAP_SHIFT,BETA_SHIFT,N0,range(first,last),(-2,0,8),
                           reverse=True,truncation=EPSILON_JET_DEGREE,precision=JET_PRECISION)
    return exact_strip(Q_CHART,BETA_SHIFT,GAP_SHIFT,N0,range(first,last),(0,0,6),
                       truncation=EPSILON_JET_DEGREE,precision=JET_PRECISION)


def strip_summary(tails):
    return {"fixed_order_range":[min(tails),max(tails)],"rows":len(tails),
            "maximum_cutoff":max(row[0] for row in tails.values()),
            "range_methods":dict(Counter(row[2] for row in tails.values())),
            "maximum_charge_ceiling_per_million":max(row[1] for row in tails.values()),
            "row_records":[[order,*tails[order]] for order in sorted(tails)]}


def uncovered_pairs(beta_strip,gap_strip):
    assert set(beta_strip) == set(range(18,K0))
    assert set(gap_strip) == set(range(5,L0))
    kmax = max(K0,*(row[0] for row in gap_strip.values()))
    lmax = max(L0,*(row[0] for row in beta_strip.values()))
    box = {}
    for k in range(18,kmax):
        cols = []
        for l in range(max(5,31-k),lmax):
            if k >= K0 and l >= L0:
                continue
            if k < K0 and l >= beta_strip[k][0]:
                continue
            if l < L0 and k >= gap_strip[l][0]:
                continue
            cols.append(l)
        if cols:
            box[k] = cols
    assert 13 in box[18]
    return box


def box_part(box,truncation,precision):
    return exact_box(POLYNOMIAL,BETA_SHIFT,GAP_SHIFT,N0,box,
                     truncation=truncation,precision=precision)


def worker_setup():
    flint.ctx.threads = 1
    soft,hard = resource.getrlimit(resource.RLIMIT_AS)
    if soft == resource.RLIM_INFINITY or soft > 2**31:
        resource.setrlimit(resource.RLIMIT_AS,(2**31,hard))


def box_jobs(executor,box,truncation,precision):
    orders = list(box)
    jobs = [executor.submit(box_part,{k:box[k] for k in orders[i:i+24]},truncation,precision)
            for i in range(0,len(orders),24)]
    totals = Counter()
    failures = []
    for job in jobs:
        stats,unresolved = job.result()
        totals.update(stats)
        failures.extend(unresolved)
    return totals,failures


def verify(workers):
    global POLYNOMIAL,Q_CHART
    POLYNOMIAL = interior_square()
    Q_CHART = q_chart(POLYNOMIAL)
    boundary = boundary_square()
    print('configuration',N0,BETA_SHIFT,GAP_SHIFT,K0,L0,'workers',workers,flush=True)
    print('interior sparse terms',len(POLYNOMIAL),'q-chart terms',len(Q_CHART),flush=True)
    rectangle = exact_rectangle(POLYNOMIAL,BETA_SHIFT,GAP_SHIFT,N0,K0,L0)
    charge = Fraction(rectangle['maximum_charge_numerator'],rectangle['maximum_charge_denominator'])
    print('rectangle maximum charge',charge,flush=True)
    assert charge < 1
    with ProcessPoolExecutor(max_workers=workers,mp_context=multiprocessing.get_context('fork'),
                             initializer=worker_setup) as executor:
        finite_job = [executor.submit(ordered_degree,n) for n in range(1,N0)]
        beta_jobs = [executor.submit(strip_part,False,k,min(k+64,K0)) for k in range(18,K0,64)]
        gap_jobs = [executor.submit(strip_part,True,l,min(l+48,L0)) for l in range(5,L0,48)]
        face = verify_boundary(boundary)
        identities = verify_identities(POLYNOMIAL,boundary)
        beta_strip = {k:record for job in beta_jobs for k,record in job.result().items()}
        gap_strip = {l:record for job in gap_jobs for l,record in job.result().items()}
        finite_degrees = [job.result() for job in finite_job]
        box = uncovered_pairs(beta_strip,gap_strip)
        expected = sum(map(len,box.values()))
        print('finite box pairs',expected,'maximum indices',max(box),
              max(max(row) for row in box.values()),flush=True)
        totals,failures = box_jobs(executor,box,EPSILON_JET_DEGREE,JET_PRECISION)
        retries = []
        for truncation,precision in ((48,2**256),(64,2**320)):
            if not failures:
                break
            unresolved = {}
            for k,l in failures:
                unresolved.setdefault(k,[]).append(l)
            retry,failures = box_jobs(executor,unresolved,truncation,precision)
            totals['power'] += retry['power']
            totals['bernstein'] += retry['bernstein']
            retries.append({"degree":truncation,"checked":retry['pairs'],"remaining":len(failures)})
        assert not failures,failures
        assert expected == totals['power']+totals['bernstein']
    print('PASS: zero-center all n, ordered interior 1 through',N0-1,
          'and uniform positive-center Taylor certificate for n >=',N0,flush=True)

    return {
        "all_n_proved":True,"uniform_N0":N0,"zero_center":face,
        "interior":{"taylor_shift":[BETA_SHIFT,GAP_SHIFT],"identities":identities,
                    "rectangle":rectangle,"beta_strip":strip_summary(beta_strip),
                    "q_strip":strip_summary(gap_strip),
                    "box":{"pairs":expected,"power_checks":totals['power'],
                           "bernstein_checks":totals['bernstein'],"retried":retries,
                           "maximum_indices":[max(box),max(max(row) for row in box.values())],
                           "strict_positive_witness":[18,13]},
                    "finite_degrees":[1,N0-1],"finite_certificates":finite_degrees},
        "lean_4_34_1":{"status":"not_run","interior_sparse_terms":len(POLYNOMIAL),
                       "q_chart_sparse_terms":len(Q_CHART),
                       "strip_cutoff_records":len(beta_strip)+len(gap_strip),
                       "box_sign_checks":expected,
                       "ordered_nonzero_coefficient_checks":sum(
                           coefficients['positive_coefficients'] for degree in finite_degrees
                           for coefficients in degree['integer_polynomial_coefficients'].values()),
                       "rounded_jet_degree":EPSILON_JET_DEGREE,
                       "rounding_precision_bits":JET_PRECISION.bit_length()-1,
                       "analytic_lemmas":["finite geometric formulas and mixed derivative chain rule",
                                           "integral moment ratio and finite difference bounds",
                                           "exact Bernstein enclosure for rounded jets",
                                           "entire Taylor series and strict positive witness"]},
        "trace_consequences":["MixedDerivNonpos n","ConjectureE d n 3",
                              "ConjectureL d n 3","ConjectureL d 3 n"]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=4,choices=range(1,5))
    args = parser.parse_args()
    worker_setup()
    result_path = HERE/'all_n_result.json'
    try:
        result = verify(args.workers)
    except Exception as exc:
        result_path.write_text(json.dumps({"all_n_proved":False,"uniform_N0":N0,
                                           "failure":str(exc)},indent=2)+'\n')
        raise
    result_path.write_text(json.dumps(result,indent=2)+'\n')
    print('exact statistics',json.dumps({"finite_box":result['interior']['box'],
          "rectangle":result['interior']['rectangle'],"lean":result['lean_4_34_1']}),flush=True)


if __name__ == '__main__':
    main()
