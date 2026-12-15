"""Reproduce the extremal trajectories and cross-check the matrix objective at 110 digits."""
import json
from pathlib import Path
import numpy as np
from search import run, verify_candidate, average, evaluate
from structure import mat,mean,power,tr

here=Path(__file__).resolve().parent
records=[r for name in sorted(here.glob('search_[0-3].log')) for r in map(json.loads,name.open())]
checks=[]
for case in ('E','H','L'):
    for field in ('real','complex'):
        row=min((r for r in records if r['case']==case and r['field']==field),key=lambda r:r['min_raw'])
        n,m,d=row['n'],row['m'],row['d']
        job=n,m,d,case,field=='complex',row['family'],row['repetition']
        raw,pair=run(job,12,14,True)
        assert raw==row['min_raw']
        precise=verify_candidate(*pair,case,n,m)
        assert abs(float(precise)-raw)<1e-12
        checks.append(dict(seed=row['seed'],job=job,min_raw=raw,mpmath_defect=precise))

# Exact unnormalized word-DP oracle, unitary with explicit rational entries.
from fractions import Fraction as F
q=mat([[F(3,5),F(-4,5)],[F(4,5),F(3,5)]])
results=[]
for n,m in [(5,4),(5,5),(7,6),(7,7),(8,8)]:
    for y in ([2,1],[-2,1]) if m%2==0 else ([2,1],):
        a=mat(np.diag([1,2**m]))
        b=q@mat(np.diag(y))@q.T
        # Integer scaling keeps the exact integer-trace oracle applicable.
        integer_b=25*b
        exact=mean(a,integer_b,n,m)-tr(power(mat(np.diag([1,2**n]))@integer_b,m))
        normalizer=(2**m)**n*(25*2)**m
        lhs,rhs,_=evaluate(np.array([[1/2**m,1.]]),np.array([y])/2,
                           np.array([q],dtype=float),n,m,'E')
        val=float((lhs-rhs)[0])
        assert abs(val-float(exact/normalizer))<3e-14
        results.append(dict(n=n,m=m,b_eigs=y,oracle=str(exact/normalizer),float_defect=val))
print(json.dumps(dict(reproduced_group_minima=checks,exact_objective_samples=results),indent=2))
