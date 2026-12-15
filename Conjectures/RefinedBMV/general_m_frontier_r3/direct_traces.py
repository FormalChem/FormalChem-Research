"""Direct finite-word averages and the continuous exponential series at the proved radius."""
from decimal import Decimal as D, getcontext
from math import comb,factorial
from random import Random
import json
import numpy as np
from local_operator import radius


def run():
    getcontext().prec=92
    rng=Random(20261212)
    for d,m in ((10,3),(10,4),(20,5),(20,6),(50,7),(50,8)):
        r0=radius(m)
        r=D(r0.numerator)/D(r0.denominator)
        H=np.array([D(rng.randrange(-100,101))/100 for i in range(d)],dtype=object)
        H[0],H[-1]=D(-1),D(1)
        R=np.array([[D(rng.randrange(-2,3)) for _ in range(d)] for _ in range(d)],dtype=object)
        if m%2:
            B=(R.T@R)/(4*d*d)
        else:
            B=(R+R.T)/(8*d)
            for j in range(d):
                B[j,j]+=D(1 if j%2==0 else -1)/2
        # In either case ||B|| <= 1 by the row-sum bound on R.
        eye=np.array([[D(i==j) for i in range(d)] for j in range(d)],dtype=object)
        def moments(left,count,order):
            prev=[eye]
            for j in range(order): prev.append(B@prev[-1])
            traces=[np.trace(prev[-1])]
            for i in range(1,count+1):
                row=[left[:,None]*prev[0]]
                for j in range(1,order+1):
                    row.append(left[:,None]*prev[j]+B@row[-1])
                traces.append(np.trace(row[-1]))
                prev=row
            return traces
        balanced_factor=np.array([(r*h/m).exp() for h in H])
        M=eye
        for _ in range(m):
            M=balanced_factor[:,None]*(B@M)
        balanced=np.trace(M)
        for n in (2,None):
            if n is None:
                terms=moments(H,6,m)
                first=sum(D(factorial(m))*r**k*t/D(factorial(m+k)) for k,t in enumerate(terms))
                analytic_tail=D(2*d)*r**7/D(factorial(7))
            else:
                A=np.array([(r*h/n).exp() for h in H])
                first=moments(A,n,m)[-1]/comb(n+m,m)
                analytic_tail=D(0)
            true_gap=first-balanced
            assert true_gap>analytic_tail+D('1e-80')
            print(json.dumps(dict(d=d,m=m,n=n or 'infinity',decimal_precision=getcontext().prec,
                                  radius=str(r0),gap=str(true_gap),gap_over_r_squared=str(true_gap/(r*r)),
                                  continuous_series_tail_upper=str(analytic_tail))),flush=True)

if __name__=='__main__':run()
