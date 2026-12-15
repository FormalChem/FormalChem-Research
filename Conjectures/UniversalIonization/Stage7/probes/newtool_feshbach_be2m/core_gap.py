"""Rational continuum enclosures for the hole in the genuine Dirichlet nuclear 1s."""
from math import isqrt,ceil
from continuum import ROOT,F,aux,constant,floors,estimate
import json

def upper_sqrt(x):
    d=10**9
    return F(1+isqrt(x.numerator*d*d//x.denominator),d)

def trial(n,R):
    # psi=(1-r/A)_+^p; ratio integrals for T and <1/r> reduce to beta functions.
    p,A=32,F(8)
    recip=F(2*p+3,2)/A
    kinetic=F(p*p,2)/(A*A)*F((2*p+3)*(2*p+2),(2*p)*(2*p-1))
    nuclear=kinetic-4*recip
    def tail(t):
        u=1-t
        return u**(2*p+1)/(2*p+1)-2*u**(2*p+2)/(2*p+2)+u**(2*p+3)/(2*p+3)
    norm=tail(F(0))
    correction=F(0)
    intervals=256
    for j in range(intervals):
        lo,hi=F(j,intervals),F(j+1,intervals)
        prob=(tail(lo)-tail(hi))/norm
        upper=sum(c/(A*lo+s) for c,s in aux(n,R))
        correction+=prob*upper
    # Round only upward to keep the printed certificate short.
    return nuclear,nuclear-recip/4+F(ceil(correction*10**8),10**8)

def main():
    rows=[]
    for R in (8,12,16,20,25):
        for n in (4,5,6):
            pre=[estimate(n,R,F(0),0)[:2],estimate(n,R,F(0),1)[:1]]
            spec=floors(n,R,F(0),[0,1],pre)
            e1=spec[0][0];e2=min(spec[0][1],spec[1][0])
            hn,hs=trial(n,R)
            # In the nuclear problem lambda1 >= -8 and lambda2 >= -2 by domain inclusion.
            sn=(hn+8)/6
            ss=(hs-e1)/(e2-e1)
            assert sn>=0 and ss>=0 and hs<e2
            sine2=(upper_sqrt(sn)+upper_sqrt(ss))**2
            # On Q=1-P_nuc^double, n_scr <= 1+P_scr^double.
            # ||P_scr^double Q||^2 <= 2 sin(theta)^2 by the two spin number operators.
            lower=n*e2-(e2-e1)*(1+2*sine2)-constant(aux(n,R))
            rows.append(dict(R=R,N=n,screened_s1_lower=str(e1),screened_next_lower=str(e2),
                             trial_nuclear_upper=str(hn),trial_aux_upper=str(hs),
                             squared_sine_upper=str(sine2),complement_lower=str(lower),lower_float=float(lower),
                             threshold_gap_float=float(lower+F('14.667356'))))
            print(R,n,float(lower),flush=True)
    (ROOT/'core_gap.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':
    main()
