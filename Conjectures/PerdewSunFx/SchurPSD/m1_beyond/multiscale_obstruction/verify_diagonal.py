"""Necessary continuous-spectrum inequality for the retained diagonal of the archived LP.

Let the diagonal density be lambda*f+q, where f is a positive mixture of spherical
Gaussian shells and q is an additive stabilizer with nonnegative Fourier transform.
A test supported in an arbitrarily narrow log-frequency band around k>0 eliminates
all off-diagonal shifts in the limit. Its off-diagonal absolute quadratic contribution
is bounded by twice the integral of theta^(7/2)*mass over shifts shorter than the
band width. This tends to zero for a finite weighted atomless-at-one remainder.
Thus lambda*fhat+qhat>=0. Since qhat>=0 as well, the complete diagonal multiplier is
at least lambda*max(fhat,0). The marginal constraint implies 2*(lambda*f+q)(0)<=1.
Fourier inversion with a decreasing heat cutoff followed by monotone convergence
gives lambda * integral max(fhat,0) k^2 dk/(2*pi^2) <= 1/2.
Any off-diagonal measure with bounded A can be used in this argument.
A positive unregularized Yukawa density exp(-a*r)/r at the diagonal gives
M(r)>=2*q(r) and diverges as r tends to zero. Positive exponential densities
have a finite optimal Fourier contribution per unit marginal as checked below.
Only lower Riemann sums on [1,125] are needed below. Exact inputs are binary
rationals from the NPZ, exported as numerator/denominator strings.
"""
from fractions import Fraction as F
from pathlib import Path
import json
from mpmath import iv
HERE=Path(__file__).resolve().parent
iv.dps=30

def q(x):
    a=F(x);return iv.mpf(a.numerator)/a.denominator

def check(data):
    r=[q(v[0]) for v in data['rows']]
    m=[rr*q(v[1]) for rr,v in zip(r,data['rows'])]
    result=[]
    for a,b,target in [('0.002','0.038','1.1'),('0.008','0.08','0.70'),('0.02','0.1','0.51')]:
        sig=[q(a)+q(b)*rr for rr in r]
        def ft(k):
            return sum(mm*iv.exp(-(k*s)**2/2)*iv.sin(k*rr)/(k*rr) for s,rr,mm in zip(sig,r,m))
        h=F(1,4); total=q(0);negative=q(0)
        for i in range(4,500):
            lo=q(i*h);hi=q((i+1)*h)
            val=ft(iv.mpf([lo.a,hi.b]))
            volume=(hi**3-lo**3)/(6*iv.pi**2)
            if val.a>0:total+=volume*val.a
            if val.b<0:negative+=volume*(-val.b)
        assert total.a>q(target)
        k=q('36.75')
        g=ft(k)
        # Maximum phat(k) of any mixture of exponentials per unit of marginal at zero.
        budget=9*iv.pi/(4*iv.sqrt(3)*k**3)
        p0=sum(mm*(2*iv.pi*s*s)**(-q('3/2'))*iv.exp(-(rr/s)**2/2) for rr,s,mm in zip(r,sig,m))
        assert g.b<0
        print('sigma',a,b,'positive_budget_lower',total.a,'negative_budget_lower',negative.a,
              'lambda_upper',(.5/total).b,'fhat_at_36.75',g,'2*f0',2*p0,'exp_capacity',budget,flush=True)
        result.append(dict(sigma0=a,sigma_slope=b,positive_budget_lower=str(total.a),
                      negative_budget_lower=str(negative.a),retained_fraction_upper=str((.5/total).b),
                      diagonal_transform_at_36_75=str(g),two_f0=str(2*p0)))
    # Independent widths, or a probability mixture of widths at each individual shell.
    # Every heat factor is in [exp(-k^2*sigma_max^2/2),1]; signs of sinc are unrestricted.
    for a,b,target in [('0.002','0.038','1.20'),('0.005','0.055','0.55'),('0.008','0.08','0')]:
        sig=[q(a)+q(b)*rr for rr in r]
        def envelope(k):
            value=q(0)
            for rr,ss,mm in zip(r,sig,m):
                damping=iv.exp(-(k*ss)**2/2)
                value+=mm*iv.mpf([damping.a,1])*iv.sin(k*rr)/(k*rr)
            return value
        h=F(1,4);total=q(0)
        for i in range(4,500):
            lo=q(i*h);hi=q((i+1)*h)
            val=envelope(iv.mpf([lo.a,hi.b]))
            if val.a>0:total+=val.a*(hi**3-lo**3)/(6*iv.pi**2)
        at=envelope(q('36.75'))
        assert total.a>q(target) and at.b < -budget.b
        print('independent_sigma_upper',a,b,'positive_budget_lower',total.a,'retention_upper',(.5/total).b,
              'fhat_upper_at_36.75',at.b,'optimal_exp_capacity',budget.b,flush=True)
    return result

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--extract',action='store_true')
    args=p.parse_args()
    path=HERE/'diagonal_input.json'
    if args.extract:
        from extract import load_prices
        t,r,y=load_prices()
        rows=[[str(F(float(a))),str(F(float(b)))] for a,b in zip(r[(t==1)&(r>0)],y[(t==1)&(r>0)])]
        path.write_text(json.dumps(dict(rows=rows),indent=2)+'\n')
    check(json.loads(path.read_text()))
