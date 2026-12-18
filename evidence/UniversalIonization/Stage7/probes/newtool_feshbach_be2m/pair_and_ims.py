"""Rational Kato-Temple correlation bound, octahedral escape and IMS diagnostics."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,comb,sqrt
from pathlib import Path
import json
import numpy as np
from scipy.linalg import eigh

ROOT=Path(__file__).resolve().parent
@lru_cache(None)
def moment(n,k,upper=False):
    # s=r1+r2, v=r12/s, z=abs(r1-r2)/r12. Jacobian proportional to s^5 v^2(1-v^2 z^2).
    # A=(grad_1 r1 . grad_1 r12)+(grad_2 r2 . grad_2 r12)=2v(1-z^2)/(1-v^2 z^2).
    sf=F(factorial(5+n),factorial(5))*F(8)**(-n)
    if k==0:
        return sf*(F(1,n+3)-F(1,3*(n+5)))
    if k==1:
        return sf*F(4,3*(n+4))
    K=24
    val=4*sum((F(1,2*j+1)-F(2,2*j+3)+F(1,2*j+5))/(n+5+2*j) for j in range(K))
    tail=4*(F(1,2*K+1)-F(1,2*K+3))/(n+5+2*K)
    return sf*(val+(tail if upper else 0))

def inner(left,right,upper=False):
    return sum(a*b*moment(n+m,k+l,upper and a*b>0)
               for a,n,k in left for b,m,l in right)

def apply_h(n,eta):
    # psi=e^{-4s}u^n. Angular derivative of u gives +4n A u^(n-1).
    return [(F(-16),n,0),(eta,n-1,0)]+(
        [(F(-n*(n+1)),n-2,0),(F(4*n),n-1,1)] if n else [])

def pair(eta):
    dim=5
    basis=[[(F(1),n,0)] for n in range(dim)]
    mass=np.array([[float(inner(x,y)) for x in basis] for y in basis])
    hm=np.array([[float(inner(x,apply_h(n,eta))) for n in range(dim)] for x in basis])
    assert np.max(abs(hm-hm.T))<1e-10
    _,vectors=eigh(hm,mass)
    coeff=[F(float(i)).limit_denominator(10000) for i in vectors[:,0]/vectors[0,0]]
    u=[(c,n,0) for n,c in enumerate(coeff)]
    hu=[(c*x,m,k) for n,c in enumerate(coeff) for x,m,k in apply_h(n,eta)]
    norm=inner(u,u)
    mean=inner(u,hu)/norm
    residual=hu+[(-mean*c,n,0) for c,n,_ in u]
    variance=inner(residual,residual,upper=True)/norm
    assert mean < -10
    lower=mean-variance/(-10-mean)
    return dict(eta=str(eta),trial_coefficients=list(map(str,coeff)),mean=str(mean),
                variance_upper=str(variance),lower=str(lower),lower_float=float(lower),
                upper_float=float(mean),gain_lower=float(lower+16))

def main():
    pairs=[pair(eta) for eta in map(F,['0','0.25','0.5','1'])]
    # Each coefficient is an upper witness on the equal outer shell, for k bounded interior sites.
    coeff=['12*sqrt(2)-21','2*sqrt(3)+6*sqrt(2)-14','3*sqrt(6)-8','2*sqrt(3)-3','1','1','0']
    vals=[12*sqrt(2)-21,2*sqrt(3)+6*sqrt(2)-14,3*sqrt(6)-8,2*sqrt(3)-3,1,1,0]
    z=F(-5340487529285657357740361,369386059221814466028288)
    box=json.loads((ROOT/'continuum.json').read_text())
    rows=[]
    for r in (8,12,16,20,25):
        b=F(r,2); r=F(r)
        cost=6*F(355,113)**2/(8*(r-b)**2)
        for k in range(7):
            m=6-k
            if k<=3:
                inside=[0,-8,F(pairs[-1]['lower']),-18][k]
            else:
                entry=next(x for x in box if x['R']==r and x['N']==k and not x['core_hole_complement'])
                inside=F(entry['twice_spin_bounds'][str(k%2)])
            # Order m exterior radii. Each earlier outer site contributes at least 1/(2r_j).
            # k/(r_j+R) >= k*b/(b+R)/r_j globally on the exterior.
            outside=-sum(max(0,4-k*b/(r+b)-F(i,2))/b for i in range(m))
            margin=inside+outside-cost-z
            rows.append(dict(R2=int(r),R1=str(b),k=k,threshold_trial=str(z),sector_lower=str(margin),
                             lower_float=float(margin),ims_cost_upper=str(cost)))
    result=dict(pair=pairs,spin_singlets=[6,5,3,0],spin_triplets=[9,10,12,15],
                spin_resolved_weighted_pair_bottom=['-infinity','-infinity'],
                bare_pair_escape_coefficient='-3/5',outer_shell_coefficients=coeff,
                outer_shell_coefficients_float=vals,ims=rows)
    (ROOT/'pair_ims.json').write_text(json.dumps(result,indent=2)+'\n')
    print([(x['eta'],x['lower_float'],x['upper_float']) for x in pairs])
    print([(x['k'],x['lower_float']) for x in rows[-7:]])
if __name__=='__main__':
    main()
