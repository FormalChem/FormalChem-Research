"""Independent axial integration of costs for disjoint Lane balls.
Use the optimizer potential inside each ball, Newton outside. No FFT,
no discretization of the self energy, and no new spectral assertion.
"""
from fractions import Fraction as Q
import json
from pathlib import Path
import resource
import sys

import numpy as np
from scipy.special import roots_legendre

ROOT = Path(__file__).resolve().parent
sys.path.insert(1,str(ROOT.parent/'stage3_track_a2b_operator_spectral'))
from spectral import PS,C1,lane_rho
from barrier import record


def axial(R,d,n,eps=.016):
    z = np.r_[0.,np.cumsum(d)]
    x,w = roots_legendre(n)
    r = (x[:,None]+1)/2
    m = np.pi*r*r*lane_rho(r)*w[:,None]*w
    V = 1+(4*C1/3)*np.cbrt(lane_rho(r))
    neighbors = []
    for center in z:
        i = len(neighbors)
        neighbors.append(np.maximum.reduce([
            ((c-center)**2+(r*R[i])**2-2*(c-center)*R[i]*r*x)**(-.5)
            for c in z if c!=center]))
    means = np.array([(M*m).sum() for M in neighbors])
    b = means.max()
    I = sum(1.5/(v*C1) for v in R)
    clip,delta,minimum = 0.,0.,np.inf
    for radius,raw,mean in zip(R,neighbors,means):
        M = raw+(b-mean)
        L = .5*(V/radius-M)
        minimum = min(minimum,L.min())
        clip += (m*np.maximum(0.,.5*b-M)).sum()/I
        delta += (m*np.maximum(0.,eps-L)).sum()/I
    return dict(n=n,radii=R,spacings=d,b=b,max_raise=b-means.min(),min_L_sample=minimum,
                floor=eps,clip=clip,extra=delta,envelope=C1+clip+2*delta,
                envelope_minus_PS=C1+clip+2*delta-PS,mass_error=abs(1-m.sum()))


def extension():
    # Worst bound in the N>=3 derivation is attained at N=3.
    e,N = Q(1,150),3
    m = 1+e
    slacks = dict(b_coeff=Q('6.1')-2*N*(N+m)/(N-m)**2,
                  cross_coeff_squared=Q('1.5')**2-4*m/(N-1),
                  square_completion=1/(1+16*e**2/(1-8*e))-(1-51*e**2))
    if min(slacks.values())<=0:
        raise ArithmeticError(slacks)
    return dict(scope='All integer N >= 3, any unit partition, delta>=0, common b, nonnegative cross completion, form-PSD screens. ENVELOPE only.',
                profile='Same p0, masses 151/150 and N-151/150. Radii 1 and H=10000*N^2, centers H+2 apart.',
                derivation='barrier.py',envelope_over_I_lower_approx=record()['Y_over_I_lower_approx'],
                exact_strict_slacks={k:str(v) for k,v in slacks.items()})


def main():
    path = ROOT/'summary.json'
    data = json.loads(path.read_text())
    data['large_N_envelope_obstruction'] = extension()
    data['definitions']['newton_costs'] = 'Independent axial Gauss cost replay using the Lane identity and C1 reference, avoiding midpoint self-energy bias. Conditional on PSD. No new spectral assertion.'
    data['definitions']['product_T_growth'] = 'space.py: for separated identical balls in a growing crystal product T contributes order N^2 on a bounded cell-mean-zero trial. Additive completion removes projected far blocks at sufficiently large spacing.'
    data['newton_costs'] = rows = []
    for radii,d in [([.5,2.],[2.5]),([.5,2.],[4.]),([1.,.5,2.],[1.5,2.5]),([.5,1.,2.],[1.5,5.])]:
        rows.append([axial(radii,d,n) for n in (128,256)])
        print('Newton cost',radii,d,'envelopes',[r['envelope'] for r in rows[-1]])
    data['peak_rss_kib'] = max(data['peak_rss_kib'],resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    path.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    print('N>=3 envelope bound',data['large_N_envelope_obstruction']['envelope_over_I_lower_approx'])


if __name__=='__main__':
    main()
