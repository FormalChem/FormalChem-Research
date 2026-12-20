"""Translation/rotation/dilation representation of Coulomb by cross-cell clusters."""
import itertools
from fractions import Fraction
from math import comb
import json
from pathlib import Path

import numpy as np
from mpmath import iv
from scipy.integrate import quad
from scipy.spatial.distance import cdist
from projector_moments import states,fcap
from sector_extrema import lane

OUT=Path(__file__).resolve().parent
V=4*np.pi/3


def kappa_pair(D):
    # C_ij=(4pi)^(-1) int_Omega_i int_Omega_j |u-v|^(-2), both unit balls.
    def fun(s):
        ov=V*(1-s/2)**2*(1+s/4)
        return s*ov/(2*D)*np.log((D+s)/(D-s))
    return quad(fun,0,2,epsabs=1e-14,epsrel=1e-13)[0]


def constant_intervals():
    """Analytic enclosures independent of the floating-point radial quadrature."""
    iv.dps=55
    s=iv.mpf(1)/3
    terms=48
    a=[iv.mpf(n+1)**(-s) for n in range(terms)]
    eta=iv.mpf(0)
    for j in range(terms):
        eta+=sum((-1)**n*comb(j,n)*a[n] for n in range(j+1))/2**(j+1)
    # The differences of n^(-s) are in [0,1] by its Laplace representation.
    eta+=iv.mpf([0,1])/2**terms
    zeta=eta/(1-2**(1-s))
    ball=(4*iv.pi/3)**(4*s)/(6*iv.pi)*(-9*zeta/2)
    c={1:(13-16*iv.ln(2))/15}
    for m in (2,3):
        # Value of kappa_pair(2 sqrt(m))/pi from the atanh series.
        N=40
        def denominator(n):
            return (2*n+1)*(2*n+3)*(2*n+4)*(2*n+6)
        low=sum(Fraction(8,m**(n+1)*denominator(n)) for n in range(N))
        tail=Fraction(8,m**N*(m-1)*denominator(N))
        c[m]=iv.mpf(low.numerator)/low.denominator+iv.mpf([0,1])*tail.numerator/tail.denominator
    out={'single_ball':str(ball)}
    for k in [2,3,4,8]:
        strength=k*(k-1)*c[1] if k<8 else 24*c[1]+24*c[2]+8*c[3]
        out[str(k)]=str(ball*(iv.mpf(k-1)/k)*iv.mpf(k)**(4*s)/strength)
    return out


def main():
    simplex=np.array([[0.,0,0],[2,0,0],[1,np.sqrt(3),0],[1,1/np.sqrt(3),np.sqrt(8/3)]])
    shapes={2:simplex[:2],3:simplex[:3],4:simplex,8:2*np.array(list(itertools.product([0,1],repeat=3)))}
    single=json.loads((OUT/'sector_extrema.json').read_text())['single_ball_UEG_cap']
    records={}
    for k,centers in shapes.items():
        dist=cdist(centers,centers)
        kap=sum(2*kappa_pair(dist[i,j]) for i,j in itertools.combinations(range(k),2))
        ratio=(1-1/k)*k**(4/3)*np.pi/kap
        records[str(k)]=dict(kappa=kap,uniform_locally_sharp_cap=single*ratio,
                             lower_from_disjoint_balls_rearrangement=single*(1-1/k)/(1-k**(-1/3)))
    local={}
    for name,coords,U,group in states():
        radial=np.linalg.norm(coords,axis=1)
        rows=[]
        for k in [2,3,4,8]:
            for R in [1.6,2.2,3.]:
                # A finite atom matrix version. Masks select whole mutually
                # disjoint, three-dimensional site orbitals in a chosen parent.
                active=np.where(radial<=R)[0]
                ix=active[np.argsort(coords[active]@np.array([.7,1.43,-.4]))]
                A=[U[j].conj().T@U[j] for j in np.array_split(ix,k)]
                d=np.trace(A,axis1=1,axis2=2).real
                q=d.sum()
                b=np.einsum('iab,jba->ij',A,A).real
                val=b.sum()-np.trace(b)
                cap=min(q*q-d@d,(1-1/k)*fcap(q))
                rows.append(dict(k=k,R=R,Q=q,ordered_cross=val,cap=cap,slack=cap-val))
        local[name]=rows
    records['kappa_pair_touching_closed_form']=dict(expression='pi*(13-16*log(2))/15',
                                                  value=np.pi*(13-16*np.log(2))/15,
                                                  quadrature=kappa_pair(2.))
    records['independent_UEG_constant_intervals']=constant_intervals()
    records['local_sweeps']=local
    records['exact_rank1_ratio_evaluated_on_Lane']=lane()['ratio']
    (OUT/'multiscale_clusters.json').write_text(json.dumps(records,indent=2)+'\n')
    for k in shapes:
        print(k,records[str(k)])
    print('local minimum slacks',{k:min(x['slack'] for x in v) for k,v in local.items()})
if __name__=='__main__':
    main()
