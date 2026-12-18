"""Form comparisons against E5. All thresholds below are in Hartree."""
from fractions import Fraction as F
from math import isqrt
import json
import sys
import numpy as np
from scipy.optimize import minimize_scalar
from atom import PROBES, core
from radial import count
sys.path.insert(0, str(PROBES / "stage6_be2m_probe"))
from exterior import exterior, PI

SCALE = 10**12


def sqrt_down(x):
    return F(isqrt((x*SCALE*SCALE)//1),SCALE)


# D2-D4: Jensen at the regular simplex. D5-D6: Hermite interpolation
# for f(t)=(2-2t)^(-1/2) at -1,0,0. f''' > 0 gives the minorant
# a + a t/2 + (1-a)t^2/2 with a=1/sqrt(2).
# sum t >= -m/2 and sum t^2 >= (m^2/3-m)/2 (Gram rank <= 3).
# The octahedron attains both and all its pair dots are -1 or 0.
def sphere(m):
    if m<2:
        return F(0)
    if m<=4:
        return sqrt_down(F((m*(m-1)//2)**2*(m-1),2*m))
    a = sqrt_down(F(1,2))
    return a*(F(m*(m-1),2)-F(m,4))+(1-a)*F(m*(m-3),12)


DVAL = [sphere(m) for m in range(7)]


def radial_cost(m, R, q):
    # Continuous-dual maximizer proposes a rational field. All m+1
    # separate scores are evaluated, regardless of which one is active.
    def score(h):
        v = np.interp(h, np.arange(m+1), np.array(DVAL[:m+1],float))
        return (float(q)*h-v)/float(R)-m/2*(h/(float(R)*(m-h)))**2
    p = minimize_scalar(lambda h:-score(h),bounds=(0,m-1e-6),method='bounded')
    h = max([p.x,*range(m)],key=score)
    lam = F(round(10**6*h/(float(R)*(m-h))),10**6)
    sigma = F(round(10**6*m/(m-h)),10**6)
    fee = lam**2/2 + lam*(sigma-1)**2/R
    scores = [i*(q-lam*sigma**2)-DVAL[i] for i in range(m+1)]
    return dict(m=m,R=R,q=q,lam=lam,sigma=sigma,scores=scores,
                lower=-m*fee-max(scores)/R)


def order_gaps(pair,U):
    # On r_(j)>b at most j-1 radii are in the transition. For the product
    # partition, k inner labels imply m=6-k exterior radii >=a, upgraded
    # to >=b if k=j-1. Lipschitz cutoff angles on [a,b] suffice in H^1.
    out = []
    for j,a,b in [(1,F(0),F(4,5)),(2,F(51,100),F(3,2)),(3,F(1),F(5))]:
        ims = (j-1)*PI**2/(8*(b-a)**2)
        rows = []
        for k in range(j):
            R = b if k==j-1 else a
            q = 4-k*R/(R+b)
            inner = F(-8*k)
            if k==2:
                # Sum the four cross deficits s_i/[r(r+s_i)]. Each inner
                # radius <= b, each exterior >= b. Total <= min(4s/b²,4/b).
                inner = core.penalized(pair,4/b**2,4/b)
                q = F(2)
            ex = radial_cost(6-k,R,q)
            rows.append(dict(k=k,inner=inner,outer=ex,gap=inner+ex['lower']-ims-U))
        out.append(dict(j=j,a=a,b=b,ims=ims,rows=rows,
                        gap=min(r['gap'] for r in rows)))
    return out


def sturm_exterior(k,old):
    m = 6-k
    if k==2:
        data = old['k2']['exterior']
        setting = tuple(map(F,data['setting']))
        levels = [(l,j,F(v)) for l,j,v,_ in data['sturm']]
        z,sub,ref = 2,320,F(data['lower'])
    else:
        data = old['sectors'][k]['old_data']['spectral_comparison']
        setting = tuple(map(F,data['screening']))
        levels = [(l,j,F(v)) for l,row in enumerate(data['screened_sturm_floors'])
                  for j,v in enumerate(row)]
        z,sub,ref = 4,256,F(data['exterior_floor_with_IMS'])
    vals,rows = [],[]
    for l,j,tau in levels:
        idx = count(z,None,l,tau,lower=True,start=F(6),subdivisions=sub,screening=setting)
        if idx>j:
            raise ArithmeticError((k,l,j,tau,idx))
        rows.append([l,j,tau,idx])
        vals.extend([tau]*(2 if l==0 else 6))
    # The last s floor also bounds all remaining s levels by monotonicity.
    vals.extend([max(t for l,j,t in levels if l==0)]*m)
    low = sum(sorted(vals)[:m])-setting[-1]**2/(2*setting[-2])
    if low!=ref:
        raise ArithmeticError((k,low,ref))
    return dict(charge=z,setting=setting,subdivisions=sub,sturm=rows,lower=low)


def fixed(pair,U,gap,d):
    ims = PI**2/200
    old = json.loads((PROBES/'stage5_be2m_and_2p_probe/results.json').read_text())['D1']['D1b']['IMS']
    inner = core.penalized(pair,F(1,9)+ims/6,2*(F(4,9)+ims))
    # In k=2 charge 2 absorbs the monopole, the capped Temple penalty
    # absorbs inner IMS and cross errors. k=3 has E3-E5 >= E3-E4.
    bases = [-U,-8-U,inner-U,gap-3*ims,-4*ims,-5*ims,-d-6*ims]
    rows = []
    for k,base in enumerate(bases):
        ex = sturm_exterior(k,old) if k<6 else dict(lower=F(0))
        if k==1:
            base -= ims
        rows.append(dict(k=k,inner_relative_after_ims=base,exterior=ex,
                         margin=base+ex['lower']))
    return dict(ramp=[6,12],ims_per_coordinate=ims,penalized_pair=inner,
                rows=rows,minimum=min(r['margin'] for r in rows))


def outer(R,cap,k,m):
    base = radial_cost(m,R,4-k*R/(R+cap))
    ordered = exterior(R,cap,k,m)
    return dict(sphere=base,ordered=ordered,lower=max(base['lower'],ordered['lower']))


def wide(pair,U,d):
    # Same partition as the Stage 6 far branch, here extended to all
    # seven label counts without imposing any condition on a fourth radius.
    R,L = F(70), F(102)
    ims = PI**2/(8*(L-R-1)**2)
    E2 = F(pair['lower'])
    a,b,c,eps = F(7,2),9,F(1,4),F(17,10000)
    w = core.ims_grid(a,b,c,eps)
    if w[1]>=b-a:
        raise ArithmeticError("inner width")
    e,t = core.barta(F(4),a)
    g,alpha,poly = core.add_trial(F(b))
    sub = []
    for j,E in enumerate([0,-8,E2,None]):
        # May discard interactions with the newly exterior labels.
        ex = outer(R,b,j,3)
        base = g if j==3 else E-U+(3-j)*(e-c)
        sub.append(dict(j=j,outer=ex,inner=base-3*eps,
                        margin=base-3*eps+ex['lower']-6*ims))
    rows = []
    for k,E in enumerate([-U,-8-U,E2-U,None,0,0,-d]):
        if k==3:
            rows.append(dict(k=k,subsectors=sub,margin=min(r['margin'] for r in sub)))
        else:
            ex = outer(R,L,k,6-k) if k<6 else dict(lower=F(0))
            rows.append(dict(k=k,outer=ex,inner=E,margin=E+ex['lower']-6*ims))
    return dict(ramp=[R,L],ims_per_coordinate=ims,
                inner_cut=dict(a=a,b=b,c=c,eps=eps,width=w,barta=e,ratio=t,
                               addition=g,alpha=alpha,polynomial=poly),
                rows=rows,minimum=min(r['margin'] for r in rows))


def adaptive(wide,d,M0=1450,M1=1700,h=37,eps=F(11,1000)):
    # Stage 6 adaptive recombination. M=max r, a4=fourth smallest.
    # a4>=L forces k<=3 in the wide split. a4<=rho M allows symmetric
    # removal of either of the two largest with weights (r_i-a4)_+^3.
    B = min(r['margin'] for r in wide['rows'][:4])
    rho = wide['ramp'][1]/M0+F(1,h)
    near = F(1,2)-F(9,2)*rho-F(18,M0)/(1-rho)**2
    # On t=clip(h*(a4-L)/M), |grad t|^2 <= (h^2+1)/M^2.
    # Integrate a piecewise linear angle on [0,1] with
    # angle_prime^2/2 <= M0/(h^2+1) * [eps+(M0 B-near) sin^2(angle)].
    # Its IMS error is <= eps/M+(B-near/M) sin^2(angle).
    scale = F(M0,h*h+1)
    if not B>near/M0>0 or rho>=1:
        raise ArithmeticError("near/far separation")
    width = core.ims_grid(0,1,scale*(M0*B-near),scale*eps)
    mixed = near-eps
    ims = PI**2/(8*(M1-M0-1)**2)
    if width[1]>=1 or mixed<=M1*ims:
        raise ArithmeticError((width,float(mixed-M1*ims)))
    return dict(M0=M0,M1=M1,h=h,rho=rho,far=B,near=near,eps=eps,steps=1024,
                width=width,mixed=mixed,outer_ims=ims,
                exterior_coefficient=mixed-M1*ims,compact=-d-ims)
