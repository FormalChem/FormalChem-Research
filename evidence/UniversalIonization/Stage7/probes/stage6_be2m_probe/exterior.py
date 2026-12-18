"""Threshold-relative estimates for fixed and adaptive exterior partitions."""
from fractions import Fraction as F
from core import barta,ims_grid,add_trial,penalized,ceilroot
from math import isqrt
import numpy as np
PI=F(355,113)
def exterior(R,b,k,m):
    # r_j ordered increasingly. Use one Barta field (same lambda) on all m coordinates.
    q=[max(0,F(4)-F(k*R,R+b)-F(j,2)) for j in range(m)]
    x=np.arange(401)/1000
    cost=m*x*x/2+sum(np.maximum(0,float(z)**.5-x**.5)**2/R for z in q)
    lam=F(int(np.argmin(cost)),1000)
    root=ceilroot(lam)-F(1,10**16)
    assert 0<=root and root*root<=lam
    lower=-m*lam**2/2-sum(max(0,ceilroot(z)-root)**2 for z in q)/R
    return dict(charges=q,lam=lam,lower=lower)

def adaptive(pair,U,delta,R=70,L=102,M0=2000,M1=2400):
    E2=F(pair['lower'])
    ims=PI**2/(8*(L-R-1)**2)
    a,b,c,eps=F(7,2),9,F(1,4),F(17,10000)
    width=ims_grid(a,b,c,eps)
    assert width[1]<b-a
    e,t=barta(F(4),a)
    g,alpha,poly=add_trial(F(b))
    channels=[]
    for k,E in enumerate([0,-8,E2]):
        ex=exterior(R,L,k,6-k)
        channels.append(dict(k=k,outer=ex,margin=E-U+ex['lower']-6*ims))
    inner=[]
    for j,E in enumerate([0,-8,E2,None]):
        # Within k=3, j electrons remain inside radius b. Other 3-j are charged the extra cutoff.
        ex=exterior(R,b,j,3)
        base=g if j==3 else E-U+(3-j)*(e-c)
        inner.append(dict(j=j,outer=ex,inner_relative=base-3*eps,margin=base-3*eps+ex['lower']-6*ims))
    channels.append(dict(k=3,subsectors=inner,margin=min(row['margin'] for row in inner)))
    far=min(row['margin'] for row in channels)
    h=26
    rho=F(L,M0)+F(1,h)
    near=F(1,2)-F(9,2)*rho-F(18,M0)/(1-rho)**2
    A=PI**2*(h*h+1)/2
    assert far>near/M0>0 and rho<1
    coefficient=near-A*A/(4*M0**3*(far-near/M0))
    outerims=PI**2/(8*(M1-M0-1)**2)
    net=coefficient-M1*outerims
    assert net>0
    print('adaptive',[(x['k'],float(x['margin'])) for x in channels],float(net),flush=True)
    return dict(R=R,L=L,max_start=M0,max_end=M1,per_particle_ims=ims,
                inner_cut=dict(a=a,b=b,c=c,eps=eps,width=width,steps=1024,alpha=alpha,polynomial=poly,
                               addition_gain=g,barta_sqrt_ratio=t,barta_floor=e),
                far=channels,far_floor=far,h=h,rho=rho,near_coefficient=near,angle_cost=A,
                mixed_coefficient=coefficient,outer_ims=outerims,exterior_inverse_max_coefficient=net,
                compact_margin=-delta-outerims)

def fixed(old,pair,gap,d):
    U=F(old['threshold_upper']['rational'])
    ims=PI**2/200
    rows=[]
    for entry in old['D1b']['IMS']['sectors']:
        k=entry['k']
        prev=F(entry['CI_margin']['rational'])
        m=prev
        detail={'method':'inherited'}
        if k==2:
            x=old['D1b']['IMS']['k2']
            a=penalized(pair,F(x['inner']['c']),F(x['inner']['cap']))
            m=a+F(x['exterior']['lower'])-U
            detail=dict(method='updated Temple',inner=a,exterior=F(x['exterior']['lower']))
        if 3<=k<=5:
            ext=F(entry['old_data']['spectral_comparison']['exterior_floor_with_IMS'])
            cost=k*ims
            m=(gap if k==3 else 0)-cost+ext
            detail=dict(method='E4 or E5 cancellation',exterior=ext,inner_IMS_cost=cost,
                        inner_gap=gap if k==3 else 0)
        if k==6:
            m=-d-6*ims
            detail=dict(method='global weighted comparison on fully antisymmetric inner sector',cost=6*ims)
        rows.append(dict(k=k,stage5=prev,margin=max(m,prev),new=detail))
    return rows

if __name__=='__main__':
    from core import pair_core
    adaptive(pair_core(8),F('-14.6301238199'),F(17,100))
