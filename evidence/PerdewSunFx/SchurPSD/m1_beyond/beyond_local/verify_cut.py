"""Rational verification of a rounded triangle dual on the stored continuous witness."""
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from triangles import BinnedPairs


def exact_witness_price(cut,pieces=128):
    """Exact integrals of constant bins; enclose the smooth diagonal term.
    A monotone Gaussian is bounded by its endpoint values on each subinterval.
    For x>=0, exp(-x) is enclosed by the order-12/13 alternating series for
    exp(-x/256) raised to power 256 whenever x/256<=1. At x>=48 use
    0<=exp(-x)<2^-48. All arithmetic entering the bound is rational.
    """
    model=BinnedPairs()
    data=lambda x:F(float(x))  # interpret the archived doubles as exact real coefficients
    bounds=[F(str(float(x))) for x in cut.edges]
    ts=list(map(data,model.ts))
    us=list(map(data,model.us))
    cells=[(ts[i],ts[i+1],us[j],us[j+1],data(model.state[i,j]))
           for i,j in np.argwhere(model.state>0)]
    atom=[(us[i],us[i+1],data(z)) for i,z in enumerate(model.atom) if z]
    gaussian=[(F(b),data(v)) for b,v in zip((1.5,5,20),model.gaussian) if v]
    labels=list(zip(bounds,bounds[1:]))
    @lru_cache(None)
    def exp_bounds(x):
        if x>=48:
            return F(0),F(1,2**48)
        # Round rational enclosures outwards after each squaring to avoid giant numerators.
        den=10**23
        z=x/256
        term=F(1)
        hi=term
        for i in range(1,13):
            term*=-z/i
            hi+=term
        lo=hi-term*z/13
        for _ in range(8):
            lo=F((lo*lo*den).__floor__(),den)
            hi=F((hi*hi*den).__ceil__(),den)
        return lo,hi
    @lru_cache(None)
    def ordered(a,b):
        base=F(0)
        for ta,tb,uc,ud,v in cells:
            left=max(uc,a[0],b[0]/tb)
            right=min(ud,a[1],b[1]/ta)
            if left>=right:
                continue
            points=sorted({left,right,*[z for z in (b[0]/ta,b[1]/tb) if left<z<right]})
            for x,y in zip(points,points[1:]):
                mid=(x+y)/2
                c=(tb if tb<=b[1]/mid else 0)-(ta if ta>=b[0]/mid else 0)
                k=(b[1] if tb>b[1]/mid else 0)-(b[0] if ta<b[0]/mid else 0)
                base+=2*v*(c*(x**-4-y**-4)/4+k*(x**-5-y**-5)/5)
        left,right=max(a[0],b[0]),min(a[1],b[1])
        lower=upper=F(0)
        if left<right:
            for uc,ud,v in atom:
                x,y=max(left,uc),min(right,ud)
                if x<y:
                    base+=v*(x**-4-y**-4)/2
            for beta,v in gaussian:
                for i in range(pieces):
                    x=left+(right-left)*i/pieces
                    y=x+(right-left)/pieces
                    mass=v*(x**-4-y**-4)/2
                    lower+=mass*exp_bounds(beta*y**2)[0]
                    upper+=mass*exp_bounds(beta*x**2)[1]
        return base+lower,base+upper
    total_lo=total_hi=F(0)
    for table,ell in zip(cut.coefficients,(F(1),F(str(float(cut.ell))))):
        for (i,j),w in table.items():
            if w==0:
                continue
            a=tuple(ell*z for z in labels[i-1])
            b=tuple(ell*z for z in labels[j-1])
            lo,hi=ordered(a,b)
            if i!=j:
                v1,v2=ordered(b,a)
                lo+=v1
                hi+=v2
            if w<0:
                lo,hi=hi,lo
            total_lo+=w*ell**4*lo
            total_hi+=w*ell**4*hi
    lo,hi=total_lo/cut.rational_cap,total_hi/cut.rational_cap
    assert lo>1 and hi>=lo
    unit=10**9
    return (lo*unit).__floor__()/unit,(hi*unit).__ceil__()/unit


if __name__=='__main__':
    from marked_triangle import MarkedTriangle
    from continuum import calibration
    from triangle_extension import atomic_ordered
    from level_windows import discrete_pairs
    cut=MarkedTriangle()
    lo,hi=exact_witness_price(cut)
    print('fixed marked interval [.064,.070), universal cap 1')
    print('continuous binned witness, rigorous interval',lo,hi)
    print('atomic witness',cut.observed(atomic_ordered(discrete_pairs())))
    print('UEG and Lane-Emden normalizations',*calibration()[:2])
