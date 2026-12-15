"""Direct continuous constrained Hardy bound via a finite-rank majorant.

For u(0)=0, u' in L², <r exp(-2r),u>=0, write L for the continuous
piecewise-linear interpolant (constant on the tail), w=u-L. Then L' is
the orthogonal projection of u' on cell constants, zero on the tail.
K=(1+2r)exp(-2r)/4 represents the constraint against u'; ||K||²=5/128.
With b the nodal functional for <K,L'>, C=||K-PK||²,
|b·L|²<=C ||w'||². Reserve half the bubble energy for this penalty.

At the origin int_0^h V|u|² <= h int_0^h |u'|². On the tail V<=r^-3,
int_R^inf V|u|² <= |u(R)|²/R²+||w'||²_tail/R by Cauchy.
On each interior cell, V<=V(left). Poincare gives ||w||<=h/3 ||w'||.
For k=c V(left) h²/9<1/2, weighted Cauchy yields
 c int V|u|² <= c V(left)/(1-2k) int |L|² + ||w'||²_cell/2.
Thus q >= L^T T L + (b·L)²/(2C), T tridiagonal. Certify positivity
via the two Schur complements of [[T,b],[b^T,-2C]]. No spectral
truncation or assumed smoothness beyond absolutely continuous on cells.
"""
from verify import arb,Q,ball,ctx
def radial(c=Q(25,6),ratio=Q(101,100),n=1100):
    c=ball(c)
    z=ball(ratio)
    r=arb(0)
    def F(x): return (1+x)*(-2*x).exp()/4
    def v(x):
        s=(x*x+2).sqrt()
        return 2/(x*s*(s+x))
    projected=arb(0)
    count=0
    d=b=acc=arb(0)
    for i in range(n):
        y=z*r if i else arb(1)/128
        h=y-r
        f=(F(r)-F(y))/h
        projected+=h*f**2
        if not i:
            assert c*h<ball(Q(1,2))
            d=(1-c*h)/h
            b=f
        else:
            k=c*v(r)*h**2/9
            assert 2*k<1
            mass=c*v(r)*h/(6*(1-2*k))
            diag=1/h-2*mass
            off=-1/h-mass
            d+=diag
            b-=f
            assert d>0 or d<0
            count+=int(d<0)
            acc+=b**2/d
            b=f-off*b/d
            d=diag-off**2/d
        r=y
    assert c/r<ball(Q(1,2))
    d-=c/r**2
    assert d>0 or d<0
    count+=int(d<0)
    acc+=b**2/d
    C=ball(Q(5,128))-projected
    delta=-2*C-acc
    return dict(c=c.str(16),ratio=ratio,n=n,R=r.str(16),C=C.str(16),
                negative_pivots=count,inverse_pairing=acc.str(16),schur=delta.str(16),
                passed=bool(C>0 and count==1 and delta>0))
if __name__=='__main__':
    for ratio,n in [(Q(101,100),1100),(Q(201,200),2200),(Q(501,500),5500)]:
        print(radial(ratio=ratio,n=n))
