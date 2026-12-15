"""Direct four-cycle computation comparing the finite and continuous word means."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial,comb,prod

def check():
    B=((0,1,1),(1,-30,32),(1,32,-37))
    low=sum(2*Q(1,3)**(2*j+1)/(2*j+1) for j in range(32))
    high=low+2*Q(1,3)**65/(65*(1-Q(1,9)))
    @cache
    def mean(ids,n):
        if n:
            h=[Q(1)]+[Q(0)]*n
            for i in ids:
                a=Q(1,2**((34//n)*i))
                for k in range(1,n+1):h[k]+=a*h[k-1]
            return (h[n]/comb(n+3,3),)*2
        entries=[(Q(1,2**(34*i)),)*2 for i in ids]
        for d in range(1,4):
            nxt=[]
            for k in range(4-d):
                if ids[k]==ids[k+d]:
                    nxt.append((Q(1,2**(34*ids[k])*factorial(d)),)*2)
                else:
                    vals=[(z-y)/(-34*(ids[k+d]-ids[k])*l)
                          for z,y,l in product(entries[k+1],entries[k],(low,high))]
                    nxt.append((min(vals),max(vals)))
            entries=nxt
        return tuple(6*v for v in entries[0])
    sums=[]
    for n in (17,34,0):
        l=u=Q(0)
        for ids in product(range(3),repeat=4):
            c=prod(B[i][j] for i,j in zip(ids,ids[1:]+ids[:1]))
            z=[c*v for v in mean(tuple(sorted(ids)),n)]
            l+=min(z);u+=max(z)
        sums.append((l,u))
    assert sums[0][0]-sums[1][1]==Q(-16816170313071953591479,95554134301815477370880)
    assert Q(-195,1000)<sums[0][0]-sums[2][1]<=sums[0][1]-sums[2][0]<Q(-194,1000)
    return dict(alpha='34 log(2)',beta='34 log(2)',B=B,
                D17_minus_D34=str(sums[0][0]-sums[1][1]),
                D17_minus_Dinfinity=['-195/1000','-194/1000'],
                inference='Continuum positivity alone cannot be transferred by monotonicity of the matrix defect. The balanced term cancels in both differences.')

def band_obstruction():
    @cache
    def w(slot,n):
        roots=tuple(Q(100,101)**(i*(306//n)) for i in range(3))
        h=[1]+[0]*n
        for i in slot:
            x=roots[i]**4
            for j in range(1,n+1):h[j]+=x*h[j-1]
        return h[n]/comb(n+3,3)-prod(roots[i] for i in slot)**n
    s=(1,1,1,2);middle=(1,1,2,2);triangle=(0,1,1,2)
    bound=w(s,18)-(w(middle,17)-w(middle,18))/4-(w(triangle,17)-w(triangle,18))/4
    assert Q(-513,10**7)<bound<Q(-512,10**7)
    return {'n_band':[17,18],'alpha':'1224 log(101/100)','beta':'1224 log(101/100)',
            'spatial_width':'0','surrogate_low_edge_diagonal':['-513/10000000','-512/10000000'],
            'effect':'The row-reserve compact verifier rejects even the exact spectral point on this order band. Spatial subdivision alone cannot certify a box containing it.'}
