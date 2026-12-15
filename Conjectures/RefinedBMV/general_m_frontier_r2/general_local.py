"""Integer/rational checks of the scalar and counting bounds in the general-m local proof."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import comb
import json

def main():
    for m in range(3,9):
        vals=range(-5,6) if m%2==0 else range(6)
        for a,b in product(vals,repeat=2):
            expression=Q(m-1,2)*(a**m+b**m)-sum(a**j*b**(m-j) for j in range(1,m))
            telescoping=Q(1,2)*sum((a**j-b**j)*(a**(m-j)-b**(m-j)) for j in range(1,m))
            assert expression==telescoping
            assert 2*expression>=(a-b)**2*max(abs(a),abs(b))**(m-2)
        denom=2048*(2**m)*m*m*(m*m-1)
        # e-series indices k>=3 have ratio <= (4/3)^6 / 4 * x < 1/2 for x<=1/4.
        assert Q(4,3)**6/16<Q(1,2)
        assert Q(243*(2**m)*m*(m-1),denom)<Q(1,8*m*(m+1))
        print(json.dumps(dict(m=m,domain='Hermitian' if m%2==0 else 'PSD',
                              radius_times_sqrt_dimension=str(Q(1,denom)),
                              second_order_lower=str(Q(1,4*m*(m+1))))))
    # Square the two-edge estimate so fractional exponents also use pure integers.
    for m in (4,5,6,7,8):
        for k in (3,4,5):
            for b in product((-3,-1,0,2),repeat=k):
                if m%2 and min(b)<0:
                    continue
                top=max(map(abs,b))
                gap=[abs(b[i]-b[(i+1)%k]) for i in range(k)]
                g2=[gap[i]**2*max(abs(b[i]),abs(b[(i+1)%k]))**(m-2) for i in range(k)]
                bound=(2**(m+2)*k*k)**2*max(g2[i]*g2[j] for i,j in combinations(range(k),2))
                assert all((gap[i]*gap[j]*top**(m-2))**2<=bound for i,j in combinations(range(k),2))
    print(json.dumps(dict(check='two_distinct_edges',exact=True)))


if __name__=='__main__':
    main()
