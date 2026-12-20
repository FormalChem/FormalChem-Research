"""Directed spot checks of the one-star reserve at the analytic exterior threshold."""
from decimal import Context,ROUND_CEILING
from fractions import Fraction as Q
import json
from certify import constants,Interval,precision


def run():
    precision(1680)
    short=Context(prec=35,rounding=ROUND_CEILING)
    for n in (1,100,None):
        for beta in ('1e-50','1','4096','100000'):
            w=constants(Q(4096),Q(beta),n)
            b=[w(0,j,j,j) for j in (1,2)]
            h=[w(0,0,j,j)/2 for j in (1,2)]
            v=[w(j,j,0,3-j) for j in (1,2)]
            v0=w(0,0,1,2)
            low=w(1,1,2,2)/2
            s=[w(0,0,0,j)-z*z/t for j,z,t in zip((1,2),h,b)]
            def absolute(a):
                return max(a.hi.copy_abs(),a.lo.copy_abs())
            offset=Interval(max(absolute(v[1-i]*v[1-i]/b[1-i]-v[i]) for i in (0,1)))
            L=Interval(absolute(v0-h[0]*v[0]/b[0]-h[1]*v[1]/b[1]))
            upper=offset+L*L/(4*Interval(min(z.lo for z in s)))
            reserve2=2*low*Interval(min(z.lo for z in h))
            fraction=upper*upper/reserve2
            assert fraction.hi<1 and min(z.lo for z in s)>0
            print(json.dumps(dict(n=n or 'infinity',alpha=4096,beta=beta,all_p=True,
                                  upper_squared_loss_over_squared_reserve=str(short.plus(fraction.hi)))),flush=True)

if __name__=='__main__':run()
