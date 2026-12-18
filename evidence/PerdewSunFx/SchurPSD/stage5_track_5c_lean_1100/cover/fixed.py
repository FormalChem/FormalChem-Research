"""Replay every accepted Taylor rectangle with 80-bit centre enclosures.

The degree d+1 remainder is still the original 192-bit Arb enclosure. For an
argument z >= 32 we bound exp(-z/16)^16 before multiplying by the polynomial.
This avoids replacing exp(-z)*z^m by an 80-bit absolute error times z^m.
"""
from high_degree import (Cover, Q, F, S, TRACK, DEGREES, GOALS, arb, arb_mat,
                         ctx, powers, floor_arb, ceil_arb, up, transform, fmpz_mat)
from cover import PI
from anchors import arguments,envelope
from functools import lru_cache
from math import isqrt
from smaller import smaller
from shard import leaves
import json,sys

def hull(l,h):
    return (arb(l)/S).union(arb(h)/S)

@lru_cache(32768)
def pref(s):
    lo=isqrt(int((s/PI[1])**3*S**2))
    hi=isqrt(int((s/PI[0])**3*S**2))+1
    return hull(lo,hi)

class Fixed(Cover):
    @lru_cache(64)
    def rates(self,t):
        return [F(c*t*t,(a*Q*Q+b*t*t)*Q) for a,b,c,_ in self.e.gs]

    def model(self,a,b,c,d):
        t,u=(a+b)//2,(c+d)//2
        x,y=b-t,d-u
        xp,yp=powers(arb(x)/Q,self.d+1),powers(arb(y)/Q,self.d+1)
        orders=self.orders[0]
        fp=[xp[i]*yp[j]*(1 if j%2 else arb(u)/Q)*S for i,j in orders]
        value=[arb(0) for _ in orders]
        for s,(rate,mat) in zip(self.rates(t),self.angular(t,t,False)):
            z=s*F(u*u,Q*Q)
            k=16 if z>=32 else 1
            self.fixed_anchors.add(z/k)
            kg=pref(s)*hull(*envelope(z/k))**k
            # Cancel the Arb angular prefactor to enclose exactly the Row
            # quantity checked by M1IntJet. The final prefactor is dyadic.
            arg=(rate/arb.pi())*(rate/arb.pi()).sqrt()
            v=arb(z.numerator)/z.denominator
            vec=arb_mat(self.d+6,1,powers(v,self.d+5))
            for l,r in enumerate((mat*vec).entries()):
                q=r*fp[l]/arg
                lo,hi=floor_arb(q),ceil_arb(q)
                value[l]+=arb(lo).union(arb(hi))*kg
        al=self.e.alpha
        base={(0,0):t*Q**3-al*t*(Q+t)*u,(1,0):x*Q**3-al*x*(Q+2*t)*u,
              (0,1):-al*t*(Q+t)*y,(2,0):-al*x*x*u,(1,1):-al*x*(Q+2*t)*y,
              (2,1):-al*x*x*y}
        rem=sum(ceil_arb((v*xp[i]*yp[j]*S).abs_upper()) for v,(i,j) in
                zip(self.radial(a,b,c,d,True),self.orders[1]))
        p=[[0]*(self.d+1) for _ in range(self.d+1)]
        for v,(i,j) in zip(value,orders):
            v+=arb(base.get((i,j),0))*S/Q**4
            p[i][j]=floor_arb(v)
            rem+=ceil_arb(v)-p[i][j]
        p[0][0]+=rem
        return p

def repeat(goal,d,rank6):
    prefix='rank6_' if rank6 else ''
    data=json.loads((TRACK/'cover'/f'{prefix}{goal}_d{d}.json').read_text())
    f=Fixed(d,goal,smaller(goal) if rank6 else None)
    f.fixed_anchors=set()
    checked=misses=0
    worst=None
    for ix,panel in enumerate(data['panels']):
        a,b,c,h,code=panel
        if not code:
            continue
        p=f.model(a,b,c,h)
        m,A,B,split=transform(d)
        it=iter(code)
        def proof(a,b,c,h,z,k,den):
            nonlocal worst,checked,misses
            if next(it)=='0':
                rhs=f.e.floor(c,h)+a**6*f.e.floor(a*c//Q,up(b*h,Q))//Q**6
                gap=rhs-up(max(0,int(max(z.entries())))*b*b,den*S*Q)
                worst=gap if worst is None else min(worst,gap)
                misses+=int(gap<0)
                checked+=1
                return
            den<<=d
            if k%2==0:
                mid=(a+b)//2
                proof(a,mid,c,h,split[0]*z,k+1,den)
                proof(mid,b,c,h,split[1]*z,k+1,den)
            else:
                mid=(c+h)//2
                proof(a,b,c,mid,z*split[0].transpose(),k+1,den)
                proof(a,b,mid,h,z*split[1].transpose(),k+1,den)
        proof(a,b,c,h,A*fmpz_mat(p)*B,0,m)
        assert next(it,None) is None
    assert checked==data['stats']['subleaves']
    print(prefix+goal,d,len(f.fixed_anchors),checked,misses,worst,flush=True)

if __name__=='__main__':
    d=int(sys.argv[1])
    for g in GOALS:
        repeat(g,d,False)
        if g!='1.0999':
            repeat(g,d,True)
