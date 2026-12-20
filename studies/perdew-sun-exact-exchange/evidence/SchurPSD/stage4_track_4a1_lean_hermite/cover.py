"""Exact arithmetic for the base Hermite block. Dyadic fixed point, Q=2^160."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from bisect import bisect_right
from math import isqrt, comb, factorial
from pathlib import Path
import argparse
import json

HOME = Path(__file__).resolve().parent
PROBE = HOME.parent / 'stage4_probe_lean_1100/PROBE_4A0_RESULT.json'
NAME = 'e40_210s60rk25pad'
Q = 1 << 160
PI = F(314159265358979323846, 10**20), F(314159265358979323847, 10**20)
U = 64 * Q
T = Q >> 32
L = [[16], [24, -16], [60, -80, 16], [210, -420, 168, -16],
     [945, -2520, 1512, -288, 16]]
ORDERS = [(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2), (0,3)]

def up(a,b):
    return -(-a//b)

def exact(x):
    y = F(x)*Q
    assert y.denominator == 1
    return int(y)

def mul(x,y):
    a,b=x
    c,d=y
    assert c>=0
    return a*(c if a>=0 else d)//Q, up(b*(d if b>=0 else c),Q)

def div(x,y):
    a,b=x
    c,d=y
    assert c>0
    return a*Q//(d if a>=0 else c), up(b*Q,(c if b>=0 else d))

def pref(x):
    a,b=div(x, (int(PI[0]*Q),int(PI[1]*Q)+1))
    return mul((a,b),(isqrt(a*Q),isqrt(b*Q-1)+1 if b else 0))

def mag(x):
    return max(-x[0],x[1])

@lru_cache(maxsize=65536)
def exp_pt(x):
    # e^(-x) between (1-y)^n and (1-y+y^2)^n, n=2^68, y=x/n.
    if x>=128*Q:
        return 0,1024
    a,b=Q-up(x,1<<68),Q-(x>>68)+up(x*x,Q<<136)
    for _ in range(68):
        a,b=a*a//Q,up(b*b,Q)
    return a,b

def decay(x,record):
    a,b=x
    record.extend([a,b])
    return exp_pt(b)[0],exp_pt(a)[1]

def joint_hi(j,z,record):
    x=max(j*Q,z)
    record.append(x)
    return up(min(x,128*Q)**j*exp_pt(x)[1], Q**j)

def groups(w):
    f = [[exact(e) for e in row] for row in w['blocks'][0]['factors']]
    def gram(i,j):
        a=sum(r[i]*r[j] for r in f)
        assert a%Q==0
        return a//Q
    assert gram(0,0)==exact(w['c0'])
    p = list(map(exact,w['p']))
    for i,a in enumerate(p):
        direct={(0,0,k):gram(0,1+3*i+k) for k in range(3)}
        # s = C t² / (A+B t²), w = B t² / (A+B t²)
        yield (0,Q,a*Q,direct)
        yield (Q,0,a*Q,direct)
        for j,b in enumerate(p):
            pair={(k,l,k+l):gram(1+3*i+k,1+3*j+l) for k in range(3) for l in range(3)}
            yield (a,b,a*b,pair)

def polys(rows):
    # u prefactor included. t^i u^j ∂t^i ∂u^j has homogeneous degree 4+i
    # in w,1-w. Raising the degree uses w+(1-w)=1.
    p=defaultdict(int)
    for (k,l,m),v in rows.items():
        for j,c in enumerate(L[m]):
            for h in range(5-k-l):
                p[k+h,j]+=2*v*c*comb(4-k-l,h)//16
    out={}
    for a in range(4):
        d=p
        for b in range(4-a):
            out[a,b]=[[(k,4+a-k,v) for (k,r),v in d.items() if r==j and v] for j in range(5+a+b)]
            e=defaultdict(int)
            for (k,j),v in d.items():
                e[k,j]+=v*(1+2*j-b)
                e[k,j+1]-=2*v
            d=e
        e=defaultdict(int)
        for (k,j),v in p.items():
            e[k,j]+=v*(3+2*j+2*k-a)
            e[k+1,j]+=v*(-2*(4+a-k)-a)
            e[k,j+1]-=2*v
        p=e
    return out

def rate(g,t):
    a,b,c,_=g
    x=b*t*t
    d=a*Q*Q+x
    return c*t*t//d,up(c*t*t,d),x*Q//d,up(x*Q,d)

def scale_data(g,derivs,t0,t1,orders):
    sl,_,wl,_=rate(g,t0)
    _,sh,_,wh=rate(g,t1)
    s=sl,sh
    k0,k1=pref(s)
    cache={}
    def coeff(poly):
        l=r=0
        for k,m,v in poly:
            key=k,m
            if key not in cache:
                cache[key]=(wl**k*(Q-wh)**m,wh**k*(Q-wl)**m)
            x,y=cache[key]
            l+=v*(x if v>=0 else y)
            r+=v*(y if v>=0 else x)
        return l,r
    def row(i,j):
        # Extract one z for ∂u² and ∂u³, avoiding a division by u at u=0.
        z=derivs[i,j]
        if j>=2:
            assert not z[0]
            z=z[1:]
        denom=Q**(5+i)
        a,b=div((k0,k1),(t0**i//Q**(i-1),up(t1**i,Q**(i-1)))) if i else (k0,k1)
        if j>=2:
            a,b=mul((a,b),s)
        return [(x*(a if x>=0 else b)//denom,up(y*(b if y>=0 else a),denom))
                for x,y in map(coeff,z)]
    return s,[row(i,j) for i,j in orders]

def evaluate(rows,u,v,orders,record):
    # Evaluate all selected derivatives using one exp enclosure per group.
    uu=u*u//Q,up(v*v,Q)
    result=[[0,0] for _ in orders]
    for s,block in rows:
        z0,z1=mul(s,uu)
        e=decay((z0,z1),record)
        # x^j exp(-x) decreases beyond 128, so for intervals crossing
        # 128 we can truncate and adjoin zero to each monomial separately.
        if z1>128*Q:
            for r,cs in zip(result,block):
                for j,(x,y) in enumerate(cs):
                    hi=up(min(z1,128*Q)**j*e[1],Q**j)
                    r[0]+=min(0,x)*hi//Q
                    r[1]+=up(max(0,y)*hi,Q)
        else:
            for r,cs in zip(result,block):
                a,b=cs[-1]
                for x,y in cs[-2::-1]:
                    a=x+a*(z0 if a>=0 else z1)//Q
                    b=y+up(b*(z1 if b>=0 else z0),Q)
                r[0]+=a*(e[0] if a>=0 else e[1])//Q
                r[1]+=up(b*(e[1] if b>=0 else e[0]),Q)
    return [mul(r,(u,v)) if j%2==0 else tuple(r) for r,(_,j) in zip(result,orders)]

def objective(w,h):
    k=list(map(F,w['knots']))
    y=[F(x,Q) for x in h]
    moment=sum((b-a)*((2*a+b)*v+(a+2*b)*z)/6 for a,b,v,z in zip(k,k[1:],y,y[1:]))
    return F(w['alpha'])+F(w['c0'])+4*F("3.1415926535897932385")*moment

class Engine:
    def __init__(self,goal):
        self.goal=goal
        w=json.loads(PROBE.read_text())['witnesses'][NAME]
        self.k=list(map(exact,w['knots']))
        self.h=list(map(exact,w['h']))
        self.alpha=exact(w['alpha'])
        base=objective(w,self.h)
        assert base==F(w['C'])
        margin=F(goal)-base
        assert margin>0
        # For weaker fallback rungs add a positive, decreasing piecewise linear buffer.
        if goal!='1.09985':
            pad=[int(Q/(1+F(x,Q)**4*32)) if x<8*Q else 0 for x in self.k]
            cost=objective(w,[a+b for a,b in zip(self.h,pad)])-base
            self.h=[a+int(F(99,100)*b*margin/cost) for a,b in zip(self.h,pad)]
        self.cost=objective(w,self.h)
        assert self.cost<F(goal)
        self.gs=list(groups(w))
        self.ds=list(map(lambda g:polys(g[3]),self.gs))
        self.stats=Counter()
        self.exps=set()
        self.panels=[]
        self.tail=[]
        self.tailrecord=[]
        self.min_slack=None

    def hat(self,u):
        n=bisect_right(self.k,u)
        if n==len(self.k):return 0
        a,b=self.k[n-1:n+1]
        v,z=self.h[n-1:n+1]
        return (v*(b-u)+z*(u-a))//(b-a)

    def floor(self,u,v):
        return min(self.hat(u),self.hat(v),*self.h[bisect_right(self.k,u):bisect_right(self.k,v)])

    def tails(self):
        # Divide direct sum by exp(-p_min u²); the first factor must be
        # nonincreasing, and the remaining monomials decrease beyond U.
        p=self.gs[0][2]//Q
        bound=0
        for g in self.gs[::6]:
            q=g[2]//Q
            z=q*64**2
            ps=[sum(L[k][j]*v//16 for (_,_,k),v in g[3].items() if k>=j) for j in range(3)]
            if p==q:
                assert ps[2]<=0 and ps[1]*Q+2*z*ps[2]<=0
                d=ps[0]+ps[1]*z//Q+ps[2]*z*z//Q**2
                assert d<0
                bound+=up(d*pref((q,q))[0],Q)
            else:
                gap=(q-p)*64**2
                assert gap>=2*Q
                self.tailrecord.append(gap)
                bound+=sum(up(abs(ps[j])*z**j*pref((q,q))[1]*exp_pt(gap)[1],Q**(2+j))
                           for j in range(3))
        assert bound<0
        self.direct_sign=bound
        # Bound the normalized A/t on u≥64; include t=0 by s≤q t².
        def term(g,a,b,large):
            x,y,c,r=g
            sl,_,wl,_=rate(g,a or 1)
            _,sh,_,wh=rate(g,b)
            if a==0 and x:
                sl,wl=0,0
            l=sl*64**2 if large else 0
            J=[joint_hi(j,l,self.tailrecord) for j in range(5)]
            H=[up(sum(abs(v)*m for v,m in zip(row,J)),16) for row in L]
            h=sum(up(abs(v)*wh**i*(Q-wl)**j*H[k],Q**(1+i+j)) for (i,j,k),v in r.items())
            if not large:
                return up(h*pref((sh,sh))[1],Q)
            assert x and c%x==0
            return up(h*pref((c//x,c//x))[1]*b*b,Q**3)
        cap=sum(term(g,0,T,False) for g in self.gs)
        self.small_slack=self.floor(0,U)-up(T*T*(T+128*cap),Q*Q)
        assert self.small_slack>0
        def slab(a,b):
            den=sum(term(g,a,b,True) for g in self.gs if g[0])
            h=self.alpha*(Q+a)//Q-Q//64-2*den
            if h>=0:
                self.tail.append((a,b,h))
            else:
                assert b-a>Q>>40
                slab(a,(a+b)//2)
                slab((a+b)//2,b)
        slab(0,Q)

    @lru_cache(maxsize=144)
    def data(self,a,b,orders):
        if orders==0: select=ORDERS[:1]
        elif orders==1: select=ORDERS[:6]
        else:select=ORDERS[6:]
        return [scale_data(g,d,a,b,select) for g,d in zip(self.gs,self.ds)]

    def model(self,a,b,c,d,record):
        t,u=(a+b)//2,(c+d)//2
        x,y=b-t,d-u
        g=evaluate(self.data(t,t,1),u,u,ORDERS[:6],record)
        h=evaluate(self.data(a,b,2),c,d,ORDERS[6:],record)
        # Normalized [-1,1]^2; model t*(1-alpha*(1+t)*u)+2*u*A.
        # Keep each lower endpoint; add the sum of the six interval widths as a uniform error.
        al=self.alpha
        base=[t*Q**3-al*t*(Q+t)*u, x*Q**3-al*x*(Q+2*t)*u,-al*t*(Q+t)*y,
              -al*x*x*u,-al*x*(Q+2*t)*y,0]
        poly=[]
        err=0
        for z,(i,j),v in zip(g,ORDERS,base):
            denom=Q**(i+j)*factorial(i)*factorial(j)
            k=x**i*y**j
            lo=z[0]*k//denom+v//Q**3
            hi=up(z[1]*k,denom)+up(v,Q**3)
            poly.append(lo)
            err+=hi-lo
        errors=[up(mag(z)*x**i*y**j,Q**3*factorial(i)*factorial(j))
                for z,(i,j) in zip(h,ORDERS[6:])]
        # Charge the base cubic to the radial side of the split heuristic.
        # The certified bound uses the sum, including alpha*x^2*y exactly once.
        errors[2]+=up(al*x*x*y,Q**3)
        poly[0]+=err+sum(errors)
        return poly,errors

    def bern(self,bounds,p):
        # Four corners, four edge-middle controls and the center. For i=1 the
        # linear basis maps to (L+R)/2, the squared basis to L*R.
        a,b,c,d=bounds
        t,u=(a+b)//2,(c+d)//2
        x,y=b-t,d-u
        C,A,B,D,E,G=p
        def sub(l,r,m,n,depth):
            tl,th=t+x*l//256,t+x*r//256
            ul,uh=u+y*m//256,u+y*n//256
            h0=self.floor(ul,uh)
            h1=self.floor(tl*ul//Q,up(th*uh,Q))
            rhs=h0+tl**6*h1//Q**6
            val=0
            for i,ii in ((l,l*l),((l+r)//2,l*r),(r,r*r)):
                for j,jj in ((m,m*m),((m+n)//2,m*n),(n,n*n)):
                    val=max(val,(C*256+A*i+B*j)*256+D*ii+E*i*j+G*jj)
            gap=rhs-up(val*th*th,65536*Q**2)
            if gap>=0:
                return '0',gap
            if depth>=14:
                return None
            if r-l>=n-m:
                k=(l+r)//2
                left=sub(l,k,m,n,depth+1)
                if not left:return None
                right=sub(k,r,m,n,depth+1)
            else:
                k=(m+n)//2
                left=sub(l,r,m,k,depth+1)
                if not left:return None
                right=sub(l,r,k,n,depth+1)
            if not right:return None
            return '1'+left[0]+right[0],min(left[1],right[1])
        return sub(-256,256,-256,256,0)

    def cover(self,a,b,c,d,depth=0):
        self.stats['visited']+=1
        rec=[]
        gap=-1
        if depth<5:
            z=evaluate(self.data(a,b,0),c,d,ORDERS[:1],rec)[0][1]
            f=b-self.alpha*a*(Q+a)*c//Q**3+z
            gap=self.floor(c,d)+a**6*self.floor(a*c//Q,up(b*d,Q))//Q**6-up(max(0,f)*b*b,Q**2)
        if gap>=0:
            code=''
            self.stats['direct']+=1
        else:
            rec=[]
            box=a,b,c,d
            p,e=self.model(a,b,c,d,rec)
            pr=self.bern(box,p)
            if not pr:
                assert depth<42,(a/Q,b/Q,c/Q,d/Q,e,p)
                if 3*e[0]+2*e[1]+e[2]>=e[1]+2*e[2]+3*e[3]:
                    self.cover(a,(a+b)//2,c,d,depth+1)
                    self.cover((a+b)//2,b,c,d,depth+1)
                else:
                    self.cover(a,b,c,(c+d)//2,depth+1)
                    self.cover(a,b,(c+d)//2,d,depth+1)
                return
            code,gap=pr
            self.stats['taylor']+=1
            self.stats['subleaves']+=code.count('0')
        self.stats['exp_arguments']+=len(rec)
        self.exps.update(rec)
        self.panels.append((a,b,c,d,code))
        if self.min_slack is None or self.min_slack>gap:
            self.min_slack=gap

    def run(self,limit):
        self.tails()
        print('cost',self.cost,float(self.cost),'tails',len(self.tail),
              'small',self.small_slack/Q,'direct sign',self.direct_sign/Q,flush=True)
        s=Q
        us=[0,Q//32]
        while us[-1]<U:
            us.append(min(U,us[-1]*3//2))
        i=0
        while s>T:
            t=max(T,s*2//3//(Q>>60)*(Q>>60))
            for a,b in zip(us,us[1:]):
                self.cover(t,s,a,b)
            print('scale',i,t/Q,self.stats,len(self.exps),flush=True)
            s=t
            i+=1
            if i==limit:break
        self.stats['theta_slabs']=i
        self.stats['tail_slabs']=len(self.tail)
        self.stats['tail_exp_arguments']=len(self.tailrecord)
        self.stats['unique_exp_arguments']=len(self.exps.union(self.tailrecord))
        self.stats['distinct_t_intervals']=len({(a,b) for a,b,*_ in self.panels})
        self.stats['minimum_gap_units']=self.min_slack
        return s==T

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=0)
    parser.add_argument('--goal',choices=['1.09985','1.105','1.115'],default='1.09985')
    args=parser.parse_args()
    engine=Engine(args.goal)
    complete=engine.run(args.limit)
    print('complete',complete,engine.stats,flush=True)
    if complete:
        path=HOME/'.work'/args.goal
        path.mkdir(exist_ok=True,parents=True)
        for name,payload in [('cover',engine.panels),('tails',engine.tail),('summary',dict(
            goal=args.goal,cost=str(engine.cost),stats=engine.stats,small_gap_units=engine.small_slack,
            direct_sign_units=engine.direct_sign,heights=engine.h))]:
            (path/(name+'.json')).write_text(json.dumps(payload,allow_nan=False)+'\n')
