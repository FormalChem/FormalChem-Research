"""Directed Arb bounds for a total-degree jet and exact integer tensor controls."""
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, comb, lcm
from time import monotonic
import argparse, json
from flint import arb, arb_mat, fmpz_mat, ctx
from witness import Engine, TRACK, Q, T, U, L, NAME, F, up
from cover import evaluate, ORDERS

ctx.prec = 192
ONE = arb(1)
BITS = 80
S = 1 << BITS
DEGREES = (4,6,8,10)
GOALS = ('1.0999','1.105','1.115')

def derivatives(rows, n):
    # P_i,j(w,v,z) * u * (s/pi)^(3/2) * exp(-z) / (t^i u^j)
    # w+v=1. First homogenize to degree four in w,v.
    p = defaultdict(int)
    for (k,l,m),val in rows.items():
        for r,c in enumerate(L[m]):
            for h in range(5-k-l):
                p[k+h,r] += val*c*comb(4-k-l,h)
    for i in range(n+1):
        d = p
        for j in range(n-i+1):
            # Remove z^floor(j/2) to cancel all negative powers of u.
            shift = j//2
            assert all(not v or r >= shift for (k,r),v in d.items())
            yield (i,j), {(k,r-shift):v for (k,r),v in d.items() if v}
            nxt = defaultdict(int)
            for (k,r),v in d.items():
                nxt[k,r] += v*(1+2*r-j)
                nxt[k,r+1] -= 2*v
            d = nxt
        nxt = defaultdict(int)
        for (k,r),v in p.items():
            nxt[k,r] += v*(3+2*r+2*k-i)
            nxt[k+1,r] -= v*(2*(4+i-k)+i)
            nxt[k,r+1] -= 2*v
        p = nxt

def powers(x,n):
    out = [ONE]
    for _ in range(n):
        out.append(out[-1]*x)
    return out

def rate(g,t):
    a,b,c,_ = g
    t2 = (arb(t)/Q)**2
    den = a+b*t2
    return c*t2/den/Q, b*t2/den, arb(a)/den

class Block:
    def __init__(self,g,n):
        self.g = g
        self.n = n
        self.mats = []
        # Apply the angular basis once per scale interval.
        by_i = defaultdict(list)
        for (i,j),p in derivatives(g[3],n):
            by_i[i].append(p)
        for i,rows in by_i.items():
            m = n+5
            self.mats.append(arb_mat(m*len(rows),i+5,
                [p.get((k,r),0) for p in rows for r in range(m) for k in range(i+5)]))

    def angular(self,a,b,tail):
        s,w,v = rate(self.g,a)
        p = (s/arb.pi())*(s/arb.pi()).sqrt()
        if b != a:
            h,x,y = rate(self.g,b)
            p = p.union((h/arb.pi())*(h/arb.pi()).sqrt())
            s,w,v = s.union(h), w.union(x), v.union(y)
        n = self.n
        wp,vp = powers(w,n+4),powers(v,n+4)
        sp = powers(s,n//2)
        tp = powers((arb(Q)/a).union(arb(Q)/b),n)
        vals = []
        for i,mat in enumerate(self.mats):
            deg = i+4
            basis = arb_mat(deg+1,1,[wp[k]*vp[deg-k] for k in range(deg+1)])
            raw = (mat*basis).entries()
            for j in ([n-i] if tail else range(n-i)):
                f = p*tp[i]*sp[j//2]/(8*Q*factorial(i)*factorial(j))
                vals.extend(x*f for x in raw[j*(n+5):(j+1)*(n+5)])
        return s,arb_mat(len(vals)//(n+5),n+5,vals)

def floor_arb(x):
    return int(x.lower().floor().unique_fmpz())

def ceil_arb(x):
    return -floor_arb(-x)

@lru_cache(None)
def transform(d):
    # [x^k]_i in the Bernstein basis on [-1,1] by degree elevation.
    m = lcm(*(comb(d,k) for k in range(d+1)))
    z = [[sum((-1)**(k-h)*comb(i,h)*comb(d-i,k-h)
              for h in range(k+1))*(m//comb(d,k)) for k in range(d+1)]
            for i in range(d+1)]
    left = [[comb(i,k) << (d-i) for k in range(d+1)] for i in range(d+1)]
    right = [r[::-1] for r in left[::-1]]
    A = fmpz_mat(z)
    return m*m, A, A.transpose(), (fmpz_mat(left),fmpz_mat(right))

class Cover:
    def __init__(self,d,goal,engine=None):
        self.e = Engine(goal) if engine is None else engine
        self.d = d
        self.blocks = [Block(g,d+1) for g in self.e.gs]
        self.orders = [[(i,j) for i in range(d+2) for j in
                        ([d+1-i] if tail else range(d+1-i))] for tail in (False,True)]
        self.stats = Counter()
        self.panels = []
        self.min_gap = None
        self.anchors = set()

    @lru_cache(120)
    def angular(self,a,b,tail):
        return [block.angular(a,b,tail) for block in self.blocks]

    def radial(self,a,b,c,d,tail):
        u = (arb(c)/Q).union(arb(d)/Q) if c!=d else arb(c)/Q
        uu = (arb(c)/Q)**2
        if c!=d:
            uu = uu.union((arb(d)/Q)**2)
        orders = self.orders[tail]
        values = arb_mat(len(orders),1)
        for s,mat in self.angular(a,b,tail):
            z = s*uu
            # An outward hull can extend slightly below zero when the endpoint
            # ratio is extreme. Bound exp(-z) from above by 1 in that case.
            decay = (-z).exp() if z>0 else arb(0).union(ONE)
            zp = powers(z,self.d+5)
            values += mat*arb_mat(len(zp),1,[r*decay for r in zp])
        return [r if j%2 else r*u for (_,j),r in zip(orders,values.entries())]

    def model(self,a,b,c,d):
        t,u = (a+b)//2,(c+d)//2
        x,y = b-t,d-u
        assert x==t-a and y==u-c
        xp,yp = powers(arb(x)/Q,self.d+1),powers(arb(y)/Q,self.d+1)
        def scaled(a,b,c,d,tail):
            return [v*xp[i]*yp[j]*S for (i,j),v in
                    zip(self.orders[tail],self.radial(a,b,c,d,tail))]
        rem = [ceil_arb(v.abs_upper()) for v in scaled(a,b,c,d,True)]
        center = scaled(t,t,u,u,False)
        al = self.e.alpha
        base = {(0,0): t*Q**3-al*t*(Q+t)*u, (1,0): x*Q**3-al*x*(Q+2*t)*u,
                (0,1): -al*t*(Q+t)*y, (2,0): -al*x*x*u,
                (1,1): -al*x*(Q+2*t)*y, (2,1): -al*x*x*y}
        width = self.d+1
        p = [[0]*width for _ in range(width)]
        err = 0
        for v,(i,j) in zip(center,self.orders[0]):
            v += arb(base.get((i,j),0))*S/Q**4
            p[i][j] = floor_arb(v)
            err += ceil_arb(v)-p[i][j]
        p[0][0] += err+sum(rem)
        return p,rem

    def bernstein(self,a,b,c,d,p):
        m,A,B,split = transform(self.d)
        control = A*fmpz_mat(p)*B
        def sub(a,b,c,d,z,depth,den):
            h0 = self.e.floor(c,d)
            h1 = self.e.floor(a*c//Q,up(b*d,Q))
            rhs = h0+a**6*h1//Q**6
            val = max(0,int(max(z.entries())))
            gap = rhs-up(val*b*b,den*S*Q)
            if gap>=0:
                return '0',gap
            if depth>=14 or rhs*den*S*Q < int(min(z.entries()))*a*a and depth>=3:
                return None
            den <<= self.d
            if depth%2==0:
                h = (a+b)//2
                l = sub(a,h,c,d,split[0]*z,depth+1,den)
                if not l: return None
                r = sub(h,b,c,d,split[1]*z,depth+1,den)
            else:
                h = (c+d)//2
                l = sub(a,b,c,h,z*split[0].transpose(),depth+1,den)
                if not l: return None
                r = sub(a,b,h,d,z*split[1].transpose(),depth+1,den)
            if r: return '1'+l[0]+r[0],min(l[1],r[1])
        return sub(a,b,c,d,control,0,m)

    def cover(self,a,b,c,d,depth=0):
        self.stats['visited'] += 1
        rec = []
        gap = -1
        if depth<4:
            z = evaluate(self.e.data(a,b,0),c,d,ORDERS[:1],rec)[0][1]
            f = b-self.e.alpha*a*(Q+a)*c//Q**3+z
            gap = self.e.floor(c,d)+a**6*self.e.floor(a*c//Q,up(b*d,Q))//Q**6-up(max(0,f)*b*b,Q**2)
        if gap>=0:
            code = ''
            self.stats['direct'] += 1
        else:
            p,r = self.model(a,b,c,d)
            res = self.bernstein(a,b,c,d,p)
            if not res:
                assert depth<44, (a/Q,b/Q,c/Q,d/Q,r)
                if sum((2*i-self.d-1)*v for i,v in enumerate(r))>=0:
                    self.cover(a,(a+b)//2,c,d,depth+1)
                    self.cover((a+b)//2,b,c,d,depth+1)
                else:
                    self.cover(a,b,c,(c+d)//2,depth+1)
                    self.cover(a,b,(c+d)//2,d,depth+1)
                return
            code,gap = res
            self.stats['taylor'] += 1
            self.stats['subleaves'] += code.count('0')
            for g in self.e.gs:
                x,y,z,_ = g
                t,u = (a+b)//2,(c+d)//2
                self.anchors.add(F(z*t*t*u*u,(x*Q*Q+y*t*t)*Q**3))
        self.panels.append((a,b,c,d,code))
        if self.min_gap is None or gap<self.min_gap:
            self.min_gap = gap

    def run(self):
        self.e.tails()
        # All low scale direct cells are checked with Stage 4 integer bounds.
        hi = Q
        us = [0]+[Q*(1<<i)//16 for i in range(11)]
        assert us[-1]==U
        start = monotonic()
        while hi>T:
            lo = max(T,hi//2)
            for c,d in zip(us,us[1:]):
                self.cover(lo,hi,c,d)
            hi = lo
            print(self.d,hi/Q,dict(self.stats),round(monotonic()-start,2),flush=True)
        self.stats.update(panels=len(self.panels),unique_center_exp=len(self.anchors),
            tail_slabs=len(self.e.tail),minimum_gap_units=self.min_gap,
            unique_theta_intervals=len({(a,b) for a,b,c,d,k in self.panels if k}))
        return dict(goal=self.e.goal,cost=str(self.e.cost),witness=NAME,degree=self.d,
                    arb_bits=ctx.prec,control_bits=BITS,domain_scale=Q,stats=self.stats,
                    small_gap_units=self.e.small_slack,direct_sign_units=self.e.direct_sign,
                    tail=self.e.tail,panels=self.panels)

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('degree',type=int,choices=DEGREES)
    parser.add_argument('goal',choices=GOALS)
    args = parser.parse_args()
    result = Cover(args.degree,args.goal).run()
    path = TRACK/'cover'/f'{args.goal}_d{args.degree}.json'
    path.write_text(json.dumps(result,allow_nan=False,separators=(',',':'))+'\n')
