"""Exact certificate reader, objective, cloud check and continuum-verifier driver."""
from fractions import Fraction as F
import argparse
import json
from pathlib import Path
import random
from math import isqrt, factorial
import subprocess

HERE = Path(__file__).resolve().parent
PI_HI = F(31415926535897932385,10**19)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse(s):
    require(type(s) is str and s.count('/') == 1, 'expected a rational string')
    x = F(s)
    require(s == f'{x.numerator}/{x.denominator}', 'noncanonical rational')
    return x


def atan_bounds(d):
    terms = [F((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(22)]
    return sum(terms), sum(terms[:-1])


BITS = 192
UNIT = 1 << BITS


class Interval:
    __slots__ = ('lo','hi')
    def __init__(self,lo,hi):
        self.lo,self.hi=lo,hi

    def __add__(self,b):
        b=iv(b)
        return Interval(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __sub__(self,b):
        return self+-iv(b)

    def __rsub__(self,b):
        return iv(b)+-self

    def __mul__(self,b):
        b=iv(b)
        z=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return Interval(min(z)//UNIT,-(-max(z)//UNIT))
    __rmul__=__mul__

    def __truediv__(self,b):
        b=iv(b)
        if b.lo<=0:
            raise ValueError('cloud denominator')
        return self*Interval(UNIT**2//b.hi,-(-UNIT**2//b.lo))


def iv(x):
    if isinstance(x,Interval):return x
    if isinstance(x,int):return Interval(x*UNIT,x*UNIT)
    a=x.numerator*UNIT
    return Interval(a//x.denominator,-(-a//x.denominator))


def sqrt(x):
    a=iv(x)
    low=isqrt(a.lo*UNIT); h=a.hi*UNIT; high=isqrt(h)
    return Interval(low,high+(high*high<h))


def decay(x):
    # At a single argument z in [0,192], first enclose exp(-z/256).
    # Its degree-32 Taylor error is <= 1/33! since |z/256| <= 1.
    def point(arg):
        if arg<0:raise ValueError('cloud exp domain')
        if arg>=192*UNIT:return Interval(0,1)
        r=Interval(arg//256,-(-arg//256))
        s=iv(1)
        for c in EXP_RECIP:
            s=1-r*s*c
        s=s+EXP_ERROR
        for _ in range(8):s=s*s
        return s
    x=iv(x)
    if x.lo==x.hi:return point(x.lo)
    return Interval(point(x.hi).lo,point(x.lo).hi)


EXP_RECIP=[iv(F(1,j)) for j in range(32,0,-1)]
EXP_ERROR=Interval((-UNIT)//factorial(33), -(-UNIT//factorial(33)))


def modulation(kind,parameter,scale):
    if kind=='base':return iv(1)
    # The generated scales obey 1/2 <= scale <= 2. Use the atanh series.
    if not F(1,2)<=scale<=2:raise ValueError('cloud scale ratio')
    z=(scale-1)/(scale+1)
    v=sum((z**(2*j+1)/(2*j+1) for j in range(46)),F(0))
    err=abs(z)**93/(93*(1-z*z))
    s=Interval(iv(2*(v-err)).lo,iv(2*(v+err)).hi)
    if scale==1:return iv(1)
    if kind=='gau':return decay(s*s*parameter)
    x=s*parameter
    if max(-x.lo,x.hi)>5*UNIT:raise ValueError('cloud cosine range')
    w=x*x
    res=iv(1)
    for j in range(48,1,-2):res=1-w*res*F(1,j*(j-1))
    e=iv(F(5**49,factorial(49))).hi
    return res+Interval(-e,e)


def laguerre(z):
    values=[iv(1),F(3,2)-z]
    for k in range(1,4):
        values.append((F(4*k+3,2)-z)*values[-1]-F(k*(2*k+1),2)*values[-2])
    return values


def cloud(blocks,p,y,pi_lo,pi_hi):
    rng=random.Random(10938)
    points=[tuple(F(rng.randrange(250),13) for _ in range(3)) for _ in range(14)]
    scales=[F(rng.randrange(100,201),100) for _ in points]
    # Regularize the contact basis alone by a normalized Gaussian of precision D^2
    # in E and a normalized Yukawa of decay D in Y, before applying each local scale.
    D=32
    pi=Interval(iv(pi_lo).lo,iv(pi_hi).hi)
    matrices=[]
    for kind,mod,param,rows in blocks:
        m=len(rows[0])
        gram=[[iv(sum(row[i]*row[j] for row in rows)) for j in range(m)] for i in range(m)]
        matrices.append((kind,mod,param,gram))
    es=[(F(D*D),[0])]+[(P,[1+3*i+j for j in range(3)]) for i,P in enumerate(p)]
    yr=[F(D),*y]
    lower=[0]*len(points)
    max_off=0
    for i,(a,x) in enumerate(zip(scales,points)):
        for j in range(i+1):
            b=scales[j];r2=sum((u-v)**2 for u,v in zip(x,points[j]));r=sqrt(r2)
            Q={}
            for kind,mod,param,gram in matrices:
                phi=modulation(mod,param,a/b)
                if kind not in Q:
                    Q[kind]=[[phi*v for v in row] for row in gram]
                else:
                    for ib,row in enumerate(gram):
                        Q[kind][ib]=[z+phi*v for z,v in zip(Q[kind][ib],row)]
            total=iv(0)
            for P,ii in es:
                P=P*a*a
                for W,jj in es:
                    W=W*b*b
                    s=P*W/(P+W);z=iv(s*r2)
                    l=laguerre(z);sp=iv(s/P);sw=iv(s/W)
                    cp=(iv(1),sp,sp*sp);cw=(iv(1),sw,sw*sw)
                    val=sum(Q['E'][h][k]*cp[m]*cw[n]*l[m+n]
                            for m,h in enumerate(ii) for n,k in enumerate(jj))
                    rad=iv(s)/pi
                    total=total+val*rad*sqrt(rad)*decay(z)
            cache_a=[decay(rate*a*r) for rate in yr]
            cache_b=[decay(rate*b*r) for rate in yr]
            for h,rate in enumerate(yr):
                A=rate*a
                for k,rate2 in enumerate(yr):
                    B=rate2*b
                    coeff=Q['Y'][h][k]*(A*B)**2/(4*pi*(A+B))
                    if not r2:f=iv(1)
                    elif A==B:f=cache_a[h]
                    elif A<B:f=(cache_a[h]-cache_b[k])/(r*(B-A))
                    else:f=(cache_b[k]-cache_a[h])/(r*(A-B))
                    total=total+coeff*f
            value=total/(a*b)
            if i==j:lower[i]+=value.lo
            else:
                bound=max(-value.lo,value.hi)
                lower[i]-=bound;lower[j]-=bound
                max_off=max(max_off,bound)
    if min(lower)<=0:raise ValueError('cloud strict diagonal dominance failed')
    print(f'3D full regularized Schur Gram PASS: 14 points, seed 10938, D={D}, '
          f'105 independent entry enclosures, max |offdiag| <= {(-(-max_off*1000//UNIT))}/1000, '
          f'Gershgorin lambda_min >= {min(lower)//UNIT} > 0',flush=True)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',nargs='?',type=Path,default=HERE/'m1_mellin_certificate.json')
    ap.add_argument('--verify',type=Path)
    args=ap.parse_args()
    z=json.loads(args.input.read_text())
    p,y,k,h=[[parse(v) for v in z[name]] for name in ('p','y','knots','h')]
    alpha=parse(z['alpha'])
    require(alpha>0 and all(x>0 for x in p+y),'positive parameters')
    require([parse(s) for s in z['orders']]==[0,1,2],'Hermite orders')
    require(len(k)==len(h)>=2 and k[0]==h[-1]==0 and min(h)>=0 and all(a<b for a,b in zip(k,k[1:])),'radial hats')
    blocks=[]
    for b in z['blocks']:
        typ=b['kind']; name=b['mod']; v=parse(b['parameter'])
        require(typ in ('E','Y'),'kernel kind')
        mod='base' if name=='base' else name[:3]
        require((mod=='base' and v==0) or (mod in ('cos','gau') and v==F(name[3:]) and v>0),'Bochner parameter')
        rows=[[parse(x) for x in row] for row in b['factors']]
        require(all(len(row)==1+(len(p)*3 if typ=='E' else len(y)) for row in rows),'Gram shape')
        blocks.append((typ,mod,v,rows))
    # Constant, cosine and Gaussian modulations are characteristic functions of
    # delta_0, (delta_w+delta_-w)/2, and N(0,2*beta), respectively.
    # Each factor supplies an autocorrelation of scaled radial Fourier features
    # 1, exp(-s)*s^m for s=|k|^2/(4*p), or a^2/(a^2+|k|^2).
    # Schur multiplication preserves PSD; every modulation is one at coincidence.
    c0=sum(row[0]**2 for _,_,_,rows in blocks for row in rows)
    require(parse(z['c0'])==c0,'contact Gram coefficient')
    l5,h5=atan_bounds(5); l239,h239=atan_bounds(239)
    require(F(float.fromhex('0x1.921fb54442d18p+1')) < 16*l5-4*h239 and
            16*h5-4*l239 < F(float.fromhex('0x1.921fb54442d19p+1')), 'C++ binary pi enclosure')
    require(3<16*l5-4*h239 and 16*h5-4*l239<PI_HI,'Machin pi enclosure')
    integral=sum((b-a)*(x*(2*a+b)+y0*(a+2*b))/6 for a,b,x,y0 in zip(k,k[1:],h,h[1:]))
    c=alpha+c0+4*PI_HI*integral
    cube=32*PI_HI*c**3/81
    den=10**12
    ceil=lambda v: -(-v.numerator//v.denominator)
    fx=1
    while F(fx,den)**3<cube:fx*=2
    lo=0
    while fx-lo>1:
        mid=(lo+fx)//2
        if F(mid,den)**3>=cube:fx=mid
        else:lo=mid
    fmt=lambda i:f'{i//den}.{i%den:012d}'
    print('exact c0',c0,'exact upper objective',c,flush=True)
    print('objective ceiling',fmt(ceil(c*den)),'cube-comparison Fx ceiling',fmt(fx),flush=True)
    print('exact Gram factors',sum(len(rows) for _,_,_,rows in blocks),'blocks',len(blocks),flush=True)
    require(c <= F(1093741, 1000000), 'C exceeds 1.093741')
    require(cube <= F(fx, den)**3 and F(fx, den) <= F(1175401, 1000000),
            'Fx ceiling must enclose the cube and be at most 1.175401')
    cloud(blocks,p,y,16*l5-4*h239,16*h5-4*l239)
    if args.verify:
        data=[len(p),len(y),len(k),len(blocks)]
        def emit(v):
            require(max(abs(v.numerator),v.denominator)<2**53,'C++ exact integer range')
            data.extend([v.numerator,v.denominator])
        for v in [alpha,*p,*y,*k,*h]:emit(v)
        for kind,mod,v,rows in blocks:
            data.extend([kind,mod,len(rows)]);emit(v)
            for row in rows:
                for entry in row:emit(entry)
        subprocess.run([str(args.verify.resolve())],input=' '.join(map(str,data)),text=True,check=True)
        print('continuum certified C <=',fmt(ceil(c*den)),'Fx <=',fmt(fx),flush=True)


if __name__=='__main__': main()
