"""Rational radial shell evaluation using polynomial summation on each
coarse half-cell, with a strictly positive Fourier diagonal. Follows the
marked-square construction in m1_beyond/non_gram_obstruction/verify.py.
Uniform marks on each shell; no log jitter needed. For i<j, theta=b_j/b_i,
f_i=G_t*(b_i^3 1_{shell i}), p_theta(u)+=c*b_i/b_j^3 (f_i*f_j)(u/b_i).
Use half of this weight at i=j. Repeated equal marks are allowed; every
unordered equal-mark contribution is collected into the diagonal. Add
w*P to p_1, P(r)=1/(pi^2(1+r^2)^2), Fourier multiplier exp(-k).
K_omega is c T_omega^* T_omega+2w exp(-k), with
T psi(q)=sum_i b_i^(-1-i omega) fhat_i(q) psi(q/b_i).
Contact completion costs at most M(0), including every character.
The Poisson term proves strict positivity at each k; the global infimum
of H is zero by unit vectors escaping to k=infinity. Low-symbol formula
S= c abs(sum_i m_i sqrt(b_i) exp(i omega log b_i))^2+2w >= 2w.
"""
import json,sys,math
from fractions import Fraction as F
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'m1_beyond/non_gram_obstruction'))
from verify import pi_range,decimal
def integral(v,n):
    # sum a degree <=10 polynomial on 0,...,n-1 from its forward differences
    tot=0
    for i in range(len(v)):
        tot+=math.comb(n,i+1)*v[0]
        v=[b-a for a,b in zip(v,v[1:])]
    return tot
def moments(a,r):
    # 2r subcells per coarse cell. The lth interpolation segment has
    # z_j=(4r-b)a_l+b a_(l+1), b=2j+1-2r-4rl.
    s=i=m=d=0;n=len(a)
    for l in range(-1,n):
        p=a[max(0,l)];q=a[l+1] if l+1<n else -a[-1]
        begin=max(0,(2*l+1)*r);count=r if l in (-1,n-1) else 2*r
        v=[];b0=s
        for j in range(begin,begin+12):
            b=2*j+1-2*r-4*r*l;z=(4*r-b)*p+b*q
            vol=(j+1)**3-j**3;t=z**3
            # s(j) is degree 6 on a segment. Hence this increment has degree <=10.
            dd=t*(5*(b0-t*j**3)*(2*j+1)+2*t*((j+1)**5-j**5))
            b0+=t*vol
            v.append((t*vol,t*z*vol,t*t*vol,dd))
        ds,di,dm,dd=(integral(list(col),count) for col in zip(*v))
        s+=ds;i+=di;m+=dm;d+=dd
    return s,i,m,d
def cube(x,up=False):
    f=10**27
    lo=0;hi=2*f
    while hi-lo>1:
        k=(hi+lo)//2
        if k**3*x.denominator<=x.numerator*f**3:lo=k
        else:hi=k
    return F(hi if up else lo,f)
def main():
    rel='../m1_beyond/non_gram_obstruction/witness.json'
    cfg=json.load(open(here/rel))
    a=cfg['base_marks'];p0,p1=pi_range()
    assert a[-1]>0 and all(x>=y for x,y in zip(a,a[1:]))
    out=[]
    for r in [128,2048,2**20]:
        n=2*r*len(a);den=cfg['mark_denominator']*4*r
        h=F(cfg['outer_radius'])/n
        s,i,m,d=moments(a,r)
        S=4*h**3*s/(3*den**3);I=4*h**3*i/(3*den**4)
        M=4*h**3*m/(3*den**6);D=16*h**5*d/(30*den**6)
        # S,I,M omit pi and D omits pi^2. Unit mass marks b=a/(pi S)^(1/3).
        # c=(1-eps)/J, J=pi I/(pi S)^(4/3). Heat loss <=4pi t ||rho||_2^2.
        t=F('1e-23');eps=F('1e-20');w=F('1e-22')
        assert D>4*t*M and 0<2*w<eps
        lo=(1-eps)*cube(p0*(D-4*t*M)**3/(S*S*I**3))+2*w/p1
        hi=(1-eps)*cube(p1*D**3/(S*S*I**3),True)+2*w/p0
        row=dict(shells=n,refinement=2*r,E_lower=decimal(lo,24),E_upper=decimal(hi,24,True),
                 A=decimal(1-eps+2*w,24),M_upper=decimal(1-eps+2*w/p0**2,24,True))
        out.append(row);print(row,flush=True)
    data=dict(input=rel,interpolation='same integer marks as verify.py',heat_time=str(t),slack=str(eps),poisson_weight=str(w),
              H_spectrum_infimum=0,uniform_gap=False,symbol_lower=str(2*w),rows=out)
    Path('lower.json').write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':main()
