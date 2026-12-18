"""Upper bound for one specified finite shell dictionary, using necessary PSD tests.

At a fixed orbit k_i = r^(-i-phase), testing on shrinking disjoint equal-width
log intervals with constant log-amplitudes v_i and taking the limit gives
2 sum_j theta_j^(7/2) sum_i v_i v_(i+j) phat_j(k_i) >= 0.
The zero-frequency symbol is tested by translating these vectors to -infinity
and taking long plane-wave windows, giving 2 sum_j theta_j^(7/2) mass_j T_j(z)>=0.
Only necessity is used. If E_i + all prices <= a A_i + sum_r b_r M_i(r)
on every column, then E<=a+sum b_r for every globally feasible combination.
All rows below can be multiplied only by nonnegative scalar weights.
"""
import argparse
import json
from pathlib import Path
from fractions import Fraction as F
import mpmath as mp

HERE=Path(__file__).resolve().parent


def generate():
    import numpy as np
    from primal import Dictionary
    from barrier import Fiber
    d=Dictionary(.84,11,.1,[.08],8)
    z=np.load(HERE/'restricted.npz')
    tau=float(z['tau']);p=z['x'];x=p/d.scale
    r=np.arange(0,2.65,.009); M=d.M(r)
    # Ignore inactive multiplier values. Any omitted rows are harmless after explicit price repair.
    y=tau/np.maximum(1-M@p,1e-16)
    co=np.cos(np.linspace(0,np.pi,240))
    sy=tau/(d.constant(np.linspace(0,np.pi,240))@p)
    a=tau/max(1-d.A@p,1e-16)
    out={'ratio':'0.84','marks':11,'shell_centres':[str(F(i,10)) for i in range(22)],
         'sigma':'0.08','exp_rate':8,'marginal':str(a),
         'majorant':[[str(F(9*i,1000)),str(v)] for i,v in enumerate(y) if v>2e-7],
         'symbol':[[str(co[i]),str(v)] for i,v in enumerate(sy) if v>2e-7], 'fibers':[]}
    for phase in [0.,.5]:
        f=Fiber(d,phase,-35)
        e,V=np.linalg.eigh(f.mat(x))
        # Absorb both sqrt(multiplier) and numerical congruence into the exact test-vector coefficients.
        vectors=(V[:,tau/e>2e-7].T * (tau/e[tau/e>2e-7])[:,None]**.5)*(1+(f.k/8)**2)
        out['fibers'].append({'phase':str(phase),'first':-35,'vectors':[[format(v,'.13g') for v in vec] for vec in vectors]})
    (HERE/'restricted_upper.json').write_text(json.dumps(out,separators=(',',':'))+'\n')


def verify():
    z=json.loads((HERE/'restricted_upper.json').read_text());mp.iv.dps=45
    iv=mp.iv
    def q(v):
        a=F(v);return iv.mpf(a.numerator)/a.denominator
    ratio=q(z['ratio']); n=z['marks']; t=[ratio**j for j in range(n)];s=q(z['sigma'])
    rr=[q(v) for v in z['shell_centres']]; a=q(z['exp_rate']);A0=q(z['marginal']);pi=iv.pi
    if not (A0>=0): raise ValueError('marginal multiplier')
    def erf_upper(R):
        if R==0:return iv.sqrt(2/pi)/s
        X=R/(s*iv.sqrt(2));Z=X**2
        if X>6:return 1/R
        term=q(1);total=term
        for k in range(1,181):
            term*=-Z*(2*k-1)/(k*(2*k+1)); total+=term
        # Remainder of alternating decreasing tail after its positive term is nonpositive.
        return 2*X/(iv.sqrt(pi)*R)*total
    def spatial(u,R):
        v=u*R/s**2
        shell=q(1) if v==0 else -iv.expm1(-2*v)/(2*v)
        return (2*pi*s**2)**(-q('3/2'))*iv.exp(-((u-R)/s)**2/2)*shell
    energy=[erf_upper(R) for R in rr]
    maj=[(q(r),q(b)) for r,b in z['majorant']]
    sym=[(q(c),q(v)) for c,v in z['symbol']]
    for r,b in maj:
        if not (r>=0 and b>=0): raise ValueError('majorant multiplier')
    for c,b in sym:
        if not (c>=-1 and c<=1 and b>=0):raise ValueError('symbol multiplier')
    symbol=[q(0) for _ in t]
    for c,b in sym:
        v,w=q(1),c
        for j in range(n):
            symbol[j]+=2*t[j]**q('7/2')*b*v
            v,w=w,2*c*w-v
    fibers=[]
    for item in z['fibers']:
        v=[[F(val) for val in row] for row in item['vectors']]
        m=len(v[0]); ks=[ratio**(-i-item['first']-q(item['phase'])) for i in range(m)]
        w=[[q(sum((vec[i]*vec[i+j] for vec in v),F(0))) for i in range(m-j)] for j in range(n)]
        fibers.append((ks,w))
    maxrepair=q(0)
    for j,th in enumerate(t):
        for h,R in enumerate(rr):
            Y=symbol[j]
            for ks,w in fibers:
                term=q(0)
                for k,v in zip(ks,w[j]):
                    sinc=1 if R==0 else iv.sin(k*R)/(k*R)
                    term+=v*iv.exp(-(k*s)**2/2)*sinc
                Y+=2*th**q('7/2')*term
            P=sum((b*(spatial(r,R)+th**4*spatial(r/th,R)) for r,b in maj),q(0))
            A=th**3*(1+th)
            repair=(th**3*energy[h]+Y-P)/A-A0
            if repair.b>maxrepair:maxrepair=repair.b
    Y=symbol[0]
    for ks,w in fibers:Y+=2*sum((v*(a**2/(a**2+k**2))**2 for k,v in zip(ks,w[0])),q(0))
    P=sum((b*a**3/(4*pi)*iv.exp(-a*r) for r,b in maj),q(0))
    repair=(a/2+Y-P)/2-A0
    if repair.b>maxrepair:maxrepair=repair.b
    upper=A0+maxrepair+sum((b for _,b in maj),q(0))
    print('dictionary',n,len(rr),'normalized exp columns',1,'M rows',len(maj),
          'symbol rows',len(sym),'PSD directions',sum(len(d['vectors']) for d in z['fibers']))
    print('repair',maxrepair,'upper',upper)
    if not upper<q('1.09243721447'):raise ValueError('target not excluded for this dictionary')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--generate',action='store_true')
    if p.parse_args().generate:generate()
    verify()
