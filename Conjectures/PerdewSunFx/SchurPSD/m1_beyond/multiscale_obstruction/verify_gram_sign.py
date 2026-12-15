"""Exact rational geometry and outward arithmetic for a negative signed-Gram slice."""
from fractions import Fraction as F
from pathlib import Path
import argparse
import numpy as np
from mpmath import iv
HERE=Path(__file__).resolve().parent
iv.dps=40

def rat(z):return F(float(z))
def ivq(z):return iv.mpf(z.numerator)/z.denominator

def balls(r,a,b):
    # Overlap / pi, exact at every branch including a zero-radius ball.
    if r>=a+b:return F(0)
    if r<=abs(a-b):return 4*min(a,b)**3/3
    return (a+b-r)**2*(r*r+2*r*(a+b)-3*(a-b)**2)/(12*r)

def check(tag):
    d=np.load(HERE/(tag+'.npz'));v=np.load(HERE/(tag+'_validation.npz'))
    ratio=rat(d['ratio']);n=int(d['n']);leak=int(d['leak'])
    rb=list(map(rat,d['rb']));ab=[ratio**i for i in range(n)]
    m=int(round(np.log(float(v['theta']))/np.log(float(ratio))))
    r=rat(v['radius'])
    mass=[a**3*(rb[i+1]**3-rb[i]**3) for i,a in enumerate(ab)]
    normal=sum(mass)
    weights=list(map(rat,d['weight']));V=[[rat(x) for x in row] for row in d['ray']]
    src=[]
    for i in range(n):
        cells=[(i,i+1)]
        if leak<0:
            for j in (int(.55*i),min(n-1,int(1.65*i)+2),max(0,i-1),min(n-1,i+1)):
                if (j,j+1) not in cells:cells.append((j,j+1))
            cells.append((0,max(2,n//5)))
        else:
            for k in [1,-1,3,-3][:leak]:
                if 0<=i+k<n:cells.append((i+k,i+k+1))
        src.extend((i,rb[a],rb[b]) for a,b in cells)
    assert len(src)==len(V[0]) and all(w>0 for w in weights)
    grouped=[F(0)]*n
    for h,(i,a,b) in enumerate(src):
        rr=r/ab[i]
        for j,(ii,c,e) in enumerate(src[h:],h):
            if ii!=i+m:continue
            geom=balls(rr,b,e)-balls(rr,b,c)-balls(rr,a,e)+balls(rr,a,c)
            if not geom:continue
            coef=sum(w*vec[h]*vec[j] for w,vec in zip(weights,V))
            grouped[i]+=coef*geom*ab[i]/ab[ii]**3/((b**3-a**3)*(e**3-c**3))*(F(1,2) if h==j else 1)
    total=sum((ivq(vv)*iv.sqrt(ivq(mass[i]*mass[i+m])) for i,vv in enumerate(grouped[:n-m])),iv.mpf(0))
    val=9*total/(16*iv.pi*ivq(normal))
    assert val.b<0
    print(tag,'m',m,'r_exact',r,'radius',float(r),'unscaled_physical_density',val)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('tag');check(ap.parse_args().tag)
