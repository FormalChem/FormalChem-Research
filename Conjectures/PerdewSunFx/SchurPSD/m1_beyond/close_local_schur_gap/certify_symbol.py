"""Directed interval arithmetic for the limiting symbol of the saved binary weights.
Uniform intervals cover real omega by symmetry, a derivative bound, and a
bounded-variation estimate for the infinite tail. Label knots are rational.
"""
from fractions import Fraction as F
import numpy as np
from mpmath import iv
from profiles import dictionaries
import json

iv.dps=35

def exact(x):
    return iv.mpf(x.numerator)/x.denominator

def verify(w,kw):
    di,off=dictionaries(kw['rich'])
    h=F.from_float(kw['ds'])
    assert h>0 and F(5)%h==0 and np.all(w>=0)
    mass=[sum(map(F.from_float,row),F(0)) for row in w[len(di):].reshape(-1,len(off))]
    assert h*(len(mass)-1)==5
    D=exact(sum(map(F.from_float,w[:len(di)]),F(0)))
    m=list(map(exact,mass))
    step=exact(h)
    a=iv.mpf(-7)/2
    decay=[iv.exp(a*step*i) for i in range(len(m))]
    slope=[(y-x)/step for x,y in zip(m,m[1:])]
    jumps=[slope[0]]+[y-x for x,y in zip(slope,slope[1:])]+[-slope[-1]]
    coeff=[u*v for u,v in zip(decay,jumps)]
    end=m[-1]*decay[-1]
    L=iv.mpf(0); V=end
    for i,(x,y) in enumerate(zip(m,m[1:])):
        maximum=exact(max(mass[i],mass[i+1]))
        L+=2*step*(i+1)*step*decay[i]*maximum
        V+=decay[i]*(abs(y-x)-a*step*maximum)
    cutoff=80
    while not (2*D-2*V/cutoff>iv.mpf(1)/100):
        cutoff+=20
    mesh=10
    while L/(2*mesh)>iv.mpf(1)/100: mesh*=2
    low=iv.mpf(2)
    for j in range(cutoff*mesh+1):
        omega=iv.mpf(j)/mesh
        t=omega*step
        rotate=iv.mpc(iv.cos(t),iv.sin(t))
        poly=iv.mpc(0)
        for c in reversed(coeff): poly=poly*rotate+c
        z=iv.mpc(a,omega)
        endpoint=end*iv.mpc(iv.cos(5*omega),iv.sin(5*omega))-m[0]
        sym=2*D+2*(endpoint/z+poly/(z*z)).real
        if sym.a<low.a: low=sym.a
    interior=low-L/(2*mesh)
    tail=2*D-2*V/cutoff
    assert interior>0 and tail>0
    print('omega_cutoff',cutoff,'mesh',F(1,mesh),'compact_symbol_lower',interior.a,'tail_symbol_lower',tail.a)
if __name__=='__main__':
    d=np.load('before_after.npz')
    for key in ('before','after'):
        print(key,flush=True)
        verify(d[key],json.loads(str(d['kw'])))
