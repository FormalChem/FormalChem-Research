"""Rigorous low-frequency exclusion and an independent high-frequency restriction.

Translating a normalized long log-frequency window carrying exp(i*omega*x) to
minus infinity freezes phat_s at its total mass. Then taking window length to
infinity gives the limiting Fourier multiplier. Finite shift support justifies
both limits by dominated convergence. A negative multiplier excludes H with
v0=0 and tests supported below ANY positive k0. One of the real and imaginary
parts also has negative energy. A nonzero limit convolution there also prevents
compactness of the off-diagonal operator on (0,Kcut) in log coordinates:
translates of a fixed compactly supported function are weakly null and retain
nonzero image norms whenever its limit-convolution image is nonzero.

The additional tail bound uses the full directed row sum, hence in particular
bounds the restriction to k>=cut. It does not assert positivity across the
boundary of that restriction.
"""
from fractions import Fraction as F
from mpmath import iv
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
iv.dps=38

def q(x):
    a=F(x);return iv.mpf(a.numerator)/a.denominator


def run(tag,omega):
    z=np.load(HERE/(tag+'.npz'))
    h=q(float(z['h']));x=z['x']; w=q(omega);n=int(z['nb'])
    assert np.all(x>=0)
    # The reconstructed shell radii and widths are the exact binary values in the output archive.
    mass=[sum((q(float(v)) for v in row),q(0)) for row in x[:-1].reshape(n+1,-1)]
    stab=q(float(x[-1]));m=mass[0]+stab;cap=mass[0]
    for j,wt in enumerate(mass[1:]):
        if bool(z.get('cubic',False)):
            half=w*h/2
            scale=iv.exp(-j*h/2)
            m+=wt*scale*iv.cos(w*j*h)*(iv.sin(half)/half)**4
            cap+=wt*scale
        else:
            t=q('3.5')
            def primitive(s):return iv.exp(-t*s)*(-t*iv.cos(w*s)+w*iv.sin(w*s))/(t*t+w*w)
            scale=iv.exp(3*(j+q('0.5'))*h)
            m+=wt*scale*(primitive((j+1)*h)-primitive(j*h))/h
            cap+=wt*scale*(iv.exp(-t*j*h)-iv.exp(-t*(j+1)*h))/(t*h)
    print(tag,'omega',omega,'zero_frequency_symbol',2*m,flush=True)
    assert m.b<0
    # Every Gaussian row, including incoming and diagonal terms, is <=2 cap exp(-beta*k^2).
    sm=q(float(np.min(z['sigma'])));S=(n+int(bool(z.get('cubic',False))))*h
    beta=sm**2*iv.exp(-2*S)/2
    rate=q(6);K=q(10**6)
    # k>=K>=a: exp(-beta*k^2)<=10!/(beta*k^2)^10 and (a^2+k^2)^2<=4 k^4.
    # Ratio of all possible negative rows to the positive diagonal stabilizer is <= const/k^16.
    ratio=4*cap*3628800/(stab*rate**4*beta**10*K**16)
    assert K>rate and ratio.b<1
    print('high_frequency_row_ratio_upper',ratio.b,'for_k_above',1000000,flush=True)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('tag');p.add_argument('omega')
    a=p.parse_args();run(a.tag,a.omega)
