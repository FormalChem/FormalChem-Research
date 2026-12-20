"""Physical-distance damping of a marked Lane-Emden correlation; angular quadrature."""
from pathlib import Path
import json
import numpy as np
from scipy.special import roots_legendre
HERE=Path(__file__).resolve().parent

def data(n=140,order=48):
    z=json.loads((HERE.parent/'non_gram_obstruction/witness.json').read_text())
    a=np.array(z['base_marks'])/z['mark_denominator']
    outer=float(z['outer_radius']) if '/' not in str(z['outer_radius']) else float(__import__('fractions').Fraction(z['outer_radius']))
    r=(np.arange(n)+.5)*outer/n
    a=np.interp(r,(np.arange(len(a))+.5)*outer/len(a),a)
    f=a**3*4*np.pi*(r**2+(outer/n)**2/12)*outer/n
    a=a/f.sum()**(1/3); f=f/f.sum(); I=f@a
    rr=r[:,None];ss=r[None,:]
    m=f[:,None]*f[None,:]/2
    lo=abs(rr-ss);hi=rr+ss;g,w=roots_legendre(order)
    dist=(hi+lo)[:,:,None]/2+(hi-lo)[:,:,None]/2*g
    ce=(m/ (2*rr*ss)*(hi-lo)/2)[:,:,None]*w/I
    ca=(a[:,None]+a[None,:])[:,:,None]*dist*ce
    return a,dist,ce,ca

if __name__=='__main__':
    a,d,ce,ca=data()
    print('base',ce.sum(),ca.sum(),flush=True)
    for q in [.01,.03,.1,.3,.7,1.5,3,6,10]:
        for mode in ['gauss','sinc','sq','hole']:
            s=np.sinc(d*q/np.pi)
            h={'gauss':np.exp(-.5*(q*d)**2),'sinc':(1+s)/2,'sq':s*s,'hole':(0.218+s)/1.218}[mode]
            A=(ca*h).sum();E=(ce*h).sum()
            print(q,mode,E/A**(2/3),E,A)
