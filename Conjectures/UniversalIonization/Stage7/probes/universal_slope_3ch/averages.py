"""Exact quartic Coulomb average for rational rotational invariants via shell integration."""
from pathlib import Path
import json
from sympy import Rational, Symbol, expand, integrate

q=Symbol('q',positive=True)
def one_side(R,T,d,z2,zpar,source,target):
    """E_{u around x, v around z} |u|^4/|u-v|.
    R,T radii, d=|x-z|, z2=|z|^2, zpar=z dot (x-z)/d (unused if d=0).
    source/target each 'ball' or 'sphere'."""
    R,T,d,z2,zpar=map(Rational,(R,T,d,z2,zpar))
    if min(R,T)<=0 or d<0 or z2<0 or (d and z2<zpar**2):
        raise ValueError('invalid invariants')
    if {source,target}-{'ball','sphere'}: raise ValueError('unknown distribution')
    def potential(q,inside):
        if not inside: return 1/q
        if target=='sphere': return 1/T
        return (3*T**2-q**2)/(2*T**3)
    if d==0 and source=='sphere':
        return (z2**2+R**4+Rational(10,3)*z2*R**2)*potential(R,R<=T)
    lo=max(0,d-R) if source=='ball' else abs(d-R)
    hi=d+R
    cuts=sorted({lo,hi,*[u for u in (T,R-d) if lo<u<hi]})
    # At radius q about z, azimuth average of |z+q*omega|^4 is A+B*t+C*t^2.
    A=(z2+q**2)**2+2*q**2*(z2-zpar**2)
    B=4*q*zpar*(z2+q**2)
    C=q**2*(6*zpar**2-2*z2)
    result=0
    for a,b in zip(cuts,cuts[1:]):
        mid=(a+b)/2
        if d==0 or (source=='ball' and mid<R-d):
            density=3*q**2/R**3*(z2**2+q**4+Rational(10,3)*z2*q**2)
        else:
            t=(q**2+d**2-R**2)/(2*q*d)
            if source=='sphere':
                density=q/(2*R*d)*(A+B*t+C*t**2)
            else:
                density=3*q**2/(2*R**3)*(A*(1-t)+B*(1-t**2)/2+C*(1-t**3)/3)
        result+=integrate(expand(density*potential(q,mid<T)),(q,a,b))
    return result

def pair(R,T,d,z2,zpar,source,target):
    R,T,d,z2,zpar=map(Rational,(R,T,d,z2,zpar))
    x2=z2+2*d*zpar+d*d
    return (one_side(R,T,d,z2,zpar,source,target)+
            one_side(T,R,d,x2,-zpar-d,target,source))

if __name__=='__main__':
    samples={}
    for obj in ('ball','sphere'):
        for d in (0,1,2,3):
            samples[f'{obj}_r1_z0_d{d}']=str(pair(1,1,d,0,0,obj,obj))
    assert samples['sphere_r1_z0_d0']=='2'
    assert samples['ball_r1_z0_d0']==str(Rational(20,21)) # 3 int_0^1 q^6(3-q^2)dq
    Path('averages.json').write_text(json.dumps(samples,indent=2)+'\n')
    print(samples)
