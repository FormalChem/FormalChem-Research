"""Arb audit independent of interval C++, including the original probe before rounding."""
from bisect import bisect_right
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from flint import arb, acb, acb_mat, arb_mat, ctx


def Q(q):
    return arb(str(F(q)))


def phase(mode,t):
    if mode=='base':
        return acb(1)
    r = Q(mode[3:])
    if mode.startswith('gau'):
        return acb((-r*t.log()**2).exp())
    return acb(0,r*t.log()).exp()


def matrices(z,t):
    size = 1+len(z['p'])*len(z['orders'])
    n = 1+len(z['y'])
    E,Y = arb_mat(size,size),arb_mat(n,n)
    for b in z['blocks']:
        V = acb_mat([[acb(Q(x),Q(y)) for x,y in zip(r,i,strict=True)]
                     for r,i in zip(b['factors'],b['imag'],strict=True)])
        G = (V.conjugate().transpose()*V*phase(b['mod'],t)).real
        if b['kind']=='E':
            E += G
        else:
            Y += G
    return E,Y


def original_probe(t):
    # Use the original binary64 coordinates as exact dyadics. In particular
    # the non-dyadic square-root rescaling of a ray is unnecessary: form
    # w*(W v)^* (W v) and only then add the archive and the other rays.
    ar = json.loads(Path('../stage3_track_b2_lean_cert/fine_12_13_trim.json').read_text())
    root = Path('../stage5_probe_5a0_m1_clarabel')
    z = np.load(root/'polished_lift.npz')
    ref = np.load(root/'polished_refined.npz')
    base = len(z['original_k'])
    order = 4
    E = arb_mat(1+5*len(ar['p']),1+5*len(ar['p']))
    Y = arb_mat(1+len(ar['y']),1+len(ar['y']))
    idx = [0]+[1+5*j+i for j in range(len(ar['p'])) for i in range(3)]
    def add(i,gram):
        nonlocal E,Y
        if i==0:
            for l,a in enumerate(idx):
                for m,b in enumerate(idx):
                    E[a,b] += gram[l,m]
        elif i==1:
            E += gram
        else:
            Y += gram
    for b,w in zip(ar['blocks'],z['X'][base:],strict=True):
        V = arb_mat([[Q(x) for x in row] for row in b['factors']])
        add(0 if b['kind']=='E' else 2,V.transpose()*V*(Q(w)*phase(b['mod'],t).real))
    for i,s in enumerate('012'):
        W = acb_mat(z['W'+s].tolist())
        for v,w,j in zip(z['v'+s],z['w'+s],z['ids'+s],strict=True):
            V = W*acb_mat([[complex(a)] for a in v])
            q = V.conjugate()*V.transpose()
            add(i,(q*(Q(w)*phase('cos'+str(z['omega'][j]),t))).real)
    ar.update(alpha=str(F(float(ref['alpha']))),orders=list(range(order+1)),
              knots=[str(F(a)) for a in ref['k']],h=[str(F(a)) for a in ref['h']])
    return ar,E,Y


def laguerre(z,d):
    a = [arb(1),Q('3/2')-z]
    for j in range(1,d):
        a.append((2*j+Q('3/2')-z)*a[-1]-j*(j+Q('1/2'))*a[-2])
    return a


def residual(z,theta,r,E,Y):
    k,h = [list(map(F,z[q])) for q in ('knots','h')]
    def hat(x):
        if x>=k[-1]:
            return arb(0)
        j = bisect_right(k,x)-1
        return Q(h[j]+(h[j+1]-h[j])*(x-k[j])/(k[j+1]-k[j]))
    t,u = Q(theta),Q(r)
    p,y = [[Q(a) for a in z[key]] for key in ('p','y')]
    d = len(z['orders'])
    pi = arb.pi()
    def scalar(s):
        x = s*u*u
        b = s/pi
        return b*b.sqrt()*(-x).exp(),laguerre(x,2*d-2)
    g = arb(0)
    for i,a in enumerate(p):
        A = 1+i*d
        for b,l in [(a,0),(a*t*t,1)]:
            w,P = scalar(b)
            g += w*sum(P[j]*(E[0,A+j] if l else E[A+j,0]) for j in range(d))
        for j,q in enumerate(p):
            b = q*t*t
            s = a*b/(a+b)
            w,P = scalar(s)
            g += w*sum(E[A+l,1+j*d+m]*(s/a)**l*(s/b)**m*P[l+m] for l in range(d) for m in range(d))
    v = arb(0)
    for i,a in enumerate(y):
        b = a*t
        v += Y[i+1,0]*a*a*(-a*u).exp()+Y[0,i+1]*b*b*(-b*u).exp()
        for j,q in enumerate(y):
            b = q*t
            # The nine specified corners have b<a, proved in Arb.
            if not b<a:
                raise ArithmeticError('extreme corner')
            dv = ((-b*u).exp()-(-a*u).exp())/(a-b)
            v += Y[i+1,j+1]*(a*b)**2/(a+b)*dv
    return t*t*(t*(1-Q(z['alpha'])*(1+t)*u)+2*(u*g+v/(4*pi)))-hat(r)-t**6*hat(theta*r)


def audit(z):
    with ctx.workprec(192):
        theta = F('1e-30')
        old,E,Y = original_probe(Q(theta))
        bad = residual(old,theta,1024,E,Y)
        if not (bad>0 and bad.is_finite()):
            raise ArithmeticError('expected positive probe residual')
        out = []
        for n in [30,18,10]:
            theta = F(1,10**n)
            E,Y = matrices(z,Q(theta))
            for u in [128,1024,4096]:
                val = residual(z,theta,u,E,Y)
                if not (val<0 and val.is_finite()):
                    raise ArithmeticError((theta,u,val))
                out.append(dict(theta='1e-'+str(n),u=u,residual=val.str(48)))
        print('Arb 192 bits, negative corners',len(out),'original probe',bad.str(57),flush=True)
        return dict(bits=192,corners=out,original_probe=dict(theta='1e-30',u=1024,residual=bad.str(57)))
