"""Independent floating holdout and refinement evaluator (not proof arithmetic)."""
from fractions import Fraction as F
import numpy as np
from numba import njit
from math import exp,expm1


def floats(seq):
    return np.array([float(F(q)) for q in seq])


def laguerre(degree):
    L = np.zeros((degree+1,degree+1))
    L[0,0] = 1
    for i in range(degree):
        L[i+1] = (2*i+1.5)*L[i]-i*(i+.5)*L[i-1]
        L[i+1,1:] -= L[i,:-1]
    return L


@njit
def radial(t,u,p,y,E,Y,alpha,L):
    # Generalized Probe 5A-0 radial sum, grouping pair coefficients
    # by total Laguerre degree. No pricing or whitening tensors are used.
    stride = (len(E)-1)//len(p)
    deg = 2*(stride-1)
    m,n = len(p),len(y)
    rates_g = np.empty(m*m+2*m)
    pol = np.zeros((len(rates_g),deg+1))
    idx = 0
    for i in range(m):
        for side in range(2):
            rates_g[idx] = p[i] if side==0 else p[i]*t*t
            for h in range(stride):
                ii = 1+stride*i+h
                val = E[ii,0] if side==0 else E[0,ii]
                for q in range(h+1):
                    pol[idx,q] += val*L[h,q]
            idx += 1
        for j in range(m):
            b = p[j]*t*t
            s = p[i]*b/(p[i]+b)
            rates_g[idx] = s
            for h in range(stride):
                for l in range(stride):
                    val = E[1+stride*i+h,1+stride*j+l]*(s/p[i])**h*(s/b)**l
                    for q in range(h+l+1):
                        pol[idx,q] += val*L[h+l,q]
            idx += 1
    for i in range(len(rates_g)):
        pol[i] *= (rates_g[i]/np.pi)**1.5

    # Split the divided difference only away from equality of the rates.
    f = np.zeros(2*n)
    rates = np.empty(2*n)
    near = np.empty((n*n,3))
    c = 0
    for i in range(n):
        rates[i],rates[n+i] = y[i],y[i]*t
        f[i] += y[i]**2*Y[i+1,0]
        f[n+i] += (y[i]*t)**2*Y[0,i+1]
        for j in range(n):
            b = y[j]*t
            w = Y[i+1,j+1]*(y[i]*b)**2/(y[i]+b)
            if abs(b-y[i])>1e-4*min(b,y[i]):
                f[i] += w/(b-y[i])
                f[n+j] -= w/(b-y[i])
            else:
                near[c,0],near[c,1],near[c,2] = min(y[i],b),abs(y[i]-b),w
                c += 1
    out = np.empty(len(u))
    for l in range(len(u)):
        r,g,z = u[l],0.,0.
        for i in range(len(rates_g)):
            x = rates_g[i]*r*r
            if x>110:
                continue  # diagnostic only, never used for an interval bound
            v = pol[i,deg]
            for q in range(deg-1,-1,-1):
                v = pol[i,q]+x*v
            g += v*exp(-x)
        for i in range(2*n):
            z += f[i]*exp(-rates[i]*r)
        for i in range(c):
            gap = near[i,1]
            z += near[i,2]*exp(-near[i,0]*r)*(r if gap==0 else -expm1(-gap*r)/gap)
        out[l] = t*t*(t*(1.-alpha*(1+t)*r)+2.*(r*g+z/(4*np.pi)))
    return out


def evaluate(z, ts, us, hats=True):
    p,y = floats(z['p']),floats(z['y'])
    a = float(F(z['alpha']))
    if hats:
        k,h = floats(z['knots']),floats(z['h'])
    stride = len(z['orders'])
    L = laguerre(2*stride-2)
    blocks = []
    for b in z['blocks']:
        V = np.array([floats(row) for row in b['factors']])+1j*np.array([floats(row) for row in b['imag']])
        blocks.append((b['kind'],b['mod'],float(F(b['parameter'])),V.conj().T@V))
    out = np.empty((len(ts),len(us)))
    for j,t in enumerate(ts):
        E = np.zeros((1+len(p)*stride,)*2)
        Y = np.zeros((1+len(y),)*2)
        for kind,mode,r,Q in blocks:
            f = np.exp(-r*np.log(t)**2) if mode.startswith('gau') else np.exp(1j*r*np.log(t))
            G = E if kind=='E' else Y
            G += (Q*f).real
        out[j] = radial(t,us,p,y,E,Y,a,L)
        if hats:
            out[j] -= np.interp(us,k,h,right=0.)+t**6*np.interp(t*us,k,h,right=0.)
    if not np.isfinite(out).all():
        raise ValueError('nonfinite radial evaluation')
    return out


def holdout(z):
    k = floats(z['knots'])
    result = []
    for shift,n,m in [(.3817,735,225),(.7291,843,231),(.15793,726,280),(.64381,879,311)]:
        ts = np.unique(np.r_[10.**np.linspace(-32+shift,-1.4,m), (np.arange(n)+shift)/n,
                             np.linspace(.19+shift/4000,.27,107),1-1.e-7*shift,1.])
        us = np.r_[0.,k[:-1]+shift*np.diff(k),np.geomspace(1024+shift,1.e6,39)]
        r = evaluate(z,ts,us)
        a,b = np.unravel_index(np.argmax(r),r.shape)
        result.append(dict(shape=list(r.shape),offset=shift,maximum=r[a,b],
                           positive_deficit=max(0.,r[a,b]),theta=ts[a],u=us[b]))
    return result
