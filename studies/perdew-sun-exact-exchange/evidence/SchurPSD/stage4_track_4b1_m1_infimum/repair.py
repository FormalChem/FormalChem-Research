"""Rationalize PSD factors, repair on dense meshes, then audit on offset holdout."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from search import ARCHIVE, WORK, lag, modulation, vals, rational, save_json, hat_cost


def qs(q):
    return f'{q.numerator}/{q.denominator}'


def pack(tag):
    z = json.loads(ARCHIVE.read_text())
    data = np.load(WORK/(tag+'.npz'))
    k, X = data['k'], data['X']
    z['knots'] = [rational(v,32) for v in k]
    z['alpha'] = rational(X[0], 43)
    z['h'] = [rational(max(v,0),48) for v in X[1:len(k)]]+['0/1']
    groups = {}

    def put(kind, name, row):
        if (kind,name) not in groups:
            groups[kind,name] = dict(kind=kind, mod=name, parameter=qs(F(0 if name=='base' else name[3:])),
                                     factors=[])
        block = groups[kind,name]
        block['factors'].append([rational(x,39) for x in row.real])
        if tag=='extended':
            block.setdefault('imag', []).append([rational(x,39) for x in row.imag])

    for b, mult in zip(z['blocks'], X[len(k):]):
        if mult > 1e-15:
            for row in b['factors']:
                put(b['kind'], b['mod'], vals(row)*np.sqrt(mult))
    for w, v, j in zip(data['w'], data['v'], data['ids']):
        if w > 1e-15:
            om = data['omega'][j]
            put('E', 'base' if not om else 'cos'+str(om), data['W']@v*np.sqrt(w))
    # Pricing may drive the archived Yukawa scale to zero. A separate rank-one
    # base row of the slowest rate supplies a strictly negative Delta tail.
    if not any(kind=='Y' for kind,name in groups):
        z['y'] = z['y'][:1]
        put('Y','base',np.array([2.**-12,-2.**-13]))
    z['blocks'] = list(groups.values())
    z['c0'] = qs(sum(F(row[0])**2 for b in z['blocks'] for row in b['factors']+b.get('imag', [])))
    return z


def residual(z, ts, us):
    # Independent of the pricing tensor and whitening. Group polynomial coefficients
    # by total degree, evaluate Yukawa divided differences without cancellation.
    p,y,k,h = (vals(z[s]) for s in ('p','y','knots','h'))
    a = float(F(z['alpha']))
    blocks = []
    for b in z['blocks']:
        V = np.array(list(map(vals, b['factors'])),complex)
        if 'imag' in b:
            V += 1j*np.array(list(map(vals,b['imag'])))
        blocks.append((b['kind'], b['mod'], V.conj().T@V))
    u = us[:,None]
    U = u*u
    out = []
    for t in ts:
        E = np.zeros((1+3*len(p),)*2)
        Y = np.zeros((1+len(y),)*2)
        for kind, name, gram in blocks:
            mat = E if kind=='E' else Y
            mod = np.exp(1j*float(name[3:])*np.log(t)) if name.startswith('cos') else modulation(name,t)
            mat += (gram*mod).real
        q = p*t*t
        V = np.zeros(len(us))
        for v, m0 in [(p,E[:,0]),(q,E[0,:])]:
            x = U*v
            V += (np.exp(-x)*(v/np.pi)**1.5*sum(lag(i,x)*m0[i+1::3] for i in range(3))).sum(axis=1)
        s = p[:,None]*q/(p[:,None]+q)
        x = U*s.ravel()
        poly = np.zeros_like(x)
        for n in range(5):
            c = sum(E[1+i::3,1+n-i::3]*(s/p[:,None])**i*(s/q)**(n-i)
                    for i in range(max(0,n-2), min(n,2)+1))
            poly += lag(n,x)*c.ravel()
        V += (poly*np.exp(-x))@((s.ravel()/np.pi)**1.5)
        A,B = y[:,None],y*t
        Z = np.exp(-u*y)@(y*y*Y[1:,0])+np.exp(-u*B)@(B*B*Y[0,1:])
        d = abs(A-B).ravel()
        diff = np.divide(-np.expm1(-u*d),d,where=d>0,out=np.broadcast_to(u,(len(us),d.size)).copy())
        Z += (diff*np.exp(-u*np.minimum(A,B).ravel()))@(Y[1:,1:]*(A*B)**2/(A+B)).ravel()
        out.append(t*t*(t*(1-a*(1+t)*us)+2*(us*V+Z/(4*np.pi)))
                   -np.interp(us,k,h,right=0)-t**6*np.interp(t*us,k,h,right=0))
    return np.array(out)


def peak(r,t,u):
    i,j = np.unravel_index(np.argmax(r),r.shape)
    return dict(mesh=list(r.shape), signed_max=r[i,j], positive_deficit=max(0.,r[i,j]), theta=t[i], u=u[j])


def repair(tag):
    z = pack(tag)
    k,h = vals(z['knots']),vals(z['h'])
    t = np.unique(np.r_[np.geomspace(1.e-11,.003,99), np.geomspace(.003,.042,120),
                        np.linspace(.042,.13,241), np.linspace(.13,.30,315),
                        np.linspace(.302,1.,433), .99997, .9999])
    mesh = (k[:-1,None]+np.arange(8)/8*np.diff(k)[:,None]).ravel()
    u = np.r_[mesh, k[-1]]
    r = residual(z,t,u)
    old = peak(r,t,u)
    print('repair',old,flush=True)
    # A segment lift bounds the deficits at all its sampled points.
    mx = np.maximum(0, r.max(axis=0))
    lifts = np.maximum(mx[:-1], mx[1:]).reshape(-1,8).max(axis=1)
    add = np.maximum(np.r_[0,lifts],np.r_[lifts,0])*1.22
    # Small positive floors for small theta, and slack for interval interpolation.
    add += 2.e-12*np.clip((96-k)/32,0,1)
    add += 1.8e-5*np.clip((.15-k)/.10,0,1)+1.6e-6*np.clip((.63-k)/.35,0,1)
    add += 2.2e-7*np.clip((1.85-k)/.45,0,1)
    add[-1] = 0.
    delta = 4.e-6
    z['h'] = [rational(x,48) for x in h+add]
    z['alpha'] = rational(F(z['alpha'])+F(str(delta)),43)
    ts = np.unique(np.r_[np.geomspace(2.32e-10,.007,99),np.geomspace(.0071,.03731,73),
                         np.linspace(.03761,.12631,163),np.linspace(.12583,.99978,451),
                         np.linspace(.195731,.243761,95),.99999937,1.])
    us = np.r_[0, (k[:-1,None]+(np.arange(5)+.3827)/5*np.diff(k)[:,None]).ravel(),
               np.geomspace(96.91,1.e5,21)]
    R = residual(z,ts,us)
    before = R+np.interp(us,k,add,right=0)+ts[:,None]**6*np.interp(ts[:,None]*us,k,add,right=0)
    before += delta*ts[:,None]**3*(1+ts[:,None])*us
    audit = dict(repair_mesh=old, independent_before_repair_approx=peak(before,ts,us),
                 independent_after_repair=peak(R,ts,us), hat_cost_increment=add[:-1]@hat_cost(k),
                 alpha_increment=delta)
    print(audit,flush=True)
    save_json(WORK/(tag+'_holdout.json'),audit)
    save_json(tag+'.json',z)


if __name__=='__main__':
    repair(sys.argv[1])
