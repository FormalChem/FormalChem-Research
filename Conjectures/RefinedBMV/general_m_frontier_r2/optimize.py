"""Analytic-gradient optimization at fixed spectra, with independent log-domain L inputs."""
import argparse
from math import factorial
import json
import numpy as np
from scipy.optimize import minimize

from continuous import coefficient_blocks
from search import matrix, spectrum, pack


def optimize(d,m,field,case,k,maxiter):
    seed = [70321,d,m,int(field),('Hermitian','PSD','L').index(case),k]
    rng = np.random.default_rng(seed)
    h = spectrum(rng,d,k%8,(.1,5,20,50)[k%4])
    family = ('fourier','top_compression','graded','rank_one_or_two','dense',
              'sparse','singular','one_cycle')[k%8]
    b0 = matrix(rng,h,family,field,case!='Hermitian')
    ev,u = np.linalg.eigh(b0)
    if case == 'PSD':
        keep = ev>1e-11
        start = u[:,keep]*np.sqrt(ev[keep])
    elif case == 'L':
        start = (u*np.log(np.maximum(ev,1e-8)))@u.conj().T
    else:
        start = b0
    if not field:
        start = start.real
    shape = start.shape
    def vec(v):
        return np.concatenate([v.real.ravel(),v.imag.ravel()]) if field else v.real.ravel()
    def unpack(v):
        p = np.prod(shape)
        return (v[:p]+1j*v[p:]).reshape(shape) if field else v.reshape(shape)
    e = np.exp(h/(2*m))
    smallest = [float('inf'),None]
    calls = 0

    def objective(x):
        nonlocal calls
        calls += 1
        raw = unpack(x)
        if case == 'PSD':
            b = raw@raw.conj().T
        elif case == 'Hermitian':
            b = (raw+raw.conj().T)/2
        else:
            beta = (raw+raw.conj().T)/2
            t,u = np.linalg.eigh(beta)
            # A scalar shift cancels from the ratio. Bounds retain finite beta.
            t = t - t.max()
            beta = (u*t)@u.conj().T
            ev = np.exp(t)
            b = (u*ev)@u.conj().T
        blocks = coefficient_blocks(h,b,m)
        a = factorial(m)*np.trace(blocks[m]).real
        da = factorial(m)*blocks[m-1]
        if case == 'L':
            t2, v = np.linalg.eigh(np.diag(h)+m*beta)
            exp2 = np.exp(t2)
            r = exp2.sum()
            dr = m*(v*exp2)@v.conj().T
            gap = t[:,None]-t[None,:]
            loewner = (ev[:,None]+ev[None,:])/2
            np.divide(ev[:,None]-ev[None,:],gap,where=np.abs(gap)>1e-7,out=loewner)
            da = u@(loewner*(u.conj().T@da@u))@u.conj().T
        else:
            balance = e[:,None]*b*e[None,:]
            prev = np.linalg.matrix_power(balance,m-1)
            r = np.trace(prev@balance).real
            dr = m*e[:,None]*prev*e[None,:]
        energy = max(abs(a)+abs(r),1e-280)
        val = (a-r)/energy
        # r>=0; in a<0 sector the signed normalized gap is constant -1.
        grad = ((1-val*np.sign(a))*da-(1+val)*dr)/energy
        grad = (grad+grad.conj().T)/2
        if case == 'PSD':
            grad = 2*grad@raw
        size = max(abs(np.linalg.eigvalsh(b)))
        fixed_gap = (a-r)/max(size**m,1e-280)
        if fixed_gap < smallest[0]:
            smallest[:] = [float(fixed_gap),x.copy()]
        return val,vec(grad)
    x = vec(start)
    initial = objective(x)[0]
    sol = minimize(objective,x,jac=True,method='L-BFGS-B',
                   bounds=[(-32,32) if case=='L' else (-2,2)]*len(x),
                   options=dict(maxiter=maxiter,ftol=2e-14,gtol=1e-9,maxls=16))
    row = dict(seed=seed,d=d,m=m,field='complex' if field else 'real',case=case,
               family=family,h=h.tolist(),start_ratio=float(initial),end_ratio=float(sol.fun),
               minimum_unit_norm_gap=smallest[0],calls=calls,iterations=sol.nit,message=str(sol.message))
    if smallest[0]<-1e-9:
        row['worst_parameter'] = pack(unpack(smallest[1]))
    return row


if __name__=='__main__':
    p = argparse.ArgumentParser()
    p.add_argument('d', type=int)
    p.add_argument('--starts', type=int, default=8)
    p.add_argument('--iterations',type=int,default=38)
    args = p.parse_args()
    for k in range(args.starts):
        for case in ('Hermitian','PSD','L'):
            for m in ([4,6,8] if case=='Hermitian' else [4,5,6,7,8]):
                for field in (False,True):
                    print(json.dumps(optimize(args.d,m,field,case,k,args.iterations)),flush=True)

