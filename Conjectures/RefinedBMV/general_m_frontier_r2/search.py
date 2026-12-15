"""Seeded block-exponential search. Emit all trial values (including equalities)."""
import argparse
import gzip
import json
import sys
from contextlib import nullcontext
import numpy as np
from continuous import evaluate

SPECTRA = ('uniform', 'two_clusters', 'lower_cluster', 'upper_cluster',
           'geometric', 'multiple_top', 'linear', 'interior_collision')
FAMILIES = ('dense', 'rank_one_or_two', 'singular', 'fourier', 'sparse',
            'top_compression', 'near_commuting', 'graded', 'projection', 'one_cycle')


def normal(rng, shape, complex_field):
    a = rng.normal(size=shape)
    return a+1j*rng.normal(size=shape) if complex_field else a


def unitary(rng, d, complex_field):
    return np.linalg.qr(normal(rng, (d,d), complex_field))[0]


def pack(b):
    return {'real':b.real.tolist(), 'imag':b.imag.tolist()}


def spectrum(rng, d, idx, width):
    z = rng.random(d)
    if idx == 1:
        z = np.round(z) + rng.uniform(1e-11,1e-4)*z
    elif idx == 2:
        z[:-1] = 1-rng.uniform(1e-10,1e-2)*z[:-1]
        z[-1] = 0
    elif idx == 3:
        z[:-1] *= rng.uniform(1e-10,1e-2)
        z[-1] = 1
    elif idx == 4:
        z = np.geomspace(1e-9,1,d)
    elif idx == 5:
        z[:2] = 0
    elif idx == 6:
        z = np.linspace(0,1,d)
    elif idx == 7:
        z[1] = z[0]
    z = np.sort(z)
    if z[-1] == z[0]:
        z[-1] += 1
    return -width*(z-z[0])/(z[-1]-z[0])


def matrix(rng, h, family, field, psd):
    d = len(h)
    u = unitary(rng, d, field)
    if family == 'fourier':
        j = np.arange(d)
        if field:
            u = np.exp(2j*np.pi*np.outer(j,j)/d)/np.sqrt(d)
            u = np.exp(2j*np.pi*rng.random(d))[:,None]*u
        else:
            u = np.cos(np.pi*(j[:,None]+.5)*j/d)*np.sqrt(2/d)
            u[:,0] /= np.sqrt(2)
    vals = rng.uniform(.03,1,d)
    if not psd:
        vals[1::2] *= -1
    if family == 'rank_one_or_two':
        vals[(1 if psd and rng.random()<.5 else 2):] = 0
    elif family == 'singular':
        vals[rng.integers(2,d):] = 0
    elif family == 'projection':
        vals = np.where(np.arange(d)<rng.integers(1,d),1.,0.) if psd else np.sign(vals)
    elif family == 'graded':
        vals = np.sign(vals)*np.exp(-np.linspace(0,25,d)[rng.permutation(d)])
    b = (u*vals)@u.conj().T
    if family == 'top_compression':
        top = h == h.max()
        b[np.ix_(top,top)] = 0
        if psd:
            b[top,:] = 0
            b[:,top] = 0
    elif family in ('sparse','one_cycle'):
        mask = (rng.random((d,d))<.3 if family == 'sparse' else
                np.roll(np.eye(d,dtype=bool),1,axis=1))
        b = b*(mask|mask.T|np.eye(d,dtype=bool))
        if psd:
            b = b@b
    elif family == 'near_commuting':
        diag = np.diag(np.diag(b))
        b = diag+10.**rng.uniform(-7,-1)*(b-diag)
    b = (b+b.conj().T)/2
    return b/np.max(np.abs(np.linalg.eigvalsh(b)))


def run(d, repetitions, output):
    for field in (False,True):
        for psd in (False,True):
            for si, spec in enumerate(SPECTRA):
                for fi, family in enumerate(FAMILIES):
                    for k in range(repetitions):
                        seed = [20261212,d,int(field),int(psd),si,fi,k]
                        rng = np.random.default_rng(seed)
                        width = (.1,1,10,50)[k%4] if k%8<4 else np.exp(rng.uniform(np.log(.1),np.log(50)))
                        h = spectrum(rng,d,si,width)
                        b = matrix(rng,h,family,field,psd)
                        beta = None
                        if psd:
                            # Evaluate E for the original PSD input, and L for a separately
                            # recorded strictly PD regularization of it.
                            ev, u = np.linalg.eigh(b)
                            floor = 10.**(-rng.uniform(3,13))
                            logev = np.log(np.maximum(floor,ev))
                            beta = (u*logev)@u.conj().T
                            bp = (u*np.exp(logev))@u.conj().T
                        orders = [4,5,6,7,8] if psd else [4,6,8]
                        values = evaluate(h,b,orders)
                        lv = evaluate(h,bp,orders,beta) if psd else {}
                        minima = {}
                        for m in orders:
                            lhs,rhs,_ = values[m]
                            minima[str(m)] = [float(lhs),float(rhs),float(lhs-rhs)]
                            if psd:
                                a,_,r = lv[m]
                                minima[str(m)].extend([float(a),float(r),float(a-r)])
                        row = dict(seed=seed, h=h.tolist(), field='complex' if field else 'real',
                                   case='PSD' if psd else 'Hermitian', spectrum=spec,
                                   family=family, values=minima)
                        if psd:
                            row['positive_floor'] = floor
                        if min(v[i] for v in minima.values() for i in range(2,len(v),3)) < -1e-9:
                            row.update(B=pack(b), beta=pack(beta) if psd else None)
                        print(json.dumps(row, separators=(',',':')),file=output)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('dimension', type=int)
    p.add_argument('--repetitions', type=int, default=12)
    p.add_argument('--output', help='gzip-compressed JSONL; compression runs on the numerical thread')
    a = p.parse_args()
    with (gzip.open(a.output,'wt') if a.output else nullcontext(sys.stdout)) as output:
        run(a.dimension,a.repetitions,output)

