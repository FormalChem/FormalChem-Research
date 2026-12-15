"""Deterministic spectra and complex signed Gram parameterizations."""
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
import json

import numpy as np

HERE = Path(__file__).resolve().parent
PSD = "original_psd"
INDEF = "even_indefinite_relaxation"


def partitions(n,d):
    if d==1:
        yield (n,)
        return
    for j in range(n+1):
        for w in partitions(n-j,d-1):
            yield (j,*w)


def dual_terms(path):
    # Recompute the pairing on (sum x_i)^3 (h_6 - 462 prod x_i).
    # All moments have the same additive offset, killed by the coefficient sum.
    dual = json.loads(Path(path).read_text())
    y = {tuple(k):v for *k,v in dual["moments"]}
    c = Counter()
    for a in partitions(3,6):
        mult = {1:6,2:3,3:1}[max(a)]
        for b in partitions(6,6):
            w = tuple(u+v for u,v in zip(a,b))
            orbit = min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(6))
            c[orbit] += mult*(1-462*prod(b))
    anchor = y[1,1,1,2,2,2]
    terms = sorted((v*(y[k]-anchor),k) for k,v in c.items())
    pairing = sum(v for v,_ in terms)
    if pairing!=dual["target_pairing"] or sum(c.values())!=0:
        raise ArithmeticError("inconsistent dual source")
    return dict(source="general_m_frontier_r7/pooled_dual_6_3.json",
                moments=len(y),pairing=pairing,anchor=anchor,terms=terms[:12])


@lru_cache(maxsize=1)
def orbits():
    return json.loads((HERE/"dual_seeds.json").read_text())["terms"]


def regimes():
    for m,ns,ds in [(6,[4,5,6,7,8,10,12,0],[3,4,5,6]),
                    (8,[4,6,8,10,0],[3,4,5,6]),(10,[4,6,8,10,0],[3,4,5,6]),
                    (5,[5,7,8,0],[5,6,7]),(7,[7,0],[5,6,7]),(9,[0],[5,6,7]),
                    (4,[37,40,60,0],[4,5,6,8])]:
        for domain in ([PSD] if m%2 else [PSD,INDEF]):
            for n in ns:
                for d in ds:
                    yield domain,n,m,d


def jobs(count,corner_count):
    seed = 60010000
    for domain,n,m,d in regimes():
        for trial in range(count):
            yield dict(domain=domain,n=n,m=m,d=d,trial=trial,
                       seed=seed,kind="general",shift=0)
            seed += 1
    for n in (7,8):
        for d in (5,6,7):
            for shift in [0,*range(4,n+1)]:
                for trial in range(corner_count):
                    yield dict(domain=PSD,n=n,m=5,d=d,trial=trial,seed=seed,shift=shift,
                               kind="three_level_corner" if shift else "distinct_corner")
                    seed += 1


def spectrum(job,rng):
    n,m,d,j = (job[k] for k in ("n","m","d","trial"))
    word = None
    if job["kind"]!="general":
        # s and rho are fixed on each start. All non-top levels in the
        # distinct case are at relative positions in [0,1/16).
        rho = 2.**(-rng.uniform(4.001,25))
        s = 10.**rng.uniform(-4,0.5)
        if job["shift"]:
            labels = np.array([0,1,2]+rng.integers(0,3,size=d-3).tolist())
            g = np.sort(np.array([0,rho,1])[labels])
        else:
            g = np.r_[0.,rho*np.sort(rng.uniform(.01,.98,d-3)),rho,1.]
        h = n*np.log((s+g)/(1+s))
        return h,[(v,v) for v in h],g,None,job["kind"]
    spread = rng.uniform(2,18)
    mode = j%8
    if m==6 and n in (0,6) and j%3==0:
        word = np.array(orbits()[(j//3)%len(orbits())][1])
        base = np.array([word[i::d].mean() for i in range(d)])
        vals = base + rng.uniform(-.22,.22,d)
        h = -spread*(vals.max()-vals)/np.ptp(vals)
        tag = "dual"
    elif mode in (0,1,2):
        h = np.linspace(-rng.uniform(25,115),0,d)
        if mode==1:
            h = -np.geomspace(abs(h[0]),.05,d)
            h[-1] = 0
        tag = "hierarchy"
    else:
        h = -spread*np.r_[1.,np.sort(rng.uniform(.1,.9,d-2))[::-1],0.]
        tag = "irregular"
        if mode in (3,4,5):
            k = rng.integers(d-1)
            h[k] = h[k+1]-10.**rng.uniform(-10,-3)
            tag = "collision"
    # Local spectral motion within disjoint intervals about each node.
    order = np.argsort(h)
    v = h[order]
    bounds = [None]*d
    for i,t in enumerate(order):
        bounds[t] = ((v[i]-.49*(v[i]-v[i-1]) if i else 1.7*v[i]),
                     v[i]+.49*(v[i+1]-v[i])) if i<d-1 else (0.,0.)
    return h,bounds,None,word,tag


def factors(job,rng,word=None):
    d,j = job["d"],job["trial"]
    psd = job["domain"]==PSD
    rank = ([1,2,3,d,d,2,d,3,d,2,d,d] if psd else
            [2,3,d,d,2,d,d,3,d,d,2,d])[(j+j//8)%12]
    signs = np.ones(rank)
    if not psd:
        signs[:1+j%(rank-1)] = -1
    def rand(*shape):
        return rng.normal(size=shape)+1j*rng.normal(size=shape)
    v = rand(rank,d)
    tag = "dense"
    if word is not None or j%6==1:
        # Frustrated ring. Fold the six-index orbit onto d vertices,
        # using the orbit exponents to set edge sizes and initial levels.
        ring = np.zeros((d,d),complex)
        exponents = word if word is not None else np.ones(d)
        phases = rng.uniform(-np.pi,np.pi,len(exponents))
        phases[-1] += np.pi-phases.sum()+rng.uniform(-.45,.45)
        for i,(q,phase) in enumerate(zip(exponents,phases)):
            ring[i%d,(i+1)%d] += np.exp(1j*phase)*(1+q/3)
        e,u = np.linalg.eigh(ring+ring.conj().T)
        if psd:
            ix = np.arange(d-rank,d)
            scales = e[ix]-e[0]+.03
        else:
            neg = int((signs<0).sum())
            ix = np.r_[0:neg,d-rank+neg:d]
            scales = abs(e[ix])+.03
        v = np.sqrt(scales[:,None])*u[:,ix].conj().T+.01*v
        tag = "dual_ring" if word is not None else "ring"
    elif j%6==2:
        f = np.fft.fft(np.eye(d))/np.sqrt(d)
        v = f[rng.permutation(d)[:rank]]*rng.uniform(.3,1.4,(rank,1))
        tag = "circulant"
    elif j%6==3:
        v *= np.exp(rng.uniform(-2,2,d))
        tag = "graded"
    elif not psd and j%6 in (0,4):
        for s in (-1,1):
            v[signs==s] /= np.linalg.norm(v[signs==s])
        tag = "traceless"
    return v/np.linalg.norm(v),signs,tag


if __name__=="__main__":
    import sys
    data = dual_terms(sys.argv[1])
    (HERE/"dual_seeds.json").write_text(json.dumps(data,indent=2)+"\n")
    print(data)
