"""Seeded population search in diagonal spectra and orthogonal/unitary eigenbases."""
import argparse
import json
from math import comb
import os
from pathlib import Path
import sys
import time

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                 "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
FAMILIES = ("haar", "low_rank", "near_singular", "circulant", "extremal")
TARGETS = {4: ([3, 5, 6, 7, 9, 10, 13], [3, 4, 5, 6]),
           5: ([3, 4, 5, 6, 7, 8, 10], [5, 6, 8]),
           6: ([3, 4, 5, 6, 7, 8, 9, 12], [3, 4, 5, 6]),
           7: ([4, 5, 7], [3, 4, 5, 6]),
           8: ([4, 5, 6, 7, 8, 9, 12], [3, 4, 5, 6])}


def adjoint(matrix):
    return matrix.conj().swapaxes(-2, -1)


def orthogonalize(matrix):
    q, r = np.linalg.qr(matrix)
    diagonal = r.diagonal(axis1=-2, axis2=-1)
    return q * np.where(abs(diagonal) > 0, diagonal / np.maximum(abs(diagonal), 1e-300), 1)[..., None, :]


def noise(rng, shape, complex_field):
    real = rng.standard_normal(shape)
    if complex_field:
        return (real + 1j * rng.standard_normal(shape)) / np.sqrt(2)
    return real


def matrix(u, b):
    return (u * b[..., None, :]) @ adjoint(u)


def average(a, b, n, m):
    """Coefficient DP, all members of the population evaluated in parallel."""
    d = a.shape[-1]
    value = np.broadcast_to(np.eye(d, dtype=b.dtype), (*a.shape[:-1], 1, d, d)).copy()
    for length in range(1, n + m + 1):
        lo = max(0, length - n)
        hi = min(length, m)
        prev_lo = max(0, length - 1 - n)
        prev_hi = min(length - 1, m)
        out = np.zeros((*a.shape[:-1], hi - lo + 1, d, d), dtype=b.dtype)
        if lo <= prev_hi:
            out[..., :prev_hi-lo+1, :, :] = value[..., lo-prev_lo:, :, :] * a[..., None, None, :]
        first = max(lo, prev_lo + 1)
        if first <= hi:
            out[..., first-lo:, :, :] += value[..., first-prev_lo-1:hi-prev_lo, :, :] @ b[..., None, :, :]
        value = out
    return np.trace(value[..., 0, :, :], axis1=-2, axis2=-1).real / comb(n + m, m)


def evaluate(a, b, u, n, m, case):
    B = matrix(u, b)
    lhs = average(a, B, n, m)
    if case == "L":
        h = m * matrix(u, np.log(b))
        diagonal = np.arange(a.shape[-1])
        h[..., diagonal, diagonal] += n * np.log(a)
        rhs = np.exp(np.linalg.eigvalsh(h)).sum(axis=-1)
    else:
        weights = a ** (n / (2 * m))
        sandwich = weights[..., :, None] * B * weights[..., None, :]
        rhs = (np.linalg.eigvalsh(sandwich) ** m).sum(axis=-1)
    comm = np.linalg.norm((a[..., :, None] - a[..., None, :]) * B, axis=(-1, -2))
    return lhs, rhs, comm


def initial(rng, d, family, complex_field, case):
    u = orthogonalize(noise(rng, (d, d), complex_field))
    x, y = -rng.uniform(.1, 5, (2, d))
    if family == "low_rank":
        x[:d//2] = -np.inf
        y[:min((d+1)//2, d-2)] = -np.inf
    elif family == "near_singular":
        x[0], y[0] = -24, -26
    elif family == "extremal":
        x, y = (-rng.choice([0., 10.], size=(2, d)) - rng.uniform(0, .08, (2, d)))
    elif family == "circulant":
        j = np.arange(d)
        if complex_field:
            u = np.exp(2j * np.pi * np.outer(j, j) / d) / np.sqrt(d)
        else:
            columns = [np.ones(d)/np.sqrt(d)]
            for k in range(1, (d+1)//2):
                columns.extend(np.sqrt(2/d)*f(2*np.pi*k*j/d) for f in (np.cos,np.sin))
                y[2*k] = y[2*k-1]
            if d % 2 == 0:
                columns.append((-1.)**j/np.sqrt(d))
            u = np.stack(columns, axis=1)
    if case == "L":
        x, y = np.maximum(x, -32), np.maximum(y, -32)
    x[-1] = 0
    y[0 if family == "circulant" else -1] = 0
    signs = np.ones(d)
    if case == "H":
        signs = rng.choice([-1., 1.], size=d)
        active = np.flatnonzero(np.isfinite(y))
        signs[active[-2:]] = [-1, 1]
        if family == "circulant" and not complex_field:
            for k in range(1, (d+1)//2):
                signs[2*k] = signs[2*k-1]
    return (x, y, u), signs


def encode(a, b, u):
    return dict(a=a.tolist(), b=b.tolist(), u_real=u.real.tolist(), u_imag=u.imag.tolist())


def verify_candidate(a, b, u, case, n, m):
    # Orthogonalize the supplied columns at 110 digits to reconstruct a valid spectral pair.
    import mpmath as mp
    mp.mp.dps = 110
    aa, bb = [mp.matrix([mp.mpf(float(v)) for v in z]) for z in (a,b)]
    U = mp.matrix([[mp.mpc(float(z.real),float(z.imag)) for z in row] for row in u])
    U, _ = mp.qr(U)
    A, B = mp.diag(aa), U*mp.diag(bb)*U.H
    table = {(0,0):mp.eye(len(a))}
    for i in range(n+1):
        for j in range(m+1):
            if i+j:
                item = table[i-1,j]*A if i else mp.zeros(len(a))
                if j:
                    item += table[i,j-1]*B
                table[i,j] = item
    tr = lambda z: sum(z[k,k] for k in range(len(a)))
    if case == "L":
        rhs = mp.expm(n*mp.diag(aa.apply(mp.log)) + m*U*mp.diag(bb.apply(mp.log))*U.H)
    else:
        rhs = (mp.diag(aa.apply(lambda t: mp.power(t,mp.mpf(n)/m)))*B)**m
    return mp.nstr((tr(table[n,m])/comb(n+m,m)-tr(rhs)).real, 100)


def run(job, population, generations, keep_minimum=False):
    n, m, d, case, field, family, repetition = job
    seed = [64073,n,m,d,ord(case),int(field),FAMILIES.index(family),repetition]
    rng = np.random.default_rng(seed)
    (x, y, u), signs = initial(rng, d, family, field, case)
    min_raw = min_separated = min_ratio = np.inf
    max_comm = 0.
    triggers = []
    best_pair = None
    for step in range(generations + 1):
        count = population if step else 1
        scale = (0.02 + .50*(1-step/(generations+1))) * rng.lognormal(0,.65,(count,1))
        xx = np.clip(x + scale*rng.normal(size=(count,d)), -38, 5)
        yy = np.clip(y + scale*rng.normal(size=(count,d)), -38, 5)
        xx[:, ~np.isfinite(x)] = -np.inf
        yy[:, ~np.isfinite(y)] = -np.inf
        uu = u @ orthogonalize(np.eye(d) + scale[...,None]*noise(rng,(count,d,d),field)/np.sqrt(d))
        xx[0], yy[0], uu[0] = x,y,u
        xx -= xx.max(axis=1, keepdims=True)
        yy -= yy.max(axis=1, keepdims=True)
        a, b = np.exp(xx), np.exp(yy)*signs
        lhs, rhs, comm = evaluate(a,b,uu,n,m,case)
        raw = lhs-rhs
        if not np.isfinite(raw).all():
            raise ArithmeticError(job)
        for i in np.nonzero(raw < -1e-9)[0]:
            val = verify_candidate(a[i],b[i],uu[i],case,n,m)
            entry = dict(job=job, generation=step, raw=float(raw[i]), high_precision=val,
                         matrices=encode(a[i],b[i],uu[i]))
            triggers.append(entry)
            if float(val) < 0:
                print(json.dumps(entry), file=sys.stderr, flush=True)
                raise RuntimeError("candidate_awaits_exact_verification")
        ratio = raw / np.maximum(abs(lhs)+abs(rhs), 1e-290)
        if keep_minimum and raw.min() < min_raw:
            i = int(np.argmin(raw))
            best_pair = (a[i].copy(),b[i].copy(),uu[i].copy())
        min_raw = min(min_raw,float(raw.min()))
        separated = comm >= .04
        if separated.any():
            min_separated = min(min_separated,float(raw[separated].min()))
            min_ratio = min(min_ratio,float(ratio[separated].min()))
        max_comm = max(max_comm,float(max(comm)))
        score = ratio + (np.maximum(.04-comm,0)/.04)**2
        best = int(np.argmin(score))
        x,y,u = xx[best],yy[best],uu[best]
    if keep_minimum:
        return min_raw, best_pair
    return dict(n=n,m=m,d=d,case=case,field="complex" if field else "real",family=family,
                repetition=repetition, seed=seed, evaluations=1+population*generations,
                min_raw=min_raw, min_separated=min_separated if np.isfinite(min_separated) else None,
                min_separated_ratio=min_ratio if np.isfinite(min_ratio) else None, max_comm=max_comm,
                triggers=triggers)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--population",type=int,default=12)
    p.add_argument("--generations",type=int,default=14)
    p.add_argument("--repetitions",type=int,default=1)
    p.add_argument("--shard",type=int,default=0)
    p.add_argument("--shards",type=int,default=1)
    p.add_argument("--probe",action="store_true")
    args=p.parse_args()
    jobs=[(n,m,d,case,field,family,r) for m,(ns,ds) in TARGETS.items()
          for n in ns for d in ds for case in (("E","L","H") if m%2==0 else ("E","L"))
          for field in (False,True) for family in FAMILIES for r in range(args.repetitions)]
    if args.probe:
        jobs=[(5,5,5,k,True,"circulant",0) for k in ("E","L")]+[(7,6,4,"H",False,"low_rank",0)]
    begin=time.monotonic()
    for job in jobs[args.shard::args.shards]:
        print(json.dumps(run(job,args.population,args.generations),allow_nan=False),flush=True)
    print(f"jobs={len(jobs[args.shard::args.shards])} elapsed_s={time.monotonic()-begin:.2f}",
          file=sys.stderr)


if __name__=="__main__":
    main()
