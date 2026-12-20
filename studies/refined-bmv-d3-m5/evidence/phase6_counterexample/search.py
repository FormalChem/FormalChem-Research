"""CPU search. Every objective call is observed, including global/polish trials."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key]="1"

from argparse import ArgumentParser
from collections import Counter
from functools import partial
import json
from multiprocessing import get_context
from time import monotonic

import numpy as np
from scipy.optimize import minimize, differential_evolution, basinhopping

from certify import certify
from kernel import gaps, shift_tensor, shift_grad
from starts import HERE, jobs, spectrum, factors

THRESHOLD = 1.e-7


def point(job,z,v,signs,step):
    return dict(job,z=z.tolist(),V=np.stack((v.real,v.imag),axis=-1).tolist(),
                J=signs.astype(int).tolist(),step=step)


class Restart(Exception):
    """A small-gap point has been retained for high-precision evaluation."""


class Search:
    def __init__(self,job):
        self.job = job
        self.rng = np.random.default_rng(job["seed"])
        self.n,self.m,self.d = job["n"],job["m"],job["d"]
        h,bounds,g,word,self.spectrum = spectrum(job,self.rng)
        v,self.signs,self.pattern = factors(job,self.rng,word)
        self.weight = shift_tensor(self.n,job["shift"],g) if job["shift"] else None
        self.x0 = np.r_[h,v.real.ravel(),v.imag.ravel()]
        self.bounds = bounds+[(-2.,2.)]*(2*v.size)
        self.lo,self.hi = np.array(self.bounds).T
        self.calls = 0
        self.best = {}
        self.small = []
        self.zero_gram = 0
        self.small_limit = 1
        self.counter = Counter()
        self.stage = "lbfgs"
        j = job["trial"]
        self.mode = ("shift" if job["shift"] else
                     ["cycle","cycle","weighted","cycle","norm","energy","cycle"][j%7])

    def evaluate(self,x):
        n,m,d = self.n,self.m,self.d
        h = x[:d]
        a,c = x[d:].reshape(2,-1,d)
        v = a+1j*c
        t = self.signs[:,None]*v
        u = v.conj().T@t
        u = (u+u.conj().T)/2
        norm = np.linalg.norm(u)
        if norm==0:
            # A simultaneous box hit can make two signed rows identical.
            # Rule out a nonzero dyadic Gram that only *rounded* to zero.
            from certify import acb, acb_mat, diagonal, ctx
            ctx.dps = 1500
            mat = acb_mat([[acb(x.real,x.imag) for x in row] for row in v])
            exact = mat.conjugate().transpose()*diagonal(self.signs.astype(int).tolist())*mat
            if not all(x.is_zero() for x in exact.entries()):
                raise ArithmeticError(("unresolved Gram cancellation",self.job))
            self.zero_gram += 1
            return 1.e12,np.zeros_like(x)
        b = u/norm
        z = np.exp(h/(n*m)) if n else h
        # Authoritative finite coordinates are the dyadic roots z.
        if n:
            h = (n*m)*np.log(z)
        (num,den),db,dh = gaps(h,b,n,m)
        tr = 1. if n else np.exp(h).sum()
        val = float(num/tr)
        self.calls += 1
        self.counter[self.stage] += 1
        if not np.isfinite(num+den):
            raise ArithmeticError("nonfinite value")
        def save(metric,value):
            if metric not in self.best or self.best[metric]["value"]>value:
                self.best[metric] = dict(value=float(value),norm_gap=val,
                                          point=point(self.job,z,v,self.signs,self.calls))
        save("gap",val)
        if den>0:
            save("cycle",num/den)
        if val<THRESHOLD:
            p = point(self.job,z,v,self.signs,self.calls)
            self.small.append(dict(value=val,step=self.calls,check=certify(p),point=p))
            # Spend the next descent on a new basin instead of the equality set.
            if len(self.small)>=self.small_limit or num<=0 or den<=0:
                raise Restart()
        if den<=0:
            raise ArithmeticError("ill-conditioned absolute cycle mass")
        if self.mode=="shift":
            g = shift_grad(self.weight,b)
            scale = np.vdot(b,g).real/m
            save("shift",scale)
            # W_k is a guide only. Always evaluate the true defect above.
            f = scale/den
            gb,gh = (g-f*db[1].real*b/np.maximum(abs(b),1.e-300))/den, np.zeros(d)
        elif self.mode=="norm":
            f = np.log(val)
            gb,gh = db[0]/num,dh[0]/num
            if not n:
                gh -= np.exp(h)/tr
        elif self.mode=="energy":
            # Normalize by ||[diag(exp(h/2)),B]||_F^2 on the unit sphere.
            s = np.exp(h/2)
            diff = s[:,None]-s
            energy = np.sum(abs(b*diff)**2)
            f = np.log(num)-np.log(energy)
            gb = db[0]/num-2*diff**2*b/energy
            gh = dh[0]/num-2*s*np.sum(diff*abs(b)**2,axis=1)/energy
        else:
            # Absolute weighted cycles remove much of the attraction of
            # commuting matrices. A log barrier favors appreciable cycle mass.
            power = 1.06 if self.mode=="weighted" else 1.002
            phase = b/np.maximum(abs(b),1.e-300)
            f = np.log(num)-power*np.log(den)
            gb = db[0]/num-power*db[1].real*phase/den
            gh = dh[0]/num-power*dh[1]/den
        gb = (gb+gb.conj().T)/2
        grad = 2*t@((gb-b*np.vdot(b,gb).real)/norm)
        if self.job["kind"]!="general":
            gh = np.zeros_like(gh)
        return f,np.r_[gh,grad.real.ravel(),grad.imag.ravel()]

    def solve(self,limit):
        j = self.job["trial"]
        algo = ["lbfgs","lbfgs","de","lbfgs","basin","powell","lbfgs","simplex",
                "lbfgs","basin","lbfgs","lbfgs","de"][j%13]
        start = self.x0
        options = dict(maxiter=limit,ftol=1.e-14,gtol=1.e-10,maxls=24)
        status = []
        try:
            if algo in ("powell","simplex","de"):
                # A random 5D subspace for derivative-free global steps.
                frame = np.linalg.qr(self.rng.normal(size=(len(start),5)))[0]
                def lift(y):
                    return np.clip(start+frame@y,self.lo,self.hi)
                def sub(y):
                    return self.evaluate(lift(y))[0]
                if algo=="de":
                    self.stage = "de"
                    subres = differential_evolution(sub,[(-.4,.4)]*5,x0=np.zeros(5),
                                rng=self.rng,popsize=4,maxiter=max(2,limit//12),polish=False)
                else:
                    self.stage = "lbfgs"
                    opt = minimize(self.evaluate,start,method="L-BFGS-B",jac=True,
                                   bounds=self.bounds,options=dict(options,maxiter=limit//3))
                    status.append(str(opt.message))
                    start = opt.x
                    self.stage = algo
                    opts = dict(maxfev=limit)
                    if algo=="simplex":
                        opts["initial_simplex"] = np.vstack((np.zeros(5),.04*np.eye(5)))
                    subres = minimize(sub,np.zeros(5),method="Powell" if algo=="powell"
                                     else "Nelder-Mead",options=opts)
                status.append(str(subres.message))
                start = lift(subres.x)
            if algo=="basin":
                self.stage = "basin"
                res = basinhopping(self.evaluate,start,niter=3,stepsize=.14,T=.3,rng=self.rng,
                        minimizer_kwargs=dict(method="L-BFGS-B",jac=True,bounds=self.bounds,
                                              options=dict(options,maxiter=max(6,limit//3))))
                status.append(str(res.message))
            else:
                self.stage = "lbfgs"
                res = minimize(self.evaluate,start,method="L-BFGS-B",jac=True,
                               bounds=self.bounds,options=options)
                status.append(str(res.message))
        except Restart:
            status.append("small_gap_restart")
        return dict(self.job,method=algo,mode=self.mode,rank=len(self.signs),pattern=self.pattern,
                    spectrum=self.spectrum,calls=self.calls,by_stage=dict(self.counter),status=status,
                    best=self.best,small=self.small,zero_gram=self.zero_gram)


def run(job,limit):
    return Search(job).solve(limit)


def main():
    parser = ArgumentParser()
    parser.add_argument("--workers",type=int,choices=range(1,21),default=16)
    parser.add_argument("--count",type=int,default=130)
    parser.add_argument("--corner-count",type=int,default=64)
    parser.add_argument("--limit",type=int,default=164)
    parser.add_argument("--stride",type=int,default=1)
    parser.add_argument("--out",default="build/campaign.jsonl")
    parser.add_argument("--resume",action="store_true")
    args = parser.parse_args()
    path = HERE/args.out
    path.parent.mkdir(exist_ok=True)
    todo = list(jobs(args.count,args.corner_count))[::args.stride]
    np.random.default_rng(751).shuffle(todo)
    if args.resume:
        with path.open() as stream:
            done = {json.loads(row)["seed"] for row in stream}
        todo = [job for job in todo if job["seed"] not in done]
    t = monotonic()
    calls = checks = 0
    print(vars(args),len(todo),flush=True)
    with path.open("a" if args.resume else "x") as out,get_context("fork").Pool(args.workers) as pool:
        for i,row in enumerate(pool.imap_unordered(partial(run,limit=args.limit),todo),1):
            calls += row["calls"]
            checks += len(row["small"])
            out.write(json.dumps(row,separators=(',',':'),allow_nan=False)+"\n")
            if i%250==0 or i==len(todo):
                out.flush()
                print("starts",i,"calls",calls,"checked",checks,
                      "elapsed",round(monotonic()-t,3),flush=True)


if __name__=="__main__":
    main()
