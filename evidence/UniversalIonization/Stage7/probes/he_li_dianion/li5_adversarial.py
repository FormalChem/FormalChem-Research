"""Fixed-candidate Li5 minimization in 3D and in a Gram-rank-relaxed space."""
import argparse
import json
from pathlib import Path
import time

import numpy as np
from scipy.optimize import minimize

from search import Geometry
from li5_radial import BETA, THETA, B, D, RATE, FIELD, RAMP, GEOMETRY_TARGET


def search(dim, count, source, seed):
    start = time.monotonic()
    geometry = Geometry(3,5,"full",float(THETA),collective=True,
                        ramp=float(RAMP),angular_dim=dim)
    rng = np.random.default_rng(seed)
    v = np.array([BETA,0,*FIELD,*RATE],dtype=float)
    bs,ds = np.array(B,dtype=float),np.array(D,dtype=float)
    starts = list(geometry.seeds(rng,count))
    rows = json.loads(Path(source).read_text())
    for row in rows[-5:]:
        for raw in row["witnesses"][:4]:
            dirs = np.array(raw[5:]).reshape(5,3)
            if dim > 3:
                dirs = np.column_stack((dirs,rng.normal(scale=.08,size=(5,dim-3))))
            starts.append(np.r_[raw[:5],dirs.ravel()])
    found = []
    for x in starts:
        sol = minimize(geometry.evaluate,x,args=(v,(bs,ds)),jac=True,method="L-BFGS-B",
                       bounds=[(-15,np.log(20000))]*5+[(None,None)]*(5*dim),
                       options={"maxiter":350,"ftol":1e-12,"gtol":1e-7,"maxls":40})
        found.append(dict(value=float(sol.fun),x=sol.x.tolist(),converged=bool(sol.success)))
    found.sort(key=lambda row:row["value"])
    best = found[0]
    best["radii"] = sorted(np.exp(best["x"][:5]).tolist())
    return dict(dimension=dim,status="numerical_falsification_search",starts=len(found),
                converged=sum(row["converged"] for row in found),best=best,
                geometry_target=str(GEOMETRY_TARGET),
                sampled_slack=best["value"]-float(GEOMETRY_TARGET),
                seconds=time.monotonic()-start,low_witnesses=found[:20])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source")
    parser.add_argument("output")
    parser.add_argument("--dimension",type=int,choices=[3,5],required=True)
    parser.add_argument("--starts",type=int,default=130)
    parser.add_argument("--seed",type=int,default=184775)
    args = parser.parse_args()
    info = search(args.dimension,args.starts,args.source,args.seed)
    Path(args.output).write_text(json.dumps(info,indent=2)+"\n")
    print({k:v for k,v in info.items() if k!="low_witnesses"},flush=True)
