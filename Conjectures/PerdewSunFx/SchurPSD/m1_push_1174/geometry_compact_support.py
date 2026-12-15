"""Try a geometry Gram kernel with scale-dependent ball overlap."""

from argparse import ArgumentParser
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from optimize import Block, FastBlock, fit, grids, load, sample_points, save

RADIUS = .72


def overlap_ratio(t, u):
    """Inner product of L2-normalized balls of radii R and R/t."""
    r = t*u
    outer = RADIUS*(1+t)
    inner = RADIUS*(1-t)
    q = (outer-r)**2*(r*r+2*r*outer-3*inner**2)
    lens = q/(16*np.maximum(r, 1e-200)*RADIUS**3*t**1.5)
    return np.where(r <= inner, t**1.5, np.where(r < outer, lens, 0))


class CompactGeometry(Block):
    def packed(self, theta, u):
        return super().packed(theta, u)*overlap_ratio(theta, u)[:, None]


def scan(data, size):
    knots = np.asarray(data["knots"])
    heights = np.maximum(0, data["h"])
    kernels = [FastBlock(Block(**b)) for b in data["blocks"] if b["factors"]]
    tgrid, ugrid = grids(knots, size, dense=True)
    worst = (-np.inf, 0., 0.)
    upper = -np.inf
    violations = []
    for t in tgrid:
        u = np.unique(np.r_[ugrid, np.geomspace(.003, 1.8, 105)/t])
        exchange = t**3*(1-data["alpha"]*u*(1+t))
        geometry = np.zeros_like(u)
        for b in kernels:
            v = b.values(t,u)
            if b.kind=="geometry":
                geometry += v*overlap_ratio(t,u)
            else:
                exchange += v
        residual = (np.maximum(0, exchange)+geometry-np.interp(u,knots,heights,right=0)
                    -t**6*np.interp(t*u,knots,heights,right=0))/t**3
        upper = max(upper, float(np.max(residual))*t**3)
        idx = int(np.argmax(residual))
        worst = max(worst, (float(residual[idx]), float(t), float(u[idx])))
        inds = np.flatnonzero(residual>1e-8)
        inds = inds[np.argsort(residual[inds])[-8:]]
        violations.extend((float(residual[i]),float(t),float(u[i])) for i in inds)
    print(f"compact support scan {len(tgrid)} x {len(ugrid)} plus tails, "
          f"maximum residual={upper:.12g}; normalized worst={worst}",flush=True)
    return np.array([(t,u) for _,t,u in sorted(violations,reverse=True)[:2000]]).reshape(-1,2)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("seed",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--rounds",type=int,default=10)
    p.add_argument("--scan",type=int,default=250)
    args=p.parse_args()
    seed=load(args.seed)
    knots=np.array(seed["knots"])
    blocks=[Block(**b) for b in seed["blocks"] if b["kind"]=="exchange"]
    widths=np.geomspace(1.25,23,14)
    blocks.append(CompactGeometry("geometry",widths,np.ones(len(widths),int),np.eye(len(widths))))
    points=sample_points(knots,blocks,43)
    config=SimpleNamespace(output=args.output,margin=1e-5,penalty=8e-10,
                           solver="highs-ds",freeze=False,price=4)
    data=fit(points,knots,blocks,config,rounds=args.rounds)
    for _ in range(3):
        data["geometry_multiplier"]={"kind":"normalized_ball_overlap","radius":RADIUS}
        save(args.output,data)
        added=scan(data,args.scan)
        if not len(added):
            break
        points=np.unique(np.vstack((points,added)),axis=0)
        data=fit(points,knots,blocks,config,rounds=0)
    data["geometry_multiplier"]={"kind":"normalized_ball_overlap","radius":RADIUS}
    save(args.output,data)


if __name__=="__main__":
    main()
