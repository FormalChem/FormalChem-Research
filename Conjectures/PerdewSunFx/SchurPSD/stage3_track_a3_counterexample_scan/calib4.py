"""Calibrate the exchange engine on exact cases after the overlap fix."""
import math, time
import numpy as np
import a3core as core, a3engines as eng, run_part1 as P
PI=math.pi
d=P.Droplet(); R=d.R; C1=3*PI/d.d.J3**(2/3)
D1=d.d.coulomb_self()
print(f"exact: single X={D1:.12f}, touching pair X={2*D1:.12f}, C1={C1:.12f}",flush=True)
zs=[-1.0,1.0]; seeds=[d.seed(z) for z in zs]; kinks=d.kinks(zs)
r,w,pid,edges=eng.panel_grid(2.4,30,12,splits=(R,))
orb,S=P.orthonormalise(seeds,r,w,kinks,n_gl=20,n_panels=4)
print("S =",S.tolist(),flush=True)
for Lmax,nga,npa in ((24,20,2),(30,24,4),(36,28,4),(44,32,6)):
    t0=time.time()
    g=eng.AxisymGrid(r,Lmax,kink_fun=kinks,n_gl=nga,n_panels=npa)
    X=eng.axisym_exchange(orb,[1.0,1.0],g,w,pid,edges,n_tri=14)
    print(f"  Lmax={Lmax} ngl={nga} npan={npa}: X={X:.12f} dev={X-2*D1:+.2e} "
          f"ratio dev={X/(2*D1)*(D1/d.d.coulomb_self()) - 1:+.1e}  {time.time()-t0:.0f}s",flush=True)
# single droplet
seed1=[d.seed(0.0)]
r1,w1,pid1,edges1=eng.panel_grid(1.2,30,12,splits=(R,))
orb1,S1=P.orthonormalise(seed1,r1,w1,None,n_gl=20,n_panels=4)
g1=eng.AxisymGrid(r1,30,n_gl=24,n_panels=4)
X1=eng.axisym_exchange(orb1,[1.0],g1,w1,pid1,edges1,n_tri=14)
print(f"  single droplet X={X1:.12f} exact={D1:.12f} dev={X1-D1:+.2e}",flush=True)
