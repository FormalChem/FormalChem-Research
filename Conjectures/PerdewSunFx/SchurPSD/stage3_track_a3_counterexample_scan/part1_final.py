"""Part 1 final: overlap rows recovered from the run log + phases + fractional paths."""
import json, math, re, time
from pathlib import Path
import numpy as np
import a3core as core, a3engines as eng, run_part1 as P1
OUT=Path(__file__).resolve().parent
lines=[]
def log(m):
    print(m,flush=True); lines.append(m)
t0=time.time()
drop=P1.Droplet(); R=drop.R; C1=3*math.pi/drop.d.J3**(2/3)
D1=drop.d.coulomb_self(); I1=drop.d.density_moment()
log("=== WP-A3 Part 1 (final) ===")
log(f"droplet R={R:.15f} mass={drop.d.mass():.15f} D={D1:.15f} I={I1:.15f} D/I={D1/I1:.15f} C1={C1:.15f}")
# recover overlap rows from the completed scan log
rows=[]
pat=re.compile(r"overlap N=(\d+) L/R=([0-9.]+): X/I=([0-9.]+) dev=([+-][0-9.e+-]+)")
for line in (OUT/"part1_run.log").read_text().splitlines():
    m=pat.search(line)
    if m:
        rows.append(dict(N=int(m.group(1)),L_over_R=float(m.group(2)),ratio=float(m.group(3)),
                         dev_from_C1=float(m.group(4))))
log(f"recovered {len(rows)} overlap rows from part1_run.log")
Lmax,nga,npa=32,26,4
# ---- phases ----
ph_rows=[]
for N,Lfrac,phases in ((2,1.2,[(0,0),(0,math.pi/4),(0,math.pi/2),(0,3*math.pi/4),(0,math.pi)]),
                        (3,1.0,[(0,0,0),(0,2*math.pi/3,4*math.pi/3),(0,math.pi/2,math.pi)])):
    L=Lfrac*R; zs=[(i-(N-1)/2)*L for i in range(N)]
    seeds=[drop.seed(z) for z in zs]; kinks=drop.kinks(zs)
    r,w,pid,edges=eng.panel_grid(max(abs(z) for z in zs)+R+0.4,30,12,splits=tuple(abs(z)-R for z in zs if abs(z)-R>0))
    base,S=P1.orthonormalise(seeds,r,w,kinks,n_gl=20,n_panels=4)
    grid=eng.AxisymGrid(r,Lmax,kink_fun=kinks,n_gl=nga,n_panels=npa)
    for ph in phases:
        orb=[lambda rr,u,o=base[j],p=ph[j]: (math.cos(p)+1j*math.sin(p))*np.asarray(o(rr,u),float) for j in range(N)]
        X,I=P1.evaluate_state(orb,[1.0]*N,r,w,pid,edges,Lmax,nga,npa,kinks,grid=grid)
        ph_rows.append(dict(N=N,L_over_R=Lfrac,phases=list(ph),ratio=X/I,dev_from_C1=X/I-C1))
        log(f"  phases N={N} L/R={Lfrac} theta={[round(p,3) for p in ph]}: X/I={X/I:.12f} dev={X/I-C1:+.3e}")
# ---- fractional paths ----
frac_rows=[]
for base_name,base_zs in (("one_droplet",[0.0]),("two_droplets_sep",[-1.05*R,1.05*R])):
    seeds=[drop.seed(z) for z in base_zs]
    r,w,pid,edges=eng.panel_grid(max(abs(z) for z in base_zs)+R+6.0,44,12,splits=tuple(abs(z)-R for z in base_zs if abs(z)-R>0)+(R,))
    kinks=drop.kinks(base_zs)
    base,S=P1.orthonormalise(seeds,r,w,kinks,n_gl=20,n_panels=4)
    grid=eng.AxisymGrid(r,Lmax,kink_fun=kinks,n_gl=nga,n_panels=npa)
    occ0=[1.0]*len(base)
    X0,I0=P1.evaluate_state(base,occ0,r,w,pid,edges,Lmax,nga,npa,kinks,grid=grid)
    log(f"  base {base_name}: X/I={X0/I0:.12f} dev={X0/I0-C1:+.3e}")
    for name,extra in (("p_z",P1.gaussian_yl0(1,2.0)),("d_z2",P1.gaussian_yl0(2,2.5)),("s_node",P1.radial_node_orbital(1.5,1.0))):
        coef=[P1.axisym_overlap(b,extra,r,w,20,4,kinks) for b in base]
        def eo(rr,u,coef=coef,base=base,extra=extra):
            v=np.asarray(extra(rr,u),float)
            for c,b in zip(coef,base): v=v-c*np.asarray(b(rr,u),float)
            return v
        sc=1.0/math.sqrt(P1.axisym_overlap(eo,eo,r,w,20,4,kinks))
        orb=list(base)+[lambda rr,u,e=eo,s=sc: s*e(rr,u)]
        for lam in (1e-3,3e-3,1e-2,3e-2,0.1,0.3):
            X,I=P1.evaluate_state(orb,occ0+[lam],r,w,pid,edges,Lmax,nga,npa,kinks,grid=grid)
            frac_rows.append(dict(base=base_name,extra=name,lam=lam,ratio=X/I,dev_from_C1=X/I-C1,X=X,I=I,dev_X=X-X0,dev_I=I-I0))
            log(f"  frac {base_name}+{name} lam={lam:.0e}: X/I={X/I:.12f} dev={X/I-C1:+.3e} dX={X-X0:+.2e} dI={I-I0:+.2e}")
best=max(rows+ph_rows,key=lambda x:x["ratio"]); bf=max(frac_rows,key=lambda x:x["ratio"])
summary=dict(part="1",C1=C1,C_PS=core.C_PS,C_Dirac=core.C_DIRAC,
             droplet=dict(R=R,mass=drop.d.mass(),D=D1,I=I1),
             overlap=rows,phases=ph_rows,fractional=frac_rows,
             max_overlap=best,max_fractional=bf,
             max_ratio_all=max(best["ratio"],bf["ratio"]),
             exceeds_C1=bool(max(best["ratio"],bf["ratio"])>C1),
             exceeds_CPS=bool(core.exceeds_ps(max(best["ratio"],bf["ratio"]))),
             note="overlap rows were produced with settings calibrated at N=2 and carry a systematic error growing with N (measured at L/R=2 where the exact value is C_1: 7.4e-5 at N=3, 1.9e-3 at N=4, 1.9e-2 at N=6); the N=8 overlap scan is not present because it did not complete; fractional and phase rows are at the calibrated N<=3 settings",
             seconds=time.time()-t0)
(OUT/"part1_results.json").write_text(json.dumps(summary,indent=2,default=float)+"\n")
(OUT/"part1_log.txt").write_text("\n".join(lines)+"\n")
log(f"max overlap/phase {best['ratio']:.12f}; max fractional {bf['ratio']:.12f}")
