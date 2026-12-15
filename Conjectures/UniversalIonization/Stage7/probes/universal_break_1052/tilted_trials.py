"""Additional non-axisymmetric seeds, rotating the dipole over log radius."""
from shell_search import BASE, DEG, NR, HERE, optimize, entry
import numpy as np
import json

def run():
    out={}
    u=np.arange(NR)
    k=np.linspace(-1,1,DEG+1)
    for power in ['4.65','4.63','4.62','4.6','4.7']:
        s=float(power)
        rows={}
        for rate in (0.085,0.15,0.26):
            z=np.empty((3,NR,DEG+1))
            for a in range(3):
                angle=rate*(u-70)+2*np.pi*a/3
                pop=np.exp(-((u-66)/24)**2-(s-1)*np.log(float(BASE))*(u-66)/2)
                z[a]=pop[:,None]*np.exp(4*np.cos(angle)[:,None]*k)
            val,mass=optimize(s,3,z)
            rows[str(rate)]=dict(search_value=val,counts=entry(mass))
        out[power]=rows
        print(power,[round(r['search_value'],9) for r in rows.values()],flush=True)
        (HERE/'tilted_shells.json').write_text(json.dumps(dict(base=str(BASE),degree=DEG,
                    radii=NR,axes=3,seeds=out),separators=(',',':'))+'\n')
if __name__=='__main__': run()
