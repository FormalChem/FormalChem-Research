"""Price-filtered geometric inequalities with a separate rational replay.
Their normalization is the formal energy, i.e. y(theta,u)*theta^3.
These are diagnostics of LP prices only."""
import sys,json,time
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from blas_limits import local_serial
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'stage3_track_a1_3pt_2rdm'))
from lift import geometric,mark_specs,SHORT,LONG
from exact_marks import evaluate
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from dual_exchange import Archive,Mellin,base_rows,hat_cost
local_serial()
def diagnose(name):
    z=np.load(name+'.npz')
    t=np.repeat(z['tt'],len(z['uu']));u=np.tile(z['uu'],len(z['tt']))
    price=z['price'];E=t**3*price
    ids=np.flatnonzero((E>0)&(u>0))
    bind=ids[np.argsort(-E[ids])]
    ie=E[ids]
    def quant(a):
        k=np.argsort(a[ids]);s=np.cumsum(ie[k]);return a[ids][k[np.searchsorted(s,s[-1]*np.array([.1,.25,.5,.75,.9]))]].tolist()
    ratio=geometric(t[ids],u[ids])@ie
    specs=list(mark_specs())
    def frac(q):return F(str(q))
    sites=[tuple(map(F.from_float,v)) for v in zip(t[ids],u[ids],ie)]
    exact={}
    weak=[]
    for A,B,L in specs:
        IA=(A[0]**-4-A[1]**-4)/4;IB=(B[0]**-4-B[1]**-4)/4;h=1/(8*L)
        weak.append((IA+2*h*IB)/((2-2*h)*IA+2*h*IB))
    weak=ratio*weak
    for key,i in [('largest',np.argmax(ratio)),('additional',np.argmax(np.where(weak<1,ratio,0.)))]:
        A,B,L=specs[i];spec=(tuple(map(frac,A)),tuple(map(frac,B)),frac(L))
        exact[key]=evaluate(sites,spec)
        exact[key].update(dict(index=int(i),score=float(ratio[i]),plain=float(weak[i]),decimal_window=[list(A),list(B),L]))
    out=dict(positive_radius_count=len(ids),zero_radius_energy=float(E[u==0].sum()),price_objective=float(E.sum()),positive_energy=float(ie.sum()),
             A=float(E@((1+t)*u)),quantile_levels=[.1,.25,.5,.75,.9],theta=quant(t),u=quant(u),
             energy_fraction_theta_one=float(E[t==1].sum()/E.sum()),energy_fraction_u_lt_015=float(E[u<.15].sum()/E.sum()),
             largest_atoms_theta_u_energy=np.stack([t[bind],u[bind],E[bind]],axis=1)[:10].tolist(),
             triangular_cuts=len(ratio),violated=int(sum(ratio>1)),strong_only=int(sum((ratio>1)&(weak<1))),
             short=SHORT,long=LONG,exact=exact)
    print(json.dumps(out,allow_nan=False),flush=True)
    Path(name+'_support.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n')
if __name__=='__main__':
    for name in sys.argv[1:]:diagnose(name)
