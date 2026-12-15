"""Replay the shell lower endpoint and probe one finite SDP with new cuts."""
from fractions import Fraction as F
from pathlib import Path
import sys
import json
import time
import numpy as np

SQUEEZE = Path('../stage5_track_5a_m1_squeeze')
sys.path.insert(0, str(SQUEEZE))
import primal_bounds as pb
import primal_search as ps
from certify_laguerre import strict, write_json, PROBE


def shells(audit):
    frozen = audit['full_spectrum']
    base = pb.shell_proof(audit['profile'])
    if json.loads(json.dumps(base,allow_nan=False)) != frozen:
        raise ArithmeticError('frozen shell replay')
    pb.REF = 2**40
    refined = pb.shell_proof(audit['profile'])
    gain = F(refined['E_lower_exact']) - F(frozen['E_lower_exact'])
    return dict(stage5_lower=frozen['E_lower'], stage5_replayed=True,
                refined=refined, gain_exact=str(gain), gain=float(gain))


def finite(audit):
    with np.load(PROBE/'coarse.npz') as z:
        d = ps.Model(float(z['h']),z['J'],z['R'],z['D'])
    seed = np.array(audit['numerical_search']['candidates'][-1])
    cuts,initial = ps.cut(d,seed,3,.334,.004,900.)
    r = np.unique(np.r_[0.,np.arange(.0007,.1,.0017),np.arange(.1,.9,.004),np.arange(.9,3.4,.012)])
    M = d.M(r,12)
    prior = [float(F(v['k_left'])) for v in audit['compact_arb_rejections']]
    kd = np.unique(np.r_[np.arange(.0,115,.145),np.geomspace(115,1800,245),prior])
    D = np.zeros((len(kd),d.n))
    D[:,d.groups[0]] = d.diagonal(kd)*(1+(kd/7)**2)[:,None]
    S = d.symbol(np.linspace(0,np.pi/d.h,401))
    cap = np.vstack([d.A,M,-S,-D]), np.r_[np.ones(1+len(r)),np.zeros(len(kd)+len(S))]
    x,training = ps.optimize(d,cap,1/np.maximum(1,M.max(0)),cuts,.334,.125,82.)
    np.savez('.work/primal.npz',x=x)
    post = ps.cut(d,x,4,.767,.003,1200.)[1]
    k = np.arange(1,150000)*.001
    diag = d.diagonal(k)@x[d.groups[0]]
    center = F(1+int(np.argmin(diag)),1000)
    width = F('1e-12')
    A = pb.A
    with pb.ctx.workprec(192):
        b = A(center).union(A(center+width))
        diag_val = A(float(x[-1]))/(1+(b/A(float(d.D[-1])))**2)**2
        for j in d.groups[0][:-1]:
            q = b*A(float(d.R[j]))
            sinc = q.sin()/q if d.R[j] else pb.arb(1)
            diag_val += A(float(x[j]))*sinc*(-(b*A(float(d.D[j])))**2/2).exp()
        off = 4*sum(A(float(x[j])) for j in np.where(d.J>0)[0])/(3*A(d.h))
        upper = 2*diag_val+off*A(width/center)
        reject = dict(k_left=str(center),k_width=str(width),omega=0,
                      log_indicator_rayleigh_upper=upper.str(22),rejected=bool(upper<0))
    return dict(training=training,E_clipped=d.E@x,A=d.A@x,M_sampled_max=max(M@x),
                seed_k_min=initial['K_min'],post_k_min=post['K_min'],
                post_min_quadrature=min(v['step_quadrature'] for v in post['vectors']),
                compact_arb=reject,full_spectrum_certified=False)


if __name__=='__main__':
    start = time.monotonic()
    audit = strict(SQUEEZE/'primal_audit.json')
    shell = shells(audit)
    write_json('.work/shell.json',shell)
    print(shell['refined']['E_lower'],shell['gain'],flush=True)
    trial = finite(audit)
    print(trial,flush=True)
    write_json('.work/primal.json',dict(shell=shell,sdp=trial,seconds=time.monotonic()-start))
