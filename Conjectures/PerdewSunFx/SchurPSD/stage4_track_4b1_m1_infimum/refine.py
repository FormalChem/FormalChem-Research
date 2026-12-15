"""Deterministic one-pass hat repair with the 1B Gram factors frozen.

At radius u_j the other argument t*u_j is <= u_j. Once all earlier
values are fixed, the constraint is linear in the single unknown h_j
(including the contribution t^6 h(t u_j) on the current interval).
The maximum of the sampled lower bounds supplies a proposal only.
"""
import json
from pathlib import Path
import numpy as np
from repair import WORK, vals, residual, peak, rational, save_json, hat_cost


def refine():
    z = json.loads(Path('extended.json').read_text())
    k, h = vals(z['knots']), vals(z['h'])
    # Keep the origin and tail exactly as in the first lift. Retain all breakpoints.
    part = np.flatnonzero((k[:-1]>=.15)&(k[:-1]<1.85))
    seg = np.arange(8)/8
    new = np.unique(np.r_[k,(k[part,None]+np.diff(k)[part,None]*seg).ravel()])
    idx = np.flatnonzero((new>k[part[0]])&(new<k[part[-1]+1]))
    t = np.unique(np.r_[np.geomspace(.0001,.045,220),np.linspace(.045,.30,601),
                        np.linspace(.30,1.,901),.9999,.999999])
    old = np.interp(new,k,h)
    values = old.copy()
    u = new[idx]
    # Smooth part evaluated with the previously rationalized coefficients.
    F0 = residual(z,t,u)+old[idx]+t[:,None]**6*np.interp(t[:,None]*u,k,h)
    for column, j in enumerate(idx):
        x = t*new[j]
        l = new[j-1]
        frac = np.maximum(0.,(x-l)/(new[j]-l))
        prev = (1-frac)*np.interp(x,new[:j],values[:j])
        low = np.max((F0[:,column]-t**6*prev)/(1+t**6*frac))
        pad = (2.5e-7+7.e-7*np.clip((.75-new[j])/.45,0,1))*np.clip((1.94-new[j])/.22,0,1)
        values[j] = max(low,0.)+pad
    # A convex combination protects narrow peaks between sampled angles.
    values = .94*values+.06*old
    z['knots'] = [rational(v,35) for v in new]
    z['h'] = [rational(v,48) for v in values]
    delta = float(hat_cost(new)@(vals(z['h'])-old)[:-1])
    print('knots',len(new),'cost change',delta,flush=True)
    ts = np.unique(np.r_[np.geomspace(2.32e-10,.007,99),np.geomspace(.0071,.03731,73),
                         np.linspace(.03761,.12631,163),np.linspace(.12583,.99978,451),
                         np.linspace(.195731,.243761,95),.99999937,1.])
    us = np.r_[0.,new[:-1]+.5217*np.diff(new),np.geomspace(96.91,1.e5,21)]
    check = peak(residual(z,ts,us),ts,us)
    print('offset',check,flush=True)
    save_json(WORK/'refined_holdout.json',dict(independent_after_repair=check,
              mesh=[len(t),len(idx)],hat_cost_change=delta))
    save_json(WORK/'refined.json',z)


if __name__=='__main__':
    refine()
