"""Compact nonlocal probes under a phase boost in four continuum states."""
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.special import erf, spherical_jn
from projector_moments import states

OUT = Path(__file__).resolve().parent


def lane_state():
    eps = 1e-7
    def stop(r,y):
        return y[0]
    stop.terminal,stop.direction = True,-1
    sol = solve_ivp(lambda r,y:[y[1],-2*y[1]/r-y[0]**3],(eps,9),[1-eps**2/6,-eps/3],
                    events=stop,dense_output=True,rtol=3e-13,atol=2e-15,method='DOP853')
    R = sol.t[-1]
    M = -R**2*sol.y[1,-1]
    def dm(r):
        return r*r*sol.sol(max(eps,r))[0]**3/M
    def tprob(shift):
        return quad(lambda r:dm(r)*np.sinc(shift*r/np.pi),0,R,epsabs=2e-14,limit=500)[0]**2
    def moment(n):
        return quad(lambda r:dm(r)*(sol.sol(max(eps,r))[0]/M+1/R)**n,0,R,epsabs=2e-14)[0]
    return tprob,moment(2)-moment(1)**2


def fermi(t):
    # Unit Fermi radius, |h_hat(k)|²=pi^(-3/2) exp(-|k|²).
    # Transverse disk integration at each axial coordinate.
    return quad(lambda z: np.exp(-(z+t)**2)*(-np.expm1(z*z-1))/np.sqrt(np.pi),-1,1,epsabs=1e-15)[0]


def main():
    ts=[0.,2.,8.,40.,100.]
    tlane,variance=lane_state()
    rows={'UEG_continuum':[fermi(a) for a in ts], 'Lane_continuum':[tlane(a) for a in ts]}
    for name,loc,U,group in states():
        if name not in ('core_halo','random_3D'):
            continue
        h=np.ones(len(loc))/np.sqrt(len(loc))
        prob=[]
        for t in ts:
            s=.20*t
            form=3*spherical_jn(1,s)/s if s else 1.
            prob.append(float((np.abs((h*np.exp(1j*t*loc[:,0]))@U)**2).sum()*form**2))
        rows[name]=prob
    records={k:{'t':ts,'window_occupation':p,
                'G_covariance':[float(np.clip(x,0,1)*(1-np.clip(x,0,1))) for x in p]} for k,p in rows.items()}
    records['Lane_Coulomb_covariance']=variance
    records['UEG_Gaussian_t0_closed_form']=float(erf(1)-2*np.exp(-1)/np.sqrt(np.pi))
    (OUT/'gauge_boost.json').write_text(json.dumps(records,indent=2)+'\n')
    for name,rec in records.items():
        print(name,rec if not isinstance(rec,dict) else rec['G_covariance'])
if __name__=='__main__':
    main()
