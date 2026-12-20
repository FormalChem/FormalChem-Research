"""Analytic finite-mode optima for equal azimuthal sectors of a round ball."""
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.special import roots_legendre, spherical_jn
import mpmath as mp

OUT = Path(__file__).resolve().parent
VOLUME = 4*np.pi/3


def uniform_weights(k, cutoff=160):
    theta, weights = roots_legendre(cutoff+48)
    theta = (1+theta)*np.pi/2
    weights *= np.pi/4*np.sin(theta)
    t, s = np.cos(theta),np.sin(theta)
    sectors = np.arange(k)
    spectrum = np.zeros((cutoff+1,k))
    pmm = np.ones_like(t)
    for m in range(cutoff+1):
        if m:
            pmm = -np.sqrt((2*m-1)/(2*m))*s*pmm
        prev, current = np.zeros_like(t),pmm.copy()
        factor = (1 if m==0 else 2)*np.sinc(m/k)**2*np.cos(2*np.pi*m*sectors/k)
        for ell in range(m,cutoff+1):
            spectrum[ell] += (weights@current)**2*factor
            den = np.sqrt((ell+1)**2-m*m)
            nxt = (2*ell+1)*t/den*current - np.sqrt(ell**2-m*m)/den*prev
            prev,current = current,nxt
    ell = np.arange(cutoff+1)
    radial = 18/(5*(ell+3))
    ws = radial@spectrum
    remainder_budget = k-(2*ell+1)@spectrum[:,0]
    tail = remainder_budget*18/(5*(cutoff+4)*(2*cutoff+3))
    return ws,tail


def lane():
    eps = 1e-6
    def stop(r,u):
        return u[0]
    stop.terminal = True
    stop.direction = -1
    ode = solve_ivp(lambda r,y: [y[1],-2*y[1]/r-y[0]**3],(eps,9),[1-eps*eps/6,-eps/3],
                    rtol=3e-13,atol=2e-15,method='DOP853',events=stop,dense_output=True)
    radius = ode.t[-1]
    mass = -radius**2*ode.y[1,-1]
    def u(r):
        return ode.sol(max(r,eps))[0]
    def dm(r):
        return r*r*u(r)**3/mass
    def m(r):
        return -r*r*ode.sol(max(r,eps))[1]/mass
    x = quad(lambda r:m(r)*dm(r)/r,0,radius,epsabs=1e-13)[0]
    den = quad(lambda r:4*np.pi*r*r*(u(r)**3/(4*np.pi*mass))**(4/3),0,radius,epsabs=1e-13)[0]
    return dict(first_zero=radius,emden_mass=mass,X=x,I=den,ratio=x/den,
                formula=.75*(4*np.pi)**(1/3)/mass**(2/3))


def main():
    results = {}
    for k in [2,3,4,8]:
        Q = k/2
        density = Q/VOLUME
        I = VOLUME*density**(4/3)
        w,tail = uniform_weights(k)
        # All equal off-diagonal weights for k=3. For even k adjacent matching saturates.
        edge_sum = .25 if k==3 else k/8
        xmax = k*w[0]/8 + edge_sum*w[1]
        kf = (6*np.pi**2*density)**(1/3)
        physical = 2*np.pi*density**(2/3)*quad(
            lambda r:r*(3*spherical_jn(1,kf*r)/(kf*r))**2*(1-.75*r+r**3/16),0,2)[0]
        results[str(k)] = dict(Q=Q,w=w.tolist(),I=I,finite_mode_X=xmax,finite_mode_X_over_I=xmax/I,
                               infinite_series_tail_over_I=(k/8+edge_sum)*tail/I,
                               actual_Fermi_gas_X_within_ball_over_I=physical)
    results['rank1_lane'] = lane()
    results['physical_infinite_UEG']=.75*(6/np.pi)**(1/3)
    results['single_ball_UEG_cap']=float(VOLUME**(4/3)/(6*np.pi)*(-4.5)*mp.zeta(mp.mpf(1)/3))
    (OUT/'sector_extrema.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=1))
if __name__=='__main__':
    main()
