"""Two Lane-Emden droplets: exact exchange gap and geometric realization."""
import json
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.integrate import quad,solve_ivp
from scipy.optimize import brentq

OUT=Path(__file__).resolve().parent


def main():
    # Length unit is one droplet support radius. Centers at (+/-5,0,0).
    def zero(x,y):
        return y[0]
    zero.terminal,zero.direction=True,-1
    eps=1e-6
    ode=solve_ivp(lambda x,y:[y[1],-2*y[1]/x-y[0]**3],(eps,8),[1-eps**2/6,-eps/3],
                  method='DOP853',dense_output=True,events=zero,rtol=3e-13,atol=2e-15)
    xi=ode.t[-1]
    M=-xi*xi*ode.y[1,-1]
    distance=F(10)
    center=float(distance)/2
    def enclosed(R):
        def shell(s):
            cosmax=(R**2-center**2-s*s)/(2*center*s)
            area_fraction=np.clip((cosmax+1)/2,0,1)
            return area_fraction*xi**3*s*s*max(ode.sol(max(xi*s,eps))[0],0)**3/M
        return quad(shell,0,1,points=[min(1.,abs(R-center))],epsabs=1e-13)[0]
    records={}
    for name,per_drop,k in [('three_half_filled',F(3,4),3),('two_whole_droplets',F(1),4)]:
        Q=2*per_drop
        f=int(Q)+(Q-int(Q))**2
        edges=(Q**2-f)/2
        proxy_loss=edges/4
        physical_loss=per_drop**2/(distance-2)
        # Strictly positive mass in each shell below support ensures existence
        # by continuity. Edge/coulomb bounds do not depend on the numeric radius.
        radius=brentq(lambda r:enclosed(r)-float(per_drop),4,6,xtol=1e-13) if per_drop<1 else 6.
        values=dict(Q=Q,f=f,sector_mass=Q/k,exchange_block_HS2_for_each_pair=2*(per_drop/k)**2,
                    ordered_half_edge_deficit=edges,model_Hartree_deficit_lower=proxy_loss,
                    physical_Hartree_deficit_upper=physical_loss,physical_minus_model_lower=proxy_loss-physical_loss)
        records[name]=dict(exact={key:str(value) for key,value in values.items()},
                           numerical_mother_radius=radius,numerical_mass_per_drop=enclosed(radius))
    (OUT/'droplet_witness.json').write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps(records,indent=2))
if __name__=='__main__':
    main()
