"""Extract all stored LP prices and evaluate the contact + normalized annular compression."""
from pathlib import Path
import sys
import csv
from fractions import Fraction as F
import numpy as np
from scipy.linalg import eigh
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'non_gram_obstruction'))
from dual import Annuli


def load_prices():
    data = np.load(HERE.parent/'mellin_mod_converged.npz')
    i,j = np.nonzero(data['mu2d'])
    return data['theta_grid'][i],data['u_grid'][j],data['mu2d'][i,j]


def summary(t,u,price):
    energy = t**3*price
    physical = u*price
    with (HERE/'lp_atoms.csv').open('w') as f:
        table=csv.writer(f)
        table.writerow(['theta','u','lp_price','physical_radial_mass','formal_energy',
                        'exact_theta','exact_u','exact_price','exact_physical_mass','exact_formal_energy'])
        for th,r,y in zip(t,u,price):
            T,R,Y=map(lambda v:F(float(v)),(th,r,y))
            table.writerow([*(format(z,'.17g') for z in (th,r,y,r*y,th**3*y)),T,R,Y,R*Y,T**3*Y])
    print('positive_radius_energy',energy[u>0].sum(),'exact_binary_input_ratios','lp_atoms.csv')
    print('active_atoms',len(price),'positive_radius',np.count_nonzero(u),'A',physical@(t**3*(1+t)))
    print('quantile levels', [.01,.1,.25,.5,.75,.9,.99])
    def quant(z,w):
        i=np.argsort(z)
        return z[i[np.searchsorted(np.cumsum(w[i]),w.sum()*np.array([.01,.1,.25,.5,.75,.9,.99]))]]
    for tag,w in [('price',price),('mass',physical),('energy',energy)]:
        print(tag,'total',w.sum(),'diagonal_fraction',w[t==1].sum()/w.sum(),
              'fraction_u_le_0.15',w[u<=.15].sum()/w.sum(),'theta',quant(t,w).tolist(),'u',quant(u,w).tolist())
    print('zero_radius_price',price[u==0].sum(),'zero_radius_formal_energy',energy[u==0].sum())
    print('theta,radial mass,energy')
    for v in np.unique(t):
        g=t==v
        print(f'{v:.7f} {physical[g].sum():.12g} {energy[g].sum():.12g}')


def spectrum(t,u,price,bins=512):
    edges=np.r_[0,np.geomspace(.025,500,bins)]
    # Source design stores ordered off-diagonal coefficients. Hermitian averaging is essential.
    ann=Annuli(edges,False)
    H=np.zeros((ann.n,ann.n))
    for th in np.unique(t):
        sel=(t==th)&(u>0)
        if sel.any():
            H+=np.asarray(ann.design(th,u[sel]).T@price[sel]).reshape(H.shape)
    H=(H+H.T)/2
    H[0,0]=1
    vals,vec=eigh(H)
    hom=eigh(H[1:,1:],eigvals_only=True)
    ths=np.unique(t)
    k=np.r_[0,np.geomspace(1e-5,500,8192),200*np.pi]
    ft=np.array([np.sinc(np.outer(k,u[t==v])/np.pi)@(u[t==v]*price[t==v]) for v in ths])
    j=np.argmin(ft[-1]); print('diagonal transform min',ft[-1,j],'k',k[j])
    print('annular_compression bins',bins,'[0,500] H_min',vals[0],'homogeneous_min',hom[0],
          'count_eig_lt_-1e-10',sum(vals < -1e-10),'worst_v0',vec[0,0])
    np.savez_compressed(HERE/'archived_spectrum.npz',theta=ths,k=k,ft=ft,edges=edges,spectrum=vals,
                        homogeneous_spectrum=hom,worst_vector=vec[:,0])
    return H


if __name__=='__main__':
    t,u,price=load_prices()
    summary(t,u,price)
    spectrum(t,u,price)
    if "--print-atoms" in sys.argv:print((HERE/"lp_atoms.csv").read_text(),end="")
