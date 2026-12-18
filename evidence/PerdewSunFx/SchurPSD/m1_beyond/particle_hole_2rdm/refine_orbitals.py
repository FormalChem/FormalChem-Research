"""Re-evaluate the saved multi-center competitors using an independent Cartesian grid."""
import json
from pathlib import Path

import numpy as np
from orbital_search import Basis

OUT=Path(__file__).resolve().parent


def cartesian(b,C,spacing):
    # The finite Cartesian box extends 12 length units beyond every primitive.
    # Grid and spherical partition quadratures use unrelated nodes and weights.
    axes=[np.arange(b.loc[:,j].min()-12+.27*spacing,b.loc[:,j].max()+12,spacing) for j in range(3)]
    gaussian=[np.exp(-b.a*(axis[:,None]-b.loc[:,j])**2) for j,axis in enumerate(axes)]
    xy=(gaussian[0][:,None,:]*gaussian[1][None,:,:]).reshape(-1,len(b.a))
    coefficients=b.norm[:,None]*(b.T@C)
    mass=0.
    integral=0.
    for zz in gaussian[2]:
        orb=xy@(zz[:,None]*coefficients)
        rho=np.einsum('ij,ij->i',orb,orb.conj()).real
        mass+=rho.sum()
        integral+=np.sum(rho*np.cbrt(rho))
    return mass*spacing**3,integral*spacing**3


def main():
    ref=json.loads((OUT/'orbital_search.json').read_text())
    results={}
    for row in ref['cases']:
        if row['name']!='multi_center':
            continue
        n=row['rank']
        b=Basis(row['sites'],True)
        C=np.load(OUT/f'orbitals_{n}_multi_center.npy')
        ratio,X,I,mass=b.energy(C,b.grid((83,29,57)))
        rec=dict(fine_spherical=dict(ratio=ratio,mass=mass,I=I),X=X,cartesian={})
        for h in [.21,.15,.11]:
            total,den=cartesian(b,C,h)
            rec['cartesian'][str(h)]=dict(ratio=X/den,mass=total,I=den)
        results[str(n)]=rec
        print(n,rec,flush=True)
    (OUT/'refine_orbitals.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':
    main()
