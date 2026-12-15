"""Run with one BLAS thread and Python -B. Confinement and localized core probes."""
from pathlib import Path
from math import comb, pi, sqrt
import json
import numpy as np
from orbitals import basis, ci_matrix, fci
from pqg import PQG

ROOT=Path(__file__).resolve().parent
def section(radius,order=96):
    h,weighted,v,vc,ell=basis(radius,order)
    return h,weighted,v,vc,ell

def main():
    result={'basis':'Three s functions and one p_z; both spins. See orbitals.py for exponents.',
            'reference_Ha':-14.667356,'units':'Hartree unless explicitly normalized',
            'solver':'floating primal/dual estimates, no interval rounding',
            'box':[], 'core':[], 'continuum_lower_method':'min-max hydrogenic Pauli sum plus N(N-1)/(4R)',
            'weighted_net_without_moments':'-infinity','weights':'beta=16, g(r)=-4r',
            'true_box_eigenvalues':'unknown','continuum_PQG':'not_run','ordered_moment_extension':'see moment_split.json and diffuse_ceiling.json'}
    for r in [8,12,16,20,25]:
        h,w,v,vc,ell=section(r)
        fine=section(r,144)
        err=max(float(np.max(abs(a-b))) for a,b in zip((h,w,v,vc),fine))
        for n in [4,5,6]:
            ci=fci(h,v,n)
            # At exactly two holes Q is a trace-one density on wedge^2; P and G follow.
            # The electron D is reconstructed from Q and its one-hole contraction.
            if n==6:
                pq={'two_hole_exact_PQG_float':ci}
            else:
                pq=PQG(ell,n).solve(h,v)
            low=-16-2*(n-2)+comb(n,2)/(2*r)
            row=dict(radius=r,N=n,FCI_float=ci,PQG=pq,continuum_lower=low,
                     max_matrix_change_96_to_144=err,ims_six_uniform_R1_half=6*pi**2/(2*r**2))
            result['box'].append(row)
            print(r,n,ci,pq,flush=True)
        if r==25:
            beta=16.
            heff=h+w/beta
            pauli=float(2*sum(np.linalg.eigvalsh(heff)[:3]))
            for name,kernel in [('full',v),('core_r_le_1',vc)]:
                for eta in [0.0,0.25,0.5,1.0]:
                    val=fci(heff,eta*kernel,6)
                    result['core'].append(dict(kernel=name,eta=eta,PQG_equals_FCI_per_beta=val,
                                              pauli_per_beta=pauli,gain_per_beta=val-pauli))
        (ROOT/'spectra.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':
    main()
