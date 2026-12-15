"""A second, sharper uniform physical-core off-diagonal bound by single excitations.

On a spin sector, remove the two occupied core spin orbitals. In first quantization
of the resulting valence wavefunction, interactions not involving a core electron
preserve both occupancies. To avoid any exchange-norm estimate we use a direct
commutator instead: for one core spin orbital, antisymmetry bounds its total
occupation by one. Expanding [V,n_s]=sum_i [W_i,p_{s,i}], W_i=sum_{j!=i}v_ij,
is an identity. For any normalized antisymmetric a,c with n_s a=a, n_s c=0,
<c,V a>=sum_i <c,W_i p_i a>, since p_i c=0 individually. By Cauchy in the
index i, ||sum_i W_i p_i a||<=sqrt(N)*max_i||W_i p_i||. With two core spins,
Q=(1-n_up)+n_up(1-n_dn) is an orthogonal decomposition; use the two single-core
bounds in quadrature. This is an upper estimate, not a variance measurement.
"""
import json
from fractions import Fraction as F
from pathlib import Path
from math import isqrt

ROOT=Path(__file__).resolve().parent


def upper_sqrt(x,unit=10**10):
    return F(1+isqrt((x*unit**2).numerator//(x*unit**2).denominator),unit)


def main():
    data=json.loads((ROOT/'jastrow_continuum.json').read_text())
    z=F(data['z'])
    t=4+upper_sqrt(F(1,21))
    # A better one-center Coulomb-to-core bound than Hardy for ball ground
    # uses Newton/rearrangement and Hardy in radial form; only standard
    # translated Hardy is used here.
    B2=2*6*(5*2*t)**2
    B=upper_sqrt(B2)
    out=[]
    for row in data['continuum']:
        c=F(row['QHQ_lower']); L=F(row['continuum_E_lower'])
        # Explicit projection tilt result for beta=1000. delta=tanh(15/(4beta))<=15/(4beta).
        beta=1000
        delta=F(15,4*beta)
        qnew=c-(c-L)*delta**2-2*B*delta
        if qnew<=z:
            beta=2000
            delta=F(15,4*beta)
            qnew=c-(c-L)*delta**2-2*B*delta
        assert qnew>z
        out.append(dict(R=row['R'],transported_QHP_squared_upper=str(B2),
                       transported_Sz_norm_upper=str(B2/(c-z)),
                       cusp_correlated_beta=beta,cusp_correlated_Q_gap_lower=str(qnew-z),
                       cusp_correlated_Sz_over_AminusL_upper=str((qnew-L)/(qnew-z)),
                       certified_energy_lower=str(L)))
    (ROOT/'schur_core_bounds.json').write_text(json.dumps(
        dict(core_derivative_norm_upper=str(t),details="See schur_trial.py; no cancellation of the transported off-diagonal block",radii=out),indent=2)+'\n')


if __name__=='__main__':
    main()
