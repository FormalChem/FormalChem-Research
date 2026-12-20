"""Numerical experiments with explicit scope.

For a smooth normalized shape mu away from the origin let b be the ratio
of the weighted Hartree repulsion to the attractive moment at unit mass
and charge. Along mu_L(x)=L^-3 mu(x/L), dimensionless total mass t,
the signed weighted potential is L^(s-1) t M_(s-1)(t b-1).
The weighted density kinetic term is proportional to L^(s-2);
the additive multiple of the unweighted energy gap is O(1) at infinity.
Thus every finite lambda fails to exclude t<1/b in the single combined
unconstrained density inequality. Shells can first be thickened: their
Coulomb integrals converge, and each fixed thickening has finite kinetic
density integral. In the ideal model with exact TF energy benchmark,
positive weighted kinetic term and exact direct Hartree term,
the critical ratio equals 1/beta_s, beta_s=inf_mu b, because TF gap>=0.
For smaller kinetic coefficient this lower bound on t_c still holds.
These are not admissible bound-state counterexamples to simultaneous
binding and energy inequalities. The physical Hamiltonian has no
lambda-dependent critical ratio.

An anticommutator form with a pure positive weighted LT bound is false:
psi=r^(-(s+1)/2) sin(pi log(r)/L), 1<r<exp(L), gives form divided by
int r^(s-2)|psi|^2 equal to (1-s^2)/4+pi^2/L^2. This is in the form
domain and may also be approximated there by smooth annular functions.
Use L=4*pi for the exact numbers. For the 1-RDM, the equally weighted
superposition of |12> and |34> has occupations (1/2,1/2,1/2,1/2).
A second state (|13>+|24>)/sqrt(2) has the same 1-RDM but a different
pair probability on (1,2). Exchange in a determinant lowers repulsion.
Ordinary LO controls the unweighted indirect energy, not a weighted
two-body expectation, and any genuine weighted bound needs its own proof.
Along TF scaling rho=Z^2 f(Z^(1/3)x) for a fixed regular profile, a
local exchange term int r^s rho^(4/3) scales as Z^((5-s)/3), weighted
direct and weighted kinetic as Z^((7-s)/3). This finite-moment scaling
should not be applied to the infinite-moment neutral TF tail (s>=4
for the weighted nuclear moment). No operator lower bound is assumed.
"""
import json
import os
from fractions import Fraction as F
from pathlib import Path
from math import factorial, sqrt

for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np


def trial_counts(s, n=110):
    # Convex combinations of uniform spherical measures on r_i=(41/40)^i.
    r=(41/40)**np.arange(n)
    d=r**(s-1)
    kernel=(r[:,None]**s+r[None,:]**s)/(2*np.maximum.outer(r,r))
    x=np.ones(n)/n
    v=kernel@x
    for step in range(24000):
        den=x@d
        q=(x@v)/den
        gradient=2*v-q*d
        i=int(np.argmin(gradient))
        j=int(np.argmax(np.where(x>0,gradient,-np.inf)))
        slope=gradient[i]-gradient[j]
        if slope>=-1.e-9:
            break
        curve=kernel[i,i]+kernel[j,j]-2*kernel[i,j]
        change=d[i]-d[j]
        limit=x[j]
        # Sign of the exact derivative along a pairwise mass transfer.
        def derivative(z):
            return den*slope + curve*z*(2*den+change*z)
        if derivative(limit)<=0:
            amount=limit
        else:
            low,high=0.,limit
            for _ in range(32):
                mid=(high+low)/2
                if derivative(mid)<0:
                    low=mid
                else:
                    high=mid
            amount=(low+high)/2
        x[i]+=amount
        x[j]-=amount
        v+=amount*(kernel[:,i]-kernel[:,j])
        if step%500==0:
            v=kernel@x
    return np.rint(10**8*x).astype(int).tolist()


def radical_interval(base, exponent):
    target=base**exponent.numerator
    d=exponent.denominator
    if d==1:
        return target,target
    lo,hi=F(1),max(F(2),target)
    for _ in range(70):
        mid=(lo+hi)/2
        if mid**d<=target:
            lo=mid
        else:
            hi=mid
    return lo,hi


def certified_upper(s, counts):
    base=F(41,40)
    total=sum(counts)
    radii=[base**i for i in range(len(counts))]
    lo,hi=radical_interval(base,s-1)
    # Node potential computed by Newton. Round upper endpoint to 6 decimals.
    numerator,denominator=F(0),F(0)
    for i,mass in enumerate(counts):
        if mass:
            field=sum(c*min(F(1),radii[i]/radii[j])
                      for j,c in enumerate(counts) if c)
            numerator+=mass*hi**i*field
            denominator+=mass*lo**i*total
    ratio=numerator/denominator
    return F(-(-ratio.numerator*10**6//ratio.denominator),10**6)


def angular_five():
    # Independent recomputation from an existing rational-angular trial.
    data=json.loads((Path(__file__).resolve().parent.parent/'universal_slope_3ch'/'ceiling.json').read_text())
    key=str(data['integer_power_trial_upper']['5']['trial'])
    counts=data['counts_by_trial'][key]
    b=F(data['radius_ratio'])
    types=data['signed_angular_degrees']
    def moment(k,l):
        m=abs(k)
        if l>m:
            return F(0)
        return F((-1 if k<0 and l%2 else 1)*factorial(m)*factorial(m+1),
                 factorial(m-l)*factorial(m+l+1))
    rows=[counts[i:i+len(types)] for i in range(0,len(counts),len(types))]
    profiles=[[sum(c*moment(k,l) for k,c in zip(types,row))
               for l in range(1+max(map(abs,types)))] for row in rows]
    den=sum(counts)*sum(row[0]*b**(4*i) for i,row in enumerate(profiles))
    num=sum(b**(5*i-max(i,j))*sum(x*y*b**(-abs(i-j)*l)
            for l,(x,y) in enumerate(zip(a,c))) for i,a in enumerate(profiles)
            for j,c in enumerate(profiles))
    q=num/den
    ceiling=F(data['integer_power_trial_upper']['5']['upper'])
    assert q<=ceiling
    return ceiling


def main():
    out={}
    for s in map(F,('2','3','4','4.3','4.5','5')):
        counts=trial_counts(float(s))
        radial=certified_upper(s,counts)
        cap=min(radial,angular_five()) if s==5 else radial
        assert 1/cap>F(1052,1000)
        out[str(s)]=dict(radius_ratio="41/40", radial_integer_counts=counts,
                         radial_upper=str(radial), beta_upper=str(cap),
                         threshold_lower=str(1/cap),threshold_lower_decimal=float(1/cap),
                         kinetic_counterexample=str((1-s**2)/4+F(1,16)),
                         weighted_exchange_Z_power=str((5-s)/3),
                         weighted_direct_Z_power=str((7-s)/3))
        print(f"s={str(s):>5}   beta <= {float(cap):.6f}   t_c >= {float(1/cap):.8f}")
    # Exact-TF density-model upper endpoints, using beta bounds for full
    # angular measures. At s=2 the l>=1 channels have positive kernels
    # exp(-(2l+1)|u|) cosh(2u); l=0 admits the pointwise lower bound
    # (1+x^2)/(1+x)>=2(sqrt(2)-1), 0<=x<=1.
    limits={'2': ('(1+sqrt(2))/2',(1+sqrt(2))/2)}
    source=Path(__file__).resolve().parent.parent/'universal_slope_3ch'
    for key,label in [('3','verified_3.0_3.json'),('4','verified_4.0_extended.json'),
                      ('43/10','verified_4.3_extended.json'),('9/2','verified_4.5_extended.json'),
                      ('5','verified_5.0_3.json')]:
        bound=1/F(json.loads((source/label).read_text())['kappa'])
        limits[key]=(str(bound),float(bound))
    for key,(expr,number) in limits.items():
        out[key]['ideal_model_threshold_upper']=expr
        out[key]['ideal_model_threshold_upper_decimal']=number
        assert out[key]['threshold_lower_decimal']<=number
    results={"scope":"Unconstrained combined Hartree density model for all finite lambda>=0; certified one-sided threshold bounds",
             "critical_ratio_full_quantum_functional":"undefined for the proposed uncorrected operator replacement",
             "exact_TF_model":"t_c=1/beta_s for the exact neutral TF energy reference and positive weighted kinetic term",
             "lt_to_tf_kinetic_ratio":1.456**(-2/3),
             "relative_neutral_energy_gap_from_LT_coefficient":1.456**(2/3)-1,
             "pure_two_fermion_occupations":["1/2"]*4,
             "probabilities_of_joint_occupation_of_1_and_2":["1/2","0"],
             "sharp_ball_counterexample":"Opposite unit spherical shells at R-e and R+e give enclosed charge 1 and D=(1/(R-e)-1/(R+e))/2 -> 0.",
             "mean_density_counterexample":"Add Q on a smooth annulus obtained by dilation L; D(excess)=O(Q^2/L), with arbitrary fixed Q.",
             "s":out}
    Path(__file__).with_name("power_obstructions.json").write_text(
        json.dumps(results,indent=2)+"\n")


if __name__=='__main__':
    main()
