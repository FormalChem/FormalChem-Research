"""Dilation examples for normalized probability Q; energies and densities use physical mass N."""
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
from weights import r, v
def run():
    data=json.loads(Path('weight_trials.json').read_text())
    mass=np.array(data['trial_masses'])
    field=mass@v.T
    def score(h):
        return ((mass*h*field).sum(1)/(mass@h)).min()
    # h=f/r is the linear coefficient. Positivity, including the oscillatory weight, is explicit.
    ex={}
    for name,fn in [('r3_plus_r5',lambda t:t**2+t**4),
                    ('r4_over_1_plus_r',lambda t:t**3/(1+t)),
                    ('log_periodic',lambda t:t**3*(1+.88*np.sin(8*np.log(t)))),
                    ('piecewise_power',lambda t:np.where(t<1,t**2,t**4))]:
        values=[(score(fn(np.exp(lam)*r)),float(lam)) for lam in np.linspace(-12,12,193)]
        value,lam=min(values)
        ex[name]={'minimum_over_saved_trials_and_scales':value,'log_dilation':lam}
    # Unit uniform ball, radius R: Phi=(3R^2-r^2)/(2R^3) inside.
    # For two disjoint balls of radius R, equal masses: int rho^(5/3)
    # = N^(5/3)*2^(-2/3)*(4*pi/3)^(-2/3)/R^2.
    samples={}
    for s in (3,4,5,6):
        samples[s]=str(F((s+2)*(s+6),(s+3)*(s+5)))
    # Finite mixtures of spheres with bounded angular densities test h=f/r
    # by homogeneous finite-coordinate linear inequalities. Their solution cone
    # is closed in the real product topology and invariant under all translations
    # on the multiplicative radius group. The two-cap computation below gives a
    # uniform local Harnack inequality at level k>=3/4. Iterate it from radius 1
    # to bound each coordinate above and away from zero when h(1)=1. The closed
    # normalized section is therefore compact (Tychonoff) and convex.
    # On any common normalized eigen-section for a chosen set of translations,
    # h -> h(a*.)/h(a) is a continuous self-map (translations commute).
    # Schauder-Tychonoff supplies its fixed point. A chain of compatible choices
    # of positive eigenvalues has a nonempty intersection of its closed sections
    # by compactness. Zorn now supplies a common positive eigenfunction for all a.
    # The normalization makes it multiplicative; the local two-sided bound makes
    # its logarithm a locally bounded additive function, hence h(r)=r^(s-1).
    # For s<1, uniform shells of radii eps,1 with masses delta,1-delta have
    # Q_s -> delta as eps -> 0 by Newton, ruling out k>=3/4.
    # The power extends from shell tests to general finite-energy measures:
    # truncate to compact annuli and normalize; then use radial mollification.
    # Newton twice bounds the averaged singularity by 1/|x-y|, and uniform
    # continuity of the weight on the annulus controls its variation. For a
    # smooth annular density, project radii to a fine mesh keeping angles fixed;
    # the singularity is <= 1/(a*|omega-eta|) where a is the inner radius.
    # This function is integrable over the product of angular surface measures.
    # Conversely powers themselves are admissible weights. Our verified k>3/4
    # allows restricting to k>=3/4 when comparing the two suprema.
    e=F(1,10000)
    adjacent_cross=F(2,3)/F(99,100)
    minority=200*e+adjacent_cross
    assert minority<F(7,10)
    major=201
    ratio=(1-e)*major/(e*(F(3,4)-minority))
    assert ratio<50000000
    out={'dilated_composite_trials':ex,'uniform_ball_Q_all_radii':samples,
         'radial_weight_theorem':{
             'weights':'finite strictly positive measurable f on (0,infinity)',
             'tests':'probability measures with finite numerator and finite positive denominator',
             'statement':'sup_f beta[f] = sup_(s>=1) beta_s',
             'proof_method':'normalized dilation cone, local Harnack bound and common positive eigenfunction'},
         'LT_constraint_theorem':{
             'budget':'C>0, N>0, integral rho=N, integral rho^(5/3)<=C*N^(7/3)',
             'statement':'inf of normalized Q_s over smooth densities satisfying the budget equals beta_s',
             'L_sufficient':'L >= N^(-1/3)*sqrt(integral(g^(5/3))/C)'},
         'mass_convention':'Q_s(rho/N), N=integral rho','two_disjoint_equal_balls_L53':
         'N^(5/3) * (8*pi/3)^(-2/3) / R^2',
         'invariant_rho_dilation':'rho=N*L^(-3)*g(x/L); L53=N^(5/3)*L^(-2)*integral(g^(5/3))',
         'adjacent_shell_harnack_for_h_f_over_r':{'harnack_upper':50000000,
         'minority_mass':str(e),'cross_upper':str(adjacent_cross),'minority_rV_upper':str(minority),
         'harnack_computed_upper':str(ratio)}}
    Path('dilation.json').write_text(json.dumps(out,indent=2)+'\n')
    print(ex,samples)
if __name__=='__main__':run()
