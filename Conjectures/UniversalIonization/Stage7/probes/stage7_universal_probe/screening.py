"""Scalar arithmetic and analytic dependencies of an alternative screening proof.
Convention H=-Delta/2-Z/r+repulsion, D=half the Coulomb integral.
This module checks constants only. The operator arguments are derivations
to be formalized, not imported axioms or a compiled theorem.

1. Set N>Z, so N<=2Z by the integer Lieb bound. Choose the normalized
ground state as in normalized_threshold_ground_state (also at threshold).
Let n be the rotational average of its number density, T the kinetic
energy, A=int n/r and m(t)=int_{B_t} n. Virial and hydrogen filling give
A <= (8/3)(11449/10000) Z N^(1/3) <= 4 Z^(4/3).

2. Variational upper bounds needed below. For the ground-state 1-RDM,
dephase the spin blocks and average with complex conjugation. This preserves
T,density,Pauli. In addition to this matrix use (a) localization chi gamma chi
with 0<=chi<=1 radial and (b) extra partially filled real orthogonal orbitals
on the complement of its support, total trace <=N. In each case the upper
bound on E_N is the kinetic energy plus V(n')=D(n')-Z int n'/r, where n'
is the *rotational average* of this trial density. No assertion of radial
symmetry of the ground state is needed. A direct construction:
 - Use finite sums over a tail Hilbert basis in each spin component of a
   fixed-coordinate slice times sqrt(N). Split each into real and imaginary
   parts. Bessel/Pauli bounds the resulting real frame operator by I in
   each spin block, since the inequality for a real test vector sums
   squared real and imaginary contractions. Parseval for values and weak
   gradients gives increasing densities and convergence of kinetic energies
   for localized as well as unlocalized sums. The graph-domain version of
   the slice formulas follows by H1 approximation and testing derivatives.
 - Finite averages over rotations preserve trace, Pauli, T and attraction.
   Real spectral diagonalization in each spin block gives occupations in
   [0,1]. In the occupation energy with interactions J_ij-K_ij>=0, move
   two fractional occupations in opposite directions. The quadratic is
   concave, so choose an endpoint without increasing energy, and round
   any final single occupation by linearity (ceil(trace)<=N). Apply Slater
   variational and monotonicity in the electron number. The weighted HF
   interaction is bounded above by direct energy since total exchange,
   including diagonals, integrates a squared kernel in each spin block.
 - Average the inequality over M independent Haar rotations. The expected
   direct energy is (1-1/M)D(n'_finite)+D(rho'_finite)/M. Take M to
   infinity, then increase the frame length. Coulomb integrals for finite
   H1 orbitals are finite by translated Hardy and Cauchy. For the radial
   limit use monotone convergence and Newton, D(n')<=mass(n')*A'/2.
   This avoids an infinite-operator spectral decomposition or existence
   theorem for a self-consistent minimizer. A weakly convergent kinetic
   approximation alone would not suffice for this upper bound.

3. For each configuration X smear each point by a uniform sphere of
radius d=Z^(-5/6)/4. Write m_X for this measure, K_X=D(m_X-n).
Newton bounds each smeared interaction by the original, with self energy
1/(2d). Since U_n(x)=int dm(s)/max(|x|,s), translation by <=d loses at
most d A/|x|, by subtracting the two reciprocal maxima. Thus
 E_N >= T + V(n) + E K_X - N/(2d) - d A^2.
Together with step 2 this gives E K_X <= K=8 Z^(11/6) and
 V(n) <= V(n') + T'-T + K for every trial used below.
For two radial densities their potential-energy difference is one half
the integral of [(Z-m(t))^2-(Z-m'(t))^2]/t^2 by Newton and layer cake.
Use differences, never integrate Z^2/t^2 alone at zero.

4. Exterior at scale u. Take xi=clip(2-r/u,0,1), theta=clip(r/u-4,0,1),
M=sum theta_i^2, S=sqrt(E M^2), q(t)=(Z-m(t))_+. For |x|>=4u set
F_x(y)=xi(y)|x|/|x-y| (zero outside the support). Lip <=3/u,
int |grad F_x|^2 <=96*pi*u. The Coulomb dual inequality
|int F_x (m_X-n)|<=sqrt(K_X/(2*pi))*||grad F_x||_2 therefore costs
<=7 sqrt(u K_X). It follows by integrating the Newton kernel against
-Delta F_x/(4*pi) and using positivity, then approximating in H1 and
uniformly. For finite-energy signed measures, positivity follows by
integrating Gaussian positive kernels against dt/sqrt(pi*t).
Newton gives int F_x n>=m(u). Thus for theta_i>0 the inner particles
screen by >= Z-q(u)-3Nd/u-7 sqrt(u K_X). Since xi+theta^2<=1,
the remaining ordered sum contributes >=(M^2-M)/2 by triangle.
Test the weak equation with sum_i theta_i^2 min(r_i,L). On deletion
the spectator form is >=E_N. The kinetic cost is <=7N/(2u) since
|grad(theta sqrt(min(r,L)))| <=(sqrt(5)+1/4)/sqrt(u). Use bounded
Lipschitz multiplier approximation first, then monotone convergence
for pairs and domination for the nuclear term, including threshold states.
Cauchy gives S^2 <= (1+2q(u)+6Nd/u+14 sqrt(u K)) S + 7N/u.
As E M<=S and N-E M<=m(5u), this gives
 N-Z <= m(5u)-Z + 1+2q(u)+6Nd/u+14 sqrt(uK)+sqrt(7N/u).     (*)

5. Near case. Let R=(5/2)Z^(-1/18), Y=Z^(1/9)>180 (otherwise Lieb).
If m(5R)>=Z, take m(a)=Z by continuity. Then 1/(4Z^(1/3))<=a<=5R.
Localize with a cosine transition of width w=lambda*a, lambda=2/Y^2,
starting at b in [a-w,a]. By continuity choose b so retained trace is
exactly Z. Complementary sine and IMS cost <=pi^2 N/(8w^2).
For t<=b the cumulative charges coincide. In the transition the trial
deficit is between 0 and Z, and past b+w it vanishes. Hence
 (m(5a)-Z)^2/(10a) <= K+pi^2 N/(8w^2)+Z^2 w/(2b(b+w))
                    <= K+(5/2)Z/w^2+lambda Z^2/a.
Use (*) with u=a, q(a)=0.

6. Far case m(5R)<Z. For r<=R localize with a cosine on [r,17r/16].
Add Z minus retained trace using Z orthogonal Dirichlet sine products
in [17r/16,19r/16] x [-r/16,r/16]^2, spin up, equal fractional
occupation. Modes have each index <=ceil(Z^(1/3)). This cube lies
inside B_(6r/5). The IMS and orbital costs sum to <=4480 Z^(5/3)/r^2.
The trial cumulative equals m up to r, then its deficit decreases from
q(r) to zero by 6r/5. The actual deficit on [r,2r] is >=q(2r).
Thus q(2r)^2/(4r) <= K+4480 Z^(5/3)/r^2 + q(r)^2/(12r).
Iterate from r=R/2 downwards. The remainder <=3^(-j) Z^2 vanishes.
 q(R)^2 <= (12/5) K R + 107520 Z^(5/3)/R.
Apply (*) with u=R and m(5R)<Z.

All fractions below bound these expressions after division by Z^(8/9)
(or Z^(16/9) for squares). This route requires neither an assumed TF
energy expansion nor a bound on the mean density alone.
"""
from fractions import Fraction as F

def run():
    pi=F(22,7)
    # Helpers raise on failure even if the interpreter disables assertions.
    margins={}
    def le(key,x,y):
        margin=F(y)-x
        if margin<0: raise ArithmeticError(key)
        margins[key]=str(margin)
    le('nuclear',2*(F(8,3)*F(11449,10000))**3,4**3)
    le('configuration',F(2,2)*4+F(1,4)*4**2,8)
    le('coulomb_dual',F(9*4*8,3*2),7**2)
    le('gradient', (F(9,4)+F(1,4))**2,7)
    le('sqrt5',5,F(9,4)**2)
    le('cube_support',F(19**2+2,16**2),F(6,5)**2)
    le('ims',2*pi**2/8,F(5,2))
    le('kinetic_cube',2*pi**2*16**2/8+F(3,2)*pi**2*4*8**2,4480)
    le('TF_interior_dual',F(8*61,3),13**2)
    z0=180
    b=F(5,2)
    le('w/a',F(2,z0**2),F(1,2))
    K=8
    # All powers of Z must be bounded by Z^(16/9) in the squared estimate.
    for name,expo in [('K_R',F(11,6)-F(1,18)),('transition',2-F(2,9)),
                      ('ims_crossing',1+F(1,3)+F(4,9)),('cube',F(5,3)+F(1,18)+F(1,18))]:
        le(name,expo,F(16,9))
    le('near_mass_sq',10*(5*b*K+F(2)+F(5,2)*4/4),33**2)
    le('near_field_sq',14**2*5*b*K,140**2)
    le('far_iterate_K',F(4,2)/(1-F(1,6)),F(12,5))
    le('far_iterate_cube',F(8*4480)/(1-F(2,3)),107520)
    le('sqrt_Y',13**2,z0)
    le('far_deficit_sq',F(12,5)*K*b+107520/(b*13),58**2)
    le('far_field_sq',14**2*K*b,63**2)
    # Both scales are >=Z^(-1/3)/4. Hence the other terms in (*) are
    # <=1+12 Z^(1/2)+8 Z^(2/3) <=21 Z^(2/3) <= Z^(8/9).
    le('root_N',7*2*4,8**2)
    le('small_terms',21,z0**2)
    le('near_total',33+140+1,z0)
    le('far_total',2*58+63+1,z0)
    modules=[
       ['finite spin frames, graph-domain Parseval, contraction',4,6,3000,5500],
       ['real spectral diagonalization, rounding, radial averaging',5,8,4200,7600],
       ['positive Coulomb form, smearing, signed duality',5,8,4000,7500],
       ['bounded exterior multipliers and removal',3,5,2300,4200],
       ['radial comparison, IMS, cube orbitals, two cases',5,8,3500,6200],
       ['dyadic iteration, constants, physical statement',2,3,900,1800]]
    totals=[sum(row[i] for row in modules) for i in range(1,5)]
    return dict(candidate='N <= Z + 180 Z^(8/9)',alpha='8/9',epsilon='1/9',C=180,
        units='Hartree, spin degeneracy 2',trivial_through=str(180**9),
        sufficient_crossing_vs_published=str((180*94807//5193+1)**9),
        configuration_energy='E D(m_X-n) <= 8 Z^(11/6)',radius='(5/2) Z^(-1/18)',
        proof='screening.py module docstring, steps 1-6',constant_margins=margins,
        status=dict(arithmetic='passed',operator_Lean='not_run',independent_review='not_run'),
        effort_estimate_columns=['work','min_modules','max_modules','min_LOC','max_LOC'],
        effort_estimate=modules,totals_estimate=totals,
        historical_input='SSS (13), Lemma 5 require configuration control. A scalar energy bracket or D(mean density-TF) alone does not supply that input.',
        tf_exponents={str(delta):str(1-F(3,7)*delta) for delta in (F(2,33),F(2,9),F(1,3),F(3,8),F(2,3))},
        tf_scope='If E D(m_X-n_TF) <= K0 Z^(7/3-delta), TF tail <= A/R^3, d<=Z^(-2/3), use R=Z^(-1/3+delta/7), 0<delta<=2/3, C=2A+27sqrt(K0)+21. For an external reference n_TF, the interior term N-E M must additionally use H=1-theta^2, Lip<=2/R and integral |grad H|^2 <= (16pi/3)*61 R. This adds 13sqrt(RK)+2Nd/R.',
        tf_already_probed=['configuration_screening.py: unit Laplacian, 544 Z^(75/77)',
                           'multiscale_screening.py: unit Laplacian, 87512 Z^(19/21)'],
        primary_sources=['https://doi.org/10.1007/BF02161416',
            'https://seco.risklab.ca/wp-content/uploads/2023/01/Bound-on-the-Ionization-Energy-of-Large-Atoms.pdf',
            'https://doi.org/10.1103/PhysRevLett.46.457'])
