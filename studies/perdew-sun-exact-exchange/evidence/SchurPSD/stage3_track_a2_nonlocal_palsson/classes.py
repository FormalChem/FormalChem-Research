"""Exact consequences of the supplied unit-mass sharp inequality.

1. Scaled n=3 Lane-Emden extremal p of mass one, radius R.
   Write A=p^(1/3), L=int p A, C=C1, K=1/d, D=<p,Kp>/2=CL.
   V=Kp=(4/3) C A+(2/3) C L on the ball by constrained variation
   and integration against p. Newton at the boundary gives CL=3/(2R).
   A uniform unit ball gives C>=.6 (4pi/3)^(1/3)>.9.

   D(f) <= (2/9) C int f^2/A^2 for signed f of integral zero:
   compare coefficients at order t^2 in D(p+tf)<=C int(p+tf)^(4/3),
   first for smooth compactly supported variations inside the ball.
   Extend in L2(A^-2 dx) by density, fixing mass with a fixed interior
   bump. The integral functional is continuous there (A in L2); A K A
   is Hilbert-Schmidt on the bounded ball since A is bounded.

   rho=N p, 1<=N<=29/10. Put h=N-1, z=min(h,1/9), k=1/3-z,
   c=k C N^(2/3), s=C[(2/3+2z) A-zL], mu=max(s,0).
   On the ball set F_off=(s(x)+s(y)-K)/2, zero otherwise. The contact
   operator c/a^2 + F_off kills p, by the formula for V. On the
   zero-integral subspace positivity follows from k>=2/9. Subtract
   (int f)p to cover all f. Equivalently c Id+a F_off a >= 0, so c is
   the contact coefficient (one diagonal amplitude sqrt(c)). Apply the
   form to each orbital product, bounded by a multiple of rho for fixed
   positive occupations. This uses the actual lower-side PSD condition.
   With this mu the positive pair term vanishes pointwise.

   J/(C I[rho]) = (1+k h+e)/N^(1/3), e=int p(z-(2/3+2z) A/L)_+.
   Since max_{u>=0} u^3(z-bu)_+=27 z^4/(256 b^3) and |ball| L^3 <24,
   e <= 9 z^4. For h<=1/9 this gives numerator <=1+h/3-8h^2/9
   <=(1+h)^(1/3) by the second derivative bound -2/9 for the cube root
   on [1,infinity). On [1/9,19/10], compare 1+2h/9+1/729 with
   (1+h)^(1/3) at both endpoints and use concavity. N<1 uses F=mu=0.
   This proves J<=C1 I for this entire family, conditional only on the
   supplied unit-mass optimizer theorem. No claim for other profiles.

2. A component obstruction q=sum_l f_l tensor f_l with f_l>=0 satisfying
   both the row cap int q(x,y) dy <= rho(x) and the product cap
   q(x,y) <= rho(x) rho(y) cannot beat C1. Both caps are independently
   necessary:
     (a) Without the row cap: rho = 2 p, q = rho tensor rho satisfies
         q <= rho tensor rho, violates int q(x,y) dy = 2 rho(x) > rho(x),
         and gives X_q / I = 2^(2/3) C1 ~ 1.733152 > C_PS.
     (b) Without the product cap: rho = p/2, q = 2 rho tensor rho satisfies
         int q(x,y) dy = rho(x), violates q > rho tensor rho, and gives
         X_q / I = 2^(1/3) C1 ~ 1.375603 > C_PS.
   For m_l=int f_l the row cap gives sum m_l f_l<=rho. The product cap
   integrated over B x B, differentiation on balls, and Fatou give
   sum f_l^2<=rho^2 without evaluating an a.e. inequality on the diagonal.
   Apply D(f_l)<=C1 m_l^(2/3) int f_l^(4/3) and Holder:
       sum (m_l f_l)^(2/3) (f_l^2)^(1/3) <= rho^(4/3).
   This covers countable completely positive decompositions subject to both
   row and product caps, not arbitrary positive semidefinite Gram kernels
   with nonnegative entries.
"""
from fractions import Fraction as Q
from variation import PI_HI


def lane_certificate():
    volume = Q(4, 3)*PI_HI*(Q(3, 2)/Q(9, 10))**3
    loss = Q(27, 256)*24/Q(2, 3)**3
    gaps = {str(h): str(1+h-(1+Q(2, 9)*h+Q(1, 729))**3)
            for h in [Q(1, 9), Q(19, 10)]}
    return dict(assumption='unit mass Lane-Emden sharp optimizer and C1 < C_PS as supplied',
                density='N times any translated/dilated mass-one n=3 extremal',
                range='0 < N <= 29/10', result='inf J/I <= C1',
                volume_times_L_cubed_upper=str(volume), loss_coefficient_upper=str(loss),
                endpoint_cubic_slacks=gaps,
                rational_comparisons=volume<24 and loss<9 and all(Q(v)>0 for v in gaps.values()),
                obstruction_exclusion=(
                    'countable sums q = sum_l f_l tensor f_l with f_l >= 0 satisfying '
                    'row cap int q(x,y) dy <= rho(x) and product cap q(x,y) <= rho(x) rho(y): X_q/I <= C1'),
                necessity_counterexamples=dict(
                    without_row_cap='rho = 2 p, q = rho tensor rho satisfies product cap, violates row cap, gives X_q/I = 2^(2/3) C1 (~1.733152 > C_PS)',
                    without_product_cap='rho = p/2, q = 2 rho tensor rho satisfies row cap, violates product cap, gives X_q/I = 2^(1/3) C1 (~1.375603 > C_PS)'),
                derivation='classes.py')

