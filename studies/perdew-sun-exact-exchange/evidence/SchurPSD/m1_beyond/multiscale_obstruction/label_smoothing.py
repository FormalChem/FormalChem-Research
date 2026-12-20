"""Positive, energy-controlled log-label smoothing by a congruence.

Use the signed log-shift s convention. For s>0 write theta=exp(-s), label reflection
p_{-s}(r)=exp(-4s)*p_s(exp(s)*r), and double the original atom at zero.
Integration includes label measures, so these equations also specify atoms.
The log-unitary kernel has coefficient exp(-7s/2)*phat_s(exp(x)) at the shift
from x to x+s. The three physical quantities in this convention are
 M(r)=int p_s(r), A=int exp(-3s)*mass(p_s), E=(1/2)int exp(-3s)*Coulomb(p_s).
Reflection makes the kernel self-adjoint and recovers both terms of M and A.

For a nonnegative smooth compactly supported probability h, put T f(x)=int h(b)f(x+b).
Use K'=T* K T. This is globally positive whenever K is. For every old label s and
independent draws a,b from h, the new label is s'=s+b-a and the contribution at u is
                 exp(7b/2-a/2)*p_s(exp(a)*u).
Indeed the old Fourier profile is evaluated at exp(-a)*k and its new shift weight
is exp(7*(s'-s)/2). Reflection, nonnegativity and absolute continuity in s'
follow from this formula, with reflection interchanging a and b. Differentiation
in s' acts on h(b), giving smooth log-label densities on the interior under the
usual locally finite integral bounds (in particular for finite smooth bounded slices).
All positive and negative log-shifts are included before folding to s'>=0.

Writing m(t)=E exp(t*a), the new A equals m(1/2)*m(-1/2)*A, and new E equals
m(1/2)^2*E. The new M(r)=m(7/2)*E[exp(-a/2)*M(exp(a)*r)] on ALL radii.
After the transformations c*p(r/L)/L^3, A changes by c, E by c/L, and sup M
by c/L^3. Choose c=1/(m(1/2)*m(-1/2)), L^3=m(7/2)/m(1/2) for A,M initially <=1.
For symmetric h the guaranteed retained energy factor is (m(1/2)/m(7/2))^(1/3).
If supp(h) is in [-delta,delta], it is at least cosh(7*delta/2)^(-1/3).
For bounded continuous radial slices with absolutely integrable Fourier profiles,
homogeneous positivity plus M(0)<=1 supplies contact by completing the square:
cut off the constant in K's form, use B=K1 and 2*int theta^2*p_theta(0)<=M(0).
All these operations preserve Cartesian smoothness when the input slices have it.
Log smoothing alone does not turn a shell delta into a Cartesian smooth function.
For an infeasible initial K, a fixed strictly negative test survives sufficiently
narrow smoothing, by strong convergence of T to the identity and boundedness of K.
"""
from mpmath import iv
iv.dps=36
for den in [100,1000,10000]:
    t=iv.mpf(7)/(2*den)
    factor=((iv.exp(t)+iv.exp(-t))/2)**(-iv.mpf(1)/3)
    print('symmetric_log_support_half_width',str(1/den),'retained_energy_factor_at_least',factor.a)
