"""Refined coherent-state error for the same unit-Laplacian atom.

This uses the exterior removal inequality proved in configuration_screening.py
with packet radius d=1/Z. Here K=D(sum_i eta_d(.-x_i)-n) with n=neutral
TF density. The phase-space packets below have different radii h_j and are
used ONLY for the kinetic energy and the upper trial. No change to K.
All estimates hold for a normalized eigenstate E<=E_{N-1}, Z>=1,
N-1>=Z; smaller N already obeys the stated charge bound.

A. Interior counts, using binding. Write M(r)=int_{|x|<r}rho and choose
chi=clip(2-|x|/r,0,1). The particle-removal identity with multiplier chi^2
and H_{N-1}>=E yields T_chi=Tr(-Delta chi gamma chi)
<=A_r+M(2r)/r^2, A_r=Z int chi^2 rho/|x|. Since 0<=chi gamma chi<=1,
kinetic LT>=int(chi^2 rho)^(5/3). The elementary Young bound
vu<=(1/2)u^(5/3)+v^(5/2) and int_B(2r) |x|^(-5/2)=8pi sqrt(2r)
give A_r<=T_chi/2+36 Z^(5/2)sqrt(r). Consequently
A_r<=M(2r)/r^2+72 Z^(5/2)sqrt(r) and
M(r)<=72(Zr)^(3/2)+M(2r)/(Zr).
Divide by (Zr)^(3/2) and iterate when Zr>=32. The multiplier on the
next normalized mass is <=1/8 and M is bounded by N. Thus
M(r)<=96(Zr)^(3/2). At r0=32/Z the previous A_r bound gives A_r0<=512 Z^2.

B. Screened one-body Hamiltonian. Let V=1/r, U=V*n, phi=ZV-U>=0,
n=phi^(3/2)/(3pi^2), P=2/(15pi^2). By Newton and the packet self
energy <=5/(4d), the true pair potential at each configuration is at
least K+sum_i (U*eta_d)(x_i)-D(n)-5N/(4d).
U-U*eta_d<=n*(1_{B_d}V)<= (8/(3pi)) Z^(3/2)sqrt(d)<=Z.
Here n<=(Z/r)^(3/2)/(3pi^2) and the convolution of the two radial
decreasing majorants is maximal at zero (layer cake of balls).
It suffices to estimate Tr((-Delta-phi)gamma). The neutral energy is
E_TF=-P int phi^(5/2)-D(n), and the preceding electrostatic loss is
<=27 Z^2/4 since N<=3Z.

C. Partition. Put r_j=2^j r0. J is the least nonnegative index with
r_J>=Z^(-1/3); use j=0,...,J+1, m=J+2. For H(t) equal to 1 on t<=1,
cos^2(pi(t-1)/2) on [1,2], and 0 on t>=2, take f0=H(r/r0);
f_j=H(r/r_j)-H(r/r_(j-1)) for 1<=j<=J, and f_(J+1)=1-H(r/r_J).
They sum to one. For finite shells supp(f_j) lies in B_(2r_j),
and for j>0 the inner radius is r_j/2. The exterior shell has no
upper radius. The gradient of sqrt(f_j) has norm <=4/r_j, supported
in B_(2r_j), including the exterior transition. On any one annulus
only one copy of H varies in a given f_j. The Hessian operator norm
is <=20/r_j^2 almost everywhere (use max(|H''|,|H'|/t), transition
scale >=r_j/2). The gradient is globally Lipschitz across endpoints.
Let h_j=(r_j^3/Z)^(1/4)/16, e_j=(h_j/r_j)^2<=1/256; write eta_j
for the squared normalized tent packet of radius h_j. By radial
symmetry and second-order Taylor with the Hessian bound,
|f_j*eta_j-f_j|<=10 e_j 1_{r_j/4<r<3r_j}.
There are at most four such error shells at every point.

D. Lower bound. Apply IMS with sqrt(f_j). For gamma_j=sqrt(f_j) gamma
sqrt(f_j) the coherent occupation at center q and momentum p is at most
(f_j*eta_j)(q) per spin, since gamma<=I. Integration of the negative
part of |p|^2-phi(q) gives the lower bound -P int (f_j*eta_j)phi^(5/2)
for the coherent symbol integral. The transformation to physical space
costs 10/h_j^2 int f_j rho, and (phi*eta_j)-phi>=-Z V 1_{B_h_j}
because U is superharmonic and Newton applies to V. This negative
part meets f_j only for j=0, where its integral is <=A_r0.
The phase volume excess is <=2 Z^2 per shell: use phi<=Z/r,
10e_j * 8pi sqrt(3r_j) P Z^(5/2). For finite shells the coherent
kinetic error is <=2560*288 Z^2 by A, and for the exterior shell it
is <=7680 Z^2 since r_(J+1)>=Z^(-1/3). IMS costs <=4608 Z^2 per
shell via M(2r_j). This gives a lower bound for E with the positive
E_psi K retained.

E. Upper bound with admissible canonical trial. Set a_j=1/(1+512e_j).
Use coherent projectors of width h_j with occupation
a_j f_j(q) 1_{|p|^2<=phi(q)} per spin, summed over j. Extending the
p integral to all momenta bounds this trial by the multiplication
operator A(x)=sum a_j(f_j*eta_j)(x). To see A<=1 subtract sum f_j:
the positive error is <=40 max_{j:error} e_j. At an error point,
for EVERY i with f_i(x)>0, r_i<=4|x| and r_j>|x|/3, including the
core and exterior indices. Thus e_j/e_i=sqrt(r_i/r_j)<=4. The
deduction for i=0 uses |x|>r0/4 at any error point. Now
1-a_i>=512e_i/3>160e_i, proving A<=1. Away from all error shells
the conclusion is immediate. The trace is sum int a_j f_j n<=Z.
Lieb's trial principle with padding at infinity applies since N-1>=Z.
The kinetic part is <=k int n^(5/3)+sum_j (10/h_j^2) int f_j n.
Each error is <=2560 Z^2: on finite shells integrate n<=(Z/r)^(3/2)/
(3pi^2) over B_(2r_j); outside use mass Z. Each pair of trial centers
is radially smeared independently, so by Newton its mutual Coulomb
potential is <=1/|q-q'| even for unequal packet radii. The trial
direct energy is thus <=D(n); exchange lowers it. Loss in the
nuclear integral from a_j is <=4 Z^2 per shell: on finite shells
use 1-a_j<=512e_j and Z int f_j n/r <=2 Z^(5/2) sqrt(r_j); on the
exterior use <=2 Z^2/r_j and r_j>=Z^(-1/3). Additional smearing of
the nucleus costs only on j=0, at most (8/(3pi)) Z^(5/2) sqrt(h_0)
<=6 Z^2. This proves E<=E_{N-1}<=E_TF+(2564m+6)Z^2.

F. Combining A-E gives E_psi K<=10^6 m Z^2. For integer J defined
above, m<=3+(2/3)log_2 Z<=3+ln Z (ln 2>=2/3).
The exterior removal bound is
N-Z<=1+6480/R^3+8Nd/R+27 sqrt(R E_psi K)+sqrt(14N/R).
With R=Z^(-2/7)m^(-1/7), obtain N-Z<=33512 Z^(6/7)(3+ln Z)^(3/7).
Also m<=9 Z^(1/9), using max_{z>=1} ln(z)/z^(1/9)=9/e.
With R=Z^(-19/63) directly in the exterior bound, N-Z<=87512 Z^(19/21).
Both results use E_psi K, rather than only the averaged one-particle
density. For the unsmeared density, D(rho-rho*eta_d) is at most
int rho [(1_{B_d}V)*rho]. By Young and Holder, this is at most
||rho||_(5/3)^2 ||1_{B_d}V||_(5/4) <=
5^(6/5) (16pi/7)^(4/5) Z^(14/5)d^(7/5) <=64 Z^(7/5).
The kinetic allowance used here is in configuration_screening.py.
Jensen and the Coulomb norm triangle inequality now give
D(rho-n)<=(1000+8)^2 (3+ln Z) Z^2.
"""
from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal, localcontext
import json


def verify_constants():
    pi_hi=F(22,7)
    assert 8**2*pi_hi**2*2 < 36**2
    assert F(2**3,32**2) < F(1,8)**2
    assert F(72,1)/(1-F(1,8)) <= 96
    assert F(96*8**3,32**2) + 72*6 <= 512
    assert 5**6*(16*pi_hi/7)**4 <= 64**5
    assert pi_hi**2*2 < 20  # 4 sup |H''|
    assert 40*4 < F(512,3) and 12 < 4**2
    assert F(10*8,256)*pi_hi*F(7,4) < 2
    assert F(8,9)*F(17,12) < 2
    assert F(8,27)*F(17,6) < 1  # TF mass integral, pi>3
    lower_per_shell=max(2560*288,7680)+4608+2
    upper_per_shell=2560+4
    assert lower_per_shell+upper_per_shell+512+F(27,4)+6 <= 10**6
    assert 1+6480+24+27*1000+7 == 33512
    assert 1+6480+24+27*3000+7 == 87512
    assert F(7,3)-F(19,9)==F(2,9)
    assert F(3,7)*F(19,9)==F(19,21)
    return {"configuration_C_log":10**6, "configuration_log_factor":"3+ln(Z)",
            "unsmeared_density_C_log":1008**2,
            "configuration_C_power":9*10**6,"configuration_power":"19/9",
            "charge_log_prefactor":33512,"charge_log_exponents":["6/7","3/7"],
            "charge_power_prefactor":87512,"charge_power_exponent":"19/21",
            "energy_lower_loss_per_shell":lower_per_shell,
            "energy_upper_loss_per_shell":upper_per_shell,
            "one_body_scott_order_pure_power":"not_established"}


def crossing():
    # y=Z^(1/21). RHS_three - RHS_new after division by Z^(1/3).
    # P=(5343/94657)y^14-87512y^12+162/25.
    a,b,c=25*5343,25*94657*87512,162*94657
    scale=10**100
    def sign(z):
        return (a*z**2-b*scale**2)*z**12+c*scale**14
    lo,hi=scale,2000*scale
    assert sign(lo)<0<sign(hi)
    while hi-lo>1:
        mid=(lo+hi)//2
        if sign(mid)<0:
            lo=mid
        else:
            hi=mid
    n=lo**21//scale**21
    assert n==hi**21//scale**21
    return {"nonzero_degrees":[14,12,0],"polynomial_coefficients":[a,-b,c],
            "y_lower_numerator":str(lo),"y_upper_numerator":str(hi),
            "y_denominator":str(scale),"first_integer_Z":str(n+1)}


def logarithm_interval(z):
    # Range reduction keeps both atanh arguments <=1/3.
    def twice_atanh(x):
        x2=x*x
        term=x
        partial=F(0)
        for k in range(96):
            partial+=2*term/(2*k+1)
            term*=x2
        return partial,partial+2*term/(193*(1-x2))
    k=z.bit_length()-1
    y=F(z,2**k)
    a,b=twice_atanh(F(1,3))
    c,d=twice_atanh((y-1)/(y+1))
    return k*a+c,k*b+d


def log_crossover():
    # The normalized right-hand advantage
    # (a+b*z^(-2/3))*z^(1/7)/(3+ln z)^(3/7)
    # is <140 for 1<=z<=10^9 and increasing thereafter: its logarithmic
    # derivative with respect to ln z is
    # 1/7-3/[7(3+ln z)]-(2/3)b*z^(-2/3)/(a+b*z^(-2/3))>0 there.
    a,b=F(5343,94657),F(162,25)
    with localcontext() as ctx:
        ctx.prec=100
        a0=Decimal(a.numerator)/a.denominator
        b0=Decimal(b.numerator)/b.denominator
        lo,hi=10**9,10**60
        while hi-lo>1:
            mid=(lo+hi)//2
            z=Decimal(mid)
            if (a0*z+b0*z**(Decimal(1)/3))**7>33512**7*z**6*(3+z.ln())**3:
                hi=mid
            else:
                lo=mid
    def exact_sign(z):
        log_lo,log_hi=logarithm_interval(z)
        den=10**80
        i,j=den,den*z
        target=z*den**3
        while j-i>1:
            k=(i+j)//2
            if k**3<=target:
                i=k
            else:
                j=k
        lower=(a*z+b*F(i,den))**7-33512**7*z**6*(3+log_hi)**3
        upper=(a*z+b*F(j,den))**7-33512**7*z**6*(3+log_lo)**3
        if lower>0:
            return 1
        if upper<0:
            return -1
        raise ArithmeticError("increase enclosure precision")
    assert exact_sign(lo)==-1 and exact_sign(hi)==1
    return {"first_integer_Z":str(hi),"verification":"adjacent integer signs by rational intervals for log and cube root"}


if __name__=='__main__':
    result=verify_constants()
    result['crossover_against_three_channel']=crossing()
    result['log_crossover_against_three_channel']=log_crossover()
    result['verification']={"arithmetic":"passed","Lean":"not_run",
                            "independent_review":"not_run"}
    destination=Path(__file__).with_name("multiscale_screening.json")
    destination.write_text(json.dumps(result,indent=2)+"\n")
    print("E K <= 10^6 (3+ln Z) Z^2; N-Z <= 87512 Z^(19/21)")
    print("first integer crossing (log):",result["log_crossover_against_three_channel"]["first_integer_Z"])
    print("first integer crossing (power):",result['crossover_against_three_channel']['first_integer_Z'])
