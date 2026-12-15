"""Scalar audit. Theorems are external inputs, not machine-checked by this script."""
from fractions import Fraction as F
from math import isqrt
from orbitals import write

PI_LO = F(157,50)
PI_HI = F(355,113)


def sqrt_up(x, digits=6):
    q = 10**digits
    k = isqrt(int(x*q*q))
    return F(k + (k*k < x*q*q), q)


def exponents(delta):
    # R = a Z^rho. Balance R^-3 with (R K)^1/2.
    k = F(7,3)-delta
    rho = -k/7
    alpha = -3*rho
    field = (rho+k)/2
    ims = (1-rho)/2
    return dict(delta=str(delta), K_power=str(k), R_power=str(rho), tail_power=str(alpha),
                field_power=str(field), ims_power=str(ims), alpha=str(max(alpha,field,ims)),
                beats_8_9=max(alpha,field,ims)<F(8,9), balance_residual=str(alpha-field))


def constant(K0, a=F(5)):
    A = F(81,8)*PI_HI**2
    tail = 8*A/a**3
    field = (2*sqrt_up(F(16,3))+sqrt_up(F(15)))*sqrt_up(a*K0)
    ims = sqrt_up(F(25,2)/a)
    total = 1+tail+field+ims
    return dict(K0=str(K0), a=str(a), tail_upper=float(tail), field_upper=float(field),
                IMS_upper=float(ims), C_rational_upper=str(total),
                C_float_display=float(total), C_integer_upper=-(-total.numerator//total.denominator))


def main():
    A = F(81,8)*PI_HI**2
    c_err = F(16,9)/PI_LO
    smear = sqrt_up(F(6))*(F(1,2)+c_err)
    # A_TF <= (1+8 pi c)Z^(4/3) by splitting at Z^(-1/3).
    tf_A = 1+8*sqrt_up(F(8))/(3*PI_LO)
    schwinger = sqrt_up(F(2))*sqrt_up(tf_A)/(6*PI_LO)
    # This is an upper on the limsup, not on finite-Z remainders.
    limsup = smear+schwinger
    endpoint = exponents(F(2,3))
    out = dict(
        scope=dict(quantifiers="integer Z>=1, Z<=N<=2Z, strict binding, nonrelativistic spin-1/2 fermions, one fixed nucleus",
                   D="D(f)=1/2 int f(x)f(y)/|x-y| dxdy, D signed positive semidefinite",
                   kinetic="-Delta/2", negative_trace="sum of negative eigenvalues including both spins, signed",
                   TF="neutral n=c Phi^(3/2), c=2^(3/2)/(3 pi^2), Phi=Z/r-U_n, U_n=n*|.|^(-1)",
                   status="analytic derivation with published inputs plus exact scalar arithmetic; not Lean-checked"),
        sources=[
            dict(input="asymptotic 5/7 theorem and historical references, Nam Theorem 3",
                 url="https://ems.press/content/serial-article-files/12081#page=2"),
            dict(input="Fefferman-Seco CMP 128 abstract reports 47/56; do not infer an explicit 5/7 constant from it",
                 url="https://collaborate.princeton.edu/en/publications/asymptotic-neutrality-of-large-ions/"),
            dict(input="Ivrii, Ch. 25 sections 25.4 and 25.5, especially (25.5.37)",
                 url="https://www.math.toronto.edu/ivrii/Victor_Ivrii_Microlocal_Analysis%2C_Sharp_Spectral_Asymptotics_and_Applications.pdf#page=2680"),
            dict(input="Scott and Dirac-Schwinger asymptotics, neutral atom, review section 1.4 equation (1.15)",
                 url="https://link.springer.com/article/10.1007/s11005-023-01631-9"),
            dict(input="Fefferman-Seco, The Eigenvalue Sum for a Three-Dimensional Radial Potential, Adv. Math. 119 (1996), pp. 26-116; reference FS5",
                 url="https://empslocal.ex.ac.uk/people/staff/mrwatkin/zeta/seco2.pdf#page=23"),
            dict(input="TF trace Schwinger term in -Delta convention, formula (4), references to radial eigenvalue-sum results",
                 url="https://seco.risklab.ca/wp-content/uploads/2023/01/Number-theory-and-atomic-densities.pdf#page=5")
        ],
        spectral_step=dict(
            invariant="B(Z)=E(Z,Z)-Tr_neg(-Delta/2-Phi)+D(n)",
            needed="B(Z)<=C_spec Z^(5/3), C_spec>=0. Both Scott terms must cancel.",
            chain=[
                "HVZ monotonicity E(Z,N)<=E(Z,Z). Pauli gives <sum_i(-Delta_i/2-Phi_i)> >= Tr_neg(-Delta/2-Phi).",
                "E(Z,Z)=E_TF+Z^2/2-C_DS Z^(5/3)+o(Z^(5/3)), C_DS>0.",
                "Tr_neg(-Delta/2-Phi)-D(n)=E_TF+Z^2/2-C_S Z^(5/3)+o(Z^(5/3)) by TF radial eigenvalue sum.",
                "Units: spin 2 times 1/2 cancels in Tr_neg(-Delta-2Phi). Coulomb singularity 2Z gives (2Z)^2/8. Away from 0, Delta(-2Phi)=-8pi n. C_S Z^(5/3)=sqrt(2)/(6pi) int sqrt(Phi)n.",
                "A_TF=int n/r <=(1+8pi c)Z^(4/3) by n<=c(Z/r)^(3/2) inside Z^(-1/3) and mass Z outside. C_S<=sqrt(2(1+8pi c))/(6pi).",
                "Hence limsup B(Z)/Z^(5/3) <= C_S. Finitely many small Z can be absorbed in an unspecified C_spec."
            ],
            C_S_rational_upper=str(schwinger), C_S_display=float(schwinger),
            C_spec_all_Z=None,
            insufficient=["Lieb-Simon leading o(Z^(7/3)) alone has no fixed power saving",
                          "Scott with o(Z^2) alone does not supply O(Z^(5/3))",
                          "A mean density Coulomb bound drops the configuration variance. Lieb-Oxford alone does not restore it."]),
        configuration=dict(
            definition="m_X=sum_i sigma(x_i,d_i), sigma normalized spherical surface measure, d_i=min(r_i/2,sqrt(r_i/Z)). No unsmeared self interaction.",
            change_from_stage7="Adaptive radii replace common d=Z^(-5/6)/4. Self energy of that common radius already scales as Z^(11/6).",
            steps=[
                "By Newton twice, distinct shell interactions are <= 1/d_ij even for overlapping shells; self cost 1/(2d_i)<=1/r_i+sqrt(Z/r_i)/2.",
                "U_n(x_i)-int U_n d sigma_i = int_{|y-x_i|<d_i} n(y)(1/|y-x_i|-1/d_i)dy.",
                "Since |y|>=r_i/2, this is <=(2pi/3)d_i^2 c(2Z/r_i)^(3/2) <=16/(9pi) sqrt(Z/r_i).",
                "Expand D(m_X-n). After expectation E D <= B(Z)+A+(1/2+16/(9pi)) sqrt(Z N A), A=E sum_i 1/r_i.",
                "For hydrogenic Pauli filling, T-ZA>=-Z^2(3N/2)^(1/3). Filled shell k costs Z^2 for 2k^2 electrons. Interpolate between full shells by concavity.",
                "Virial 2T=ZA-<W><=ZA, Lieb N<2Z+1. Hence A<=2Z(3N/2)^(1/3)<=3Z^(4/3)."
            ],
            result="K=E D(m_X-n)<=B(Z)+3 Z^(4/3)+sqrt(6)(1/2+16/(9pi)) Z^(5/3)",
            all_Z_K0="C_spec+6", self_and_mismatch_leading_upper=str(smear),
            limsup_K_over_Z_5_3_upper=str(limsup), limsup_display=float(limsup),
            eventual_K0=3, eventual_slack_lower=str(3-limsup),
            mean_vs_configuration="The shell comparison is pointwise before taking expectation. No assumption of independent positions or local pair decorrelation."),
        exterior=dict(
            choices="R>0; chi=clip(2R/r-1,0,1), theta=clip(r/R-4,0,1), T_X=sum theta_i^2.",
            steps=[
                "Sommerfeld comparison: Phi<=A0/r^4, A0=(3/(pi c))^2=81pi^2/8 from Delta Phi=4pi c Phi^(3/2) and maximum principle. Thus int_{r>R} n<=4 A0/R^3.",
                "For r_i>4R set h_i(y)=r_i/|x_i-y| and F_i=chi h_i. Harmonicity on supp chi gives int grad(h_i) dot grad(chi^2 h_i)=0, hence int |grad F_i|^2=int h_i^2 |grad chi|^2.",
                "At t=|y|/r_i<=1/2 the spherical average of h_i^2 is atanh(t)/t=sum_{j>=0} t^(2j)/(2j+1)<=4/3. Since int |grad chi|^2/(2pi)=4R, inner norm squared <=16R/3.",
                "Coulomb duality |int F_i(m_X-n)|<=sqrt(16R D_X/3), D_X=D(m_X-n). Newton and radial chi n give int F_i n>=Z-4A0/R^3.",
                "Shell centers r_j>=4R cannot enter supp chi since d_j<=r_j/2. Hence sum_{j:r_j<4R} r_i/d_ij >= int F_i dm_X. No self term.",
                "Multiply binding equation by g_i^2=r_i theta_i^2. Drop nonnegative spectator and kinetic terms. IMS cost <=25N/(8R), using |grad g_i|<=(sqrt(5)+1/4)/sqrt(R).",
                "Among centers r_j>=4R weight by theta_j^2<=1. Pair symmetry and (r_i+r_j)/d_ij>=1 give >= (T_X^2-T_X)/2.",
                "Set S=sqrt(E T_X^2). Cauchy-Schwarz: S^2 <= (1+8A0/R^3+2 sqrt(16RK/3))S+25N/(4R).",
                "N-T_X <= int psi dm_X with psi=min(1,15R/(2r)) since all centers r_i<=5R have shells within 15R/2. int |grad psi|^2/(2pi)=15R by direct radial integration, with psi in homogeneous H^1.",
                "Hence N-Z<=S+sqrt(15RK). Solve positive quadratic and use N<=2Z."
            ],
            charge="For q_X(4R)=(Z-# centers inside 4R)_+, chi gives q_X<=4A0/R^3+sqrt(4R D_X), so RMS and mean are O(Z^(1-3delta/7)).",
            relation="N-Z<=1+8A0/R^3+(2 sqrt(16/3)+sqrt(15))sqrt(RK)+sqrt(25Z/(2R))",
            constants=dict(A0_upper=str(A), inner_dual_norm_sq_over_R=str(4*F(4,3)),
                           mass_dual_norm_sq_over_R=str(2*F(15,2)))),
        exponents=dict(domain="0<delta<=2/3", K="K0 Z^(7/3-delta)",
                       R="a Z^(-1/3+delta/7)", balance="-3 rho=(rho+7/3-delta)/2",
                       alpha="1-3delta/7", ims_slack="1/3-5delta/14 >= 2/21",
                       beats_8_9_iff="delta>7/27",
                       table=[exponents(d) for d in [F(1,7),F(1,6),F(7,27),F(1,3),F(1,2),F(2,3)]],
                       endpoint=endpoint),
        constants=dict(formula="C(K0,a)=1+8A0/a^3+(2sqrt(16/3)+sqrt(15))sqrt(a K0)+sqrt(25/(2a))",
                       valid_for="Z>=1 wherever the K bound holds, any allowed delta",
                       estimates=[constant(F(k)) for k in [3,4,6,8,16,32,100]],
                       eventual=constant(F(3)), explicit_all_Z_C=None,
                       all_Z_reduction="If a threshold Z0 for K0=3 were explicit, max(42,Z0^(2/7)) would cover all integers by Lieb.",
                       missing="Numerical remainder bounds or explicit onset for both matching spectral expansions. No such value inferred from little-o."),
        verdict=dict(unconditional_big_O=True, stage7_constant_replaced_in_Lean=False,
                     explicit_all_Z_5_7_constant=False, Z_plus_one=False))
    write("gate3_tf_57_audit.json", out)
    print(endpoint, 'K limsup <=',float(limsup), 'eventual C <=',constant(F(3))['C_integer_upper'])


if __name__ == '__main__':
    main()
