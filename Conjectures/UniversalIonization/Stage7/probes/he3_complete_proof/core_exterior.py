"""Rational checks in Hartree units. Run with python3 -B.

Analytic inputs are identified in the JSON. The ground-state transform used
below is (g Phi,(H-E)g Phi)=1/2 int |grad g|^2 |Phi|^2. Use odd bounded
clippings of D=z1+z2 first, then even squared clippings with the mean removed.
The spectral gap gives m2<=1/gap and m4-m2^2<=4*m2/gap. The same argument for
one electron's three coordinates and |x|^2 gives M2<=3/(2*gap) and
M4-M2^2<=2*M2/gap. All cutoffs pass by monotone convergence, or use standard
exponential H1 decay below the first ionization threshold.
"""
import json
import sys
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "he_li_dianion"))
import helium_trial as hy


def sqrt_upper(x, den=10000):
    n = isqrt((x.numerator * den**2) // x.denominator)
    return F(n if F(n, den)**2 == x else n+1, den)


def laplace_integral(k, a):
    return F(factorial(k), a**(k+1))


def excited_floor():
    # P_n selects one 1s and one n-shell electron in either order. For
    # A=|x-y| the hydrogen radial second moment n²(5n²+1-3l(l+1))/8
    # and dipole exchange (norm <=1/2) bound P_n A² P_n. Its 2p block
    # is <=35/4. In the 2s block compute A directly below. Writing
    # T=P2 A P2, one has P2 A P3 A P2<=P2 A² P2-T². The block Schur
    # bound implies (P2+P3) A (P2+P3)<=a P2+b P3; weighted duality gives
    # 1/A >= P2/a + P3/b on the entire form domain. With the hydrogenic
    # sum this leaves only the rank-one 1s² subspace below the stated floor.
    # Compression of |x-y| on the two 1s,2s arrangements, Liang A.1.
    # A(r) = r+1/(4r)-(1+1/r)e^-4r/4; radial 2s density = 4r²(1-r)²e^-2r.
    diag = 0
    for i, c in enumerate([1, -2, 1]):
        diag += c*(4*laplace_integral(i+3, 2)+laplace_integral(i+1, 2)
                   -laplace_integral(i+1, 6)-laplace_integral(i+2, 6))
    exchange = -F(256,729)*sum(c*laplace_integral(i+2,6)
                                for i,c in enumerate([1,6,9]))
    assert diag == F(1007,324) and exchange == -F(448,19683)
    mp2, mp3 = F(45,4), F(105,2)
    tmax, b, a = F(47,15), F(144,5), F(16,5)
    assert diag+abs(exchange) <= tmax and F(35,4) < 9 < tmax**2
    assert mp3 <= F(29,4)**2
    # For 0<=t<=tmax, (b-29/4)(a-t)-mp2+t² is decreasing.
    assert 2*tmax < b-F(29,4)
    slack = (b-F(29,4))*(a-tmax)-mp2+tmax**2
    assert slack == F(1,225)
    levels = [-2-F(1,2)+1/a, -2-F(2,9)+1/b, -2-F(1,8)]
    assert min(levels) == -F(35,16)
    return dict(compressed_2s_distance_direct=diag, exchange=exchange,
                second_moment_shell_2=mp2, second_moment_shell_3=mp3,
                block_schur_slack=slack, floors=levels, floor=min(levels))


def trial_moments(mu):
    p = dict(zip(hy.MONOMIALS, map(F, ["1","3221/10000","-271/5000","-491/5000",
                         "101/2500","1329/10000","133/10000","-23/5000"])))
    energy, norm = hy.forms(p,p)
    mean = energy/norm
    assert mean == -F(247101313344273,85106498713900)
    density = hy.mul(hy.JACOBIAN, p, p)
    # |x+y|²=s²+t²-u², isotropic components have factors 1/3,1/5.
    total_r2 = hy.add(hy.mul(hy.S,hy.S),hy.mul(hy.T,hy.T),hy.scale(hy.mul(hy.U,hy.U),-1))
    m2 = hy.integrate(hy.mul(density,total_r2))/(3*norm)
    m4 = hy.integrate(hy.mul(density,total_r2,total_r2))/(5*norm)
    base = F("-2.9037474")  # Bazley 1960, external continuum lower bound.
    gap = mu-mean
    # Infidelity <= (mean-E)/(mu-E), decreasing in E.
    infidelity = (mean-base)/(mu-base)
    # For phase-aligned states squared L2 distance = 2s/(1+sqrt(1-s)),
    # <= 2s/(2-s). Weighted errors use the separate fourth moment bounds.
    distance = sqrt_upper(2*infidelity/(2-infidelity))
    m2_ground = min(1/gap, m2+distance*(sqrt_upper(m4)+sqrt_upper(5/gap**2)))
    alpha = 2*m2_ground/gap
    return dict(energy_upper=mean, energy_lower_Bazley=base, gap_lower=gap,
                trial_dipole_squared=m2, trial_dipole_fourth=m4,
                infidelity_upper=infidelity, norm_distance_upper=distance,
                dipole_squared_upper=m2_ground, alpha_upper=alpha,
                alpha_sum_rule_only=2/gap**2)


def exterior(core):
    gap = core["gap_lower"]
    ion = -2-core["energy_upper"]
    m2 = F(3,2)/gap
    m4 = m2**2+2*m2/gap
    # Form identity for w=|x|³ plus h(other)>=-2, Vee>=0,
    # and 2r-I*r² <= 1/I give ||grad_x(w Phi)||² <= (9+2/I) M4.
    grad = sqrt_upper((9+2/ion)*m4)
    # d=|y-x|, r=|y|, t=|x|, h=r-d, a=x.y/r.
    # r²d(1/d-1/r-a/r²) = (h²-t²)/2 + a*h, |h|<=t.
    # t<=r/2: d>=r/2. t>r/2: t²<=2t³/r; use translated Hardy
    # ||t³ Phi/d||<=2||grad_x(t³ Phi)||. Triangle over both core electrons.
    remainder = 6*(sqrt_upper(m4)+2*grad)
    dip = sqrt_upper(core["dipole_squared_upper"])
    radius = 4
    while True:
        qgap = gap-F(2,radius)
        if qgap > 0:
            # Coefficients are monotone for all r>=radius. P kinetic gives
            # 1/(8r²) via exterior Dirichlet Hardy. Q kinetic may be dropped.
            direct = 2*m4/radius**3
            schur = (dip+remainder/radius)**2/(radius**2*qgap)
            if direct+schur < F(1,8):
                break
        radius += 1
    return dict(one_electron_M2_upper=m2, one_electron_M4_upper=m4,
                gradient_r3_phi_upper=grad, dipole_norm_upper=dip,
                multipole_L2_remainder_coefficient=remainder,
                remainder_statement="||(W-D/r²)Phi|| <= coefficient/r³ for every r>0; D along y.",
                pointwise="Per core electron absolute dipole-subtracted remainder <= 3|x|²/(2r²|y-x|). No finite radius-only pointwise bound in overlap.",
                monopole="0 >= <W> >= -2*M4/r^5 by Newton and Markov.",
                radius=radius, q_gap_lower=qgap, direct_times_r2_upper=direct,
                schur_times_r2_upper=schur, hardy_surplus=F(1,8)-direct-schur,
                sector_k0=-F(6,radius), sector_k1=-2-F(4,radius),
                domain="Fixed tagged outer coordinate with zero trace at radius; no support restriction on either core coordinate. P projects onto the scalar spatial core independently in each spin component.",
                polarization_model_critical_radius="For the isolated Dirichlet -alpha/(2r^4) model R*=sqrt(alpha)/pi exactly: the zero-energy reduced solution r*sin(sqrt(alpha)*(1/R-1/r)) acquires its first interior zero iff R<R*.",
                ims="Eight product cutoffs from cosine/sine of a linear ramp from 0 to pi/2. Half the sum of squared gradients <=3*pi^2/(8*width^2).")


if __name__ == "__main__":
    ex=excited_floor()
    core=trial_moments(ex["floor"])
    ext=exterior(core)
    # Independent of Bazley's numerical ground-energy input: replay the
    # neutral Temple bound from the compact correlated core in ball_trial.py.
    ball=json.loads(HERE.joinpath("ball_trial.json").read_text())
    base=F(ball["local_neutral_temple_lower"])
    mean=core["energy_upper"]
    gap=core["gap_lower"]
    err=(mean-base)/(ex["floor"]-base)
    dist=sqrt_upper(2*err/(2-err))
    dip2=core["trial_dipole_squared"]+dist*(sqrt_upper(core["trial_dipole_fourth"])+sqrt_upper(5/gap**2))
    local=dict(neutral_temple_floor=base,norm_distance_upper=dist,
               dipole_squared_upper=dip2,alpha_upper=2*dip2/gap)
    result=dict(analytic_inputs=[
        "Hydrogenic spectrum, spectral min-max, form-domain ground-state transform, Hardy, Newton.",
        "Liang v2 Appendix A.1: radial Coulomb moment recurrence and shell compressions. Scalar inequalities replayed below.",
        "Bazley, Phys. Rev. 120, 144 (1960), E(2,2)>=-2.9037474 (used only for the trial comparison)."],
        excited=ex, core=core, local_neutral_energy_variant=local, exterior=ext)
    HERE.joinpath("core_exterior.json").write_text(json.dumps(result,default=str,indent=2)+"\n")
    for k in ["gap_lower","dipole_squared_upper","alpha_upper"]:
        print(k, f"{float(core[k]):.8f}")
    print("exterior R, positive Hardy surplus",ext["radius"],f"{float(ext['hardy_surplus']):.8f}")
