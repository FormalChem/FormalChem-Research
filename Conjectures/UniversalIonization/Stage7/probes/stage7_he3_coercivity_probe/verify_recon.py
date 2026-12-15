"""Recon-7A. Run with -B. Finite certificates and assembly data, no Lean proofs."""
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import json
import re
import sys
from flint import fmpq, fmpq_mpoly_ctx, ctx
from gmpy2 import mpq as Q

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
LEAN = BASE / "lean" / "W4Ionization"
sys.path.insert(0, str(HERE.parent / "stage5_he3_verify_probe"))
sys.path.insert(0, str(HERE.parent / "he3_complete_proof"))
from verify import ball, enclosure, independent_image, rational_replay, verify_multi
from continuum import weight_inputs
from radial import radial
from full_space import moment
from blueprint import blueprint

ctx.prec = 256
L = -Q(1451869, 500000)
U = -Q(2903723928250691, 10**15)
MU = -Q(35, 16)
E1, E2, E3, E4 = (-Q(2, n*n) for n in range(1, 5))
TMAX, M, MP = Q(19, 400), Q(13, 10), Q(41, 500)
THETA, GAP, EPS = Q(2, 3), Q(5, 7), 2*TMAX
K = 2/(2-THETA)
T = 1 + (K-1)*TMAX
A, VAR = Q(3, 4), Q(27, 32)
C = Q(10, 9)


def positive(**slacks):
    for key, v in slacks.items():
        if v <= 0:
            raise ArithmeticError((key, v))
    return slacks


def laplace(i, a):
    return Q(factorial(i)) / a**(i+1)


def triangular(i, j, a, b):
    # r > t > 0, r=t+z. Matches RealRadialIntegrals.integral_triangular.
    return sum(comb(i, k)*laplace(i-k, a)*laplace(j+k, a+b) for k in range(i+1))


def distance(i, j, a, b):
    # Angular average of d=|x-y| on r>t is r+t²/(3r). i,j include r²,t².
    def upper(i, j, a, b):
        return triangular(i+1, j, a, b) + triangular(i-1, j+2, a, b)/3
    return upper(i, j, a, b) + upper(j, i, b, a)


def poly(n, l):
    # HydrogenRadial.poly n l (n-l-1), ascending powers of the unscaled radius.
    if n == l+1:
        return [Q(1)]
    p = poly(n, l+1)
    return [(Q(1,n)+Q(1,l+1))*a-(2*l+3+i)*b
            for i, (a,b) in enumerate(zip([0]+p, p+[0]))]


def hydrogen():
    # Reduced radial profiles at Z=2 before normalization. Angular norm is one.
    profiles = {}
    for n in range(1, 4):
        for l in range(n):
            p = [Q(0)]*(l+1) + [v*2**i for i,v in enumerate(poly(n,l))]
            def rpow(d):
                return sum(x*y*laplace(i+j+d, Q(4,n))
                           for i,x in enumerate(p) for j,y in enumerate(p))
            norm = rpow(0)
            assert norm > 0
            m2 = rpow(2)/norm
            assert m2 == Q(n*n*(5*n*n+1-3*l*(l+1)),8)
            profiles[n,l] = (p, norm, m2)
            for j in range(l+1,n):
                assert not sum(x*y*laplace(i+k,Q(2,n)+Q(2,j))
                               for i,x in enumerate(p) for k,y in enumerate(profiles[j,l][0]))
    assert profiles[1,0][2] == A and 32*laplace(6,4) - A*A == VAR
    return {f"{n}{'spd'[l]}":dict(polynomial=p, squared_norm=norm, r2=m2)
            for (n,l),(p,norm,m2) in profiles.items()}


def part_a():
    # 4π times densities on radial space: 32 r² exp(-4r), 4 r²(1-r)² exp(-2r).
    diag = 128*sum(c*distance(2,2+i,4,2) for i,c in enumerate([1,-2,1]))
    exch = 128*sum((-1)**(i+j)*distance(i+2,j+2,3,3) for i in range(2) for j in range(2))
    assert (diag,exch)==(Q(1007,324),-Q(448,19683))
    p = hydrogen()
    a,b,s,t = Q(16,5),Q(144,5),Q(29,4),Q(47,15)
    u2,u3 = A+p["2s"]["r2"],A+p["3s"]["r2"]
    assert (u2,u3)==(Q(45,4),Q(105,2))
    # Even/odd separates 2s and 2p. Isotropy sharpens the dipole cost to 1/2.
    # The looser 2*||x e0||²=3/2 suffices, even for 3p + 3d treated together.
    p2=A+p["2p"]["r2"]
    p3=A+max(p["3p"]["r2"],p["3d"]["r2"])
    def schur(a,b):
        return (b-s)*(a-t)-u2+t*t
    assert schur(a,b)==Q(1,225)
    assert E1+E2+1/a==MU==E1+E3+1/b
    aa,bb = a-Q(1,10000), b-Q(1,1000)
    return dict(radial=p, formula="p(r) exp(-2r/n) / sqrt(squared_norm) in dr",
                distance_2s=dict(direct=diag,exchange=exch,eigenvalues=[diag+exch,diag-exch]),
                shell_r2=[u2,u3], dimensions=[8,18], dual_denominators=[a,b],
                slack=positive(s_bound=t-diag+exch, paper_p2_sq=9-p2-Q(1,2),
                               three_to_t_sq=t*t-9, coarse_p2_sq=t*t-p2-2*A,
                               coarse_non_s3=u3-p3-2*A, coarse_non_s2=u2-p2-2*A,
                               p3_sq=s*s-u3, first_diagonal=a-t, second_diagonal=b-s,
                               decreasing=b-s-2*t, schur=schur(a,b),
                               remaining_with_1s=E1+E4-MU, no_1s=2*E2-MU),
                zero_slack=dict(n2=E1+E2+1/a-MU,n3=E1+E3+1/b-MU),
                strict_variant=dict(denominators=[aa,bb],
                    slack=positive(first=aa-t,second=bb-s,decreasing=bb-s-2*t,
                                   schur=schur(aa,bb),n2=E1+E2+1/aa-MU,n3=E1+E3+1/bb-MU)),
                rank_one_deficit=MU-2*E1, n2_only_remainder_minus_target=E1+E3-MU,
                rank_obstruction="In the spatial complement of 1s² the negative subspace of h1+h2-mu has dimension 8+18. A rank below 26 cannot suffice as the sole positive correction.")


def neutral():
    src = (LEAN / "Unconditional/RealHylleraasCertificate.lean").read_text()
    table = src.split("def trial : List Term := [",1)[1].split("]",1)[0]
    rows = [list(map(int,x.split(","))) for x in re.findall(r"⟨([^⟩]+)⟩",table)]
    terms = [(i,2*j,k,Q(a,100),c) for i,j,k,a,c in rows]
    assert len(terms)==22
    n = independent_image(terms)
    v = verify_multi(terms)
    replay = rational_replay(v)
    en, (vl,vh) = v["energy"],v["variance_interval"]
    assert L==replay["bare_temple_floor"]
    lower = en-vh/(-Q(5,2)-en)
    bare = -Q(5,2)-U
    d = Q(3,500)
    infid = (U-L)/(-Q(5,2)-L)
    # Follow the intermediate constants in RealHeProjectedMoments, not a
    # ground-state identification with the 22-term trial.
    m_upper = Q(6,5)+d*(6+2)
    dip_upper = Q(2257,3000)+d*(Q(28,5)+2)
    return dict(trial_rows=n, trial_mean=en, trial_variance=[vl,vh], temple_replayed=lower,
        bounds=[L,U], mu=MU, one_electron=-2, gap_floor=MU-U, bare_gap=bare,
        margin=positive(energy_upper=U-en, energy_lower=lower-L,
            variance_lo=vl-Q(56794,10**10), variance_hi=Q(56796,10**10)-vh,
            temple_vs_bazley=L+Q(14518737,5000000), binding=-2-U,
            upper_A4=-Q(14511,5000)-U, lower_A4=L+Q(2323,800),
            bare_gap=bare-Q(2,5), gap_over_5_7=MU-U-GAP,
            trial_phase_sq=d*d-2*infid/(2-infid),
            occupancy_norm=Q(21,100)**2-Q(41,1000), occupancy=TMAX-(Q(21,100)+d)**2,
            radius=M-m_upper, radius4=9-M*M-5*M,
            cross=MP-(Q(27,1000)+d*(8+Q(1,2))),
            dipole=Q(4,5)-dip_upper, polarizability=4-2*dip_upper/bare),
        caveat="The excitation and eta bounds use E <= U. L enters Temple/phase control; substituting L in -E as a lower bound reverses the inequality.")


def remainder():
    a0=2*E2-E1-MU/2
    theta_max=(E2-E1)/a0
    def h(n):
        return ((1-THETA+THETA*n/2)*(n*E1+(3-n)*E2)
                -THETA*E1*n/2+THETA*MU*(3-n)/2)
    h0,h1,h2 = map(h,range(3))
    shift=h1+EPS*(h2-h1)
    assert shift==-Q(9269,3200) and K==Q(3,2)
    bare_shift=(1-THETA)*E1+(2-THETA)*E2+THETA*(E1+E2)+EPS*(
        E1-E2+THETA*(E2-(E1+E2)/2))
    return dict(theta=THETA,theta_upper=theta_max,epsilon=EPS, trace_upper=T,
        N0_sector_coefficients=[h0,h1,h2],sector2_correction=h2-h1,
        shift=shift,delta_lower=shift-U, bare_shift=bare_shift,bare_delta_upper=bare_shift-L,
        margin=positive(mu_above=MU-E1-E2,mu_below=2*E2-MU,theta_positive=THETA,
            theta_admissible=theta_max-THETA,theta_below_one=1-THETA,theta_den=a0,
            complement_cost=1-THETA/2, gram=1-TMAX, double_overlap=1-EPS,
            sector0=h0-h1,sector2_sign=h1-h2,eta_above_target=shift-U-Q(1,200)),
        zero_slack=dict(theta_7=Q(2,3)-THETA, eps_from_union=EPS-2*TMAX,
                        n1=h1-(-Q(67,24)),square_weight=(1-THETA/2)*K-1))


def reduction():
    # Center the distance at a=3/4. F(m)=2m/gap+(m-a)^2 is increasing on [0,M].
    r2 = 2*M/GAP+(M-A)**2
    b = M+(3*K-1)*MP+A-Q(10,3)
    s = (A-Q(10,3))*(K-1)
    ra,rb,rc = Q(706017349942155071,2**59),Q(529513012456616303,2**59),Q(2803697925967247679,2**60)
    slope=ra*(rb+rc)
    exact_slope=ball(K).sqrt()*(ball(VAR).sqrt()+ball(K*r2).sqrt())
    def margin(t):
        return enclosure(-ball(b+s*t)-ball(t).sqrt()*exact_slope,20)
    old=-b-s/16-slope/4
    assert old==Q(17021641132681754982656187912265253097,332306998946228968225951765070086144000)
    # A smaller rational certificate drops the entire nonpositive s*t term.
    ra2,rb2,rc2,y = Q(49,40),Q(15,16),Q(5,2),Q(11,50)
    simple=-b-ra2*(rb2+rc2)*y
    # g_up=g_down=Q B^(-1/2) f. The common c suffices on both P and Q.
    assert T==Q(819,800)
    return dict(k=K, cost_C=C,center=A,centered_r2_HS_sq=r2,
        scalar_7_6=dict(constant=b,quadratic=s,lean_endpoint_slack=old,
            arb_slack_at_1_16=margin(Q(1,16)),arb_slack_at_19_400=margin(TMAX),
            simple_root_bounds=[ra2,rb2,rc2,y], simple_uniform_margin=simple,
            paper_decimal_margin=Q(996,1000)-Q(4125,1000)/4+Q(1291,1000)/16),
        margin=positive(CP=E1-U-1/C,CQ=E2-U-K/C,
            absorb_contraction=2*A-C*C,HS_monotone=2/GAP-2*A,
            old_a=ra*ra-K, old_b=rb*rb-VAR,old_c=rc*rc-K*r2,
            old_increasing=slope+s/2,old_above_045=old-Q(45,1000),
            a=ra2*ra2-K,b=rb2*rb2-VAR,c=rc2*rc2-K*r2,y=y*y-TMAX,
            simple_above_045=simple-Q(45,1000),even_complement=2-Q(5,3),
            compression=2+A-3*VAR,odd_allowance=Q(1,10),paper_slope=Q(4125,1000)-slope,
            paper_constant=-Q(996,1000)-b,paper_quadratic=-Q(1291,1000)-s),
        zero_slack=dict(odd=2+Q(1,10)-Q(5,3)-M/3, tangent=Q(1,10)/2-Q(1,20)),
        refinement="Strict odd slack is >= (T_actual-1)*13/(30*T_actual) + (13/10-m0)/(3*T_actual); the coarse endpoint permits equality.")


def weights():
    z=weight_inputs()
    radial_replay=radial(ratio=Q(21,20),n=170)
    assert radial_replay["passed"]
    lo,hi=moment(Fraction(2)),moment(Fraction(15,7))
    assert lo[0]>0>hi[1]
    nr=(Q(1,2)+Q(1,28))/Q(9,4)
    cr=Q(6,25)
    target=Q(1,200)
    coeff=Q(1,2)-2*T*cr
    assert nr==Q(5,21) and coeff==Q(43,5000)
    return dict(arb=radial_replay,weight_enclosures=z, independent_exp_moments=[lo,hi],
        radial_constant=cr,nonradial_constant=nr,
        gradient=coeff,nonradial_gradient=Q(1,2)-2*T*nr,
        margin=positive(exp_at_2=lo[0],neg_exp_at_15_7=-hi[1],scale=cr-Q(15,7)/9,
            cubic_derivative=24-Q(9,2)**2, sqrt2=2-Q(7,5)**2,
            nr=cr-nr,trace=Q(33,32)-T,potential=Q(33,16)-2*T,
            nonradial=Q(1,2)-2*T*nr-target,gradient=coeff-target),
        zero_slack=dict(radial_reciprocal=cr*Q(25,6)-1,
                        lean_gradient=Q(1,2)-Q(33,16)*cr-target))


def identities():
    # Exact polynomial certificates. These identities do not entail analytic
    # assertions such as slicing, operator domains or convergence of integrals.
    d,r,u,v,p,q,y,z = fmpq_mpoly_ctx.get(["d","r","u","v","p","q","y","z"]).gens()
    # d²/(d²+r²)*(u+v)² <= d²/r²*u² + v² (scaled by r²*(d²+r²)).
    assert (d*d+r*r)*(d*d*u*u+r*r*v*v)-r*r*d*d*(u+v)**2==(d*d*u-r*r*v)**2
    # Input multiplier b=d, u=r²/(b²+r²)*w, v=b²/(b²+r²)*w.
    assert d*d*r*r+d**4==d*d*(d*d+r*r)
    # Reciprocal square root tangent: d=sqrt(a+eps), r=sqrt(a).
    assert 2*r**3-2*r**2*d+(d*d-r*r)*d==(d-r)**2*(d+2*r)
    # Complete the P/even-Q square with u the scalar P coefficient and v the Q pairing.
    assert 3*((2+fmpq(3,4))*u*u+2*u*v+q*q/3)==(
        (3*(2+fmpq(3,4))-9*fmpq(27,32))*u*u+(q*q+6*u*v+9*fmpq(27,32)*u*u))
    # Grouped cross square, alpha=1 or 2/3, without inverting an operator.
    for alpha in (fmpq(1),fmpq(2,3)):
        assert alpha*(u*u+v*v)+2*(u*p+v*q)+(p*p+q*q)/alpha==(
            (alpha*u+p)**2+(alpha*v+q)**2)/alpha
    # For an antisymmetric pair P_x P_y=0. The three local flags give the
    # coefficients used in the N0 calculation.
    sectors=[]
    for x0 in range(2):
        for y0 in range(2):
            for z0 in range(2):
                if x0*y0:
                    continue
                flags=(x0,y0,z0)
                n=sum(flags)
                assert (x0+y0)*z0==n*(n-1)//2
                assert (3-n)==sum(1-i for i in flags)
                sectors.append(flags)
    return dict(interpolation="(d² u - s² v)²",tangent="(d-r)²(d+2r)",
                square_groups=["1","2/3"], allowed_P_flags=sectors)


def main():
    if not __debug__ or not sys.dont_write_bytecode:
        raise SystemExit("Use python -B without -O")
    data=dict(baseline="46014e9213ff43973607304d55d6470dc1daea5f",
              source="https://arxiv.org/pdf/2611.19370v2",
              status=dict(A="GO",B="CONDITIONAL-GO",N_ge_4="GO",
                          scalar_replay="passed",unconditional_continuum_proofs="not_run",
                          resource_benchmarks="not_run", stage6_hmargin="unused"),
              neutral=neutral(), A=part_a(), B5=remainder(), B67=reduction(),
              B8=weights(), finite_identities=identities(), lean=blueprint(LEAN))
    if "--lean" in sys.argv[1:]:
        from inspect_types import inspect
        data["lean"]["inspection"]=inspect()
        data["status"]["conditional_stitch"]="passed"
    out=json.dumps(data,indent=2,ensure_ascii=False,default=str)+"\n"
    (HERE / "summary.json").write_text(out)
    print("A: Schur",data["A"]["slack"]["schur"],"gap excess",MU-U-GAP)
    print("B: eta excess",data["B5"]["margin"]["eta_above_target"],
          "7.6 slack",data["B67"]["scalar_7_6"]["simple_uniform_margin"],
          "gradient excess",data["B8"]["margin"]["gradient"])
    print("Replay passed. Proposed Lean modules:",len(data["lean"]["modules"]))


if __name__=="__main__":
    main()
