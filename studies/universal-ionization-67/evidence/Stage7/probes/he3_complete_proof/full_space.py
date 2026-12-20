"""Exact scalar witnesses for Liang v2, Sections 5, 7 and 8.

The continuum reductions (in particular 6.14, 7.1 and Lemma 8.2) are
mathematical inputs, not assertions proved by this arithmetic replay.
"""
import json
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 1 << 60


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def root_lower(x):
    return F(isqrt(floor(x*SCALE**2)), SCALE)


def moment(alpha, cells_per_bohr=1024, end=12):
    # Enclose I(a)=int r exp(-ar) v(r) dr. Taylor at one step, then
    # outward-rounded interval products. Every cell endpoint is rational.
    h = F(1,cells_per_bohr)
    z = alpha*h
    terms = [(-z)**k/factorial(k) for k in range(9)]
    qlo, qhi = floor(SCALE*sum(terms[:8])), ceil(SCALE*sum(terms))
    elo = ehi = SCALE
    lower = upper = 0
    for i in range(end*cells_per_bohr):
        l,r = i*h,(i+1)*h
        nlo = 4*(l*l if l>=1 else r*r)*(l-1)
        nhi = 4*(r*r if r>=1 else l*l)*(r-1)
        dlo, dhi = 4*l*l+5*l+4,4*r*r+5*r+4
        vlo = nlo/(dhi if nlo>=0 else dlo)
        vhi = nhi/(dlo if nhi>=0 else dhi)
        next_lo = elo*qlo//SCALE
        next_hi = (ehi*qhi+SCALE-1)//SCALE
        lower += floor(h*vlo*(next_lo if vlo>=0 else ehi))
        upper += ceil(h*vhi*(ehi if vhi>=0 else next_lo))
        elo,ehi = next_lo,next_hi
    # 0<v(r)<1 past 1; integrate r*exp(-a r) on (end,infinity).
    tail = ceil(ehi*(end/alpha+1/alpha**2))
    return [F(lower,SCALE),F(upper+tail,SCALE)]


def weight_certificate():
    # u=r/(1+r), z=1-u. W_b>=25V/6 iff
    # 72*b*q*(s+u*sqrt(s)) >=25*p² for b in [1,15/14].
    # Homogenized p=4u²+5buz+4b²z², q=3u²+7buz+3b²z², s=u²+2z².
    stack = [(F(0),F(1),F(1),F(15,14))]
    count, least = 0,None
    while stack:
        l,r,b,c = stack.pop()
        z,Z = 1-r,1-l
        q = 3*l*l+7*b*l*z+3*b*b*z*z
        p = 4*r*r+5*c*r*Z+4*c*c*Z*Z
        s = l*l+2*z*z
        margin = 72*b*q*(s+l*root_lower(s))-25*p*p
        if margin > 0:
            count += 1
            least = margin if least is None else min(margin,least)
        elif r-l >= c-b:
            m=(l+r)/2
            stack.extend([(l,m,b,c),(m,r,b,c)])
        else:
            m=(b+c)/2
            stack.extend([(l,r,b,m),(l,r,m,c)])
    return dict(leaves=count, smallest_numerator_margin=least)


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def add(*args):
    return [sum(a[i] for a in args if i<len(a)) for i in range(max(map(len,args)))]


def derivative(a):
    return [i*x for i,x in enumerate(a) if i]


def neg(a):
    return [-x for x in a]


def main():
    den,num = [4,5,4],[0,-4,4]
    dnum=add(mul(derivative(num),den),neg(mul(num,derivative(den))))
    ddnum=add(mul(derivative(dnum),den),neg(mul([2],mul(dnum,derivative(den)))))
    assert not any(add([0]+ddnum,mul([72,168,72],num)))
    # (v-(r-1)v')/[r(r-1)^3] = 16(r+1)/(r*den²).
    assert not any(add(mul(num,den),neg(mul([-1,1],dnum)),
                       neg(mul([16,16],mul([-1,1],mul([-1,1],[-1,1]))))))
    # Positive numerator of the second logarithmic derivative.
    convex=add(mul([1,2],mul(den,den)),mul([0,0,2,4,2],
               add(mul(derivative(den),derivative(den)),neg(mul([8],den)))))
    assert all(x>0 for x in convex)
    lo,hi=moment(F(2)),moment(F(15,7))
    assert lo[0]>0>hi[1]
    comp=weight_certificate()
    theta,eps,mu=F(2,3),F(19,200),-F(35,16)
    h1,h2=-2,-F(1,2)
    assert h1+h2<=mu<2*h2 and theta<=(h2-h1)/(2*h2-h1-mu/2)
    shift=(1-theta)*h1+(2-theta)*h2+theta*mu+eps*(h1-h2+theta*(h2-mu/2))
    assert shift==-F(9269,3200)
    trial=-F(247101313344273,85106498713900)
    gradient=(1-4*F(6,25)*F(33,32))/2
    assert shift-trial > F(1,200) and gradient==F(1,200)
    # Independent nonradial bound: r² V <= 1/2. For r>=1/2 square
    # (r-1/2)*sqrt(r²+2)<=r²; the resulting cubic is increasing.
    # Its derivative 3r²-9r/2+2 has negative discriminant.
    r=F(1,2)
    assert r**3-F(9,4)*r*r+2*r-F(1,2)>0 and F(9,2)**2-24<0
    # Odd correction times r² <=1/(20 sqrt(2))<=1/28. Angular kinetic
    # >=2/r² and radial Hardy supplies an additional 1/(4r²).
    nonradial=(F(1,2)+F(1,28))/F(9,4)
    assert F(7,5)**2<2 and nonradial<F(6,25)
    # Numeric last step of (7.6) for theta=2/3. Bound positive radicals
    # upward, keep the negative trace term; t=Tr Gamma_+ lies in [0,1/16].
    m,mplus,m0=F(13,10),F(41,500),F(3,4)
    b=F(3,2)
    def root_up(x):
        return root_lower(x)+F(1,SCALE)
    rad=root_up(b)*(root_up(F(27,32))+root_up(b*(2*m/F(5,7)+(m-m0)**2)))
    coeff=m+F(7,2)*mplus+m0-F(10,3)
    slope=(m0-F(10,3))/2
    # Bounding polynomial in y=sqrt(t) is increasing through y=1/4.
    assert rad+2*slope/4>0
    scalar_margin=-(coeff+rad/4+slope/16)
    assert scalar_margin>F(45,1000)
    # Localized ball consequence. If chi is the characteristic function
    # of B_R^3 and A f=a_up^*(f)Phi, then chi A f=chi A(1_B f).
    # CAR yields ||chi A f||<=||1_B f||<=2R||grad f|| by Hardy.
    # Consequently ||psi||² <=(1+4R²)(||grad f||²+||eta||²).
    radii=[2,4,6,7,10,20,25,50,100]
    out=dict(source="https://arxiv.org/html/2611.19370v2",continuum_inputs=[
        "Lemma 3.1, Proposition 4.1, Proposition 5.1, (6.14), analytic estimates (7.2)-(7.6), constrained radial Lemma 8.2 and Appendix A.",
        "Section 7 uses operator-domain form estimates and Appendix A.3 density moments; no local proof-assistant verification."],
        radial_ode_residual=0, log_convex_numerator_coefficients=convex,
        exponential_moment_intervals={"2":lo,"15/7":hi}, weight_enclosure=comp,
        independent_nonradial_bound=nonradial, section_7_6_margin=scalar_margin, radial_bound=F(6,25),trace_bound=F(33,32),
        gradient_coefficient=gradient,eta_coefficient_lower=shift-trial,
        ball_gap_over_exact_E2={r:F(1,200*(1+4*r*r)) for r in radii},
        # Rotation equivariance of the unique (f,eta) decomposition.
        # For 2S (fixed Ms), a codimension-one condition on the reduced u=rf
        # makes its B_R restriction orthogonal to the first Dirichlet-Neumann
        # mode. The second eigenvalue of -d²/dr² is (3*pi/(2R))².
        # For L>=1 use the angular barrier L(L+1) and radial Hardy.
        ball_excited_doublet_S_gap={r:F(81,200*(81+4*r*r)) for r in radii},
        ball_doublet_P_gap={r:F(9,200*(4*r*r+9)) for r in radii},
        ball_doublet_D_gap={r:F(25,200*(4*r*r+25)) for r in radii},
        angular_formula="For L>=1 in a fixed magnetic component the margin over E2 is at least (4L(L+1)+1)/[200*(4R²+4L(L+1)+1)].",
        threshold="Liang Thm 3.2 => E3>=E2; HVZ yields reverse. Attainment implies eta=0 and grad f=0. Since f is L2 this implies psi=0.",
        local_lean_build="not_run")
    HERE.joinpath("full_space.json").write_text(json.dumps(out,default=str,indent=2)+"\n")
    print("root moment signs",*(f"{float(x):.8f}" for x in lo+hi))
    print("weight cells",comp["leaves"],"gradient",gradient,"eta lower",f"{float(shift-trial):.8f}")


if __name__=="__main__":
    main()
