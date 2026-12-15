"""Check the continuous radial/angular estimate and its scalar inputs.
The three-body Schur estimate is a separate unresolved inequality.
"""
from verify import *
from radial import radial
def scalars():
    h1,h2=-2,-Q(1,2)
    theta=Q(2,3)
    m,mp,m0=Q(13,10),Q(41,500),Q(3,4)
    eps=Q(19,200)
    admissible=(h2-h1)/(2*h2-h1-beta/2)
    assert h1+h2<=beta<2*h2 and theta<=admissible
    shift=(1-theta)*h1+(2-theta)*h2+theta*beta+eps*(h1-h2+theta*(h2-beta/2))
    assert shift==-Q(9269,3200)
    trace=1+theta/(2-theta)/16
    assert trace==Q(33,32)
    a=ball(Q(3,2)).sqrt()*(ball(Q(27,32)).sqrt()+ball(Q(3,2)*(2*m/Q(5,7)+(m-m0)**2)).sqrt())
    d=(m0-Q(10,3))/2
    assert a+ball(d/2)>0
    endpoint=ball(m+Q(7,2)*mp+m0-Q(10,3)+d/16)+a/4
    assert endpoint < ball(-Q(45,1000))
    # For r>=1/2, squaring (r-1/2)sqrt(r²+2)<=r² gives this cubic.
    # Derivative 3r²-(9/2)r+2 is strictly positive.
    r=Q(1,2)
    assert r**3-Q(9,4)*r**2+2*r-Q(1,2)>0 and Q(9,2)**2<24
    # r²/(20(r²+2)^(3/2)) <= 1/(20 sqrt(2)).
    assert Q(7,5)**2<2
    angular=(Q(1,2)+Q(1,28))/(2+Q(1,4))
    assert angular==Q(5,21)<Q(6,25)
    coeff=2*trace
    kinetic=Q(1,2)-coeff*Q(6,25)
    assert kinetic==Q(1,200)
    bound=radial(ratio=Q(21,20),n=170)
    assert bound['passed']
    return dict(theta_upper=admissible,eta_shift=shift,trace=trace,trace_times_two=coeff,
                scalar_7_6_max_interval=enclosure(endpoint),angular=angular,
                angular_kinetic=Q(1,2)-coeff*angular,radial_kinetic=kinetic,
                constrained_radial=bound)

# A candidate Hilbert space decomposition can be verified without knowing
# which equivalent choice of coordinates was used in the source paper.
bridge={
 "status":"partial",
 "offline_evidence":"Local Lean and paper/main.tex contain only scalar inputs and an assumed coercivity field. Local arXiv abstract lacks sections 4-8. No full Liang v2 text located offline.",
 "spin":"H is spin-independent. For a fixed spin population restriction to one ordered spin component times sqrt(binomial(3,n_up)) is unitary, by antisymmetry. Spin flip covers 1 up. The all-up sector embeds isometrically into the mixed sector as a fully alternating spatial function. Mixed space is L²(x,y,z) alternating in x,y; it includes both doublet and quartet.",
 "notation":"g is normalized hydrogenic 1s exp(-2r), Q=I-|g><g|. Phi is normalized symmetric spatial He ground state. U=f(x)Phi(y,z), S exchanges x,y, A f=(I-S)U/sqrt(2); gamma is the trace-one marginal of Phi. h=-Delta/2-2/r, W=1/|x-y|+1/|x-z|. E=E(2,2). q is the three-body form shifted by E.",
 "decomposition":"A* A=I-gamma. Q A* A Q >= (1-Tr(Q gamma))Q. Solve Q A* A Q f=Q A* psi on Q L². Then eta=psi-Af is in K=ker Q A*. A* maps H¹ into H¹ by contraction, gamma maps L² into H¹ by differentiating the core kernel. f=Q A*psi+Q gamma f is H¹. This choice is independent of any claimed identification with Liang coordinates.",
 "diagonal":"q[Af]=Re h[(I-gamma)f,f]+Re <(I-S)U,W U>. Here h[.,.] is the polarized one-body form. q(eta,Af)=sqrt(2)<eta,W U> because A*eta is parallel to g and h g=-2g. First prove for smooth f orthogonal to g, then use H¹ continuity.",
 "inverse_form":"C[eta]=q[eta]-||eta||²/200 on K intersect H¹. For fixed f set I(f)=sup_eta (2 sqrt(2) Re <eta,W U>-C[eta]). By changing eta to -eta, full coercivity for this decomposition is equivalent to I(f)<=q[Af]-||grad f||²/200. Negative C would make the supremum infinite.",
 "sufficient_unverified_inequality":"I(f) <= q[Af]-||grad f||²/2+(33/16) int[V|f|²+|f_odd|²/(20(r²+2)^(3/2))]. This is an independently derived sufficient target, not a transcription of Liang (7.1). Neither positivity of C nor this inverse-form bound follows from scalar (7.6).",
 "domains":"Coulomb multiplication of U is L² by translated Hardy. K intersect H¹ is dense in K via the bounded H¹ projection above. The closed restriction of the semibounded form defines a self-adjoint operator on K. If C>=c I with c>0, the supremum equals 2 <P_K W U,C_op^(-1) P_K W U>. If C>=0 only, use C+epsilon and pass monotonically; finiteness requires membership in the inverse square-root domain and orthogonality to the kernel. Never commute an unbounded inverse through P_K.",
 "radial":"u=r f_00, u(0)=0, <r exp(-2r),u>=0. radial.py bounds (25/6) integral V |u|² by integral |u'|² on the entire half line, including origin and tail. The penalty is justified by the orthogonal derivative projection and bordered-matrix inertia.",
 "angular":"Odd parity implies l>=1, so apply the correction to all nonradial modes as an upper bound. Angular kinetic >=2/r², radial Hardy adds 1/(4r²). Since (1/2+1/28)/(9/4)=5/21 <6/25, the sufficient bound leaves at least 1/200 of the full gradient.",
 "missing":"No verification of the exchange and inverse-form domination from (6.14) through (7.1)-(7.6), including why the odd correction has coefficient 1/20. The separate neutral dipole resolvent bound is not this estimate. No unconditional RealHamiltonian.H 2 3 conclusion."
}

def weight_inputs():
    from flint import fmpz_mpoly_ctx, fmpz_poly
    r=fmpz_poly([0,1])
    n=4*r*(r-1)
    d=4*r*r+5*r+4
    b=n.derivative()*d-n*d.derivative()
    assert not (r*(b.derivative()*d-2*b*d.derivative())+24*(3*r*r+7*r+3)*n)
    assert n*d-(r-1)*b==16*(r+1)*(r-1)**3
    convex=(2*r+1)*d**2+2*r**2*(r+1)**2*(d.derivative()**2-8*d)
    assert all(c>0 for c in convex.coeffs())
    x,y,s,t=fmpz_mpoly_ctx.get(['x','y','s','t']).gens()
    e=14*(s+t)
    j=15*s+14*t
    charts=[]
    for u,v,m,k,l in [(x,x+y,3,22,16),(2*x+y,x+y,13,13,16),(x+2*y,y,55,46,64)]:
        assert 2*m*m+k*k<=2*l*l
        h=e*u
        g=j*v
        poly=(72*j*e*(3*h*h+7*h*g+3*g*g)*((l+m)*u*u+k*u*v+2*l*v*v)
              -25*l*(4*h*h+5*h*g+4*g*g)**2-v**4*(s+t)**4)
        co=poly.to_dict()
        assert len(co)==25 and min(co.values())>0
        charts.append(dict(tangent=[m,k,l],coefficients=len(co),minimum=int(min(co.values()))))
    def moment(a):
        # Arb cells on [0,12]; |radialMode|<=1 controls the remaining tail.
        h=arb(1)/4096
        z=ball(a)
        u=arb(0)
        for i in range(12*4096):
            r=arb(2*i+1,1)*h/2
            u+=(-z*r).exp()*4*r*r*(r-1)/(4*r*r+5*r+4)
        tail=(-12*z).exp()*(12/z+1/z**2)
        return h*u+arb(0,tail.upper())
    left=moment(Q(2));right=moment(Q(15,7))
    assert left>0 and right<0
    return dict(ode_residual=0,convex_numerator=list(map(int,convex.coeffs())),
                charts=charts,exp_moment_2=enclosure(left,10),exp_moment_15_7=enclosure(right,10))

def legacy_transfer(v,lower):
    # Use the internally certified floor with the original eight-term trial
    # in He2Polarizability. This step assumes the stronger shell separator.
    e=v['energy']
    gap=beta-e
    p=(e-lower)/(beta-lower)
    d=Q(209,10000)
    assert 2*p/(2-p)<=d*d
    u,w=Q(14671,10000),Q(31233,10000)
    assert v['dipole4']<=u*u and 5/gap**2<=w*w
    upper=v['dipole2']+d*(u+w)
    assert upper<=Q(23,25)**2 and 2*upper/gap<Q(2364153,1000000)
    m4=Q(21,4)/gap**2
    assert m4<=Q(6401,2000)**2 and (9+2/(-2-e))*m4<=Q(26793,2500)**2
    c=6*(Q(6401,2000)+2*Q(26793,2500))
    r=25
    margin=Q(1,8)-2*m4/r**3-(Q(23,25)+c/r)**2/(r*r*(gap-Q(2,r)))
    assert c==Q(739047,5000) and margin>Q(623,100000)
    return dict(internal_floor=lower,separator=beta,legacy_distance_upper=d,
                dipole_squared_upper=upper,alpha_upper=2*upper/gap,
                exterior_at_25_scalar_margin=margin,
                scope="Scalar transfer only. The exterior Dirichlet estimate requires separate continuum lemmas.")

bridge["eta_occupation"] = (
    "For eta in K use squared sector norms a,b,c,d for (Qx Py Pz), (Qx Qy Pz), "
    "(Qx Py Qz), (Qx Qy Qz). Antisymmetry gives total norm²=2a+b+2c+d and N_1s minus norm²=2a-d. "
    "Write p0,p1,p2 for the Phi probabilities PP, QP (=PQ), QQ. Contracting Qx eta against Phi gives zero. "
    "The b sector is antisymmetric in x,y, so contraction in y by a fixed vector costs at most its norm/sqrt(2): "
    "the two equal one-particle occupations for its rank-one projector sum to at most the norm². "
    "Thus sqrt(p0 a)<=sqrt(p1 b/2)+sqrt(p1 c)+sqrt(p2 d). Weighted Cauchy gives "
    "p0 a <= (p1/eps+p2/(1+eps)) (eps b+2 eps c+(1+eps)d). "
    "The recorded factor bounds 2(1-eps)(p1/eps+p2/(1+eps))/p0 below 1, proving N_1s<=(1+eps) norm²."
)
bridge["moment_order"] = (
    "For same-coordinate projection, ||Q r² Q Phi|| <= sqrt(<r^4>)+sqrt(45/32) by subtracting P Phi. "
    "The recorded lower bound exceeds 41/500. Projecting the other coordinate instead gives an upper bound below 41/500. "
    "A substitution of one compression for the other would invalidate this step."
)
