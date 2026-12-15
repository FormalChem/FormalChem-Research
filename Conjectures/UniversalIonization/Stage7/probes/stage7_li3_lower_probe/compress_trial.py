"""55-term proposal and kernel evaluation of DD, DH, HH from the physical trial."""
from math import lcm
from compress_kernel import BASE,bench
from compress_fit import Q,defaultdict,hy,weak,metrics
import radial_cert as rc
from density import inner,contraction,isqrt
from flint import ctx

# (2a, i, j, k, coefficient times 10^14), j is the actual even power.
TRIAL = [
    (5, 0, 0, 0, 98524614296431),
    (5, 0, 0, 1, 31024278815476),
    (5, 0, 0, 2, -6190101885002),
    (5, 0, 0, 3, 1385949178182),
    (5, 0, 0, 4, -170187728802),
    (5, 0, 2, 0, 14041664098714),
    (5, 0, 2, 1, -3965868738741),
    (5, 0, 2, 2, 981150619278),
    (5, 0, 2, 3, -99209391071),
    (5, 0, 4, 0, -177417131414),
    (5, 0, 4, 1, 57807122630),
    (5, 1, 0, 0, -33033729528006),
    (5, 1, 0, 1, -4227846590212),
    (5, 1, 2, 0, -907589578162),
    (5, 2, 0, 0, 5068417131838),
    (5, 2, 0, 2, 106167126659),
    (5, 3, 0, 0, -302615969670),
    (12, 0, 0, 1, 23911233119003),
    (12, 0, 0, 2, -56564545725637),
    (12, 0, 0, 3, 116581536911895),
    (12, 0, 0, 4, -133316116165994),
    (12, 0, 0, 5, 61944313611773),
    (12, 0, 2, 0, 36015161233108),
    (12, 0, 2, 1, -171931082874816),
    (12, 0, 2, 2, 269435235506573),
    (12, 0, 2, 3, -132018279025748),
    (12, 0, 2, 4, 102285677329110),
    (12, 0, 4, 2, -76385059183694),
    (12, 1, 0, 2, -122228188539188),
    (12, 1, 0, 3, 99738132169524),
    (12, 1, 2, 0, 99229763923131),
    (12, 1, 2, 1, -197054958162410),
    (12, 1, 2, 3, -281063106596216),
    (12, 1, 4, 0, -8948218256498),
    (12, 1, 4, 1, 190969405198924),
    (12, 2, 0, 0, -39792927217782),
    (12, 2, 0, 1, 216042603825727),
    (12, 2, 0, 2, -103254099268783),
    (12, 2, 0, 4, -95871960046434),
    (12, 2, 2, 0, 110360810235906),
    (12, 2, 2, 2, 453568282183054),
    (12, 2, 4, 0, -112157714637374),
    (12, 3, 0, 1, -165741296406169),
    (12, 3, 0, 3, 176965702353020),
    (12, 3, 2, 1, -395758152943240),
    (12, 4, 0, 0, -13745812558756),
    (12, 4, 0, 1, 164161259910567),
    (12, 4, 0, 2, -158550149000772),
    (12, 4, 2, 0, 169855210799784),
    (12, 5, 0, 0, -20434959933375),
    (40, 0, 0, 0, 1475385703568),
    (40, 0, 0, 1, -8929120861481),
    (40, 1, 0, 0, 10294358983452),
    (40, 1, 0, 2, -352227328288487),
    (40, 2, 2, 2, 5296647966164852),
]
EXP = sorted(set(x[0] for x in TRIAL))
Z = -Q(14991,2000)
BETA = -Q(45,8)
M2,M4,DELTA = Q(451,1000),Q(3,4),Q(21557,100000)
EPS,SIGMA = Q(212,100000),Q(51,10000)
ALPHA2 = Q(9967237,10**7)


def proposal():
    p=defaultdict(dict)
    for a,i,j,k,x in TRIAL:
        p[Q(a,2)][i,j,k]=Q(x,10**14)
    return p


def exact_checks(common):
    # Independent exact integrals of the collected polynomials. These
    # comparisons tie the kernel evaluation to the same trial used by core().
    P=proposal()
    mu,_,N,_,_=metrics(P)
    H={a:weak(w,a) for a,w in P.items()}
    hh=[sum(v) for v in zip(*(hy.square_terms(hy.mul(u,v),(a+b)/2)
            for a,u in H.items() for b,v in H.items()))]
    scale=common*9276201534600*10**36
    tests=[]
    for name,x in zip(('m','e','sq.c','sq.l','sq.p'),(N,N*mu,*hh)):
        n=x*scale
        assert n.denominator==1
        tests.append(f'{name} = ({n}) &&')
    return '\n  '.join(tests)


def trial_source():
    # Same mass/image and angle table as the checked Stage 6 certificate.
    # Only the nuclear charge changes. At Z=3 the coefficient is -4 Z.
    src=(BASE/'lean/W4Ionization/Unconditional/RealHylleraasCertificate.lean').read_text()
    def section(x,y):
        return src[src.index(x):src.index(y,src.index(x))]
    assert '-8*d' in src
    groups=[]
    for a in EXP:
        entries=[f'⟨{i},{j//2},{k},{50*a},{x}⟩' for b,i,j,k,x in TRIAL if b==a]
        groups.append(f'({a},['+',\n'.join(entries)+'])')
    common=lcm(*(a+b for a in EXP for b in EXP))**18
    return ('prelude\nimport Init\nset_option maxRecDepth 16000\nset_option maxHeartbeats 50000000\n'
            +section('structure Term','def trial :').replace('ℕ','Nat').replace('ℤ','Int').replace('-8*d','-12*d')
            +section('structure ZCoeff','def ZCoeff.val').replace('ℤ','Int')
            +section('def angularScale','private def asCoeff').replace('ℕ','Nat')
            +'def data : List (Nat × List Term) := ['+',\n'.join(groups)+']\n'
            +f'def common : Nat := {common}\n'+ KERNEL.replace('-- Equality checks',exact_checks(common)))


KERNEL = r"""
-- Radix 2^224. Slot 91*d + 13*j + k. The product has j<=6,k<=12,d<=18.
-- 660^2 summands with |c|<2^75 and angles <2^45 fit in 224 signed bits.
def pack (f : Term → List Mono) (w : List Term) : Int :=
  (w.flatMap f).foldr (fun m acc =>
    acc + m.c * Int.ofNat (1 <<< (224*(91*(m.i+2*m.j+m.k)+13*m.j+m.k)))) 0
def safe (m : Mono) : Bool :=
  0 < m.i+2*m.j+m.k && m.i+2*m.j+m.k ≤ 9 && m.j ≤ 3 && m.k ≤ 6 &&
    m.c.natAbs < (1 <<< 75)
def inputOK : Bool :=
  data.all fun (a,w) => 0 < a && (w.all fun u =>
    u.a = 50*a && u.mass.all safe && u.image.all safe) &&
    (w.flatMap Term.mass).length ≤ 660 && (w.flatMap Term.image).length ≤ 660 &&
    (data.all fun (b,_) => common % ((a+b)^18) == 0)
def plus (x y : ZCoeff) : ZCoeff := ⟨x.c+y.c,x.l+y.l,x.p+y.p⟩
def times (a : Int) (x : ZCoeff) : ZCoeff := ⟨a*x.c,a*x.l,a*x.p⟩
def zeroZ : ZCoeff := ⟨0,0,0⟩
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def digit (v : Int) (slot : Nat) : Int :=
  let x := (v.natAbs >>> (224*slot)) % (1 <<< 224)
  let r : Int := if x < (1 <<< 223) then Int.ofNat x else Int.ofNat x - Int.ofNat (1 <<< 224)
  let y := if slot = 0 then r else
    r + Int.ofNat ((v.natAbs >>> (224*slot-1)) % 2)
  if v < 0 then -y else y
def reverseAngles (f : ZCoeff → Int) : Int :=
  (List.range 7).foldr (fun j z =>
    (List.range 13).foldr (fun k s =>
      s + f (angleTable j k) * Int.ofNat (1 <<< (224*(90-13*j-k)))) z) 0
def dot (v : Int) (a : Nat) : Int :=
  (List.range 18).foldr (fun i z =>
    let d := i+1
    z + Int.ofNat ((common / a^d) * fact i * 2^d) * digit v (91*d+90)) 0
def block (v : Int) (a : Nat) : ZCoeff :=
  ⟨dot (v * reverseAngles ZCoeff.c) a, dot (v * reverseAngles ZCoeff.l) a,
    dot (v * reverseAngles ZCoeff.p) a⟩
def total (f g : Term → List Mono) : ZCoeff :=
  data.foldr (fun (a,x) z =>
    data.foldr (fun (b,y) s =>
      plus (block (pack f x * pack g y) (a+b)) s) z) zeroZ
def mass := total Term.mass Term.mass
def energy := total Term.mass Term.image
def sq := total Term.image Term.image
def check : Bool :=
  let m := mass.c
  let e := energy.c
  let s := (10^16:Int)
  let h := sq.c*s + sq.l*6931471805599453 + sq.p*98696044010893586
    + 110000*Int.ofNat sq.l.natAbs + 2*Int.ofNat sq.p.natAbs
  let varianceNum := h*m - s*e*e
  let gapNum := -45*m - 8*e
  -- Equality checks
  inputOK && m > 0 && mass.l = 0 && mass.p = 0 && energy.l = 0 && energy.p = 0 &&
    1000000*e ≤ -7279913*m && gapNum > 0 &&
    10^8*varianceNum ≤ 1167*s*m*m &&
    10^6 * 8 * varianceNum ≤ (10^6*e + 7279921*m) * s * gapNum
theorem trial_arithmetic : check = true := by decide +kernel
#print axioms trial_arithmetic
"""

if __name__=='__main__':
    print(bench('Trial',trial_source()))


def core():
    from math import comb
    from pairs import TARGET
    ctx.prec=256
    P=proposal()
    E,var,N,m2,m4=metrics(P)
    assert E<BETA and var>0 and N>0 and Z>TARGET
    low=E-var/(BETA-E)
    assert low-Z>=DELTA and E<=-Q(7279913,10**6)
    p={(0,a):Q(x,10**8) for a,x in zip(rc.Z,rc.ORBITAL)}
    c=contraction(P,p)
    mass=inner(p,p)
    sq=inner(c,c)/(N/16*mass)
    cp=inner(c,p)**2/(N/16*mass**2)
    raw=sum(hy.integrate(hy.mul(w,hy.D),(a+3)/2) for a,w in P.items())**2
    pp=raw/(N*hy.integrate(hy.D,Q(3)))
    assert 0<cp<=sq<=1 and 0<pp<=1

    def root(x):
        return Q(isqrt(int(x*10**30))+1,10**15)

    sin2=(E-low)/(BETA-low)
    assert sin2<1-Q(999,1000)**2
    dist=root(2*sin2/(1+Q(999,1000)))

    def overlap(x):
        b=(1-dist*dist/2)/root(1/x)-root(1-x)*dist
        assert b>0
        return b*b

    assert dist<1 and m2+dist*(root(m4)+M2+1/(BETA-E))<M2
    assert M2*M2+2*M2/(BETA-E)<M4
    q=1-overlap(cp)
    eps=dist+root(sq-cp)
    moments=[inner(p,p,j)/mass for j in range(7)]
    m=M2-cp*moments[2]+2*eps*root(moments[4])
    t,b=rc.t,rc.b
    assert 0<q and 0<m and eps<EPS
    # |t-d_b|² <= t²+d²/3 by the positive quadratic in density.py.
    assert (2*t*b+Q(1,3)-1)**2<4*2*t*Q(2,15)
    # sigma plus the e⊗e and alpha² rounding terms, e=chi-alpha*p.
    sigma=root(t*t*q*q+Q(2,3)*q*m)+(5-t)*(eps**2+abs(cp-ALPHA2))
    assert sigma<SIGMA
    # Radial cross: weighted Cauchy on p(s)*v(s), then on e(r).
    # |<v,(t-d_b)e⊗p v>|² <= eps² int F|v|² int (1+s)^(-4)|v|².
    # F(r) <= min(180,4.3+2.75r²) by angular averaging and saturation.
    A,C=[sum(comb(4,i)*moments[i+k] for i in range(5)) for k in (0,2)]
    assert (5-t)**2*A<180 and t*t*A+C/3<Q(43,10) and A/3<Q(11,4)
    # Off radial modes, simply pay the constant norm.
    unweighted=sigma+2*eps*(5-t)
    assert unweighted<Q(25,1000) and moments[1]/3<Q(1,5)
    p0=overlap(pp)
    eta=-Q(27,4)-Q(27,8)*(1-p0)-Z-3*b
    cost=-Q(9,2)-2*E+Z+b
    assert 0<1-p0<=2*eta and cost>=1/t
    return dict(trial=[[str(a),*m,str(c)] for a,w in P.items() for m,c in w.items()],
                term_count=len(TRIAL),exponents=list(P),separator=BETA,E=E,variance_upper=var,
                lower=low,trial_reduced_norm=N,trial_m2=m2,trial_m4=m4,M2=M2,M4=M4,
                pp_lower=p0,trial_pp=pp,distance=dist,squared_overlap=cp,projected_norm_sq=sq,
                sigma_trace=q,sigma_r2=m,chi_error=eps,HS_remainder=sigma,
                unweighted_error=unweighted,weighted_p_moments=[A,C],eta_reserve=eta,
                penalty_upper=(1-p0)/eta,R_square_floor=cost)
