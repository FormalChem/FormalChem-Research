"""Translate two physical shell trials. All polynomial coefficients are rational.
For a nonnegative removal multiplier f, put h=f/r. P_i = k*d_i-n_i
on shell b^(-i) (the outermost has index 0). Thus P(T)h(r) is a
lower bound on k*denominator-numerator, T h(r) = h(r/b).
Write R=(z-z0)A+r0, P=(z0-z)B+p0*z^m. Both quotients are
coefficientwise positive. B R + A P = r0 B + p0 z^m A > 0
coefficientwise, so for ANY h(r)>0 at least one of these 95 translated
trials beats k. A trial with denominator zero contributes zero. No
measurability issue on finite unions of radial shells, and no global
upper/lower growth or regular variation hypothesis on h is used.
"""
import json
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import brentq
from scipy.special import lambertw

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'universal_break_1052'
sys.path.insert(0, str(OLD))
from shell_certificate import coefficients, S, qbound

def physical():
    obj = json.loads((OLD/'fine_shells.json').read_text())
    rp = obj['seeds']['4.63']['radial']['counts']
    # Exactly the extraction in scripts/emit_ceiling_sharp.py. The radial
    # masses are UNIFORM, so use angular degree zero, independent of input k.
    radial = [[0,i,0,sum(w for _,j,k,w in rp if j == i)] for i in range(50,77)]
    polar = [v for v in obj['seeds']['4.64']['polar']['counts'] if 40 <= v[1] < 110]
    return (coefficients(dict(obj,degree=0),dict(counts=radial)),
            coefficients(obj,dict(counts=polar)))

def combine(pair, k, z):
    R,P = [list(reversed([k*y-x for x,y in zip(n,d,strict=True)])) for n,d in pair]
    A = [F(0)]*(len(R)-1)
    B = [F(0)]*(len(P)-1)
    for i in reversed(range(len(A))):
        A[i] = R[i+1] + (z*A[i+1] if i+1<len(A) else 0)
    for i in range(len(B)):
        B[i] = (P[i]+(B[i-1] if i else 0))/z
    r,p = R[0]+z*A[0], P[-1]+B[-1]
    if min(*A,*B,r,p) <= 0:
        raise ArithmeticError("positive multiplier failed")
    # Check the convolution independently, without floating point or LP duals.
    c = np.convolve(B,R)+np.convolve(A,P)
    if list(c) != [r*x for x in B]+[p*x for x in A] or min(c)<=0:
        raise ArithmeticError("coefficient identity")
    return dict(kappa_upper=str(k),slope_lower=str(1/k),slope_decimal=float(1/k),
                z0=str(z),trials=len(B)+len(A),shells=len(c),
                minimum_A=float(min(A)),minimum_B=float(min(B)),
                r0=float(r),p0=float(p),min_convolution=float(min(c)),
                convolution_lower_rational=str(F(int(min(c)*10**24),10**24)),
                sign_patterns=[''.join('+' if x>0 else '-' for x in a) for a in (R,P)])

def run():
    pairs=physical()
    def ratio(t,z):
        n,d=([float(x) for x in a] for a in t)
        return np.polyval(n,z)/np.polyval(d,z)
    root=brentq(lambda z:ratio(pairs[0],z)-ratio(pairs[1],z),.89,.91)
    z=F(round(root*10**10),10**10)
    k=F(int(max(ratio(t,float(z)) for t in pairs)*10**9)+1,10**9)
    fixed=json.loads((OLD/'shell_3_axes.json').read_text())
    row=fixed['seeds']['4.45']['radial']
    upper=qbound(coefficients(fixed,row),F(103,100),F(89,20))
    v = dict(base='103/100', source='universal_break_1052/fine_shells.json',
             rounding=f'outward dyadic upper numerators, denominator {S}',
             extraction='4.63 radial uniform 50..76, 4.64 polar degree 64 40..109',
             multiplier='B*R+A*P=r0*B+p0*z^69*A, T h(r)=h(r/b), h=f/r',
             stage6_ceiling_extension=combine(pairs,F(9513,10000),F(89808,100000)),
             refined=combine(pairs,k,z),s445_trial_source='universal_break_1052/shell_3_axes.json 4.45 radial',
             s445_trial_upper=str(F(-((-upper.numerator*10**8)//upper.denominator),10**8)))
    # Two uniform concentric shells at q,1. Min over the inner mass
    # x=1/(1+sqrt(h(q)/h(1))) for positive h. For p=s-1 the stationary ratio solves
    # p(1-q)=q*(1+q^(p/2)). These floating examples are illustrative.
    data=[]
    for p in (1,3,3.45,4,9,99,999,9999):
        q=brentq(lambda t:p*(1-t)-t*(1+t**(p/2)),0,1)
        cap=1-(1-q)/(1+q**(-p/2))**2
        data.append(dict(s=p+1,inner_radius=q,uniform_two_shell=cap,
                         hardy=(p*p+2*p)/8,ratio_cost=229*(p*p+2*p)/1200))
    v['two_uniform_shells']=data
    t=1+2*lambertw(np.exp(-.5)/2).real
    v['two_shell_loss_constant']=float(t/(1+np.exp(t/2))**2)
    v['two_shell_formula']='For positive h, q=r_inner/r_outer. Maximal loss over masses = (1-q)/(1+sqrt(h_outer/h_inner))^2.'
    v['multishell_formula']='Uniform directions, ordered increasing radii. Loss=sum_{i<j} m_i m_j h_i (1-r_i/r_j) / sum_i m_i h_i.'
    v['kinetic'] = dict(hardy='(s^2-1)/8 in Hartree units',
         moment_ratio='229(s^2-1)/1200 before arbitrarily small relative cutoff error, by the same algebra for s>=3',
         relative_allowance='Multiplying by (1+3/5725) gives 2864(s^2-1)/15000 in the fixed probe convention.',
         s445_exact_before_slack='574103/160000',s445_published='448753/125000',
         scope='No parametric C(s) in RealHPSMain.lean. Doubling 16 uses s<5, the cubic smearing and four-channel proofs are exponent restricted. A fixed-s cutoff can instead use any doubling factor >2^(s-1). The kinetic correction is O(s^2 Z^(1/3)) at N comparable with Z.')
    v['cap_trial']=[dict(p=p,upper=(1+float(np.exp(-3*np.log(p)/p)))**(-1)/np.sqrt(1-1/p)+8/p,
                         scaled_excess=((1+np.exp(-3*np.log(p)/p))**(-1)/np.sqrt(1-1/p)+8/p-.5)*p/np.log(p))
                    for p in [100,10000,10**8,10**12]]
    v['cutoff_kinetic']='For f=(r-R)_+^p, |grad sqrt(f)|^2/f=p^2/(4(r-R)^2) outside. The raw Hartree IMS loss per nuclear moment is p^2*r/(8(r-R)^2), singular at the boundary. Exterior localization needs additional estimates.'
    v['radial_only']='p=s-1. Loss at most max (1-q)q^p = p^p/(p+1)^(p+1), lower of order 1/p by two shells.'
    v['true_3D']='beta_s = 1/2 + (3/4+o(1)) log(p)/p. See large_s() derivation. Cutoff (r-R)_+^s, R>0, s>=1 gives exactly 1/2.'
    return v

def large_s():
    """For x,y sampled from a probability mu and h=r^p, let nu=h*mu/int h.
    The quotient is the nu x mu average of J=(r*h(r)+u*h(u))/((h(r)+h(u))*dist).
    J >= 1/2 + tanh(v/2)*tanh(p*v/2)/2 for v=abs(log(r/u)).
    Sharp large-p scaling (an analytic argument, not a Lean result):
    Upper. Put masses a=p^(-3/2), 1-a on spheres of radii 1 and
    q=exp(-3 log(p)/p), uniform on opposite caps of unit-direction
    chord radius p^(-1/2). The two weighted probabilities obey
    nu(inner)<=a, mu(outer)=a. The normalized angular self potential
    on either cap is <=4 sqrt(p): its area is pi/p and the integral
    over the larger cap of radius 2/sqrt(p) about any of its points
    is 4 pi/sqrt(p), using dArea=2 pi t dt in chord distance.
    The two self terms thus cost <=8/p. Across caps dist is at least
    (1+q)sqrt(1-1/p), and J<=1/dist. Hence beta<=1/2+
    (3/4)log(p)/p+O(1/p). Bounded surface densities have finite
    Coulomb energy and satisfy the Fourier Sobolev condition.

    Lower. By the upper bound restrict to trials of excess <=2 log(p)/p.
    Write H=h/int h. By Markov, all but O(1/log p) of nu x mu pairs
    have J-1/2 <= log(p)^2/p. For each good pair the tanh bound implies
    v=O(log(p)^2/p) (split v<=1/p and v>1/p). In particular min/max>=1/2
    eventually. Also J>=1/2+(1+cos(angle))/9 by the tangent bound for
    (1-u)^(-1/2) and ru/(r+u)^2>=2/9. Thus the two unit directions
    differ after reflection by O(log(p)/sqrt(p)). Choose one fixed y
    with a good x-section X of nu mass 1-O(1/log p), and independently
    one fixed x with good y-section Y of mu mass 1-O(1/log p).
    Inside X x X, distances divided by either radius are uniformly
    O(log(p)/sqrt(p)), by triangle and the common reference radius.
    Likewise inside Y x Y. Hence J-1/2 >= c sqrt(p)/log(p) there.
    Integrating over each square separately gives mu(X),nu(Y) both
    O(log(p)^2/p^(3/2)). On X discard points with H<p^(3/2)/log(p)^3:
    their nu mass is O(1/log p). On Y discard H>log(p)^3/p^(3/2):
    their mu mass is O(1/log p). On the remaining product of mass 1-o(1),
    v >= (3 log(p)-6 log(log(p)))/p. The monotone tanh lower bound
    gives excess >= (3/4-o(1)) log(p)/p, uniformly in the trial.

    Cutoff R=1. Take the same cap construction with radii 1+a,1-a,
    cap chord a and outer mass a^2. Then nu(inner)=0, self <=4a,
    cross <=(1+a)/(2 sqrt(1-a^2)). Send a to zero. The reverse lower
    bound follows from monotonicity of h=(r-1)_+^s/r for s>=1.
    """
