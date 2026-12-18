"""Li lower certificate. Run with Python -B. No three-body integral inputs.

Conventions: r=|x|, h=-Delta/2-3/r, Phi the real symmetric pair ground
state with energy E and norm one. A normalized angular measure may be
used by unitary rescaling. In the two-up sector x,y are up and w is down.
The fully polarized spatial sector embeds in this one, and spin flip
covers the other sectors. A single spatial component alternating in x,y
has the physical norm after the usual sqrt(3) spin extension. Everything
below is a form inequality. Real and imaginary parts may be treated
separately. The proof adapts the pair-square idea of Liang 6.9-6.11,
https://arxiv.org/pdf/2611.19370v2, without using the He- conclusion.

1. The two-body Coulomb form has a codimension-one lower bound beta
   by the distance compression in pairs.py. At lambda=1 only 1s2s and
   1s2p occur strictly below beta after excluding gg, g=1s(3). Indeed
   min(h outside n<=2)+min h=-5.0, and two n>=2 cost at least -9/4.
   On each block use <V> >= ||Pf||² / ||P d P|| by Schwarz. Thus the
   bare variant instead drops the repulsion and takes beta=-45/8. The
   low Rayleigh quotient proves existence and simplicity by the spectral
   theorem, or use the available ground-state theorem below threshold.
   Nonzero gg overlap implies symmetry, reality up to phase, rotational
   invariance. Temple and the pair gap hold on the whole spatial space.
   multi_fit.py and density.py give E, pp=|<gg,Phi>|², radial moments,
   and the exchange kernel bound. The trial coefficients are rational
   and the singular squared images use log(2) and pi² in Arb.

2. Define Jf=(f(x)Phi(y,w)-f(y)Phi(x,w))/sqrt(2), Rf(w)=int Phi(x,w)f(x),
   gamma=R*R. J*J=1-gamma. Put Q=1-|g><g|. For f in Q, the double-g
   projection of Jf is <gg,Phi> times J_gg f, an isometric copy up to
   this scalar. The remaining map has norm <=sqrt(1-pp), by the same
   antisymmetrization identity for Phi-<gg,Phi>gg. Thus JQ has closed
   range. Write psi=Jf+eta orthogonally. Contraction gives
   f=Q(J*psi+gamma f), so f is H^1 by slicing and Cauchy. If D projects
   onto double occupation, orthogonality gives
   pp ||D eta||² <= (1-pp)||(1-D)eta||². Bare filling gives on eta
   sum h >= -27/4-27/8*(1-pp). In particular H-z on eta pays all
   three W_ij=1/d_ij+b plus a positive scalar eta_reserve.

3. Set delta=E-z. Applying the pair weak equation to both terms of J
   gives (H-E)Jf = J(h f) + antisym[(1/d_xy+1/d_xw) f(x)Phi(y,w)].
   The diagonal is
    <f,hf>+2D[f]-K[f]+<Rf,(h-E)Rf>,
   with D multiplication by int gamma(y,y)/d_xy, K kernel gamma(x,y)/d_xy.
   In fact the two cross contractions left after D,K are
   -<Rf,Rh f>-<Rf,R_V f> where R_V has kernel Phi/d. The pair equation
   says Rh+hR+R_V=ER. Start with smooth f perpendicular to g by density
   and pass to forms by Hardy. In the cross with eta, J(h f) vanishes
   since hg=-9g/2. Adding b to each interaction leaves this cross
   unchanged. For arbitrary dual orbitals u,v complete two squares
     2 || sqrt(W_xw) eta + (W_xw f(x)-u(x))Phi(y,w)/sqrt(2 W_xw) ||²,
       || sqrt(W_xy) eta + (W_xy Jf-Jv)/sqrt(W_xy) ||².
   The first factor 2 uses antisymmetry in x,y. Replacing the cross
   contributes the residual 2 Re <eta,J(u+v)> which costs at most
   eta_reserve ||eta||² + (1-pp)/eta_reserve |<g,u+v>|².
   Indeed J*eta is parallel to g and ||Jg||²<=1-pp. Subtraction
   of the square constants cancels 2D-K and leaves -2b||f||²+b||Rf||².
   Before bounding the R terms the remaining mixed expression is
     <f,(h+delta-2b)f> + <Rf,(h-E-delta+b)Rf> -2 Re <Rf,Rv>
     + 2 Re <f,u+v> - <u,Au> - <v,(A-L)v> - 2 |<g,u+v>|²,
   where A(x)=int gamma(y,y) d_b(x,y), L(x,y)=gamma(x,y)d_b(x,y),
   d_b=d/(1+bd). The h term in the second summand is bounded using
   h>=-9/2. Completing its square costs t||Rv||². It suffices to make
     <f,(h+Delta-2b)f> + 2 Re <f,u+v> - <u,Au> - <v,(A+K0)v>
       - 2 |<g,u+v>|²
   nonnegative for some dual fields for every f perpendicular to g.
   Here Delta<=delta and K0=(t-d_b)gamma pointwise as a kernel.

4. Write chi=R p for the normalized six-exponential orbital p in
   radial_cert.py. Then sigma=gamma-|chi><chi| is positive, has trace
   <=q and second moment <=m. Positivity gives |sigma(x,y)|² <=
   sigma(x,x)sigma(y,y). Thus ||(t-d_b)sigma||_HS² <= t² q²+2qm/3
   by the polynomial inequality in density.py. With alpha=<pp,trial>
   (here pp denotes p tensor p), ||chi-alpha p||<=eps, so replacing
   |chi><chi| by alpha² |p><p| costs at most 2(5-t) eps in HS norm.
   Rounding alpha² is included. A is radial, and its upper bounds
   require only the true second and fourth moments, not a trial density.
   For the latter use (beta-E) Var_Phi(F)<=<|grad F|²>/2 on clipped
   powers of the first radius by the ground equation. See density.py.

5. In each spherical harmonic use r times its coefficient in L²(dr).
   The radial derivative kinetic is 1/2 int |f'|², the centrifugal part
   at least int |f|²/r² for nonradial modes. The reference angular
   kernel separates and the HS error is a single uniform norm penalty.
   radial_cert.py proves existence of dual fields for arbitrary nodal
   values, controls zero-node deviations and the free tail, and treats
   the one exact orthogonality using a scalar. No finite CI or truncated
   basis lower bound is substituted. It suffices to apply the estimate
   to finite angular expansions, then pass to H^1 by continuity (or
   sum the same bounded linear choice of fields on each harmonic).
"""
from pathlib import Path
import sys
from fractions import Fraction
import json
import density
import radial_cert as rc
import pairs
from pairs import Q,TARGET

HERE=Path(__file__).resolve().parent
Z_BOUND=-Q(3747457,500000)

def run(saved=None,bare=False):
    if not __debug__ or not sys.dont_write_bytecode:
        raise SystemExit('Use Python -B without -O')
    z=-Q(14991,2000) if bare else Z_BOUND
    M2,M4,Delta,err=rc.parameters(bare)
    a=density.certified(saved,bare=bare)
    beta=a['separator']
    assert -5>=beta and beta>a['E']
    if bare:
        assert beta==-Q(45,8)
        blocks=[]
    else:
        blocks=[pairs.bf(2,sign,beta,1) for sign in [1,-1]]
        assert all(blocks)
    assert a['HS_error']<err and a['M2']<=M2 and a['M4']<=M4
    assert a['lower']-z>=Delta and rc.b==Q(1,5) and rc.t==Q(4,11)
    p=a['pp_lower']
    eta=-Q(27,4)-Q(27,8)*(1-p)-z-3*rc.b
    cost=-Q(9,2)-2*a['E']+z+rc.b
    assert 0<1-p<=2*eta and cost>=1/rc.t and z>TARGET
    certificates=[rc.certify(radial,bare=bare) for radial in [True,False]]
    print('Li3 lower',z,'gap mHa',1000*(z-TARGET),flush=True)
    return dict(lower=z,target=TARGET,margin_mHa=1000*(z-TARGET),
                status='GO for formalization',lean='not_run',external_numeric_hypotheses=[],
                two_body=a,bf_singlet_triplet=blocks,eta_reserve=eta,
                g_penalty_upper=(1-p)/eta,R_square_floor=cost,
                Delta=Delta,b=rc.b,t=rc.t,radial_certificates=certificates)

if __name__=='__main__':
    file=HERE/'summary.json'
    data=json.loads(file.read_text()) if file.exists() else {}
    saved=data.get('certificate',{}).get('two_body',{}).get('trial')
    data['certificate']=run(None if '--refit' in sys.argv else saved)
    if '--bare' in sys.argv:
        data['bare_certificate']=run(data['certificate']['two_body']['trial'],bare=True)
    file.write_text(json.dumps(data,indent=2,default=str)+'\n')
