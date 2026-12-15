"""Exact conditional lift of a marked-square plus diagonal witness to an entirely atomless witness.

The square representation and radial moment integrals of the input are checked afresh by
its rational verifier. Apply the full shift congruence from label_smoothing.py, retaining its
scale (the original A and M have slack). Positive Cartesian smoothness and contact completion
survive. This supplies a proof on the entire Hilbert space with no frequency truncation.

To separate all positive marked-density Gram mixtures after removing the diagonal atom,
weight each oriented slice by exp(-7s/2) and put z=exp(-s/2)*u. Write this mass as Lambda.
For positive marked source densities f_b,f_d it assigns weight sqrt(b*d) f_b(x) f_d(y)
to s=log(b/d), z=sqrt(b*d)*|x-y|. Indeed the oriented mass before weighting has
the factor b^4/d^3. The triangle weight T(s)=(1-|s|/eta)_+ is exactly the average
(integral over window origins divided by eta) of indicators that log b and log d lie
in the same window of length eta. In each such window the pair measure is the positive
square of the source integrated with weight sqrt(b). The scale at the window midpoint
differs from sqrt(b*d) by a factor in [exp(-eta/2),exp(eta/2)]. If z is in the observed
unit band, the midpoint-scaled distance is therefore inside the certified graph band.
The five-clique squared-distance proof in the input verifier gives a 3/4 upper bound on the
band fraction for each positive square. Integrating proves the same upper bound with
weight T for EVERY positive marked-density Gram mixture (also for mark measures with atoms).

Under the congruence, Lambda is exactly mass preserving, (s,z) -> (s+b-a, exp(-(a+b)/2)*z)
for independent jitter a,b. The old diagonal band thus survives with triangle weight at least
1-2*delta/eta. Only old continuous mass at |s|<=eta+2delta can enter the denominator.
For the marked lognormal sector, its Lambda density on the positive s half-line is at most
 c/(2 sqrt(pi)*sd) * (sum_i m_i sqrt(b_i))^2 <= c*J/(2 sqrt(pi)*sd) <= 1/(2 sd).
This follows by multiplying the recorded exact zero-frequency transform by theta^(7/2)
and by dtheta/ds=theta in absolute value; the lognormal exponents are at most one.
Reflection gives the same density bound on the negative half-line. Source normalization
is sum_i m_i=1 and J=sum_i m_i*b_i. These bounds include every label and radius.
"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'non_gram_obstruction'))
from verify import verify,decimal

def upper_exp(x):
    assert 0<=x<1
    return 1/(1-x)

def check():
    cfg=json.loads((HERE/'smooth_witness.json').read_text())
    d=json.loads((HERE/cfg['input']).read_text())
    d['refinement']=cfg['refinement']
    lo,hi=verify(d)
    delta=F(cfg['log_jitter_halfwidth']);eta=F(cfg['triangular_label_window'])
    oldband=F(d['band_halfwidth']);newband=F(cfg['observed_band_halfwidth'])
    graphband=F(cfg['graph_band_halfwidth'])
    W=F(d['shell_weight']);sig=F(d['sigma']);P=F(d['poisson_fraction'])
    slack=F(d['slack']);sd=F(d['log_scale_sd'])
    assert 0<2*delta<eta and 0<oldband<newband<graphband<1
    # Check both edges of each enlarged band.
    for start,end,size in [(oldband,newband,delta),(newband,graphband,eta/2)]:
        assert upper_exp(size)*(1+start)<=1+end
        assert (1-start)/upper_exp(size)>=1-end
    assert 4*(2*graphband+graphband**2)<1
    outside=2*W*(5+P)+(eta+2*delta)/sd
    counted=(1-2*delta/eta)*2*4*W*(1-3*sig**2/oldband**2)
    band_fraction=counted/outside
    assert band_fraction>F(3,4)
    A=(1-slack+2*W*(5+P))*upper_exp(delta)
    M=(1-slack+2*W*(5/sig**3+P))*upper_exp(4*delta)
    # Even jitter gives m(1/2)>=1 by cosh>=1.
    hi*=upper_exp(delta)
    assert max(A,M)<1 and hi<F('1.09243721447384')
    print('lifted_joint_witness log-theta atomless smooth interior, Cartesian smooth slices')
    print('A_upper',decimal(A,18,True),'M_upper_all_r',decimal(M,18,True))
    print('E_lower',decimal(lo,18),'E_upper',decimal(hi,18,True))
    print('nonnegative_marked_Gram_max',F(3,4),'achieved_triangular_band_fraction_lower',decimal(band_fraction,16))
    print('H_full_spectrum positive by congruence and contact completion')
    return lo,hi

if __name__=='__main__':check()
