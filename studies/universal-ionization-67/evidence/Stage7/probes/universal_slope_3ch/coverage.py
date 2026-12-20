"""Continuous exponent coverage and an exact lift of the s=4 three-channel certificate.

For fixed u, each k_l(s,u)=exp(-(2l+1)u)*cosh(su) and dn=cosh((s-1)u)
satisfies y''=u^2 y in s. Interpolate the two endpoint kernels with multipliers
w_a=sinh((b-s)u)/sinh((b-a)u), w_b=sinh((s-a)u)/sinh((b-a)u).
At u=0 take the continuous values. Both multipliers are positive definite:
sinh(theta*v)/sinh(v) = theta * product_{n>=1}
[theta^2 + (1-theta^2)/(1+(v/(pi*n))^2)] by Euler's product.
Each factor is PSD by the Fourier transform of the two-sided exponential.
Products and pointwise limits preserve PSD. Lower both endpoint kappas to
their minimum, then use the same positive multipliers on each nonnegative
pointwise slack, and PSD products on each channel. This interpolation proves
a bound for every real s between endpoints; the interpolant need not be a
finite dictionary. For all intervals used here the omitted l>=3 modes are PSD.

To pass between finite harmonic sums and the full Coulomb kernel, Abel-damp
the l-th term by z^l, 0<z<1. For q=r_min/r_max the identity
1-2zqt+z^2*q^2=z*(1-2qt+q^2)+(1-z)*(1-z*q^2) dominates the damped kernel
by z^(-1/2) times the original. Dominated convergence at finite energy then
gives positivity of the integrated high-mode remainder.
"""
from fractions import Fraction as F
from pathlib import Path
import json
from verify import certify

def run():
    base=Path('candidate_4.0_extended.json')
    data=json.loads(base.read_text())
    data['channels']=4
    data['terms'] += [[3,'exp','3','0.5'],[3,'exp','11','0.5']]
    data['construction']='P3=k3; the degree-three residual is identically zero.'
    dest=Path('candidate_4.0_lift.json')
    dest.write_text(json.dumps(data,indent=2)+'\n')
    checked=certify(dest)
    Path('verified_4.0_lift.json').write_text(json.dumps(checked,indent=2)+'\n')
    choices={}
    for p in sorted(Path('.').glob('verified_*.json')):
        doc=json.loads(p.read_text()); s=F(doc['s']); k=F(doc['kappa'])
        if doc['channels']==3 and F(7,2)<=s<=F(24,5) and (s not in choices or k>choices[s][0]):
            choices[s]=(k,p.name)
    keys=sorted(choices)
    assert keys[0]==F(7,2) and keys[-1]==F(24,5)
    intervals=[{'left':str(a),'right':str(b),'kappa':str(min(choices[a][0],choices[b][0])),
                'endpoint_proofs':[choices[a][1],choices[b][1]]} for a,b in zip(keys,keys[1:])]
    out={'interval':['7/2','24/5'],'kappa':str(min(F(x['kappa']) for x in intervals)),
         'method':'hyperbolic-sine PSD interpolation','subintervals':intervals}
    Path('coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['interval'],out['kappa'],checked['kappa'])
if __name__=='__main__':run()
