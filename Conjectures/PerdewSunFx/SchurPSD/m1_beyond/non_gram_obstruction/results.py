"""Replay the local certificates and assemble the internal numerical result record."""
import contextlib
import io
import json
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import verify
import restricted
import check_spectrum

HERE=Path(__file__).resolve().parent


def record():
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):
        lo,hi=verify.verify(json.loads((HERE/'witness.json').read_text()))
        restricted.verify()
        check_spectrum.verify()
    rounded_lo=F(verify.decimal(lo))
    upper_dir=HERE.parents[1]/'m1_push_1174'
    output=subprocess.check_output([sys.executable,'-B',str(upper_dir/'certify.py'),
                                   str(upper_dir/'tight_third_certificate.json')],text=True)
    upper=F(output.split('rational objective ')[1].split()[0])
    archive=(upper_dir/'tight_third_verification.log').read_text()
    if f'certified C <= {upper}' not in archive:raise ValueError('upper certificate log mismatch')
    target=1.174*.75*(6/np.pi)**(1/3)
    dual=np.load(HERE/'repaired_dual.npz')
    intervals=buf.getvalue().strip()
    fits=[f"{name}: {float(np.load(HERE/(name+'.npz'))['E']):.15f}"
          for name in ['restricted','marked_search','fine_marked','fine_smooth']]
    lines=[
      'status = partial',
      'C_local-Schur relative to Perdew-Sun = unresolved',
      'Outcome A above target = unproved; Outcome B below target = unproved',
      f'Perdew-Sun = 1.174*(3/4)*(6/pi)^(1/3) = {target:.14f} (rounded).',
      f'Certified bracket using explicit file-backed endpoints: [{verify.decimal(lo)}, {verify.decimal(upper,12,True)}].',
      f'Outward width of these displayed bounds: {verify.decimal(F(verify.decimal(upper,12,True))-rounded_lo,15,True)}. Required width 0.0001 not reached.',
      'Upper endpoint: archived 466158-box continuum run on tight_third_certificate.json. Its exact objective was recomputed here; the upper continuum sweep was not repeated.',
      'The supplied sharp N=1 constant also bounds C_local-Schur below, independently of the finite witness.',
      '',
      'New standalone certificate: verify.py + witness.json (standard library, exact rationals).',
      'The absolutely continuous off-diagonal slices are smooth in theta and Cartesian u. The diagonal atom is smooth in Cartesian u.',
      'Each complete radial Fourier profile is a finite sum of explicitly heat-damped ball-transform products, or the explicit diagonal transform in verify.py.',
      'The full spectral proof uses the marked-square identity for the continuous part and a positive scalar multiplier for the additional diagonal atom. It needs no interpolation in k.',
      'The diagonal band [0.98,1.02] excludes every mixture of positive 3D marked-density Gram sources via the five-point distance-matrix argument in verify.py.',
      'The diagonal stabilizer in this witness is a Poisson density, with transform exp(-k). The numerical shell dictionary separately uses the requested normalized exponential, with transform a^4/(a^2+k^2)^2.',
      'By compact radial approximation of a sharp one-density optimizer, then sending heat time, lognormal scale variance, slack and added mass to zero, the same separation construction gives sup(E over genuinely non-Gram feasible sources) >= C1. This gives no strict improvement over C1.',
      '',
      intervals,
      '',
      'Computed necessary upper bound applies only to shells at theta=(21/25)^j, j=0..10, R=0,0.1,...,2.1, sigma=0.08, plus the normalized rate-8 exponential at theta=1, with arbitrary nonnegative weights.',
      'The continuum two-band exclusion applies to restricted.npz. Even with analytic high-frequency domination and two training phases, compact frequencies invalidate this candidate.',
      'Other finite primal computations (objectives only; no continuum feasibility inferred):',
      *fits,
      'The primal LP also used iterative eigenvector cuts (primal.py, primal.log). marked.py reweighted heat-smoothed shell correlations. No exact compact worst-eigenvector oracle for the unrestricted optimization was obtained.',
      '',
      'Dual: independently signed profiles on log-frequency annuli (degree-zero B-splines), analytic k^-2 tail and contact, with harmonic modulations 0,1,3.5,8,16. The saved Gaussian/Laguerre/Yukawa blocks enter through the parent archive.',
      'Fourier integrations of the annular quadratic/contact terms use endpoint primitives and Si. Log characters are included by their real cosine Schur blocks.',
      f'Column-generation training C = {float(np.load(HERE/"tail_dual.npz")["C"]):.15f}.',
      f'Independent radial-hat repair C = {float(dual["C"]):.15f}; numerical separation from explicit primal = {float(dual["C"])-float(lo):.15f}. This is not a certified gap.',
      (HERE/'repaired.log').read_text().strip(),
      '\n'.join(line for line in (HERE/'extended.log').read_text().splitlines() if line.startswith('cloud')),
      'The 32-point nonuniform 3D cloud used Gaussian test cells, angular sinc integration, radial quadrature and point-dependent marks. The repair changes only the scalar majorant. Mesh and cloud results are numerical.',
      '',
      'Normalization: see the opening of verify.py for A, E, M, H in space and frequency, log-unitary shifts and contact completion. The directed factors are theta^2, theta^5, and theta^(7/2) in log coordinates.',
      'Reproduction from this directory, in the supplied Python environment:',
      '  python3 -B verify.py',
      '  python3 -B restricted.py',
      '  python3 -B check_spectrum.py',
      '  python3 -B dual.py --n 63 --rounds 100 --tag tail_dual',
      '  python3 -B polish.py',
      '  python3 -B repair_mesh.py',
      '  python3 -B results.py',
      'The saved repaired_dual.npz contains annular matrices/edges, modulation frequencies, alpha, radial hats and archive weight; the linked input archive is ../mellin_mod_converged.npz.',
    ]
    (HERE/'RESULT.txt').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':record()
