"""Assemble the internal result record from saved verified and numerical outputs."""
from pathlib import Path
from fractions import Fraction as F
import re
import numpy as np
HERE=Path(__file__).resolve().parent

def log(file):return (HERE/file).read_text()

def outward(val,upper):
    a=(-((-val*10**18)//1) if upper else (val*10**18)//1)
    return f'{a//10**18}.{a%10**18:018d}'

def run():
    cert=log('smooth_witness.log')
    lo_s,hi_s=re.search(r'E_lower ([.\d]+) E_upper ([.\d]+)',cert).groups()
    lo=F(lo_s);tu=F('1.09243721447384')
    upper=F(re.search(r'rational objective ([\d/]+)',log('upper_objective.log')).group(1))
    previous=HERE.parent.parent/'m1_push_1174/tight_third_verification.log'
    assert 'certified C <= '+str(upper) in previous.read_text()
    extended=next(s for s in reversed(log('oscillating_cap.log').splitlines()) if re.match(r'^\d+ cap ',s))
    lines=[
        'verdict = PARTIAL',
        'target = '+str(float(tu)),
        'C_local_Schur_certified_lower = '+lo_s,
        'C_local_Schur_archived_certified_upper = '+str(upper)+' <= '+outward(upper,True),
        'interval_width_upper = '+outward(upper-lo,True),
        'target_minus_explicit_lower = '+outward(tu-lo,True),
        'obstruction_above_target = unproved',
        'continuum_dual_below_target = unproved',
        'primal_dual_gap_below_0.0001 = unproved',
        '',
        '[Fully smooth feasible witness | verify_smooth_witness.py, smooth_witness.json, smooth_witness.log]',
        *cert.split('lifted_joint_witness')[-1].strip().splitlines(),
        'construction = 1048576 radial source shells; compact even C-infinity log jitter, half-width 1e-52',
        'spectrum = T* K T for every frequency and every L2 profile; M(0) controls the contact completion',
        'positive_marked_density_Gram_separation = triangle weight in log labels of width 1e-48; radial band [0.979,1.021]',
        'upper_endpoint_evidence = exact objective recomputed here; 466158 boxes in archived tight_third_verification.log; continuum sweep not repeated',
        '',
        '[Archived LP measure | lp_atoms.csv, extraction.log, archived_spectrum.npz]',
        'source = ../mellin_mod_converged.npz, all 170 positive binary64 prices printed by extract.py --print-atoms',
        'repaired_dual.npz stores coefficients and grids; the supplied mu2d is in mellin_mod_converged.npz',
        *[s for s in log('extraction.log').splitlines() if s.startswith(('positive_radius_energy','active_atoms','quantile levels','mass total','energy total','zero_radius_price','diagonal transform','annular_compression'))],
        'LP_price_y is the price of the u-multiplied inequality; radial mass=u*y; formal objective=theta^3*y',
        'u=0 price contributes to the finite LP objective without a positive-radius measure. Displayed quantiles use the saved atom coordinates.',
        'spectrum_resolution = 8192 logarithmic samples to 500 plus k=0 and 200*pi; contact and homogeneous eigensystems refer to a finite annulus compression',
        '',
        '[Rigorous exclusion of direct heat-shell repairs | verify_diagonal.py, diagonal_input.json, diagonal.log]',
        'retained_source = archived theta=1 shell masses; off-diagonal distribution arbitrary subject to finite A',
        'necessary_bound = lambda * integral positive_part(fhat)*k^2/(2*pi^2) dk <= 1/2 for additive nonnegative-Fourier diagonal repairs',
        'sigma(u)=0.002+0.038*u: integral on [1,125] > 1.6898700848; lambda < 0.295880734',
        'independent widths 0 <= sigma_i <= 0.002+0.038*u_i, including mixtures: lambda < 0.398343120',
        'independent widths 0 <= sigma_i <= 0.008+0.08*u_i: fhat(36.75) < -0.000231194; maximal exponential-mixture repair per entire M(0) budget < 0.000082225',
        'a positive diagonal coefficient of exp(-a*r)/r forces M(r) to diverge at the origin',
        '',
        '[Continuum label optimization | floating point, trained energies do not bound the unrestricted optimum]',
    ]
    for name in ['smooth_fit','overlap','positive_fit','cubic_fit','cubic_enriched','fine_cubic','signed_gram','signed_fine','signed_wide']:
        with np.load(HERE/(name+'.npz')) as z:
            row=f'{name}: E={float(z["E"]):.15f} A={float(z["A"]):.15f}'
        val=HERE/(name+'_validation3.npz'); signed=HERE/(name+'_validation.npz')
        if val.exists():
            with np.load(val) as v:row+=f' finer_contact_Rayleigh={v["rayleigh"][0]:.10g} finer_Mmax={float(v["Mmax"]):.10g}'
        elif signed.exists():
            with np.load(signed) as v:row+=f' finer_min_scaled_density={float(v["min_scaled"]):.10g}'
        lines.append(row)
    lines.extend([
        'narrow positive shells: E fell below target by round 5; overlapping adaptive radii and reflected cubic log-label splines were also optimized.',
        'signed shell Gram: full homogeneous spectrum positive by squares; outward arithmetic rejects the signed_fine and signed_gram spatial slices (verify_gram_sign.py).',
        *log('verified_gram_sign.log').splitlines(),
        *log('wide_verified_sign.log').splitlines(),
        'near_zero_k: the negative log-frequency half-line has a nonzero translation-invariant limit. Its Fourier symbol is a necessary positivity condition.',
        'verify_symbol.py: cubic_fit at omega=13.848 has limiting symbol < -3.1161e-6 despite row domination for k>=1000000.',
        log('fine_validation.log').splitlines()[-1],
        'stress_scope = fine_cubic numerical candidate, 452 annuli; exact full-spectrum feasible witness uses a separate square proof.',
        '',
        '[Dual replay | refitted_dual.npz, refitted_heldout.npz, hybrid.npz]',
        *[s for s in log('refitted_dual.log').splitlines() if s.startswith(('training theta','midpoint validation'))],
        *[s for s in log('heldout_dual.log').splitlines() if s.startswith(('training theta','midpoint validation'))],
        *[s for s in log('hybrid.log').splitlines() if s.startswith(('104 mesh_E','holdout'))],
        'positive deficits on held-out rows exclude these unmodified dual fits as continuum upper certificates.',
        'restricted dictionary, full 21-round crossing replay: '+log('oscillating_crossing.log').splitlines()[-1],
        'extended numerical cap probe stopped after the saved crossing directions were repriced; last logged row: '+extended,
        'Gaussian-only profile comparison: '+log('gaussian_cap.log').splitlines()[-1],
        '',
        '[Reproduction | run from the directory containing RESULT.txt, sequentially]',
        'export PYTHONDONTWRITEBYTECODE=1',
        'export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1',
        'ulimit -v 8388608',
        'p() { taskset -c 0-1 python3 -B "$@"; }',
        'p verify_smooth_witness.py > smooth_witness.log',
        'p ../../m1_push_1174/certify.py ../../m1_push_1174/tight_third_certificate.json > upper_objective.log',
        'p extract.py > extraction.log   # p extract.py --print-atoms prints the exact CSV',
        'p verify_diagonal.py --extract > diagonal.log',
        'p label_smoothing.py > smoothing.log',
        'p smooth.py > smooth.log 2>&1',
        'p smooth.py --h .15 --nb 17 --radial 0 --rounds 55 --tag overlap > overlap.log 2>&1',
        'p optimize_psd.py --source overlap --tag positive_fit --seedids positive_support > positive_fit.log 2>&1',
        'p optimize_psd.py --source positive_fit --tag cubic_fit --maxcols 480 --cubic > cubic_fit.log 2>&1',
        'p optimize_psd.py --source cubic_fit --tag cubic_enriched --cubic --enrich 240 > enriched.log 2>&1',
        'p refine_labels.py && p optimize_psd.py --source fine_seed --tag fine_cubic --cubic --maxcols 740 --phases 1 > fine_cubic.log 2>&1',
        'p validate_smooth.py positive_fit --div 3 > positive_validation.log',
        'p validate_smooth.py cubic_fit --div 3 > cubic_validation.log',
        'p validate_smooth.py cubic_enriched --div 3 > enriched_validation.log',
        'p validate_smooth.py fine_cubic --div 3 --stress > fine_validation.log',
        'p verify_symbol.py positive_fit 15.07 && p verify_symbol.py cubic_fit 13.848 && p verify_symbol.py fine_cubic 21.73',
        'p gaussian_cap.py > gaussian_cap.log 2>&1',
        'p gaussian_cap.py --oscillatory --rounds '+str(1+int(extended.split()[0]))+' --tag oscillating_extension > oscillating_cap.log 2>&1   # optional replay through last logged step',
        'p gaussian_cap.py --oscillatory --rounds 21 --tag oscillating_crossing > oscillating_crossing.log 2>&1',
        'p dual_from_cuts.py > refitted_dual.log 2>&1',
        'p dual_from_cuts.py --heldout --tag refitted_heldout > heldout_dual.log 2>&1',
        'p hybrid_dual.py > hybrid.log 2>&1',
        'p gram_shells.py > signed_gram.log 2>&1',
        'p gram_shells.py --ratio .951 --n 64 --leak 2 --rounds 180 --tag signed_fine > signed_fine.log 2>&1',
        'p gram_shells.py --n 42 --ratio .926 --leak -5 --rounds 320 --rotate --tag signed_wide > signed_wide.log 2>&1',
        'for name in signed_gram signed_fine signed_wide; do p validate_gram.py "$name"; done',
        'p verify_gram_sign.py signed_fine > verified_gram_sign.log && p verify_gram_sign.py signed_gram >> verified_gram_sign.log',
        'p verify_gram_sign.py signed_wide > wide_verified_sign.log',
        'p record.py',
        'The positive_support archive fixes the 361 columns originally selected from an intermediate overlap LP checkpoint.',
        'Floating searches may select different near-tied active rays across BLAS versions; saved vectors, exact LP atom ratios and proof inputs are included.',
        'CPU only. Maximum concurrent compute affinity was six cores. An early four-core run allocated seven OS threads across two BLAS pools; the observed configuration was stopped and subsequent runs used one or two BLAS threads.',
    ])
    (HERE/'RESULT.txt').write_text('\n'.join(lines)+'\n')

if __name__=='__main__':run()
