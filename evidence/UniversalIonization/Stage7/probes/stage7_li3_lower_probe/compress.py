"""Run the standalone corrected bare-gap probe. Existing proof.py stays unchanged.

PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 python -B compress.py --bare
Add --refit to redo sparse selection and propose the radial tangent from scratch.
Only the integer matrix checks and core integral/Temple arithmetic are Lean Init
benchmarks. Arb still supplies coefficient enclosures, not Lean proof terms.
"""
import json
import subprocess
import sys
from compress_kernel import HERE,ROOT,bench
from compress_trial import Q,core,trial_source,Z,BETA,DELTA,proposal,EPS,SIGMA
from compress_radial import assemble,schur,kernel_source,KEX,DEG,C
from compress_dag import inspect
from pairs import TARGET

BASELINE='46014e9213ff43973607304d55d6470dc1daea5f'
OUTPUT=HERE/'compress_summary.json'


def main():
    if not sys.dont_write_bytecode or not __debug__:
        raise SystemExit('Use Python -B without -O')
    head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    import flint,scipy,numpy,gmpy2
    versions={p.__name__:p.__version__ for p in (flint,scipy,numpy,gmpy2)}
    versions['python']=sys.version.split()[0]
    seed=None
    if '--refit' in sys.argv:
        from compress_fit import sparse
        assert next(sparse([(Q(5,2),6),(6,6),(20,6)],(55,)))==proposal()
    elif OUTPUT.exists():
        seed=list(map(Q,json.loads(OUTPUT.read_text())['radial']['column_seed']))
    two=core()
    print('Bare gap',BETA,'trial',two['term_count'],'core floor',float(two['lower']),flush=True)
    radial=assemble(True,112,40,seed)
    higher=assemble(False,40,14)
    for cert in (radial,higher):
        cert['inertia']=schur(cert)
        print('radial' if cert['radial'] else 'nonradial',cert['nodes'],cert['slots'],
              cert['inertia']['negative_pivots'],'negative pivots',flush=True)
    runs={}
    for name,src in [('Trial',trial_source()),('Radial',kernel_source(radial)),
                     ('Nonradial',kernel_source(higher))]:
        runs[name]=bench(name,src)
        print(name,runs[name]['wall_s'],'seconds',flush=True)
    dag=inspect()
    summary=dict(baseline=BASELINE,run_head=head,unit='Ha',route='bare hydrogenic, no Bazley-Fox',
        status='GO for formalization',lower=Z,target=TARGET,margin_mHa=1000*(Z-TARGET),
        alternate_target_margin_mHa=1000*(Z+Q(74978,10000)),Delta=DELTA,
        two_body=two,radial=radial,nonradial=higher,
        constants=dict(C=C,kernel_extra=KEX,series_degree=DEG,epsilon=EPS,sigma=SIGMA,
            angular_norm=Q(225,1000),b=Q(1,5),t=Q(4,11),alpha_squared=Q(9967237,10**7)),
        corrections=dict(legacy_entry='proof.run(trial,bare=True) fails density.py M2=0.4473. Its uniform HS cap also fails.',
          density='M2=0.451, M4=0.75. The p cross term costs eps*(3/125 min(180,4.3+2.75r²)+125/3/(1+r)^4) in the radial mode.',
          scalar='Use min_mu (mu²/2+2 mu a)=-2a². The original -mu²/2 with maximization gives +2a².',
          compression='Core cell hats, independent constant dual fields, six-term triangular distance expansion, Cauchy with one exchange column. The only borders are lambda, theta, mu.',
          arithmetic='Rows encode diagonal, right edge, then three border entries if radial. The upper triangle of the 3 by 3 border is in row order. Divide by scale. Last right edge is zero.',
          mesh='First n cells end at 6 i²/n², then m cells end at 6+7 i(i+m)/m². Tail starts at 20.'),
        benchmark=runs,dag=dag,versions=versions,
        original_trial_basis='density.FINE requested every even-j monomial up to each total degree. The least-squares objective only used the shifted weak image.',
        proposal='A three-exponent degree-six dictionary of 150 terms, backward elimination by inverse Gram downdates to 55 terms, rational coefficients on a denominator of 10^14.',
        matrix_slots=radial['slots']+higher['slots'],exchange_column_size=len(radial['column_seed']),
        replay='PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 python -B compress.py --bare',
        verification=dict(kernel='Recompute weak-image polynomial integrals and integer Temple inequalities, radial inertia and nonradial positivity.',
          input_bounds='Stage 6 angle table. Log 2 within 110000/10^16 of 6931471805599453/10^16, pi² within 2/10^16 of 98696044010893586/10^16.',
          offline='Exact projected moments, HS bounds, cell integral enclosures, tangent column, local elimination and downward input rounding use rational arithmetic and Arb.',
          lean_continuum='not_run',lean_matrix_soundness='not_run',lean_interval_replay='not_run',
          new_lean_sources=0,temporary_files='TemporaryDirectory under /tmp, removed on exit'))
    OUTPUT.write_text(json.dumps(summary,default=str,ensure_ascii=False,indent=2)+'\n')
    print('Li3',Z,'margin',1000*(Z-TARGET),'mHa',flush=True)


if __name__=='__main__':
    main()
