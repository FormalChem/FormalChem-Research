"""Rebuild from versioned inputs, executing both tiers before any experiment."""
import json
import os
import resource
import time

from gates import ROOT, PS, regression
import numpy as np
import scipy


def reject(value):
    raise ValueError(value)


def unique(pairs):
    result = dict(pairs)
    if len(result)!=len(pairs):
        raise ValueError('duplicate key')
    return result


def main():
    t0 = time.monotonic()
    regression_data = regression()
    t1 = time.monotonic()
    import contact
    import cp
    import coupling
    contacts = contact.run()
    products = cp.run()
    t2 = time.monotonic()
    fitted = coupling.run(coupling.baseline())
    t3 = time.monotonic()
    fixed = contacts['baseline_fixed_mu_lower']
    exact = contacts['exact_asymmetric']['prices']['QG']
    dual = fitted['holdout']['coupled']['finite_cost']
    out = dict(
        package='WP-4B-2', PS=PS, previous_continuum_upper=1.093694517702,
        all_density_status='undecided', improvement_to_certified_all_density_record=False,
        regression=regression_data,
        rejected=[dict(stage='initial_flag_formula',reason='UEG_periodic violation',
                       slack=-.3325,formula='J=(1-delta)*(1+L)-1-2*h',used_in_fit=False),
                  dict(stage='unscaled_contact_pilot',reason='iteration limits and poor projected gradient',
                       used_in_results=False)],
        projection_ring=fitted, free_contact=contacts, cp_products=products,
        lifting=dict(scope='projection_only',premise='One C>0 for all finite ranks, occ=1, integrable rho^(4/3), exchangeMagnitude <= C * integral rho^(4/3)',
            finite='PerdewSunSchurPSD.StructuralObstructions.projection_bound_all_contractions',
            sections='apply to every traceSection gamma m with ENNReal.ofReal C',
            countable='PerdewSunSchurPSD.countable_trace_fatou',
            modules=['StructuralObstructions.lean','M1ContactBridge.lean'],premise_established_here=False),
        verdict=dict(
            smooth_windows='finite_only', finite_minus_109363=dual-1.09363,
            finite_minus_PS=dual-PS,
            ring_specific_active_weights=fitted['history']['coupled'][-1]['window_weights'][1:],
            regional_ring='strict separation from local completion at fixed regional mass',
            asymmetric_fixed_mu_barrier_removed=exact['strictly_below_PS'],
            fixed_lower_minus_explicit_QG_upper_approx=fixed-exact['ratio_upper_approx'],
            concentric_all_below_PS=all(r['QG']['C']<PS for r in contacts['quadrature'] if r['profile']!='asymmetric'),
            rank_two='conditional analytical improvement using the M3 scalar and angular inputs',
            rank_ge_three='rank-dependent angular estimate grows with N',
            not_run=['new all-density continuum dual certification','Lean replay of new arguments',
                     'global optimizer proof','GPU','Slurm']),
        runtime=dict(numpy=np.__version__, scipy=scipy.__version__,cpus=sorted(os.sched_getaffinity(0)),
                     threads={k:os.getenv(k) for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')},
                     address_space_limit=resource.getrlimit(resource.RLIMIT_AS)[0],
                     peak_rss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                     seconds=dict(gates=t1-t0,contact_and_cp=t2-t1,spectral_and_holdout=t3-t2,total=t3-t0)))
    raw = json.dumps(out,allow_nan=False,ensure_ascii=False,indent=2)+'\n'
    json.loads(raw,parse_constant=reject,object_pairs_hook=unique)
    if str(ROOT.home()) in raw or str(ROOT) in raw:
        raise ValueError('absolute path')
    (ROOT/'summary.json').write_text(raw)
    print(json.dumps(dict(verdict=out['verdict'],runtime=out['runtime']),allow_nan=False),flush=True)


if __name__=='__main__':
    main()
