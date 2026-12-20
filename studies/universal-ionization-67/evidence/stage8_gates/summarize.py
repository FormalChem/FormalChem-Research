"""Collect the gate outputs without rerunning the numerical solvers."""
from collections import Counter
from fractions import Fraction
import json

from orbitals import HERE, write


def collect():
    files = ('gate1_be2m_2rdm_dvr.json', 'gate2_twobody_weight_test.json',
             'gate3_tf_57_audit.json')
    be, weight, tf = [json.loads((HERE/name).read_text()) for name in files]
    records = be['results']
    core_max = max(records, key=lambda k: records[k]['core_gap_upper_Ha'])
    bounds = []
    for data in records.values():
        for key in '456':
            bounds.append((data['PQG'][key], data['FCI'][key]))
            if 'expanded' in data:
                bounds.append((data['expanded']['PQG'][key], data['FCI'][key]['expanded_trial']))
    t = be['T1_T2']['sto3g']
    t_bounds = [(v,records['sto3g']['FCI'][k]) for k in '456' for v in t[k].values()]
    widths = [Fraction(upper['trial_upper_exact'])-Fraction(lower['dual_lower_exact'])
              for lower,upper in bounds+t_bounds]
    boxes = []
    for r in (10,15,25,40):
        v = records[f'FEM_{r}_spd']
        schur = v['FCI']['schur']
        boxes.append(dict(R_bohr=r, FCI6_minus_5_Ha=v['FCI6_minus_FCI5_Ha'],
                          dual6_minus_U4_Ha=v['dual6_minus_upper4_Ha'],
                          dual6_minus_U5_Ha=v['dual6_minus_upper5_Ha'],
                          expanded_dual6_minus_U5_Ha=v['expanded']['dual6_minus_upper5_Ha'],
                          expanded_residual6_Ha=v['FCI']['6']['expanded_residual_Ha'],
                          trial_schur_loss_at_E5_Ha=schur['correction_on_z_at_E5_Ha'],
                          norm_margin_Ha=schur['schur_worst_norm_margin_at_E5_Ha']))
    ci = [r['FCI'][n] for r in records.values() for n in '456']
    example = weight['exact_octahedron']
    return dict(inputs=files, grounding=dict(design='caeff5ba sections 2.4, 2.5, 3.4, 4.3',
                                            obstruction='6447ae3f nonbinding.json constant_screen_obstruction'),
                reproduction=dict(order=['python3 -B '+f for f in ('gate1.py','gate2.py','gate3.py','summarize.py')],
                                  working_directory='Conjectures/UniversalIonization/stage8_gates',
                                  resource="CPU, single-thread libraries, 4 ProcessPoolExecutor workers in gate1",
                                  GPU=False, Slurm=False, Lean='not_run'),
                gate1=dict(status='finite_core_pass_continuum_unresolved',
                           basis_count=len(records), FCI_count=len(ci), FCI_converged=sum(v['converged'] for v in ci),
                           max_FCI_residual_Ha=max(v['residual_Ha'] for v in ci),
                           PQG_count_including_enlargements=len(bounds),
                           PQG_status=dict(Counter(row['status'] for row,_ in bounds)),
                           T_status=dict(Counter(row['status'] for row,_ in t_bounds)),
                           integer_dual_trial_pairs=len(widths),
                           inconsistent_integer_pairs=sum(w<0 for w in widths),
                           worst_primary_core_basis=core_max,
                           max_primary_core_gap_upper_Ha=records[core_max]['core_gap_upper_Ha'],
                           all_primary_core_below_0p02=all(r['core_below_0p02'] for r in records.values()),
                           core_kill_above_0p05=False if be["core_gap_upper_max_Ha"]<=.05 else None,
                           max_expanded_core_trial_minus_dual_Ha=max(
                               v["expanded"]["trial_minus_lower_Ha"]["4"] for v in records.values() if "expanded" in v),
                           T1_T2_triggered=be['T1_T2']['triggered'],
                           optional_STO3G_6_T1_T2_lower_Ha=t['6']['PQG+T1+T2']['dual_lower_Ha'],
                           FEM_14_and_18_orbitals=boxes,
                           Schur="Fixed RHF-core correction on the measured direction exceeds 0.02 Ha in all four spd boxes. No uniform supremum estimate.",
                           scope="Rational inequalities for binary64 projected coefficients. Each extended 18-orbital upper uses an embedded 14-orbital trial. Solver primal values are estimates only.",
                           continuum="HVZ gives E6-E5<=0. Equality vs strict binding unknown. No continuum tail enclosure."),
                gate2=dict(status='Be_reduced_operator_obstructed',
                           octahedron_V_i=example['V_i'],
                           octahedron_net={name:v['net'] for name,v in example['unit_radius'].items()},
                           configurations=sum(d['samples'] for d in weight['numerical']),
                           large_field_samples=len(weight['large_threshold_field']),
                           large_field_nonpositive_net=sum(v['net']<=0 for v in weight['large_threshold_field']),
                           selector_beta_liminf_lower=weight['asymptotic_selector']['limiting_beta_floor'],
                           limsup_Nc_over_Z_upper=weight['asymptotic_selector']['limsup_Nc_over_Z_at_most'],
                           scope="Non-effective asymptotic maximum-field argument including all spectator gradients. No uniform finite-N slope or Z+1 bound."),
                gate3=dict(status='unconditional_asymptotic_exponent',
                           adaptive_shells=tf['configuration']['definition'],
                           endpoint=tf['exponents']['endpoint'],
                           eventual_K0=tf['configuration']['eventual_K0'],
                           eventual_C=tf['constants']['eventual']['C_integer_upper'],
                           all_Z_C=tf['constants']['explicit_all_Z_C'],
                           missing=tf['constants']['missing'],
                           scope="Derived coefficient for sufficiently large Z using published spectral asymptotics. No explicit onset. No change to the Stage 7 formal theorem."),
                conjecture_proved=False, counterexample_found=False)


if __name__ == '__main__':
    data = collect()
    write('GATE_SUMMARY.json', data)
    print(json.dumps(data, indent=2))
