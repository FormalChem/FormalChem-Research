"""Aggregate exact enclosures; monotonicity tightens individual hierarchy intervals."""
import json
import sys
from fractions import Fraction as F
from pathlib import Path
from math import ceil,floor

ROOT=Path(__file__).resolve().parent
LEVELS=('PQG','PQGT1','PQGT1T2')
Z=F('-14.667356')
def read(name):
    return json.loads((ROOT/name).read_text())

def bounds(lo,hi):
    assert lo<=hi,(float(lo),float(hi))
    return {'exact':[str(lo),str(hi)],'outward_1e-9_Ha':[floor(lo*10**9)/1e9,ceil(hi*10**9)/1e9]}

def main():
    rows=[]
    for m in (12,20):
        for r in (12,16,20,25):
            for n in (4,5,6):
                raw=[]
                for level in LEVELS:
                    files=[ROOT/f'{p}{m}_{level}_N{n}_R{r}.json' for p in ('rotation','barrier','subspace')]
                    data=[(p.name,read(p.name)) for p in files if p.exists()]
                    if not data:
                        raise FileNotFoundError((m,r,n,level))
                    lower=max(F(x['lower']) for _,x in data)
                    upper=min(F(x['upper']) for _,x in data)
                    raw.append((lower,upper,[p for p,_ in data]))
                lo=[max(x[0] for x in raw[:k+1]) for k in range(3)]
                hi=[min(x[1] for x in raw[k:]) for k in range(3)]
                energies={key:bounds(a,b) for key,a,b in zip(LEVELS,lo,hi)}
                gains={f'{LEVELS[k]}_to_{LEVELS[k+1]}':bounds(max(F(0),lo[k+1]-hi[k]),hi[k+1]-lo[k])
                       for k in (0,1)}
                rows.append(dict(spin_orbitals=m,R=r,N=n,energy_Ha=energies,tightening_Ha=gains,
                                 files={k:x[2] for k,x in zip(LEVELS,raw)}))
    lifting=read('lifting.json')
    bf=[x for x in lifting['rows'] if x['R']==25 and x['N']==6][0]
    sch=read('schur_core_bounds.json')['radii'][-1]
    sector=read('jastrow_finite_comparison.json')
    ball_lower=F(sch['certified_energy_lower'])
    cell=next(x for x in read('finite_ci20.json') if x['R']==25 and x['N']==6)
    physical_upper=F(cell['physical_variational_upper'])
    ims=lifting['existing_IMS_at_25']
    result=dict(finite_basis_rows=rows,finite_basis_scope="24 Hamiltonian sections, 72 relaxation optima; intervals certified, exact optima not asserted. Real expectations and symmetry averaging are sufficient for this spin-independent rotationally invariant real-integral Hamiltonian.",
        finite_basis_method="CAR moment matrices; certified by integer Gram factors, exact equality multipliers, Gershgorin bounds on the residual, exact trace/contraction, integer PSD verification and outward-rounded Slater integrals.",
        t_conditions_reference="https://optimization-online.org/wp-content/uploads/2003/10/760.pdf",
        threshold_reference=str(Z),threshold_interpretation="comparison with the supplied rounded reference",
        R25_N6_continuum=dict(physical_ball_certified_lower=str(ball_lower),
            physical_ball_lower_minus_reference=str(ball_lower-Z),
            physical_ball_energy= bounds(ball_lower,physical_upper),
            physical_ball_minus_reference=bounds(ball_lower-Z,physical_upper-Z),origin="inherited unrestricted screened comparison",
            inner_projection_lower=bf['energy_PQG_equals_PQGT1_equals_PQGT1T2'],
            parameter_independent_intermediate_operator_ceiling=bf['parameter_independent_model_ceiling'],
            inner_projection_minus_reference=bf['minus_reference'],minimizing_active_core=bf['minimizers'],
            schur_norm_upper=sch['transported_Sz_norm_upper'],correlated_core_gap=sch['cusp_correlated_Q_gap_lower'],
            finite_schur_CS_to_direct_ratio_float=sector['finite_CS_to_Schur'],
            conclusion="No strict continuum margin was certified. The direction of the actual continuum energy difference remains undetermined."),
        R25_IMS_existing_certificate=dict(reference=ims[0]['threshold_trial'],positive_inside_counts=[x['k'] for x in ims if F(x['sector_lower'])>0],
            unresolved_inside_counts=[x['k'] for x in ims if F(x['sector_lower'])<=0]),
        Nc4_le_5_proved=False)
    result['execution']={
        'domain':'pure CPU, affinity bounded to five cores; single BLAS/OpenMP thread per numerical process',
        'verdict_interpreter':Path(sys.executable).name,
        'installed_solver_interpreter':'python (environment with Clarabel, NumPy and SciPy)',
        'interval_interpreter':'python3 (environment with mpmath, NumPy, SciPy and SymPy)',
        'entry_points_in_probe_directory':[
            'python3 -B integrals.py [--20] (interval interpreter)',
            'python3 -B finite_ci.py [--20] (interval interpreter)',
            'python -B barrier.py N --orbitals M --levels PQG PQGT1 PQGT1T2 (solver interpreter, M=12,20, N=4,5,6)',
            'python -B verify.py M N (solver interpreter)',
            'python3 -B reference_check.py and python3 -B jastrow.py (interval interpreter)',
            'python3 -B schur_trial.py; python3 -B lifting.py; python3 -B verdict.py'],
        'completed':'72 optimal-energy enclosures from full P/Q/G/T1/T2 hierarchy levels, including both 12 and 20 spin orbitals.',
        'solver_diagnostics':'Direct Clarabel runs on all reduced 20-orbital T2 blocks were interrupted for CPU cost. Full-cone Newton solves replace those runs. Loose trial duals were refined with a fraction-to-boundary Newton step. Only verified enclosures enter the final comparison.',
        'installation_or_git_actions':False,'new_human_facing_file':False}
    manifests=[f'replay_{m}_N{n}.json' for m in (12,20) for n in (4,5,6)]
    verified={filename for path in manifests if (ROOT/path).exists() for filename in read(path)['verified']}
    evidence={file for row in rows for files in row['files'].values() for file in files}
    result['certificate_replay']={
        'witness_files_checked':len(evidence & verified),
        'witness_files_used':len(evidence),
        'pending':sorted(evidence-verified),
        'CI_exact_Rayleigh_quotients_replayed':sum(len(read(f'ci_replay{m}.json')) for m in (12,20)),
        'Sturm_counts_replayed_for_radii':[v['R'] for v in read('reference_check.json')]}
    result['max_finite_energy_interval_width_Ha']=str(max(
        F(b['exact'][1])-F(b['exact'][0]) for row in rows for b in row['energy_Ha'].values()))
    (ROOT/'verdict.json').write_text(json.dumps(result,indent=2)+'\n')
    print('sections',len(rows))
    for x in rows:
        if x['N']==6 and x['R'] in (12,25): print(x['R'],x['spin_orbitals'],{k:v['outward_1e-9_Ha'] for k,v in x['tightening_Ha'].items()})
if __name__=='__main__':
    main()
