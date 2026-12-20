"""Python -B run.py to replay the main certificate and secondary comparisons.
Pass --all to additionally refit the pair trial and rerun Clarabel and
the anion search. Python -B proof.py alone only replays the lower bound.
"""
from pathlib import Path
import json,sys
from fractions import Fraction as F
import pairs, density, proof, schur, temple, wedge
from pairs import Q,TARGET

HERE=Path(__file__).resolve().parent
FILE=HERE/'summary.json'

def ims(pair,interior):
    # Product partition with linear angle 0 to pi/2 on [R,2R].
    # Each localized component preserves antisymmetry within its inner
    # group. An outer radius r>=R pays >=1/(r+2R)>=1/(3r) per inner
    # particle. Its predecessors in radial order pay >=1/(2r) each.
    # Unit net charge is not a pointwise lower comparison on these cells.
    rows=[]
    for R in (8,12,16,24,48):
        cost=3*Q(355,113)**2/(8*R*R)
        vals=[]
        for k,inside in enumerate([0,-Q(9,2),pair,interior]):
            out=sum((3-Q(k,3)-Q(i,2))/R for i in range(3-k))
            vals.append(inside-out-cost)
        rows.append(dict(R=R,IMS_cost_upper=cost,inner_counts_0_to_3=vals,
                         all_exterior_cases=min(vals[:3]),minimum=min(vals)))
    return rows

def blueprint():
    # Engineering estimates in source lines and cumulative single-module
    # wall minutes on warm imports. The large finite arithmetic needs a
    # separate prototype. No Lean build is run by this probe.
    modules=[
        ('Pair',[],[2500,4500],[15,55]),
        ('Core',['Pair'],[3200,5500],[20,100]),
        ('Density',['Core'],[2200,3800],[20,90]),
        ('Wedge',['Pair'],[2500,4500],[15,70]),
        ('Squares',['Wedge','Core'],[2000,3500],[15,70]),
        ('Angular',['Density'],[2000,4000],[15,85]),
        ('Radial',['Angular','Squares'],[3000,5000],[25,110]),
        ('Arithmetic',[],[3000,6000],None),
        ('Main',['Radial','Arithmetic'],[400,1000],[4,20])]
    return dict(prefix='WP-7B1',estimated_only=True,compile='not_run',
        units='Lean LOC excluding generated tables, cumulative warm build minutes',
        modules=[dict(name=name,dependencies=deps,LOC=loc,minutes=minutes)
                 for name,deps,loc,minutes in modules],
        certificate_budget='unknown before packed multiplication and interval replay benchmarks',
        totals_excluding_generated=[sum(row[2][j] for row in modules) for j in range(2)],
        minutes_excluding_arithmetic=[sum((row[3] or [0,0])[j] for row in modules) for j in range(2)])

def main():
    if not sys.dont_write_bytecode or not __debug__:
        raise SystemExit('Use Python -B without -O')
    all_routes='--all' in sys.argv
    old=json.loads(FILE.read_text()) if FILE.exists() else {}
    saved=old.get('certificate',{}).get('two_body',{}).get('trial')
    cert=proof.run(None if all_routes else saved)
    bare=proof.run(cert['two_body']['trial'],bare=True)
    pp=pairs.run()
    core=wedge.rigorous(pp)
    core['illustrative_CI_only']=[wedge.scan(n) for n in (200,400,700)]
    if all_routes or not ('rdm' in old and 'anion' in old):
        import finite,anion
        rdm=finite.finite()
        neg=anion.anion()
    else:
        # These auxiliary witnesses are independent of the lower proof.
        rdm=old['rdm']; neg=old['anion']
        from replay import replay
        rep=replay(neg['trial'])
        assert rep['positive_mass'] and rep['agrees_fraction']
    trial=temple.run()
    rows=ims(cert['two_body']['lower'],pp['with_occupation'])
    s=dict(baseline='46014e9213ff43973607304d55d6470dc1daea5f',
           unit='Hartree',operator='RealHamiltonian.H 3 3',
           verdict='GO for formalization; analytic proof and offline arithmetic, Lean not_run',
           proof_entry='proof.py',certificate=cert,bare_certificate=bare,
           pairs=pp,wedge_comparison=core,temple=trial,rdm=rdm,
           IMS_with_pair_only_interior=rows,anion=neg,external_comparison_only=schur.run(),
           Lean=blueprint())
    FILE.write_text(json.dumps(s,indent=2,default=str)+'\n')
    print('Full-space bound',float(cert['lower']),'margin mHa',cert['margin_mHa'])
    print('Pair only',float(pp['with_occupation']),'s-CI variance',
          float(trial['ritz']['variance_Ha2'][0]),'IMS R16',list(map(float,rows[2]['inner_counts_0_to_3'])))
    print('Finite PQGT1T2',rdm['PQGT1T2']['lower_Ha'],'anion',float(F(neg['trial']['energy'])))
    print('Lean estimates',s['Lean']['totals_excluding_generated'],s['Lean']['minutes_excluding_arithmetic'])

if __name__=='__main__':main()
