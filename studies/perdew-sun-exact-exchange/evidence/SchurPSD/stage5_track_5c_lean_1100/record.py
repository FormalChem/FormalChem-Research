"""Collect completed offline replays, kernel timings and axiom reports."""
from pathlib import Path
from fractions import Fraction
from math import ceil
import json,re,subprocess

ROOT=Path(__file__).resolve().parent
LOG=ROOT/'logs'
BASE='74689cf7cb66e011b492cf403928fba8d938c4cf'
LIMIT=2700
SLOTS=1

def read(path):
    def pairs(kv):
        obj=dict(kv)
        if len(obj)!=len(kv):
            raise ValueError('repeated key')
        return obj
    return json.loads(path.read_text(),object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def write(path,payload):
    data=json.dumps(payload,indent=2,allow_nan=False,ensure_ascii=True)+'\n'
    assert '/home/' not in data and '/mnt/' not in data
    path.write_text(data)
    assert read(path)==payload

def timing(name):
    raw=(LOG/(name+'.time.log')).read_text()
    def field(s):
        return next(row.rsplit(' ',1)[1] for row in raw.splitlines() if s in row)
    assert field('Exit status:')=='0'
    wall=0
    for k in field('Elapsed (wall clock)').split(':'):
        wall=wall*60+float(k)
    return {'wall_s':round(wall,2),'rss_KiB':int(field('Maximum resident')),
            'user_s':float(field('User time')),'system_s':float(field('System time')),
            'log':f'logs/{name}.time.log'}

def inspect(src,legacy=False):
    name=('legacy_' if legacy else '')+src.stem
    text=src.read_text()
    n=len(re.findall('^theorem ',text,re.M))
    assert src.with_suffix('.olean').stat().st_mtime_ns>=src.stat().st_mtime_ns
    assert (LOG/(name+'.scan.log')).read_text()==''
    audit=(LOG/(name+'.audit.log')).read_text() if n else ''
    assert sum(int(t) for t in re.findall(r'\[verify_axioms\] PASS: (\d+)',audit))==n
    ax=re.findall(r'\[verify_axioms\] [^:]+: axioms=\[([^\]]*)\]',audit)
    assert len(ax)==n
    axioms=sorted({v.strip() for s in ax for v in s.split(',') if v.strip()})
    data=bool(re.fullmatch(r'M1Int(?:D\d+G\d+|JetD\d+(?:R\d+G\d+)?|Anchors)',name))
    if data or legacy:
        assert not axioms
    if legacy:
        return n
    init=not any(a in text for a in ['import PerdewSunSchurPSD.','import M1IntWitness','import M1IntJetReal',
        'import M1IntBernsteinReal','import M1IntExpReal','import M1IntTail'])
    time=timing(name)
    assert time['rss_KiB'] < (2 if init else 7.8)*(1<<20)
    build=(LOG/(name+'.log')).read_text()
    run=re.search(r'\[build_queue\] slot=(\d+) workers=\d+ wall=(\d+)s exit=0',build)
    assert run
    return dict(source='proto/'+src.name,**time,init_only=init,data_shard=data,
                queue_slot=int(run[1]),after_slot_acquired_wall_s_integer=int(run[2]),
                theorem_count=n,axioms=axioms,scan='PASS',audit='PASS' if n else 'no_theorems')

def off_line(path,mods,core):
    r=read(path)
    st=r['stats']
    rank6=path.stem.startswith('rank6_')
    goal,d=r['goal'],r['degree']
    prefix='rank6' if rank6 else ''
    replay=prefix+'replay'+str(d)
    fields=next(l.split() for l in (LOG/(replay+'.log')).read_text().splitlines()
                if l.startswith(goal+' '))
    assert fields[-1]=='PASS'
    assert list(map(int,fields[1:6]))==[d,st['taylor'],st['direct'],st['subleaves'],st['unique_center_exp']]
    f=next(l.split() for l in (LOG/f'fixed{d}.log').read_text().splitlines()
           if l.startswith(('rank6_' if rank6 else '')+goal+' '))
    assert int(f[3])==st['subleaves'] and int(f[4])==0 and int(f[5])>0
    suffix=f'R{6 if rank6 else 7}G{goal.replace(".","")}'
    jet=f'M1IntJetD{d}'+suffix
    if jet not in mods:
        jet=f'M1IntJetD{d}'+('R7G10999' if d==8 else '')
    owner=jet.endswith(suffix) or (d in [4,10] and goal=='1.0999')
    jet_source=(ROOT/'proto'/(jet+'.lean')).read_text()
    sample_index=int(re.search(r'-- [0-9.]+ degree [0-9]+ panel ([0-9]+)',jet_source)[1])
    leaf=f'M1IntD{d}G{goal.replace(".","")}'
    # One full centre per file. All candidates have the same row count per
    # degree. Unmeasured high-degree centres use the primary sample.
    pieces=[(jet,st['taylor']),(leaf,ceil(st['subleaves']/16)),
            ('M1IntAnchors',ceil(int(f[2])/32))]
    def projected(p):
        jet_s=ceil(st['taylor']/p)*mods[jet]['wall_s']
        part_s=sum(ceil(count/p)*mods[module]['wall_s'] for module,count in pieces)
        floor_probe=min(x['wall_s'] for name,x in mods.items()
            if re.fullmatch(f'M1IntJetD{d}(?:R[67]G[0-9]+)?',name))
        return dict(slots=p,centres_only_s=round(jet_s,2),
                    fastest_same_degree_centre_s=round(ceil(st['taylor']/p)*floor_probe,2),
                    sampled_components_s=round(part_s+core,2),
                    centres_only_exceed_limit=jet_s>LIMIT)
    index,panel=max(enumerate(r['panels']),key=lambda pair:pair[1][4].count('0'))
    if owner:
        assert index==sample_index
    q=r['domain_scale']
    analytic=sum(b<=q//2**30 or c>=58*q or h<=q//2**48 for a,b,c,h,_ in r['panels'])
    return dict(centre_sample=jet,centre_sample_exact_subtree=owner,
        boxes_inside_proved_outer_regions=analytic if not rank6 and goal=='1.0999' else None,
        centre_sample_panel_index=sample_index,witness=r['witness'],rank=6 if rank6 else 7,goal=goal,degree=d,
        cost=r['cost'],margin=str(Fraction(goal)-Fraction(r['cost'])),
        cover='cover/'+path.name,geometry_replay='logs/'+replay+'.log',
        generator_time_key=f'rank6_d{d}' if rank6 else path.stem,
        stats=st,small_gap_units=r['small_gap_units'],direct_sign_units=r['direct_sign_units'],
        tail_min_gap_units=min(k for a,b,k in r['tail']),
        largest_subtree=dict(panel_index=index,leaves=panel[-1].count('0'),
            box=[str(Fraction(x,r['domain_scale'])) for x in panel[:4]]),
        centre_replay=dict(log=f'logs/fixed{d}.log',anchors=int(f[2]),leaves=int(f[3]),
             failed=int(f[4]),minimum_gap_units=int(f[5])),
        cost_model_counts=dict(pieces),projection=projected(SLOTS),
        optimistic_queue_sensitivity=projected(8))

def main():
    mods={s.stem:inspect(s) for s in sorted((ROOT/'proto').glob('*.lean'))}
    old=sum(inspect(s,True) for s in (ROOT/'bench').glob('*.lean'))
    data=[v for v in mods.values() if v['data_shard']]
    real=[v for v in mods.values() if not v['init_only']]
    core=round(sum(v['wall_s'] for v in mods.values() if not v['data_shard']),2)
    tools={p.name[:-9]:timing(p.name[:-9]) for p in sorted(LOG.glob('*.time.log'))
           if not p.name.startswith(('M1Int','legacy_'))}
    covers=[off_line(p,mods,core) for p in sorted((ROOT/'cover').glob('*.json'))]
    assert len(covers)==20
    lean=ROOT.parent/'lean/PerdewSunSchurPSD'
    assert not list(lean.glob('M1Int*.lean'))
    repo=ROOT.parents[3]
    paths=subprocess.check_output(['git','ls-tree','-r','--name-only',BASE,
        'attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD'],
        cwd=repo,text=True).splitlines()
    paths=[f for f in paths if f.endswith('.lean')]+['lean-toolchain','lakefile.toml']
    changed=subprocess.check_output(['git','diff','--name-only',BASE,'--',*paths],cwd=repo,text=True)
    assert not changed
    status='FALLBACK_RETAINED'
    costs=dict(package='WP-5C-2',status=status,baseline=BASE,toolchain=(repo/'lean-toolchain').read_text().strip(),
        cover_method=dict(domain_scale=1<<160,theta=['1/4294967296','1'],u=['0','64'],
            boundary='signed rectangle corners',generator='cover/high_degree.py',
            replay='cover/replay.py',fixed_replay='cover/fixed.py',arb_bits=192,
            direct='Stage 4 fixed-point interval bound',model='total degree d at midpoint',
            remainder='Arb enclosure of all order d+1 mixed derivatives on the rectangle',
            control='integer power-to-Bernstein transform and dyadic de Casteljau on both axes',
            leaf_replay='independent affine power substitution and exact integer inverse reconstruction',
            price='minimum of both endpoints and all intervening knots for each argument',
            tails='Stage 4 integer direct sign, small-scale cap and 9 scaled slabs',
            fixed_centre_bits=80,anchor_squarings=40,anchor_reduction='z/16 for z >= 32, then power 16',
            fixed_centre_scope='80-bit signed coefficient, prefactor and exponential enclosures. Remainders stay in Arb.'),
        limits=dict(total_s=LIMIT,init_GiB=2,real_GiB=7.8,python_GiB=8),
        gate=dict(verdict='NO-GO',complete_end_to_end_s=None,full_real_shard_s=None,final_glue_s=None,
            reason=['interior_not_proved','projected_centre_checks_exceed_limit'],
            conservative_queue_slots=SLOTS,available_slots_upper_bound=8,
            formula='ceil(shards/slots)*heaviest_full_shard_s+core_and_soundness_s+final_glue_s',
            measured_non_shard_prototypes_s=core,
            incomplete_model='sum(ceil(component_count/slots)*sample_wall_s)+measured_non_shard_prototypes_s',
            timing_samples=['one 24-group centre on the panel with the most leaves per degree at 1.0999 and per rank and degree 4/6 for 1.105 and 1.115',
              '16 deepest leaf residuals of the largest subtree for each rank-7 goal and degree',
              '32 rational anchors for 1.0999 degree 10'],
            transfer='Degrees 8 and 10 transfer primary centre timings to the relaxed goals. Rank 6 uses the rank-7 leaf timing of the same goal and degree. All queue wall timings include concurrent work. The sensitivity column also uses the fastest centre timing seen at each degree.',
            exclusions=['deriving all coefficient rows from Gram parameters in Lean',
                'bounding the full order d+1 remainder in Lean','direct panels','global tiling proof',
                'connecting the exact residual polynomials to all panels','final unconditional glue'],
            caution='Component estimates describe this sharding and implementation only. No end-to-end measurement or universal lower bound.',
            queue_timing='GNU time starts before lock acquisition. The build queue also reports an integer wall time after acquisition. Extrapolation uses the former.',
            previous_D8_shared_timing=timing('M1IntJetD8.shared') if (LOG/'M1IntJetD8.shared.time.log').exists() else None),
        lean=mods,offline=tools,runs=covers)
    assert all(t['rss_KiB']<8*(1<<20) for t in tools.values())
    write(ROOT/'STAGE5_LEAN_COST_CURVE.json',costs)
    primary=[c for c in covers if c['rank']==7]
    best=[]
    for g in ['1.0999','1.105','1.115']:
        options=[c for c in covers if c['goal']==g]
        sel=min(options,key=lambda c:c['optimistic_queue_sensitivity']['fastest_same_degree_centre_s'])
        degree=sel['degree']
        fast=min((x for name,x in mods.items()
            if re.fullmatch(f'M1IntJetD{degree}(?:R[67]G[0-9]+)?',name)),key=lambda v:v['wall_s'])
        best.append(dict(goal=g,rank=sel['rank'],degree=degree,taylor=sel['stats']['taylor'],
            fastest_same_degree_sample=fast['source'],centre_sample_wall_s=fast['wall_s'],
            centres_only_8_slot_projection_s=sel['optimistic_queue_sensitivity']['fastest_same_degree_centre_s']))
    summary=dict(package='WP-5C-2',status=status,milestone_5c_1_gate='NO-GO',
        lean_numerical_certificate=False,baseline=BASE,
        record_preserved=dict(C='1141033081649/1000000000000',C_decimal='1.141033081649',
            source='lean/PerdewSunSchurPSD/M1MellinCertified.lean',untouched=True),
        target=dict(C='10999/10000',strict_threshold='11/10',
            cost=next(c['cost'] for c in primary if c['goal']=='1.0999'),
            contact_included=True,rank=7,widths=4,knots=25,gaussian_groups=24),
        offline=dict(status='PASS',trust='external_only',rank7_covers=12,rank6_covers=8,
            fixed_centre_replays=len(covers),total_replayed_leaves=sum(c['stats']['subleaves'] for c in covers),
            failed_fixed_centre_leaves=sum(c['centre_replay']['failed'] for c in covers),
            controls='exact witness residuals',degrees=[4,6,8,10],
            rank7_targets=['1.0999','1.105','1.115'],rank6_targets=['1.105','1.115'],
            pruning_log='logs/prune.log',rank6_repriced_10999='negative gap at theta=1, u=3/16',
            pruning_scope='single row or width removal, not a global rank optimum'),
        formal=dict(status='partial',source='proto/M1IntSoundness.lean',
            verified=['signed integer polynomial enclosure','dyadic exponential anchor and power reduction',
                'rational pi and prefactor enclosures','arbitrary-order directional Taylor inequality',
                'tensor dimension and nonnegativity','two profile floors including interior knots',
                'contact objective and integrability','unconditional large-u and small-scale inequalities',
                'finite-rank and countable-trace implications from InteriorBound'],
            unconditional_regions=['0 < theta <= 2^-30','u >= 58','0 < u <= 2^-48'],
            outstanding='InteriorBound on 2^-30 < theta <= 1 and 2^-48 < u < 58',
            missing_links=costs['gate']['exclusions'],real_inequality_on_heaviest_shard='not_proved',
            conditional_theorems=['PerdewSunSchurPSD.HermiteTaylor.finite_of_interior',
                'PerdewSunSchurPSD.HermiteTaylor.countable_of_interior'],
            final_all_density='not_run',final_countable_trace='not_run'),
        audit=dict(status='PASS',prototype_modules=len(mods),
            data_modules=len(data),direct_real_components=['PerdewSunSchurPSD.HermiteTaylor.outer_radial',
                'PerdewSunSchurPSD.HermiteTaylor.near_origin','PerdewSunSchurPSD.HermiteTaylor.outer_scale'],
            public_theorems=sum(t['theorem_count'] for t in mods.values()),
            legacy_benchmark_theorems=old,empty_axiom_shard_theorems=sum(t['theorem_count'] for t in data),
            init_shard_max_rss_KiB=max(t['rss_KiB'] for t in data),
            real_max_rss_KiB=max(t['rss_KiB'] for t in real),
            allowed=['propext','Classical.choice','Quot.sound'],files_added_to_registered_namespace=0),
        cost_limit_s=LIMIT,complete_end_to_end_s=None,fastest_sampled_centre_projections=best,
        costs='STAGE5_LEAN_COST_CURVE.json',reproduction=['bash replay.sh generate','bash replay.sh offline',
            'bash replay.sh lean','bash replay.sh record'])
    write(ROOT/'summary.json',summary)
    print(json.dumps(summary,indent=2,allow_nan=False))

if __name__=='__main__':
    main()
