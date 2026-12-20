"""Aggregate measured probe records. No certificate promotion from these data."""
from check import *
from math import ceil
from statistics import median

BASE='1d9ba43c086435671125f7d092ada29fff314f7b'
RECORD='1141033081649/1000000000000'
CAPS=dict(wall_8slot_s=9000,olean_bytes=2**31,source_bytes=100*2**20,RssAnon_bytes=2**32)
FORMULAS=dict(
 wall_8slot_s='proto_reroot_s + soundness_s + ceil(ceil(N_anchors/U_a)/8)*t_a + ceil(ceil(N_tiles/U_t)/8)*t_t + direct_s + assembly_s + audit_s',
 direct_s='ceil(ceil(N_direct/U_d)/8)*t_d',
 audit_s='fixed_audit_s + sum_k(ceil(ceil(N_k/U_k)/8)*audit_k_s)',
 olean_bytes='proto_olean + soundness_olean + sum_k(ceil(N_k/U_k)*olean_k) + assembly_olean',
 source_bytes='proto_src + soundness_src + sum_k(ceil(N_k/U_k)*src_k) + assembly_src',
 RssAnon_bytes='max(sampled Lean RssAnon bytes across every Phase 0 build and origin check)',
 headroom='cap - projection; RssAnon must be strictly below cap')
SPLIT=['T1BTile8','T1BTile9','T1BDirect']
SOUND=['SoundJet','SoundBernstein','SoundAnchor']
def ms(n): return load(W/(n+'.json'))
def clock(n): return load(W/(n+'.clock'))
def batches(n): return load(W/(n+'.audit.json'))
def audit_time(n): return sum(r['wall_s'] for r in batches(n))
def sampled(n):
    _,a,b,_=clock(n)
    return round(b-a,6)

def module(n):
    result=ms(n)
    start,first,last,end=clock(n)
    result.update(category='data' if kind(n) else 'analysis',
                  through_first_lean_sample_s=round(first-start,6),
                  sampled_lean_interval_s=sampled(n),audit=batches(n))
    if not result['observations'] or result['exit'] or not result['olean_bytes']:
        raise ValueError('incomplete measurement '+n)
    if result['public_theorems']!=sum(q['checked'] for q in result['audit']):
        raise ValueError('theorem count '+n)
    return result

def wave_count(n,u): return ceil(ceil(n/u)/8)

def tier_record(tier,proto,mem,preview=False):
    meta=load(W/(tier+'.input.json'))
    budget=meta['spec']
    shared=['AnchorCore','Jet2DCore','Gram'+str(meta['degree']),tier+'Sign',budget]+SOUND
    assembly=['AssemblyProbe']
    groups={'anchors':[tier+'Anchors'],'tiles':[tier+'Tile'+str(j) for j in range(10)],
            'direct':[tier+'Direct']}
    if preview:
        available=set(complete())
        groups={k:[n if n in available else n+'Data' for n in ns
                   if n in available or n+'Data' in available] for k,ns in groups.items()}
    direct=load(W/(tier+'.direct.json'))
    units={'anchors':meta['anchor_units'],'tiles':1,'direct':len(direct)}
    nums={'anchors':meta['N_anchors'],'tiles':meta['stats']['taylor'],'direct':meta['refined_direct_total']}
    pieces={k:ceil(nums[k]/units[k]) for k in groups}
    waves={k:wave_count(nums[k],units[k]) for k in groups}
    def total(ns,key): return sum(ms(n)[key] for n in ns)
    def payload(n,fn):
        return fn(n)+(fn(n+'Data') if n in SPLIT else 0)
    def maximum(ns,key): return max(payload(n,lambda k: ms(k)[key]) for n in ns)
    def measure(name,fun):
        old=meta['reuse'].get(name[-1])
        return fun(name)+(fun(old) if old else 0)
    strata=[n for n in groups['tiles'] if n in [tier+'Tile'+str(j) for j in range(8)]]
    def wall(n): return ms(n)['wall_s']
    per_stratum=[round(measure(n,wall),6) for n in strata]
    times={'tiles':round(median(per_stratum),6),'anchors':wall(tier+'Anchors'),'direct':round(payload(groups['direct'][0],wall),6)}
    # Use the largest observed source and object per type, including the heavy panel.
    obj={k:maximum(g,'olean_bytes') for k,g in groups.items()}
    src={k:maximum(g,'source_bytes') for k,g in groups.items()}
    def cost(n):
        return 0 if preview and not (W/(n+'.audit.json')).exists() else audit_time(n)
    audit={k:round(median(payload(n,cost) for n in g),6) for k,g in groups.items()}
    fixed=round(sum(map(cost,proto['modules']+shared+assembly)),6)
    checks=round(fixed+sum(waves[k]*audit[k] for k in groups),6)
    terms=dict(proto_reroot_s=proto['wall_s'],soundness_s=round(total(shared,'wall_s'),6),
       assembly_s=round(total(assembly,'wall_s'),6),audit_s=checks,fixed_audit_s=fixed,
       N_anchors=nums['anchors'],N_tiles=nums['tiles'],N_direct=nums['direct'],
       U_a=units['anchors'],U_t=1,U_d=units['direct'],t_a=times['anchors'],t_t=times['tiles'],
       t_d=times['direct'],direct_s=round(waves['direct']*times['direct'],6),shards=pieces,waves=waves,
       per_stratum_s=per_stratum,proto_olean=total(proto['modules'],'olean_bytes'),
       soundness_olean=total(shared,'olean_bytes'),assembly_olean=total(assembly,'olean_bytes'),
       proto_src=total(proto['modules'],'source_bytes'),soundness_src=total(shared,'source_bytes'),
       assembly_src=total(assembly,'source_bytes'),olean_k=obj,src_k=src,audit_k_s=audit,
       soundness_modules=shared,assembly_modules=assembly)
    proj=dict(wall_8slot_s=round(terms['proto_reroot_s']+terms['soundness_s']+
         sum(waves[k]*times[k] for k in groups)+terms['assembly_s']+checks,6),
       source_bytes=terms['proto_src']+terms['soundness_src']+terms['assembly_src']+
         sum(pieces[k]*src[k] for k in groups),
       olean_bytes=terms['proto_olean']+terms['soundness_olean']+terms['assembly_olean']+
         sum(pieces[k]*obj[k] for k in groups),RssAnon_bytes=mem)
    head={k:round(CAPS[k]-v,6) for k,v in proj.items()}
    ok={k:v>0 if k=='RssAnon_bytes' else v>=0 for k,v in head.items()}
    fastest=min(sampled(meta['reuse'].get(n[-1],n)) for n in strata)
    path=W/(tier+'.wave.json')
    wave=load(path) if path.exists() else dict(status='in_progress',completed=len(strata))
    return dict(**meta,direct_checked_boxes=direct,parallel_shards=wave,measured_units=groups,
       terms=terms,projections=proj,headroom=head,within_cap=ok,
       optimistic_tiles_only=dict(fastest_sampled_lean_s=fastest,wall_s=round(fastest*waves['tiles'],6),
          excluded=['queue','startup','other modules','audit','all extra heavy-panel work']),
       all_caps_passed=all(ok.values()),real_to_integer_complete=False,decision='NO_GO',
       blockers=[k for k,passed in ok.items() if not passed]+['real_to_integer_proof_incomplete'])

def expected():
    ns=load(W/'proto.json')['modules']+SOUND+['AssemblyProbe','AnchorCore','Jet2DCore','Gram6','Gram8']
    for tier in tiers:
        ns+=[tier+'Anchors',tier+'Sign',tier+'Direct']
        ns+=[tier+'Tile'+str(i) for i in range(10)]
        if tier!='T1B': ns.append(tier+'Budget')
    return ns+[n+'Data' for n in SPLIT]

def metrics(rows):
    def category(tag):
        group=[r for r in rows if r['category']==tag]
        reports=[a for r in group for a in r['audit']]
        return dict(modules=len(group),public_theorems=sum(r['public_theorems'] for r in group),
            audit_passed=all(a['passed'] and a['observations'] for a in reports),
            axioms=sorted({ax for a in reports for ax in a['axioms']}))
    return dict(modules=len(rows),public_theorems=sum(r['public_theorems'] for r in rows),
        olean_bytes=sum(r['olean_bytes'] for r in rows),source_bytes=sum(r['source_bytes'] for r in rows),
        peak_build_RssAnon_bytes=max(r['RssAnon_bytes'] for r in rows),
        peak_audit_RssAnon_bytes=max(a['RssAnon_bytes'] for r in rows for a in r['audit']),
        data=category('data'),analysis=category('analysis'))

def decision():
    # A rejection can be recorded as soon as the observed single-panel costs
    # rule out every tier, even with zero allowance for the remaining work.
    # The complete resource projections and audits are reported separately.
    now=time.monotonic()
    initial=min(clock(n)[0] for n in load(W/'proto.json')['modules'])
    rows=[]
    for tier in tiers:
        meta=load(W/(tier+'.input.json'))
        names=[meta['reuse'].get(str(i),tier+'Tile'+str(i)) for i in range(8)]
        done=[n for n in names if (W/(n+'.json')).exists() and not ms(n)['exit']]
        fastest=min(map(sampled,done))
        waves=wave_count(meta['stats']['taylor'],1)
        optimistic=round(waves*fastest,6)
        if optimistic<=CAPS['wall_8slot_s']: raise ValueError('needs full gate')
        rows.append(dict(tier=tier,observed=len(done),units_per_shard=1,
            completed_evaluators=done,fastest_sampled_lean_s=fastest,ideal_waves=waves,
            optimistic_wall_s=optimistic,headroom_s=round(9000-optimistic,6)))
    write(W/'decision.json',dict(decision='FALLBACK_RETAINED',rows=rows,
        elapsed_since_first_build_s=round(now-initial,6),remaining_window_s=round(1800-(now-initial),6),
        model='Fastest observed complete panel at the active degree, repeated for every Taylor panel at ideal eight-way parallelism, all other costs set to zero. Outstanding representative checks and audits continue solely to complete the measurements.'))

def snapshot():
    available=set(complete())-{'PanelTile'}
    proto=load(W/'proto.json')
    start=min(clock(n)[0] for n in proto['modules'])
    peak=max(ms(n)['RssAnon_bytes'] for n in available)
    outcome=dict(phase=0,revision=4,verdict='FALLBACK_RETAINED',
        elapsed_s=round(time.monotonic()-start,6),caps=CAPS,formulas=FORMULAS,
        outstanding_modules=sorted(set(expected())-available),
        outstanding_audits=sorted(n for n in available if not (W/(n+'.audit.json')).exists()),
        scope='Live gate. Estimates use completed measurements only, with zero charge for outstanding audits and unmeasured glue. Medians for time and largest observed files for size. The later audit record retains this snapshot.',
        tiers=[tier_record(k,proto,peak,True) for k in tiers])
    if any(t['within_cap']['wall_8slot_s'] for t in outcome['tiers']):
        raise ValueError('reconsider resource decision')
    write(W/'snapshot.json',outcome)
    write(T/'PHASE0_GATE.json',outcome)

def gate():
    ns=expected()
    files=list(P.rglob('*.lean'))+list(W.glob('*.lean'))
    if ({f.stem for f in files}!=set(ns) or len(files)!=len(ns) or
        set(complete())-{'PanelTile'}!=set(ns)):
        raise ValueError('module registration')
    verify(ns)
    rows=[module(n) for n in ns]
    if any(not a['passed'] or not a['observations'] for r in rows for a in r['audit']):
        raise ValueError('incomplete probe audits')
    stats=metrics(rows)
    peak=max(stats['peak_build_RssAnon_bytes'],stats['peak_audit_RssAnon_bytes'])
    proto=load(W/'proto.json')
    initial=min(clock(n)[0] for n in ns)
    last=max(clock(n)[-1] for n in ns)
    stats['distributed_lean_source_bytes']=sum(p.stat().st_size for p in P.rglob('*.lean'))
    stats['first_build_to_last_build_s']=round(last-initial,6)
    # These overlapping intervals exclude shared prerequisites. The global
    # interval above includes the shared builds and the complete probe audit.
    stats['tier_named_jobs_through_audit_s']={}
    for tag in tiers:
        jobs=[n for n in ns if n.startswith(tag)]
        first=min(clock(n)[0] for n in jobs)
        finish=max([clock(n)[3] for n in jobs]+[clock(n+'.audit'+str(i*32))[3]
            for n in jobs for i,_ in enumerate(batches(n))])
        stats['tier_named_jobs_through_audit_s'][tag]=round(finish-first,6)
    stats['first_build_through_last_probe_audit_s']=round(max([last]+[
      clock(n+'.audit'+str(i*32))[-1] for n in ns for i,_ in enumerate(batches(n))])-initial,6)
    stats['build_window_within_1800_s']=last-initial<=1800
    stats['snapshot_s']=load(W/'snapshot.json')['elapsed_s']
    stats['gate_budget_s']=1800
    stats['first_build_to_last_build_overrun_s']=round(max(0,last-initial-1800),6)
    stats['audit_inclusive_overrun_s']=round(max(0,stats['first_build_through_last_probe_audit_s']-1800),6)
    stats['including_audit_within_1800_s']=stats['first_build_through_last_probe_audit_s']<=1800
    out=dict(phase=0,revision=4,verdict='FALLBACK_RETAINED',lean_version='4.34.1',
        caps=CAPS,formulas=FORMULAS,observed=stats,reroot=proto,
        early_wall_decision=load(W/'decision.json'),
        gate_snapshot=load(W/'snapshot.json'),
        execution=dict(queue_slots=8,lake_jobs=1,lean_threads=2,omp_openblas_mkl=2,
            build='./scripts/build_queue.sh lake env lean -DwarningAsError=true -o .lake/build/lib/lean/PerdewSunSchurPSD6Cert/<module>.olean <source>.lean',
            audit='./scripts/verify_axioms.sh PerdewSunSchurPSD6Cert.<module> <declarations>',
            initial_run_compile_failures_repaired=['T1ASign launched before Gram6 was available, then rebuilt with that dependency',
                                       'SoundAnchor positivity depth replaced by a direct product proof',
                                       'T1BTile9 consumer started before T1BTile9Data finished. Replay orders Data modules before their consumers.'],
            no_full_build=True,formal_certificate_modules=0),
        conventions=dict(tier_timing='Overlapping time spans of tier-named jobs only; shared prerequisite and baseline jobs excluded. The global probe time includes all shared prerequisites.',time='Monotonic elapsed seconds from queue submission through exit. Wall projections are conditional estimates, not full builds.',
          anchor='Exact rational z below 32, z/16 otherwise. Union of original center and endpoint arguments plus extra direct subdivision endpoints. Standalone anchors and inline jet recomputation are both charged.',
          tile='One Taylor panel per file. Median over eight stratified panels, including queue, adding first-build costs of reused exact jet proofs. Max observed shard sizes include heavy and radial boundary panels. T1B heavy, boundary and direct units include Data and conjunction modules.',
          direct='Original direct panels with intersecting cells recursively refined when needed. Project all direct cells including exterior. Units are checked child boxes.',
          sampling='One midpoint per equal-count Taylor stratum, preferring exact common rectangles for degree-six fallback tiers. Distinct prices and Bernstein controls rechecked. Panel indices are zero based.',
          audit='Sum of fixed-module origin audits plus ideal eight-slot waves at median per-shard audit costs. No measured cost for absent proof code.',
          memory='Per Lean process via /proc/<pid>/status every 15 ms plus sampling overhead. Max across all probes and probe audits. Shared queue cap 8. Observed simultaneous Lean counts may be smaller.',
          analytic_scope='The mixed derivative table comes from the Gram recurrence. Lean evaluates each point and interval row, sums all coefficient widths and the order d+1 tail. The table identity, row-to-real enclosures, packed-to-polynomial reconstruction and complete interior tiling remain unproved.'),
        tiers=[tier_record(k,proto,peak) for k in tiers],modules=rows)
    if not all(r['decision']=='NO_GO' and not r['within_cap']['wall_8slot_s'] for r in out['tiers']):
        raise ValueError('reconsider phase 1')
    write(T/'PHASE0_GATE.json',out)

def summarize():
    g=load(T/'PHASE0_GATE.json')
    panel=load(T/'STAGE6_LEAN_SCALING.json')
    baseline=load(W/'baseline.json')
    if baseline['exit'] or 'PASS: locked baseline diff' not in (W/'baseline.log').read_text():
        raise ValueError('baseline')
    if list((B/'lean'/NS).rglob('*.lean')): raise ValueError('unexpected formal modules')
    summary=dict(work_package='stage6_lean_1100_scaling',revision=4,verdict='FALLBACK_RETAINED',achieved_tier=None,
        new_all_density_theorem=False,retained_exact=RECORD,
        unproved=['Gram parameters to universal derivative tables and factorials',
                  'enclosures of every real mixed derivative from the packed integer evaluator',
                  'packed controls to polynomial including all carry invariants',
                  'direct leaf soundness and complete interior tiling'],
        proof_scope='The budget and strict rational inequalities apply to candidates only. No new finite-rank, countable-trace or strict-energy theorem was obtained.',
        trust=dict(lean='4.34.1',native_decide=False,cpp_in_kernel_proof=False),
        retained_module='PerdewSunSchurPSD.M1MellinCertified',
        retained_theorems=['m1_gaussian_fallback_all_density_ennreal','m1_gaussian_fallback_countable_trace'],
        baseline=dict(commit=BASE,exit_code=baseline['exit'],public_theorems=402,modules=34,**baseline),
        phase0=dict(file='PHASE0_GATE.json',**g['observed'],early_wall_decision=g['early_wall_decision'],
            tiers=[dict(tier=t['tier'],
            candidate=t['target'],degree=t['degree'],wall_with_queue_8_shards_s=t['parallel_shards']['wall_s'],
            concurrent_lean_peak=t['parallel_shards']['peak_simultaneous_lean'],
            fastest_tiles_only_s=t['optimistic_tiles_only']['wall_s'],
            projected=t['projections'],headroom=t['headroom'],blockers=t['blockers']) for t in g['tiers']]),
        phase1=dict(status='not_run',modules=0,public_theorems=0,source_bytes=0,olean_bytes=0,
            wall_8slot_s=None,peak_RssAnon_bytes=None,data_audit='not_run',soundness_audit='not_run',
            reason='All four wall projections exceed the cap. Arithmetic probes are not real-to-integer soundness proofs.'),
        phase2=dict(file='STAGE6_LEAN_SCALING.json',**panel),
        probe_totals=metrics(g['modules']+[module('PanelTile')]))
    summary['probe_totals']['distributed_lean_source_bytes']=sum(p.stat().st_size
        for p in T.rglob('*.lean') if W not in p.parents)
    write(T/'summary.json',summary)

def archive():
    # Preserve this run's measured objects, isolated from production imports.
    summary=load(T/'summary.json')
    if summary['verdict']!='FALLBACK_RETAINED': raise ValueError('unexpected verdict')
    names=expected()+['PanelTile']
    if set(complete())!=set(names): raise ValueError('incomplete set of probe objects')
    dest=W/('objects-'+str(time.time_ns()))
    dest.mkdir()
    for name in names:
        obj=OUT/(name+'.olean')
        obj.rename(dest/obj.name)


if __name__=='__main__':
    if sys.argv[1]=='decision': decision()
    elif sys.argv[1]=='snapshot': snapshot()
    elif sys.argv[1]=='gate': gate()
    elif sys.argv[1]=='summary': summarize()
    elif sys.argv[1]=='archive': archive()
    else: raise SystemExit(2)
