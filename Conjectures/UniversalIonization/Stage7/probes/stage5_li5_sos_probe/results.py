from common import *
from summary import combine
from forest import BENCH
import numpy as np
import clarabel, gmpy2, flint
def read(name):return json.loads((HERE/(name+'.json')).read_bytes())
def main():
    roots,n,l,m,a,z=data()
    after=lambda p:('old' if p in l else 'merged') if a[p]=='p12' else a[p]
    rows={v['path']:v for v in map(json.loads,open(HERE/'lp.jsonl'))}
    sdp={v['path']:v for v in map(json.loads,open(HERE/'sdp.jsonl'))}
    rng=random.Random(20261213)
    subset=[rng.choice(roots[i:i+8]) for i in range(0,len(roots),8)]
    base={p for p,r in rows.items() if r.get('needs_sos')==[]}
    yes=base|{p for p,r in sdp.items() if r['accepted']}
    def mix(rs,which):return combine(rs,a,rows,which,after)
    def tally(rs,which):
        final=mix(rs,which)
        return dict(total=len(final),by_method=dict(Counter(final.values())))
    start=Counter(k for k,w in l.values())
    final=mix(roots,base)
    counts=Counter(final.values())
    old=BENCH['measurements']['packed50']
    b4=json.loads((S4/'results.json').read_bytes())
    def measure(key):
        b=read(key);t=b['Batch'];cnt=b['count']
        return dict(file=key+'.json',count=cnt,**t,wall_s_unit=t['wall_s']/cnt,cpu_s_unit=(t['user_s']+t['system_s'])/cnt,olean_bytes_unit=t['olean_bytes']/cnt)
    calibrations={t:measure(t) for t in ('outer10','triangle10','p1_gram10','old10','fallback10','assembly50','packed10','compact50','integer50')}
    rate=calibrations['integer50']
    full=BENCH['tiers']
    def units(q):
        return {k:math.ceil(full[k]*q[k]/start[k]) for k in ('outer','triangle','p1_gram')} | dict(p12_tensor=math.ceil(full['p12']*(q['merged']+q['tensor'])/start['p12']),p12_legacy=math.ceil(full['p12']*q['old']/start['p12']))
    def project(q,stress=False):
        u=units(q)
        u['assembly']=sum(u.values())-1
        tables={}
        for k,name in zip(u,('outer10','triangle10','p1_gram10','integer50','old10','assembly50')):
            r=calibrations[name]
            wall,cpu,size=r['wall_s_unit'],r['cpu_s_unit'],r['olean_bytes_unit']
            if k=='p12_legacy':
                f=calibrations['fallback10']
                if stress:
                    wall=max(wall,f['wall_s_unit'],old['wall_s_per_leaf'])
                    cpu=max(cpu,f['cpu_s_unit'],old['cpu_s_per_leaf'])
                    size=max(size,f['olean_bytes_unit'],old['olean_bytes']/50)
                else:
                    frac=1/145
                    wall+=frac*(f['wall_s_unit']-wall);cpu+=frac*(f['cpu_s_unit']-cpu);size+=frac*(f['olean_bytes_unit']-size)
            if stress and k=='p12_tensor':
                wall*=2;cpu*=2;size*=2
            tables[k]=dict(units=u[k],wall_min_8_slots=u[k]*wall/480,cpu_min=u[k]*cpu/60,olean_GiB=u[k]*size/2**30)
        for k,name in [('core_integer','integer50'),('core_legacy','assembly50')]:
            b=read(name)['ProbeCore']
            tables[k]=dict(units=1,wall_min_8_slots=b['wall_s']/60,cpu_min=(b['user_s']+b['system_s'])/60,olean_GiB=b['olean_bytes']/2**30)
        sums={k:sum(t[k] for t in tables.values()) for k in ('wall_min_8_slots','cpu_min','olean_GiB')}
        sums.update(cpu_hours=sums['cpu_min']/60,ideal_cpu_min_8_slots=sums['cpu_min']/8,leaf_count=u['assembly']+1)
        return dict(totals=sums,by_tier=tables)
    pr=project(counts);tot=pr['totals']
    # Root-cluster resampling, fixed measured leaf costs. Approximate sampling variability only.
    def root(p):
        while p not in rset:p=p[:-1]
        return p
    rset=set(roots);before_by={p:Counter() for p in roots};after_by={p:Counter() for p in roots}
    for p,(c,w) in l.items():before_by[root(p)][c]+=1
    for p,c in final.items():after_by[root(p)][c]+=1
    tiers=['outer','triangle','p1_gram','p12']
    A=np.array([[before_by[p][c] for c in tiers] for p in roots])
    B=np.array([[after_by[p][c] for c in tiers[:3]]+[after_by[p]['merged']+after_by[p]['tensor'],after_by[p]['old']] for p in roots])
    draws=np.random.default_rng(20261213).multinomial(412,np.full(412,1/412),2000)
    pre=draws@A;post=draws@B
    valid=(pre>0).all(axis=1)
    pred=np.ceil((post[valid]/pre[valid][:,[0,1,2,3,3]])*np.array([full[t] for t in tiers+['p12']]))
    pred=np.column_stack((pred,pred.sum(axis=1)-1))
    sens={}
    for field in ['wall_min_8_slots','cpu_min','olean_GiB']:
        vals=list(pr['by_tier'].values())
        S=pred@np.array([r[field]/r['units'] for r in vals[:6]])+sum(t[field] for t in vals[6:])
        sens[field]=np.quantile(S,[.025,.5,.975]).tolist()
    rsub=sum(sum(before_by[p].values()) for p in subset)
    calls=[t for r in sdp.values() for t in r['calls']]
    chosen=mix(subset,yes)
    rec=read('replay');scan=read('scan')
    for label in ['overflow_pairs','pair_failure','scalar_failure']:
        scan['checks'].setdefault(label,0)
    sdpinfo=dict(seed=20261213,design='One uniformly chosen intact root per consecutive group of 8 of the 412, including last partial group. Optimize all 4666 residual nodes, attempt SDP only inside these 52 roots, stop at first uncertified pair per box.',
      roots=len(subset),original_leaves=rsub,eligible_internal=sum(v['sample'] for v in rows.values()),stage4=tally(subset,set()),lp_tensor=tally(subset,base),lp_plus_sos=tally(subset,yes),
      boxes_attempted=len(sdp),boxes_exact=sum(v['accepted'] for v in sdp.values()),pair_sdps=len(calls),pair_gram_exact=sum(t['exact'] for t in calls),pair_unresolved=sum(not t['exact'] for t in calls),solver_status=dict(Counter(t['status'] for t in calls)),
      chosen_sos_pairs=sum(len(sdp[p]['calls']) for p in chosen if chosen[p]=='sos'),reduction_vs_original=1-len(chosen)/rsub,full_leaves_simple_ratio=math.ceil(107964*len(chosen)/rsub),
      setup='3 variables (x,y,t) mapped to [-1,1]^3. Degree <=7 polynomial F=(x²+y²+5/2)²-(x²+y²-2xyt)(m+ux+vy-gt+B(3t²-1))². Degree 8 Putinar with 1-z_i² generators, Gram sizes 35+20+20+20, 165 coefficients, 1260 upper triangle entries. Clarabel dual trace normalization maximizes the common lower eigenvalue bound for all Gram blocks. Round, correct one sigma0 entry for each monomial, verify every rational coefficient and positive LDL pivots using gmpy2. python-flint constructs target.',
      gram_file='gram.jsonl.gz',gram_gzip_bytes=(HERE/'gram.jsonl.gz').stat().st_size,decisions='sdp.jsonl',positive_min_ldl_pivot_float=min(t['min_pivot'] for t in calls if t['exact']),root_paths=subset,
      status='NO-GO for 5000–7000 leaves with this ansatz. Failed SDP calls are inconclusive, not proofs of impossibility. Gram data excluded from selected kernel route.')
    passed=tot['wall_min_8_slots']<60 and tot['olean_GiB']<2
    info=dict(verdict='GO' if passed else 'NO-GO',scope='Projection for geometry replay with a new sound tensor checker. No full run or proof of its soundness. Existing checkLi5Tree does not accept tensor leaves.',
        gate=dict(wall_min_8_slots_lt_60=tot['wall_min_8_slots']<60,olean_GiB_lt_2=tot['olean_GiB']<2),
        projected_full_tree=pr,
        assumptions=['Stage 4 tier ratio estimator, ceiling per tier, separately rounding tensor and legacy p12. One split per projected leaf minus one. Timed batches include import, elaboration and serialization. Both checker cores charged once serially. Eight occupied slots assumed.','Assembly measures strict cut, both normalized children and equality of all child endpoints with explicit boxes, not cross-module theorem references or final linking.','Legacy p12 uses measured 10-leaf packed rate with 1/145 allocated to high-precision fallback. Integer 50 is a seeded sample of the chosen 2633 tensor leaves (31 Stage 4, 19 refit).','Excludes witness search, mathlib soundness development/build, audits, queue waits and concurrent memory contention. File sizes are .olean only. All wall estimates are scenarios, not bounds.'],
        stress=dict(method='Double tensor cost and bytes, charge every legacy p12 at the componentwise maximum of prior packed50 and both new legacy timings.',totals=project(counts,True)['totals']),
        sampling=dict(method='2000 root-cluster resamples, fixed timings. Percentiles 2.5, 50, 97.5. Not a scheduling or performance confidence interval.',valid_draws=int(valid.sum()),quantiles=sens),
        baseline=dict(stage4_source='../stage4_li5_corner_probe/results.json',packed_source='../li5_p2_breakthrough/bench_compact_results.json',stage4_totals=b4['projected_full_tree']['totals'],stage4_leaf_count=b4['projected_full_tree']['projected_leaves'],packed50=old,profile=BENCH['baseline_from_checkpoint'],diagnosis='packed50 stores up to 40 degree-seven corner polynomials per leaf plus subdivided interval, scale, point and Bernstein witnesses. checkSegment checks a homogeneous evaluation, envelope, and Horner equality. checkCorner also compares cleared coefficients. Q uses products of unreduced denominators. The old Bernstein/Cross subbenchmarks are not an additive breakdown of packed50.'),
        slice=dict(seed=20261212,frontier=2057,roots=len(roots),node_count=len(n),source_leaves=len(l),source_tiers=dict(start),stage4=tally(roots,set()),stage4_passing_internal=b4['slice']['passing_internal_by_tier'],remaining_internal=len(rows),stage4_initial_scalar_ge_target=sum(r['initial']>=0 for r in rows.values()),lp_sampled_positive=sum(r['lp']>0 for r in rows.values()),lp_exact_scalar_positive=sum('needs_sos' in r for r in rows.values()),lp_exact_tensor_boxes=len(base),selected=tally(roots,base),reduction=1-len(final)/len(l),selected_splits=len(final)-len(roots),method='Reuse Stage 4 donor selection and angular field fitting on the 4666 residual boxes. Regularized LP for all 30 plane coefficients plus five coordinate bounds, 7x7 radii and 129 angles per pair. Sampled constraints only propose, exact radial minima and 25 degree-(4,4) radial Bernstein rows with angular subdivision decide. No cuts across sample roots.',if_all_positive_candidates_were_certified=tally(roots,{p for p,r in rows.items() if 'needs_sos' in r}),lp_data='lp.jsonl'),
        putinar=sdpinfo,additional_radial_split=dict(accepted_boxes=len(read('refined')),remaining_leaves=len(mix(roots,set(read('refined')))),method='Bisect longer radius within individual failed pairs to depth 6. Not costed or used in main projection. See refined.json and refine.log.'),
        kernel=dict(method='Init only. 64-bit zigzag inputs, common integer denominators, 1e-12 radial lower grid, endpoints and stationary points, recomputed field and Gram entries. Pack degree (4,4,5) homogeneous coefficients with Kronecker strides (1,5,25) at radix 2^384. Reject if absolute sum bound reaches 2^383. Add 150 sign guards and inspect the mask. Greedy contiguous angular cover on 1024 bins.',segments=sum(read('integer50')['segments']),cpu_speedup_vs_prior=old['cpu_s_per_leaf']/rate['cpu_s_unit'],size_factor_vs_prior=(old['olean_bytes']/50)/rate['olean_bytes_unit'],cpu_speedup_vs_local_old10=calibrations['old10']['cpu_s_unit']/rate['cpu_s_unit'],size_factor_vs_local_old10=calibrations['old10']['olean_bytes_unit']/rate['olean_bytes_unit'],checked_axioms='integer50Batch.log, #print axioms ok0 only, [propext]',benchmarks=calibrations,notes='packed10 here is an early 512-bit tensor prototype on different Stage 4 leaves under high CPU contention, not prior packed10. compact50 and integer50 use the same boxes and greedy covers.'),
        exact_scan=scan,exact_replay=rec,fallback=dict(status='pass',path=rec['packed_input_failures'][0][0],grid=1000000,benchmark='fallback10.json',included=rec['packed_input_failures'][0][0] in read('fallback10')['paths']),
        full_tree_lean='not_run',soundness_new_checker='not_run',operator_seams='seams.json',
        reproduction=dict(cwd='probes/stage5_li5_sos_probe',python=sys.executable+' -B',versions=dict(python=sys.version.split()[0],clarabel=clarabel.__version__,gmpy2=gmpy2.version(),flint=flint.__version__,numpy=np.__version__,lean='4.34.1'),env=dict(OMP_NUM_THREADS=2,OPENBLAS_NUM_THREADS=2,CRNT_BUILD_SLOTS=8,CRNT_LEAN_THREADS=2,CRNT_LAKE_JOBS=1,CUDA_VISIBLE_DEVICES=''),commands=['optimize.py','sos.py (resume until all 121 candidates processed)','refine.py','kernel.py 1','kernel.py 10','compact.py 50','integer.py 50','other.py assembly outer triangle p1_gram old','scan.py','replay.py','fallback.py','results.py'],queue='scripts/build_queue.sh /usr/bin/time -f "METRICS %e %U %S %M" lean -j2 -DwarningAsError=true -o Batch.olean Batch.lean',affinity='12–15 initially, 36–39 after the first SDP run and early timing. Final benchmark queue CPUs 36,37. TemporaryDirectory under probe only.'))
    (HERE/'results.json').write_text(json.dumps(info,ensure_ascii=False,indent=2)+'\n')
    print(info['verdict'],tot,info['stress'],sens)
if __name__=='__main__':main()
