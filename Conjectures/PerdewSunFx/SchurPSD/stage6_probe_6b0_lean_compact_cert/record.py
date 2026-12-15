"""Collect external cover counts, kernel measurements and explicit conditional projections."""
from collections import Counter
from math import ceil
from fractions import Fraction as F
import json,re,subprocess
from compress import ROOT,W,A,strict,describe
from replay import comparison
from operations import stage5_hermite_ops

C=ROOT.parent/'stage5_track_5c_lean_1100'
D='attempts/Conjectures/W4_IonizationSublinear'
G=1<<30
def get(name):return strict(W/(name+'.json'))
def kbytes(b):return round(b/G,6)
def put(name,obj):
    path=ROOT/name
    path.write_text(json.dumps(obj,allow_nan=False,ensure_ascii=True,indent=2)+'\n')
    strict(path)

def bench(name):
    x=get(name+'.time')
    lines=x.pop('axioms')
    source=(W/(name+'.lean')).read_text()
    x['imports']=re.findall('^import (.+)$',source,re.M)
    x['proof_count']=source.count('by decide +kernel')
    if len(lines)!=x['proof_count'] or not lines or x['imports']!=['Init']:raise ValueError(name)
    x['axioms']=sorted(set(t for l in lines for t in re.findall(r'\[([^]]+)\]',l)))
    x['first_axiom_line']=lines[0]
    x['log']='.work/'+name+'.log'
    x['lean_source']='.work/'+name+'.lean'
    x['all_axiom_lines_agree']=len({line.split("' ",1)[-1] for line in lines})==1
    x['wall_s']=round(x['wall_s'],2)
    if name in ['BenchShard','TightDCT','LooseDCT','UltraDCT','TightHeavy']:
        meta=get(name)
        n=meta['leaves']
        x.update({k:v for k,v in meta.items() if k not in ['panel_indices','name']})
        x.update(leaves_per_s=round(n/x['wall_s'],6),ms_per_leaf=round(1000*x['wall_s']/n,6),
                 olean_bytes_per_leaf=round(x['olean_bytes']/n,6),indices='.work/'+name+'.json')
    return x

def project(tag,n,units=None):
    x=benches[tag]
    units=units or x['leaves']
    files=ceil(n/units)
    byte_count=files*x['olean_bytes']
    return dict(benchmark=tag,units=n,units_per_file=units,files=files,
                ideal_eight_slot_waves=ceil(files/8),ideal_eight_slot_s=round(ceil(files/8)*x['wall_s'],2),
                linear_eight_slot_s=round(n*x['wall_s']/(units*8),2),
                padded_olean_bytes=byte_count,padded_olean_GiB=kbytes(byte_count))

def cxx(name):
    path=W/(name+'.log' if name!='ultra' else name+'.panels')
    with path.open() as f:
        for row in f:
            if row.startswith('PASS covering'):break
        else: raise ValueError(path.name)
    def val(k):return int(re.search(k+' ([0-9]+)',row)[1])
    return dict(exit=0,mode='conservative' if name.endswith('safe') else 'standard',
                file='.work/'+path.name,seconds=round(float(row.split()[-1]),4),
                checked_panels=val('evaluated panels'),accepted_panels=val('accepted panels'),
                attempted_boxes=val('polynomial boxes visited'),accepted_polynomial_leaves=val('accepted polynomial leaves'),
                envelope_leaves=val('absolute-envelope leaves'),total_leaves=val('final compact-cover leaves'),
                tail_slabs=val('radial tail slabs'))

def nodes(n,ng):
    anchors=n*289*ng
    return dict(accepted_panels=n,dct_node_visits=289*n,gaussian_terms_per_visit=ng,
                gaussian_term_visits=anchors,full_3h_core_ms_per_term=round(86400000/anchors,6),
                scalar_anchor_no_reuse_scenario=project('Anchor384',anchors,384))

def dct(name,goal,src,tag):
    z=get(name)
    q=F(describe(z)['upper_exact'])
    price=comparison(q)
    cc=cxx(name)
    data=get(name+'.bern')
    if any(v.get('fail') for v in data) or len(data)!=cc['accepted_panels']:raise ValueError(name)
    n=len(data)
    full=sum(v['full'] for v in data)
    adaptive=sum(v['leaves'] for v in data)
    env=cc['envelope_leaves']
    if sum(v['old'] for v in data)!=cc['accepted_polynomial_leaves']:raise ValueError('DCT totals')
    coeffs=Counter(v['degree'] for v in data)
    info=dict(target_C=goal,source=src,fixture='.work/'+name+'.json',**describe(z),
              observed_note='external continuum + kernel sample; not a Lean exchange theorem',
              target_minus_candidate_0867_cube_scaled=str(2*867**3-1000**3*q**3),
              signed_upper_decimal=price['upper_decimal'],F_x_upper=price['F_x_upper_decimal'],
              under_decimal_target=q<F(goal),gap_to_decimal_target=float(F(goal)-q),
              below_0867=1000**3*q**3<2*867**3,below_Fx_1174=price['cube_sign']==-1,
              E_widths=len(z['p']),Y_rates=len(z['y']),max_single_order=len(z['orders'])-1,
              external_cpp=cc,external_integer=dict(
                accepted_panels=n,failed_panels=0,unchanged_envelope_leaves=env,
                degree16_bernstein_polynomial_leaves=full,degree16_total=full+env,
                adaptive_panels_by_degree=dict(coeffs),adaptive_polynomial_leaves=adaptive,
                adaptive_total=adaptive+env,adaptive_max_depth=max(v['depth'] for v in data),
                adaptive_max_subtree_leaves=max(v['leaves'] for v in data),
                adaptive_operations=get(name+'.ops')),
              kernel_sample=tag,
              ideal_eight_slot_algebraic_only=dict(by_adaptive_leaves=project(tag,adaptive),
                by_panels=project(tag,n,benches[tag]['panels']),
                count_only_original_DCT_proxy=project(tag,cc['total_leaves'])),
              naive_node_replay=nodes(n,len(z['p'])*(len(z['p'])+2)))
    if name=='tight590':
        info['conservative_cpp']=cxx('tight590safe')
        info['pruned_rows']=590
        drop={(i,j) for _,i,j in get('combined')[:590]}
        info['kept_row_indices_zero_based']=[[i,j] for i,block in enumerate(strict(A/'record_cert.json')['blocks'])
                for j in range(len(block['factors'])) if (i,j) not in drop]
    if name=='ultra':
        info['before_repricing']=dict(blocks=65,rows=219,knots=1997,standard_leaves=423743,
             C='1.092336019892921402995850870551595704',source='../stage6_probe_6a0_break_0867/PROBE_6A0_RESULT.json')
    if name!='loose':
        audit=get('audit' if name=='tight590' else 'audit_ultra')
        info['arb192']=dict(gram=audit['gram'],marginal=audit['marginal'],negative_corners=len(audit['corners']['corners']),
                            sign_check='passed',file='.work/'+('audit' if name=='tight590' else 'audit_ultra')+'.json')
    return info

def baseline():
    base=strict(A/'summary.json')
    scenarios={}
    for mode in ['conservative','standard']:
        v=base['coverage'][mode]
        line=v['cover']
        p=int(re.search(r'accepted panels (\d+)',line)[1])
        poly=int(re.search(r'accepted polynomial leaves (\d+)',line)[1])
        scenarios[mode]=dict(polynomial_leaves=poly,envelope_leaves=v['leaf_count']-poly,
            total_leaves=v['leaf_count'],node_cost=nodes(p,168),
            leaf_count_only_TightDCT_proxy=project('TightDCT',v['leaf_count']),
            leaf_count_only_degree6_proxy=project('BenchShard',v['leaf_count']))
    return dict(source='../stage5_track_5a_push/summary.json',C=base['upper_decimal'],
        C_PS_interval=base['C_PS_interval'],gap_C_PS=base['gap_to_CPS'],
        blocks=127,rows=719,knots=1997,pair_degree=12,dct_degree=16,
        subdivision=['degree16_DCT_I','axis_separate_Cauchy_17','affine_secant_profile_subtraction',
                     'Chebyshev_interval_recurrence','endpoint_and_all_interior_knot_floors',
                     'alternating_bisection_max_depth14','failed_panels_split_by_dominant_Cauchy_term'],
        scenarios=scenarios)

def hermite():
    costs=strict(C/'STAGE5_LEAN_COST_CURVE.json')
    old=strict(C/'summary.json')
    keys=['M1IntJetD6R7G1115','M1IntJetD6R7G10999','M1IntD6G10999']
    samples={k:{f:costs['lean'][k][f] for f in ['wall_s','after_slot_acquired_wall_s_integer','theorem_count','axioms']} for k in keys}
    for k,v in zip(keys,[15582096,16188696,3348224]):samples[k]['observed_olean_bytes']=v
    grids={str(d):strict(C/f'cover/1.0999_d{d}.json')['stats'] for d in [4,6,8,10]}
    for v in grids.values():v['leaves_including_direct']=v['subleaves']+v['direct']
    anchor=project('Anchor384',44619,384)
    leaf=project('BenchShard',11903)
    scenarios={}
    for tag in ['VecPairs','VecFour','VecBatch']:
        cen=project(tag,2567,8)
        seconds=round(sum(v['ideal_eight_slot_s'] for v in [cen,anchor,leaf]),2)
        size=sum(v['padded_olean_bytes'] for v in [cen,anchor,leaf])
        scenarios[tag]=dict(center_only=cen,sampled_components_s=seconds,
           plus_legacy_nonshard_proxy_s=round(seconds+costs['gate']['measured_non_shard_prototypes_s'],2),
           sampled_olean_GiB=kbytes(size),remaining_to_2GiB_bytes=2*G-size)
    return dict(target_C='1.100',witness='e40_210s60rk25pad',rank=7,blocks=1,knots=25,
        E_widths=4,gaussian_groups=24,upper_exact=old['target']['cost'],C=float(F(old['target']['cost'])),
        source='../stage5_track_5c_lean_1100/cover/1.0999_d6.json',external_covers=grids,
        degree6_operations=stage5_hermite_ops(),kernel_sample='BenchShard',legacy=dict(
        source='../stage5_track_5c_lean_1100/summary.json',already_init_and_kernel=True,
        centre_terms_per_group=28,groups_per_file=24,rows_per_center=672,
        samples=samples,projection_1115=dict(taylor_panels=2109,eight_slot_waves=264,wall_s_per_center=14.31,
        centers_only_s=3777.84,centers_only_min=62.964),projection_10999_fastest_proxy_s=4593.51,
        projection_10999_same_goal_s=9652.47,non_shard_components_s=costs['gate']['measured_non_shard_prototypes_s'],
        cause=['one_center_per_file','explicit_List_Int_literals','separate_rational_denominators',
        'homogeneous_Horner_per_row','repeated_tail_length_and_Nat_pow','queue_included_in_wall',
        'two_explicit_7x7_matrices_per_leaf_and_dense_inverse_reconstruction']),
        ablation=dict(same_goal_centers=['Jet10999','Split10999','Vec10999'],
            relaxed_goal_centers=['Jet1115','Split1115','Vec1115'],
            scalar='28 padded rows per group; 1 theorem vs 24',
            vector='LCM per group; 28 signed lanes; scatter, homogeneous Horner, two guarded comparisons',
            batch_centers=get('VecFour')['panels'],batch_group_count=192,columns_per_literal={'VecPairs':2,'VecFour':4,'VecBatch':'all'},
            padded_vs_unpadded={k:get(k) for k in ['Jet10999','Jet1115']}),
        eight_slot_components=dict(anchors=anchor,polynomial_leaves=leaf,by_center_encoding=scenarios),
        direct_leaves_unpriced=400,final_theorem='not_run')

def study():
    return dict(requested_ref='t3/w4-ionization-records',requested_head='1a86d3a7',
        requested_Li5_files=0,actual_ref='t3/atomic-ionization-proof',actual_commit='ce5482dc',
        evidence=[D+'/REPORT.md:37-39',D+'/lean/W4Ionization/Unconditional/Li5PureCore.lean',
                  D+'/lean/W4Ionization/Unconditional/Li5Cert/Shard01.lean'],
        original_leaves=107964,checked_mixed_leaves=16088,tensor_leaves=12384,angular_segments=370061,
        subtrees=833,shards=32,proofs=833,leaves_per_shard=[408,567],slots=8,shard_build_s=3179,
        size_MiB=dict(shards=172.13,with_tree_main=176.54,including_core_sound=187.96),
        measured_here=False,per_theorem='checkMixedTreeAt box tree = true',
        core=['Init','noncomputable definitions','64-bit zigzag words in Nat','11-bit consecutive angular cuts',
              'dyadic rational cross multiplication','Kronecker strides 1,5,25','150 lanes of 384 bits',
              'absolute coefficient bound under 2^383','offset and sign mask','separate real soundness and tree gluing'],
        max_bound_bits=362)
if __name__=='__main__':
    names=['BenchShard','TightDCT','TightHeavy','LooseDCT','UltraDCT','Jet1115','Jet10999','Split1115',
           'Split10999','Vec1115','Vec10999','VecBatch','VecPairs','VecFour','Anchor384']
    benches={name:bench(name) for name in names}
    summary=dict(probe='6B-0',recommendation='TIERED-GO',all_density_proved_by_this_probe=False,
        tiers={'1.092437':'GO_compact_integer_prototype_only','1.092351':'GO_compact_integer_prototype_only',
               '1.095':'GO_real_block_DCT_prototype_only','1.100':'GO_first_end_to_end_pilot'},
        full_build_guarantee='unknown',full_kernel_replay='not_run',full_wall_s=None,full_olean_bytes=None,
        toolchain=subprocess.check_output(['lean','--version'],text=True).strip(),base='1d9ba43c',
        budget=dict(wall_s=[7200,10800],olean_GiB=[1,2],per_process_RssAnon_exclusive_GiB=4,slots_assumed=8),
        W4_2=study(),stage5_push=baseline(),stage5_hermite_cert=hermite(),
        result_scope=dict(confirmed='Init integer checks on real samples; external continuum feasibility',
            unresolved='complete unconditional all-density proof and resource compliance',
            preferred_first_pilot='Stage 5 Hermite d=6; four columns/literal; 8 centers/file; 24 vector packets/center',
            next_measurement='one closed real interior tile from Gram data through remainder and both profile floors',
            node_strategy='share bounds over panels; avoid rechecking every exponential at every DCT node',
            risk='unmodified scalar DCT node replay over budget even after polynomial compression'),
        tier_1092437=dct('tight590','1.092437','../stage5_track_5a_push/record_cert.json','TightDCT'),
        tier_1095=dct('loose','1.095','../stage3_track_b2_lean_cert/fine_10_11_trim.json','LooseDCT'),
        tier_1092351=dct('ultra','1.092351','../stage6_probe_6a0_break_0867/candidate.json','UltraDCT'),
        pruning=dict(method='delete lowest peak sampled row scores; retain base Y; weighted chord split and LP price majorant; dyadic slack',
            optima_proved=False,grid_only_108_knots=[dict(dropped=int(n),blocks=int(b),rows=int(r),objective=float(q),
            max_residual=float(e),theta=float(t),u=float(u)) for n,b,r,q,e,t,u in
            (s.split() for s in (W/'combine.log').read_text().splitlines())]),
        samples=benches,measurement=dict(compiler='lake env lean',clock='GNU time -v including Lake, parsing and olean emission',
            RssAnon='peak sampled per lean process via /proc, 10 ms requested sleep, not a kernel high-water mark',
            peak_RssAnon_KiB=max(v['lean_peak_sampled_RssAnon_KiB'] for v in benches.values()),
            peak_gnu_rss_KiB=max(v['gnu_max_rss_KiB'] for v in benches.values()),
            imports=['Init'],axioms=sorted(set(x for v in benches.values() for x in v['axioms'])),
            propext_source='Nat.land',native_execution_for_proofs=False,
            standalone=True,build_slots_tested_as_eight=False,pass_scope='standalone shard compilation'),
        kernel_scope=dict(
            BenchShard=['256 stratified Taylor panels','96-bit signed center coefficients at scale 2^80',
            'eight supplied scaled absolute derivative bounds with integer 7th-order remainder',
            'recursive bisection','both profile floors','49 Bernstein signs via 256-bit guarded lanes'],
            DCT=['degree16 DCT-I intervals supplied externally','degree 2,4,6 truncation',
            'sum of absolute omitted coefficients via 128-bit lane reduction modulo 2^128-1',
            '4 M (dt/(4rt))^17 + 24 M (du/(4ru))^17; integer ceilings',
            'node uncertainty square inequality; coefficient noise supplied',
            'affine profile floors with all interior knots','homogeneous Chebyshev recurrence and guarded Bernstein sign mask'],
            center=['rational polynomial rows from Stage 5 Hermite','common denominator re-encoding external','two-sided scaled width 1'],
            Anchor384=['actual 384 of 44619 distinct reduced Stage 5 Hermite arguments','two directed chains of 40 squarings'],
            not_proved=['soundness of new packed checkers over the reals','Gram-to-polynomial identities',
            'analytic envelopes and mixed derivative majorants','DCT nodes, interpolation identity and coefficient noise',
            'direct cells, envelope cells, tails, tiling and assembly','unconditional all-density or countable-trace bound'],
            tight_additional=['complex phase and Hermitian coefficients','single orders 0..6 and pair orders 0..12',
            'M1MellinAPI.lean has real coefficients and Fin 3','M1ContactBridge.lean hermite_fourier assumes m <= 4']),
        diagnostics=dict(first_combined_row_sort='failed_mixed_list_tuple_then_corrected',
            first_ultra_pipeline='passed',first_tight_bern_read='incomplete_export_then_reran_after_close',
            first_axiom_inspection='unknown_Nat.and_corrected_to_Nat.land'),
        projection=dict(slots=8,formula='ceil(ceil(n/sample_units)/8)*sample_wall_s; padded bytes = ceil(n/sample_units)*sample_olean_bytes',
            assumption='equal full files; no contention; partial final wave charged; no dependency latency',
            limits=['not end-to-end','samples stratified by subtree size; skew and system time vary',
            'standalone files include repeated checker and startup; no full-module linkage',
            'unpruned leaf proxies charge every leaf at a different checker rate, not measured DCT16 costs',
            'node scenario uses scalar Stage 5 Hermite anchors for every Gaussian term, no clipping, reuse or batching across nodes; not a lower bound',
            'phase, Yukawa, Laguerre and basis assembly excluded from node scenario',
            'DCT envelope leaves and Stage 5 Hermite direct cells not covered by polynomial timing',
            'Stage 5 Hermite sampled bytes exclude real modules, analytic derivations and gluing'],
            operation_counts='syntactic arithmetic on successful adaptive leaves; count multiplicative terms before sharing; exclude powers, shifts, masks, parsing, guards, indexing, recursion, common panel setup and analytic nodes',
            adaptive_selection='minimize (d+1)^2*(leaves+1) subject to a bounded search; exact counts for this algorithm only',
            analytic_cost_driver='289 nodes per accepted DCT panel; scalar replay far over budget; reuse or analytic panel generation required'),
        reproducibility=['bash replay.sh offline','bash replay.sh lean','bash replay.sh record'])
    summary['measurement']['forbidden_lean_construct_matches']=sum(
        len(re.findall(r'\b(?:native_decide|ofReduceBool|trustCompiler|sorry|axiom|admit)\b',
            (W/(name+'.lean')).read_text())) for name in names)
    put('PROBE_6B0_RESULT.json',summary)
