"""Assemble machine records from local probe outputs. No build or external access."""
import json
from pathlib import Path
from math import prod
import re
from collections import Counter

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
OUT = HERE / 'probe_5b_results.json'


def read(name):
    return json.loads((HERE / (name+'.json')).read_text())


def stats(modules):
    return dict(module_count=len(modules),lines=sum(m['lines'] for m in modules),
                olean_bytes=sum(m['bytes'] for m in modules),
                wall_s=round(sum(m['wall_s'] for m in modules),3),
                peak_rss_KiB=max(m['max_rss_KiB'] for m in modules),
                peak_rss_GiB=round(max(m['max_rss_KiB'] for m in modules)/2**20,4),
                exits=[m['exit'] for m in modules])


def declarations(name):
    text=(HERE/(name+'.lean')).read_text()
    starts=list(re.finditer(r'^(?:def|abbrev) (\w+)',text,re.M))
    out={}
    for match in starts:
        tail=text[match.start():].splitlines()
        end=next((k for k,l in enumerate(tail[1:],1) if l and not l[0].isspace()),len(tail))
        out[match[1]]=dict(file=name+'.lean',line=text.count('\n',0,match.start())+1,
                           lean='\n'.join(tail[:end]).rstrip())
    return out


def check_types(stdout):
    lines=[]
    for l in stdout.splitlines():
        if not l or l.startswith(('[build_queue]', 'METRIC ', "'")):continue
        if l[0].isspace():
            if lines:lines[-1]+='\n'+l
        else:lines.append(l)
    return {l.split()[0].split('.{')[0]:l for l in lines}


def api():
    rec={}
    for f in ('API','Series'):
        m=read(f)['modules'][0]
        for name,sig in check_types(m['stdout']).items():
            rec[name]=dict(log=f+'.json',exit=m['exit'],lean=sig,
                           origin='RefinedBMV' if name.startswith('RefinedBMV.') else 'Mathlib/Lean')
    return rec


def arith(name):
    rec=read(name)
    return dict(log=name+'.json',**{k:v for k,v in rec.items() if k not in ('version','modules')},
                lean=stats(rec['modules']),checked='Boolean identity on generated numerical data')


def lean_results():
    out=read('signatures')
    stdout=out['modules'][-1]['stdout']
    checks=check_types(stdout)
    axs={k:v.split(', ') for k,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",stdout)}
    decl={}
    for name in ('Interfaces','Spectral','Energy','Quadratic','Walk','WalkBridge','Schur','Unordered'):
        decl.update(declarations(name))
    frozen={}
    for file,names in [('Foundation',('wordProd','wordSum','wordAvg','ConjectureE','compositions',
                                      'kappaKernel','deltaKernel','pathWeight')),
                       ('ArakiLiebThirring',('ConjectureL',))]:
        block=declarations('../lean/'+file)
        for name in names:frozen[name]=block[name]
    return dict(version=out['version'],mathlib='v4.34.1',
        namespace='RefinedBMV.Probe5B',section_variables='variable {d n m : ℕ}',
        scopes=['MatrixOrder','ComplexOrder','Matrix.Norms.L2Operator'],
        frozen_definitions=frozen,definitions=decl,
        target_propositions={t:dict(statement=decl[t]['lean'],status='typechecked_definition_only',
                             top_level_proof='not_run') for t in ('TargetR3','TargetR5')},
        theorem_signatures={k:dict(type=checks[k],axioms=v) for k,v in axs.items()},
        public_theorem_count=len(axs),signature_log='signatures.json',
        axiom_allowlist=['propext','Classical.choice','Quot.sound'],
        observed_axioms=sorted(set(a for v in axs.values() for a in v)),
        api_checks=api(),
        unavailable_as_public=['RefinedBMV.exp_smul_eq_rpow (private)',
              'RefinedBMV.deltaKernel_const (private)','RefinedBMV.sum_compositions_perm (private)'],
        replacements=['Interfaces.localL_of_localE inline CFC calculation',
                      'WalkBridge.flat','Finset.sum_nbij\' + Equiv.sum_comp'],
        norm_scope='Matrix.Norms.L2Operator for K, explicit double sum for HS',
        imports_narrow=(HERE/'Narrow.lean').read_text().split('open Matrix')[0].splitlines())


def compression():
    old=read('../evidence/general_m_frontier_r5/FINDINGS_R5')
    counts=old['counts']
    cont=old['independent_continuum']
    base=counts['fixed_mixed_pivots']+counts['positive_integer_M_coefficients']+cont['integer_mixed_pivots']
    total=base+counts['zero_integer_M_coefficients']
    u=read('uniform_1')
    g=read('grouped')
    r=read('rational')
    rat=read('rational_certificate')
    direct=read('crosscheck')
    p=read('payload')
    recipe=read('recipe')
    mask=g['total']['mask_checks']
    nv=sum(a['positive']+a['zero'] for a in u)
    rows=[]
    for a,b,row in zip(u,g['rows'],recipe['rows'],strict=True):
        nx,ny=a['shape']
        rows.append(dict(**a,chart=row,pivots=nx*ny,mask_checks=b['mask_checks'],
                         grouped_pass=b['status'],grouped_wall_s=b['wall_s'],
                         packed_source_bytes=p['rows'][a['name']]['packed_bytes']))
    raw=arith('affine_12')
    compact=arith('compact_12')
    compact['updates']=compact['rates']*(compact['rates']-1)//2
    compact['update_count_method']='triangular sweep, rates*(rates-1)/2'
    packed=[arith(f'packed_{n}') for n in (1,2,3)]
    return dict(original=dict(source='../evidence/general_m_frontier_r5/FINDINGS_R5.json',
            **counts,continuum_integer_pivots=cont['integer_mixed_pivots'],continuum_charts=len(cont['rows']),
            quoted_mixed_units=base,all_entries_including_affine_zero=total,
            original_wall_s=old['elapsed_seconds'],replayed_original_full_backend=False),
        algebra=dict(audit=r['audit'],basis_order=['01','02','12'],degree_p=5,
            variables=['p_ij=norm(B_ij)^2','z_i=Re(B_ii)','tau=Re(B01*B12*B20)'],
            formulas=['D/4=z^T M z+2 tau v^T z+c','p=p01*p02*p12','tau^2<=p',
              'P=c*det(M)-p*v^T*adj(M)*v','det([[2M,2v],[2p*v^T,2c]])=16P'],
            definitions=['slots','edge','tri','edgeM','crossV','edgeC','edgeProd','quad','quintic','StrictAlgebra'],
            domain='a_i>0 pairwise distinct, B Hermitian, nonzero off-diagonals',
            strict_schur_condition='M.PosDef',necessity_for_all_z_tau='schur_iff',
            implication='StrictAlgebra n -> E4 n ∧ ConjectureE 3 n 4 ∧ ConjectureL 3 n 4',
            gain='g_ij=(1-(r_i/r_j)^4)*r_j^(2*n), q_ij=g_ij*p_ij, roots=(1,x,x*y)',
            raw_zero_exponent='12 boundary coefficients via PSD edge matrices and Cauchy-Binet',
            nine_rows='sufficient',chart_coefficients='integer multiples of comparisons in gain coordinates',
            recipe='recipe.json',crosscheck_orders=[x['n'] for x in direct['rows'][0]['orders']],
            crosscheck_identities=direct['identities'],
            crosscheck_total_residual_terms=sum(q['residual_terms'] for x in direct['rows'] for q in x['orders']),
            crosscheck_log='crosscheck.json'),
        rational_sos=dict(log='rational.json',certificate='rational_certificate.json',
            certificate_bytes_including_donors=r['certificate_bytes'],versions=r['versions'],
            domain='n=1, all nine finite rows, x=1+X^2, y=1+Y^2',
            proposal='CLARABEL scaled homogeneous Gram slices, floor(1024*f)/1024',
            exact_validation='rational LDL and anti-diagonal equality',
            solver_status=dict(Counter(o['solver'] for o in rat['rounded'].values())),
            **r['rounded_SOS_n1'],per_row={k:{p:v for p,v in o.items() if p!='dyadic_transfers'}
                 for k,o in rat['rounded'].items()},
            all_n_hundreds_of_terms='not_established',global_Putinar_or_Reznick='not_run'),
        bernstein=dict(finite_transform='U=x-1=t/(1-t), V=y-1=w/(1-w), clear (1-t)^dx (1-w)^dy',
            finite_rule='control(i,j)=c_ij/(choose(dx,i)*choose(dy,j))',
            finite=[dict(n=o['n'],nonzero=o['nonzero'],slots=o['dense_slots'],
                    rows=len(o['records']),passed_initial_boxes=sum(t['initial_box_certified'] for t in o['records']),
                    negative=sum(t['negative'] for t in o['records'])) for o in r['orders']],
            finite_coverage='listed n only, one square per row, same square shared by all nine',
            adaptive_donor_intervals=r['donor_leaves'],donor_charts=rat['donors'],
            donor_domain='t=U/(U+V), zero pair by homogeneity',
            all_n_spectral_box_count=None,continuum_spectral_box_count=None,
            uniform_parameter_transform='M=z/(1-z), (1-z)^D p(M) has Bernstein controls c_i/choose(D,i)',
            uniform_parameter_intervals_per_pivot=1,
            uniform_parameter_scope='deduced from exact coefficients after analytic elimination of both log gaps'),
        hybrid=dict(logs=['uniform_1.json','grouped.json','payload.json','affine_edge.json'],
            method='unordered affine Newton annihilation in both log gaps + rational donor squares',
            finite_n_min=1,parameter='M=n-1',fixed_prefix_rows=0,affine_rows=len(u),
            log_gap_domain='s,t>=0 with x=exp(s), y=exp(t), clear denominators in strict interior',
            rates='lambda_i=a_i*(1+M)+p_i, mu_j=b_j*(1+M)+q_j',
            pivot='sum_ij c_ij(M) prod_{h<k}(lambda_i-lambda_h) prod_{h<l}(mu_j-mu_h)',
            backwards='F_next=(d/ds-lambda)F, (exp(-lambda*s)*F)\'=exp(-lambda*s)*F_next',
            strict_rate_order_required=False,coincidences_allowed=True,
            amplitude_radix_bits=256,degree_cap='12+k+l',
            delta_l1='abs(a_i-a_h)+abs(a_i+p_i-a_h-p_h)',
            height='H=sum_ij norm1(c_ij) * max(1,maxDx)^(nx-1) * max(1,maxDy)^(ny-1)',
            sign_condition='2^bits>2H, packed value>=0, no top bit set in any lane; first negative digit would set one',
            mixed_pivots=sum(prod(o['shape']) for o in u),nonzero_mixed_pivots=sum(o['nonzero_pivots'] for o in u),
            positive=sum(o['positive'] for o in u),zero=sum(o['zero'] for o in u),
            negative=0 if all(o['status']=='passed' for o in u) else None,affine_coefficient_slots=nv,
            rows=rows,wall_s_sum=round(sum(o['wall_s'] for o in u),3),
            largest_child_rss_KiB=max(o['cumulative_max_child_rss_KiB'] for o in u),
            timing_scope='sum of row timers, excludes compiler setup; memory is largest child, not aggregate',
            group_width=8,grouped=g['total'],grouped_largest_child_rss_KiB=max(o['cumulative_max_child_rss_KiB'] for o in g['rows']),
            quoted_units_per_mask=round(base/mask,4),affine_slots_per_mask=round(nv/mask,4),
            all_entries_ratio=round(total/nv,5),grouped_time_over_ungrouped=round(g['total']['wall_s']/sum(o['wall_s'] for o in u),4),
            mask_ratio_is_speedup=False,mask_ratio_is_math_term_reduction=False,
            payload=p,recipe_scope='generation inputs, not self-proving',full_lean_checker='not_run',
            independent_continuum_replay='not_run',continuum_via_finite_limit='proposed'),
        lean_arithmetic=dict(finite=packed,edge=arith('affine_edge'),raw_column=raw,compact_column=compact,
            olean_size_ratio=round(raw['lean']['olean_bytes']/compact['lean']['olean_bytes'],4),
            projection_input='311, zero-based y index 12, Python supplies projected amplitudes',
            numerical_proofs='by decide +kernel',source_to_check_soundness='not_run',
            kernel_term_scope='one theorem per numerical sample, no complete affine proof term count'))


def architecture(comp):
    measured={m['name']:m for m in read('signatures')['modules']}
    nodes=[]
    def add(target,name,deps,goal,lines=None,MB=None,rss=None,wall=None,count=1):
        measured_here=lines is None
        if measured_here:
            q=measured[name]
            lines,MB,rss,wall=q['lines'],q['bytes']/1e6,q['max_rss_KiB']/2**20,q['wall_s']
        nodes.append(dict(name=name,target=target,depends_on=deps.split(),purpose=goal,
            status='measured_probe' if measured_here else 'estimated',
            module_count=count,lines=lines,olean_MB=round(MB,6),peak_rss_GiB=round(rss,4),serial_s=wall))

    add('shared','Foundation','','frozen declarations, temporary narrow header')
    add('shared','ArakiLiebThirring','Foundation','frozen ALT, ConjectureL')
    add('shared','Interfaces','ArakiLiebThirring','targets and conditional E/L wrappers')
    add('shared','CompositionMoments','Foundation','sum of products of binomial coefficients',650,4,4.2,70)
    add('shared','WordSeries','Foundation CompositionMoments','absolutely convergent trace word expansion',950,6,4.6,100)
    add('shared','ContinuumLimit','WordSeries Interfaces','dominated passage and m-th derivative',900,5.5,4.6,95)

    add('R3','Spectral','','operator norm and spectral diameter')
    add('R3','Energy','Interfaces','commutation iff zero energy and strict prefactor')
    add('R3','Quadratic','','signed Dm endpoint estimate')
    add('R3','QuadraticTrace','CompositionMoments WordSeries Energy Quadratic','covariance trace to energy',950,6,4.4,100)
    add('R3','WordSwaps','Foundation','two marked commutators after reversal',650,4,4.3,70)
    add('R3','HilbertSchmidt','Energy','two HS factors, remaining L2 operators',750,4.5,4.4,80)
    add('R3','DyadicShells','HilbertSchmidt Spectral','finite shell decomposition, weighted overlap',850,5,4.5,90)
    add('R3','FirstExit','DyadicShells WordSwaps','disjoint arcs and exit costs',1300,8,4.9,155)
    add('R3','MarkedTrace','FirstExit','sum over anchors and alternatives',650,4,4.7,75)
    add('R3','TailBound','MarkedTrace WordSeries','k^7 majorant and radius',600,3.5,4.4,70)
    add('R3','LocalTheorem','QuadraticTrace TailBound ContinuumLimit','restore exp(c), LocalBound and LocalC',600,3.5,4.7,75)

    add('R5','Schur','','positive definite completion of squares')
    add('R5','Walk','Schur','Hermitian 81-cycle identity')
    add('R5','WalkBridge','Walk Interfaces','strict algebra to all PSD spectra by continuity')
    add('R5','Unordered','','backward positivity and rational donor squares')
    add('R5','PoleExpansion','Foundation','confluent divided differences for multiplicities at most three',1100,7,4.7,120)
    add('R5','NewtonTensor','Unordered','mixed chain construction, repeated rates, both variables',850,5.5,4.5,95)
    add('R5','RadixSoundness','','signed coefficient bound, no carries, projection and sign mask',1200,7,4.7,140)
    add('R5','IntegerSweep','','Std-only packed arithmetic and bounded batches',550,2.5,1.9,30)
    add('R5','SweepCorrectness','IntegerSweep RadixSoundness NewtonTensor','integer recurrence implies mixed positivity',1050,6.5,4.9,125)
    add('R5','BinaryEdge','PoleExpansion SweepCorrectness','W1>0 and 4 W1 W3-W2^2>0',650,4,4.6,90)
    add('R5','BorderPolynomial','Walk BinaryEdge','16P expansion and 12 boundary coefficients',1000,7,4.9,125)
    add('R5','SourceIdentity','PoleExpansion BorderPolynomial RadixSoundness','exact agreement of recipe with sparse source',1050,7,4.9,130)
    add('R5','AffineSource','IntegerSweep','one packed unprojected amplitude module per row',2400,24,3.3,240,9)
    updates=comp['hybrid']['grouped']['x_updates']+comp['hybrid']['grouped']['y_updates']
    raw=comp['lean_arithmetic']['raw_column']
    compact=comp['lean_arithmetic']['compact_column']
    extrapolated=[round(s['lean']['wall_s']*updates/s['updates']) for s in (raw,compact)]
    add('R5','AffineReplay','AffineSource IntegerSweep','nine row families, four files per family with internal tiles',
        3600,18,5.5,extrapolated[1],36)
    add('R5','QuinticNonneg','SourceIdentity AffineReplay SweepCorrectness Unordered BinaryEdge',
        'three donor comparisons, permutation/scale invariance and StrictAlgebra',950,6,4.7,120)
    add('R5','QuarticTheorem','QuinticNonneg WalkBridge ContinuumLimit','E4, frozen E/L and C4',320,2,4.4,45)
    totals={}
    for key in ('shared','R3','R5','combined'):
        sub=[m for m in nodes if m['target'] in (key,'shared') or key=='combined']
        t={k:round(sum(q[k] for q in sub),6) for k in ('module_count','lines','olean_MB','serial_s')}
        t['peak_rss_GiB']=max(m['peak_rss_GiB'] for m in sub)
        t['serial_h']=round(t['serial_s']/3600,3)
        totals[key]=t
    return dict(nodes=nodes,totals_including_shared_once=totals,
        budget=dict(olean_MB_exclusive=200,peak_rss_GiB_exclusive=6,release_compliance='not_verified',
                    fast_clean_build='not_established'),
        assumptions=dict(storage='one copy of project oleans, excluding installed Lean/Std/Mathlib and transient build files',
            MB_bytes=1000000,GiB_bytes=1073741824,execution='serial build, one Lean process, one worker, warm dependencies',
            import_variant='temporary replacement of Foundation import Mathlib only, no baseline edits',
            source_data='6.63 MB binary payload + compilation overhead, decode per row, no persisted projected columns',
            unit_costs='provisional 5–7 kB/line for proof modules, approximately 0.1 s/line plus imports; data modules separate',
            replay='blockwise regeneration with exact proof dependencies, no repeated full prefixes or expanded lists of literals',
            peak='planning envelope based on narrow imports plus bounded live tile memory, no full-size measurement',
            count_scope='each node is one module unless module_count>1; figures aggregate all modules of that node'),
        sensitivity=dict(sweep_updates=updates,sample_updates=compact['updates'],sample_y_index=compact['l'],
            projected_x_only_s=[round(x['lean']['wall_s']*comp['hybrid']['grouped']['x_updates']/x['updates'])
                                for x in (raw,compact)],
            projected_xy_s=extrapolated,model='sample wall_s * (x_updates+y_updates) / sample_updates',
            uncertainty=['one projected column only','per-column imports and decoding included',
                         'higher-order columns have larger operands','tiling may repeat work','full kernel time unknown'],
            materializing_every_projected_column_at_sample_size_MB=round(
                sum(r['shape'][1] for r in comp['hybrid']['rows'])*compact['lean']['olean_bytes']/1e6,3)),
        next_measurement=dict(row='122+3/2*032',shape=[139,221],bits=2368,
            requirements=['derive projected amplitudes from source inside Lean','trial late-column tiles',
                          'measure peak RSS, serialized bytes and time','prove coefficient mask semantics before scaling']))


def assemble():
    lean=lean_results()
    comp=compression()
    r3=read('r3_replay')
    def build(name):
        data=read(name)['modules']
        return dict(log=name+'.json',**stats(data),
                    modules=[{k:v for k,v in m.items() if k!='stdout'} for m in data])
    return dict(track='5B',baseline='5fca0b3c',record_type='formalization_feasibility_probe',
        status=dict(R3='partial',R5='partial',Tier_A=False,all_n_integer_replay='passed',
                    full_Lean_build='not_run',full_Lean_axiom_audit='not_run'),
        lean=lean,compression=comp,module_graph=architecture(comp),
        builds={name:build(name) for name in ['API','Interfaces','narrow_probe','bridge_probe','signatures']},
        R3=dict(source=['../evidence/general_m_frontier_r3/local_operator.py','../evidence/general_m_frontier_r3/FINDINGS_R3.json'],
            audit_py_scope='quartic trace/Schur comparison',local_theorem_py_present=(BASE.parents[0]/'evidence/general_m_frontier_r3/local_theorem.py').exists(),
            replay={k:v for k,v in r3.items() if k!='rows'},replay_log='r3_replay.json',
            finite='A.PosDef, H=n*CFC.log A, n>=1',continuum='H.IsHermitian',
            parity={'odd':'B.PosSemidef','even':'B.IsHermitian'},m_min=3,
            local_restriction='diam(spectrum Real H)<=2*radius(m), d arbitrary including 0',
            radius='1/(559872*4^(m-2)*m^2*(m^2-1))',lower='exp(c)*r^2*S/(8*m*(m+1))',
            covariance='f*(m*I-J)/(m^2*(m+1)), f=1+m/n finite, f=1 continuum',
            quadratic='f*sum_ij norm(K_ij)^2*Dm(b_i,b_j)/(2*m*(m+1)) >= S/(4*m*(m+1))',
            zero_radius='H=cI, choose K=0; H commutes with B even if a different K is used',
            odd_signed_extension=False,local_implies_frozen_global_E_or_L=False,
            steps_unproved=['composition factorial moments and double insertion identity',
                  'mk adjacent swaps, reversal (m-1)(k-1), two marked commutators',
                  'finite dyadic shell max in [R,2R), first anchor, two disjoint arcs, first exit at R*(1-t/(2*k))',
                  'E_R^2=sum |Cij|^2 restricted to max in [R/2,2R), charged K HS <= (2*k/R)*E_R',
                  'two HS factors <=8*k*E_R per arc including uncharged mark, remaining factors in operator norm',
                  'sum_R R^(m-2)*E_R^2 <= 3*2^(m-2)*S, marked trace <=192*4^(m-2)*k^5*S',
                  'real word difference <=96*4^(m-2)*m*(m-1)*k^7*S',
                  'sum_{k>=3} k^7*r^(k-2)/k! <=729*r for 0<=r<=1/4, restore exp(c)']),
        R5=dict(source='../evidence/general_m_frontier_r5/verify_d3_quartic_zero_gap.py',
            conditional_result='RefinedBMV.Probe5B.frozen_of_strict',
            steps_unproved=['binary block to M.PosDef','sorted roots, positive gains, 16P expansion',
                'determinant to nine rows and exact source reconstruction','2D Newton recursion and packed sign correctness',
                'complete kernel arithmetic replay and assembly','C4 limit']),
        shared_continuum=dict(status='proposed',n_limit='A_n=exp(H/n), B fixed, m>=1',
            composition='c uniform weak composition of n into m parts; |a|=k',
            identity='E prod_j choose(c_j,a_j)=choose(n+m-1,k+m-1)/choose(n+m-1,m-1)',
            weight_limit='multinomial(k,a)*E prod_j (c_j/n)^a_j -> 1/choose(k+m-1,m-1)',
            coefficient='iteratedDeriv m (fun t : Real => Re Tr exp(H+tB)) 0 = sum_k Re(wordAvg k m H B)/k!',
            majorant='d*norm(B)^m*norm(H)^k/k! in L2 operator norm',
            balanced='((exp(H/m)*B)^m).trace.re independent of n',
            apis='Series.json',needed=['exchange absolutely summable series','Tannery','Taylor coefficient to derivative']),
        reproduction=dict(cwd='directory containing this JSON',python='math-cert-venv Python -B',
            env=dict(OMP_NUM_THREADS=1,OPENBLAS_NUM_THREADS=1,MKL_NUM_THREADS=1,PYTHONDONTWRITEBYTECODE=1),
            lean_runner='lean_probe.py via lake env',
            lean_output='temporary directory under .lake, removed on exit',
            python_arguments_in_order=['../evidence/general_m_frontier_r3/local_operator.py','uniform.py 1','grouped.py',
                'rational.py','crosscheck.py','payload.py','packed_probe.py 1 2 3','affine_probe.py edge 12',
                'compact_column.py 12','lean_probe.py API.lean','lean_probe.py Interfaces.lean',
                'lean_probe.py Narrow.lean','lean_probe.py Series.lean','lean_probe.py Spectral.lean',
                'narrow_probe.py','bridge_probe.py','signature_probe.py','collect_results.py'],
            logs='JSON files in this directory, relative paths only'))


if __name__=='__main__':
    report=assemble()
    OUT.write_text(json.dumps(report,indent=2,ensure_ascii=False,allow_nan=False)+'\n')
    print('signature_count',report['lean']['public_theorem_count'])
    print('module_budget',report['module_graph']['totals_including_shared_once'])
    print('output',OUT.name,OUT.stat().st_size)
