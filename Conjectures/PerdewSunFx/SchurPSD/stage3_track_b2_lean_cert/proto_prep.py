"""CPU-only B2-0 helper. Run via ./scripts/build_queue.sh python3 -B.

From the repo root: emit (refresh the Lean data block), scan, count (save
stdout to .work/count.log), compact (save stdout to .work/compact.log),
bench startup single direct ten full, report. Keep the independent GNU time
anchor in .work/anchor.log. Only the counter and scan use the C++ source.
"""
from pathlib import Path
from fractions import Fraction as F
import json, math, subprocess, sys, os, re
here=Path(__file__).resolve().parent
work=here/'.work'
work.mkdir(exist_ok=True)
src=here.parent/'m1_cert_10938'
cert=json.loads((src/'m1_mellin_certificate.json').read_text())
def protocol(d):
    def rat(x):
        v=F(x)
        return f'{v.numerator} {v.denominator}'
    yield f"{len(d['p'])} {len(d['y'])} {len(d['knots'])} {len(d['blocks'])}"
    yield rat(d['alpha'])
    for k in ('p','y','knots','h'):
        yield ' '.join(map(rat,d[k]))
    for b in d['blocks']:
        yield f"{b['kind']} {b['mod'][:3] if b['mod']!='base' else 'base'} {len(b['factors'])} {rat(b['parameter'])}"
        for r in b['factors']:yield ' '.join(map(rat,r))
def build():
    code=(src/'verify_m1_mellin.cpp').read_text().replace('th<6','th<2').replace('threads 6','threads 2')
    code=code.replace('negative_direct_tail();','''negative_direct_tail();
        if (std::getenv("PROBE")) {
          for(double t : {1.,.999,.72,.71,.7,.5,.1}){
            Radial r{I(t)};
            for(double u : {16.,.5,.525,.55,.8,.825,.85}){
             I v=r.eval(u),rhs=hpoint(u)+power(t,6)*hpoint(t*u);
             std::cout<<t<<" "<<u<<" "<<v.hi<<" "<<rhs.lo<<" "<<(v-rhs).hi<<"\\n";
            }
          }
          return 0;
        }
    ''')
    subprocess.run(['g++','-x','c++','-std=c++17','-O3','-frounding-math','-ffp-contract=off','-pthread','-o',work/'counter','-'],input=code,text=True,check=True,env=dict(os.environ,TMPDIR=str(work)))
def run(d,probe=False):
    return subprocess.run([work/'counter'],input='\n'.join(protocol(d))+'\n',text=True,capture_output=True,env=dict(os.environ,**({'PROBE':'1'} if probe else {})),timeout=55)
if __name__=='__main__' and sys.argv[1]=='count':
    build()
    print(run(cert,True).stdout,flush=True)
    v=run(cert)
    print(v.stdout,v.stderr)
def compact():
    # On a subsequence of knots raise endpoints of each chord to dominate all omitted vertices.
    k,h=([F(x) for x in cert[key]] for key in ('knots','h'))
    idx=[0]
    while idx[-1]<len(h)-1:
        a=idx[-1]
        if a+1==len(h)-1:
            idx.append(a+1)
            break
        for b in range(a+2,len(h)):
            if k[b]-k[a]>max(F(1,100),k[a]/8) and k[a]<2 or any(h[j]>max(h[a],F(1,2**24))+(max(h[b],F(1,2**24))-max(h[a],F(1,2**24)))*(k[j]-k[a])/(k[b]-k[a]) for j in range(a+1,b)) or k[b]>64:
                break
        idx.append(b-1)
    return dict(cert,knots=[str(k[i]) for i in idx],h=[str(max(h[i],F(1,2**24))) if i<len(h)-1 else '0/1' for i in idx])
def objective(d):
    k,h=([F(x) for x in d[key]] for key in ('knots','h'))
    I=sum((b-a)*((2*a+b)*c+(a+2*b)*e)/6 for a,b,c,e in zip(k,k[1:],h,h[1:]))
    return F(d['alpha'])+F(d['c0'])+4*F('3.141592653589794')*I
if __name__=='__main__' and sys.argv[1]=='compact':
    d=compact()
    print(len(d['h']),float(objective(d)),flush=True)
    v=run(d)
    print(v.stdout,v.stderr)
if __name__=='__main__' and sys.argv[1]=='scan':
    code=(src/'verify_m1_mellin.cpp').read_text().split('int main()')[0]+'''
int main(){
 rounding();read(); double best=-1;
 for(int i=700;i<=720;i++){
   double t=i/1000.; Radial r{I(t)};
   for(int j=3000;j<=8500;j++){
     double u=j/10000.;
     I v=r.eval(u),rhs=hpoint(u)+power(t,6)*hpoint(t*u);
     if(v.lo>1e-6 && (v-rhs).hi>best){best=(v-rhs).hi;std::cout<<std::setprecision(14)<<i<<" "<<j<<" "<<v.hi<<" "<<rhs.lo<<" "<<best<<"\\n";}
   }
 }
}'''
    subprocess.run(['g++','-x','c++','-std=c++17','-O3','-frounding-math','-ffp-contract=off','-pthread','-o',work/'scan','-'],input=code,text=True,check=True,env=dict(os.environ,TMPDIR=str(work)))
    print(subprocess.run([work/'scan'],input='\n'.join(protocol(cert))+'\n',text=True,capture_output=True,check=True).stdout.splitlines()[-1])
def fx(x,q=160):
    a=F(x)*2**q
    assert a.denominator==1
    return int(a)
def emit():
    for key in ("knots","h"):
        yield "def "+key+" (i : Nat) := digit 0x"+format(sum(fx(x)<<(320*i) for i,x in enumerate(cert[key])),"x")+" i"
    yield "def c0 : Nat := "+str(fx(cert["c0"]))
    yield "def alpha : Nat := "+str(fx(cert['alpha']))
    for k,name in [('p','p'),('y','ys')]:
        yield 'def '+name+' (i : Nat) := digit 0x'+format(sum(fx(x)<<(320*i) for i,x in enumerate(cert[k])),'x')+' i'
    for i,b in enumerate(cert['blocks']):
        n=len(b['factors'][0])
        rows=[sum((fx(x,39)+2**44)<<(320*j) for j,x in enumerate(r)) for r in b['factors']]
        yield 'def '+('e'+str(i) if i<6 else 'ym')+' : Nat := gram '+str(n)+' [\n'+',\n'.join('0x'+format(v,'x') for v in rows)+']'
if __name__=='__main__' and sys.argv[1]=='emit':
    path=here/'M1MellinProto.lean'
    x=path.read_text()
    path.write_text(x.split('-- BEGIN DATA')[0]+'-- BEGIN DATA\n'+'\n'.join(emit())+'\n-- END DATA'+x.split('-- END DATA')[1])
def bench(name):
    s=(here/'M1MellinProto.lean').read_text()
    path=here/'M1MellinProto.lean'
    if name!='full':
        path=work/(name+'.lean')
        q=s.split('-- BENCH')[0]
        if name!='startup':
            q+='theorem binding : batchOK '+str({'single':1,'ten':10,'direct':1}[name])+' = true := by decide +kernel\n'
            if name=='direct':q=q.replace('batchOK 1 = true','directOK 0 = true')
        path.write_text(q+'end MellinProto\n')
    cmd=['/usr/bin/time','-v','-o',str(work/(name+'.time')),'lake','env','lean','-DwarningAsError=true','-o',str(work/(name+'.olean')),str(path)]
    with (work/(name+'.log')).open('w') as out:
        p=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT,env=dict(os.environ,LC_ALL='C'))
    print(name,p.returncode,(work/(name+'.log')).read_text()[:420],flush=True)
    print('\n'.join(x for x in (work/(name+'.time')).read_text().splitlines() if 'Elapsed' in x or 'resident set' in x),flush=True)
    return p.returncode
if __name__=='__main__' and sys.argv[1]=='bench':
    for name in sys.argv[2:]:
        if bench(name):sys.exit(1)

def read_timing(name):

    path=work/(name+('.log' if name=='anchor' else '.time'))
    raw=path.read_text()
    def find(pattern): return re.search(pattern,raw).group(1)
    clock=find(r'Elapsed .*?: (\S+)')
    seconds=sum(float(x)*60**i for i,x in enumerate(reversed(clock.split(':'))))
    return dict(elapsed=clock,wall_s=round(seconds,2),rss_KiB=int(find(r'Maximum resident set size \(kbytes\): (\d+)')),
                user_s=float(find(r'User time \(seconds\): (\S+)')),system_s=float(find(r'System time \(seconds\): (\S+)')),
                exit=int(find(r'Exit status: (\d+)')),command=find(r'Command being timed: "(.*)"'))

def report():
    names=['anchor','startup','direct','single','ten','full']
    timings={k:read_timing(k) for k in names}
    if any(v['exit'] for v in timings.values()): raise ValueError(timings)
    timings['anchor'].update(queue_included=True,queue_script_wall_s=int(re.search(r"wall=(\d+)s",(work/"anchor.log").read_text()).group(1)))
    for k in names[1:]:timings[k]['queue_included']=False
    slope=round((timings['ten']['wall_s']-timings['single']['wall_s'])/9,5)
    intercept=round(timings['single']['wall_s']-slope,5)
    tiers={}
    for name,d,log,target in [('tier1',compact(),'compact',F('1.10')),('tier2',cert,'count',F('1.093741'))]:
        from re import search
        summary=next(l for l in (work/(log+'.log')).read_text().splitlines() if 'PASS covering' in l)
        counts={s.replace(' ','_'):int(search(s+r' (\d+)',summary).group(1)) for s in
                ('theta slabs','initial radial panels','radial tail slabs','greatest cutoff','evaluated panels',
                 'accepted panels','polynomial boxes visited','accepted polynomial leaves','absolute-envelope leaves','final compact-cover leaves')}
        C=objective(d)
        p,y=len(d['p']),len(d['y'])
        panels=counts['accepted_panels']
        terms=dict(gaussian_groups=2*p+p*p,gaussian_coefficients=6*p+5*p*p,
                   yukawa_contacts=2*y,yukawa_pairs=y*y,yukawa_collapsed_rates=2*y,
                   raw_gram_upper_entries_including_contact=sum((len(b['factors'][0])+1)*len(b['factors'][0])//2 for b in d['blocks']))
        def scenario(grid):
            nodes=panels*grid
            # Use a measured batch, no synthetic scaling of RSS. Each shard
            # covers at most 250 node evaluations; the last shard is charged in full.
            batch=10 if timings['ten']['rss_KiB']<5*1024**2 and timings['ten']['wall_s']<300 else 1
            key='ten' if batch==10 else 'single'
            size=25*batch if grid==25 else 5*(4*batch+1)
            shards=math.ceil(nodes/size)
            t=timings[key]['wall_s']
            peak=timings[key]['rss_KiB']
            return dict(nodes_per_panel=grid,accepted_nodes=nodes,gaussian_group_visits=nodes*terms['gaussian_groups'],
                        uncollapsed_yukawa_pair_visits=nodes*y*y,shards=shards,nodes_per_shard=size,shared_boundary_discount=(grid==25),
                        wall_s_per_shard=t,peak_KiB_per_shard=peak,two_slots_peak_sum_KiB=2*peak,
                        ideal_two_slot_wall_s=round(math.ceil(shards/2)*t,2),
                        ideal_two_slot_hours=round(math.ceil(shards/2)*t/3600,3))
        tiers[name]=dict(knots=len(d['h']),widths=p,decays=y,ranks_by_block=[len(b['factors']) for b in d['blocks']],
                         objective_upper_fraction=str(C),objective_upper_float=float(C),target=float(target),below_target=C<target,
                         counts=counts,terms=terms,tensor_4_4_scenario=scenario(25),reference_node_volume_scenario=scenario(289),
                         verifier_summary=summary)
    output=dict(scope='Step B2-0 only',toolchain='Lean 4.34.1',slots=2,jobs=2,lean_threads=2,
                evidence='decide +kernel for finite Nat calculations; no real-analysis bridge or full Lean cover',
                times=timings,marginal_wall_s_per_panel=slope,fitted_intercept_s=intercept,
                cases=dict(large=dict(t=1,u=16,z=102400,V_open=[-22.304342791,-22.304342790],cutoff=128),
                  equal=dict(t=[.999,1],u=[.5,.55],transform='x=(1-t)/(1+t), v=u/(1+x), W=V/t^3',degrees_in_x_squared_v=[3,19],
                    nodes=80,phi_degree=16,W_upper=0.000029,rhs_lower=0.000030),
                  tail=dict(theta='(0, 2^-33]',radial_split=64,compact_normalization='V/t^2',outer_normalization='V/(u*t^3)'),
                  active=dict(t0=.7,u0=.6718,cpp_V_upper=2.6924759618687e-5,cpp_rhs_lower=3.6277805218999e-5,
                    cpp_residual_upper=-9.3530456003114e-6,scan='max upper residual with V_lo>1e-6 on t=700..720/1000, u=3000..8500/10000',
                    direct_side='4e-24',direct='termwise Cauchy radius around slab-collapsed point',
                    polynomial_side='4e-9',polynomial='tensor Lagrange to Bernstein (4,4), 25 nodes, explicit Cauchy remainder',
                    batch='10 adjacent u boxes on the same t slab, 250 node visits and 205 distinct nodes, direct subbox plus containing polynomial each')),
                tiers=tiers,limitations=[
                   'Tier 1 compresses h only. Both candidates retain 56 factors. Counts from the C++ reference with two workers.',
                   'The JSON contains no cover tree. The active boxes are local subpanels; the kernel did not check all reference panels.',
                   'Analytic envelope, directed-error budget and Cauchy/interpolation identities require later proofs over the reals.',
                   '25-node scenario assumes equal panel count despite different degree. 289-node scenario prices node volume only, using 205 distinct nodes per measured batch.',
                   'No queue wait, DCT, splitting, polynomial leaf checks, aggregation, full analytic bridge or parallel contention in projections.',
                   'Do not budget a 5–30 minute full build from these measurements.'
                ])
    (here/'PROTO_B2_0_BENCHMARK.json').write_text(json.dumps(output,indent=2,ensure_ascii=False)+'\n')
    lines=['Step B2-0 | Lean 4.34.1 | CRNT_BUILD_SLOTS=2 CRNT_LAKE_JOBS=2 CRNT_LEAN_THREADS=2',
           'anchor includes shared queue wait; all other clocks are inside build_queue.sh',
           'case        wall(s)    RSS(KiB)    exit']
    lines.extend(f"{k:10} {t['wall_s']:8.2f} {t['rss_KiB']:11d} {t['exit']:7d}" for k,t in timings.items())
    lines.extend([f'wall slope (ten-single)/9 = {slope} s/panel, fitted intercept = {intercept} s',
                  'startup = identical definitions without proofs; single/ten = active direct + degree (4,4)',
                  'full = source, large, equalPanel, tiny, binding',
                  *[k+' '+json.dumps(v,ensure_ascii=False) for k,v in output['cases'].items()]])
    for k,v in tiers.items():
        lines.extend([f"{k} | C <= {v['objective_upper_float']:.15g} | {v['knots']} knots | 56 factors",v['verifier_summary']])
        for key in ('tensor_4_4_scenario','reference_node_volume_scenario'):
            a=v[key]
            lines.append(f"{key} | {a['shards']} shards x {a['wall_s_per_shard']} s, {a['peak_KiB_per_shard']} KiB/shard | ideal 2-slot {a['ideal_two_slot_hours']} h")
    lines.extend(output['limitations'])
    lines.append('Raw GNU time and anchor build queue output')
    for name in names:
        lines.append(name)
        lines.append((work/(name+('.log' if name=='anchor' else '.time'))).read_text().rstrip())
    (here/'PROTO_B2_0_LOG.txt').write_text('\n'.join(lines)+'\n')
if __name__=='__main__' and sys.argv[1]=='report':
    report()
