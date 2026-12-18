"""Exact profile bindings, anchor inventory, and shared homogeneous Gram rows."""
from runner import *
from math import isqrt, factorial
from functools import lru_cache
from anchors import envelope
from high_degree import derivatives, S
from cover import PI

def lit(values):
    return '⟨'+','.join(hex(v) if isinstance(v,int) else v for v in values)+'⟩'

def pre(name,dep):
    return f"""import {NS}.{dep}
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}.Gate.{name}
noncomputable section
"""

def save(name,text):
    dest=W/(name+'.lean')
    full=text+'\nend\nend '+NS+'.Gate.'+name+'\n'
    if not dest.exists() or dest.read_text()!=full: dest.write_text(full)

def spread(xs,n=8):
    return [xs[(2*j+1)*len(xs)//(2*n)] for j in range(n)]

def inputs(tier):
    goal,d,target,strict=tiers[tier]
    e=Engine(goal)
    data=load(F/'cover'/f'{goal}_d{d}.json')
    if str(e.cost)!=data['cost'] or not e.cost<Fraction(target)<Fraction(strict):
        raise ValueError('budget mismatch')
    return e,d,data

@lru_cache(None)
def rates(a,b,c,t):
    return Fraction(c*t*t,(a*Q*Q+b*t*t)*Q)

@lru_cache(None)
def pref(s):
    return isqrt(int((s/PI[1])**3*S**2)),isqrt(int((s/PI[0])**3*S**2))+1

def pnt(s,u):
    return lit((s.numerator,s.denominator,u,*pref(s)))

def select(tier,ps,ids):
    picks=spread(ids)
    reuse={}
    if tier in ('T2','T3'):
        # The width block, alpha and hence the raw analytic jet are identical.
        # Only reuse a center if its exact closed rectangle lies in this stratum.
        old=inputs('T1A')[2]['panels']
        prior=spread([i for i,p in enumerate(old) if p[-1]])
        boxes={tuple(old[i][:4]):j for j,i in enumerate(prior)}
        for j in range(8):
            candidates=[i for n,i in enumerate(ids) if n*8//len(ids)==j]
            match=next((i for i in candidates if tuple(ps[i][:4]) in boxes),None)
            if match is not None:
                picks[j]=match
                reuse[str(j)]='T1ATile'+str(boxes[tuple(ps[match][:4])])
        if ps[0][:4]==old[0][:4]: reuse['9']='T1ATile9'
    return picks,reuse

def inventory(tier):
    e,d,data=inputs(tier)
    ps=data['panels']
    ids=[i for i,x in enumerate(ps) if x[-1]]
    dr=[i for i,(a,b,c,h,code) in enumerate(ps) if not code and b>Q>>30 and c<58*Q]
    zero=[i for i in ids if ps[i][2]==0]
    heavy=max(ids,key=lambda i:len(ps[i][-1]))
    selected,reuse=select(tier,ps,ids)
    selected += [heavy,next(i for i in zero if i!=heavy)]
    raw=set()
    ends=set()
    direct=set()
    points={}
    # Account for radial refinements used by the interval direct checker.
    from tiles import refine
    extras=[]
    split=[]
    for i in dr:
        children=list(refine(e,d,ps[i]))
        if len(children)>1:
            split.append([i,len(children)])
            extras.extend(panel for panel,hs in children)
    for a,b,c,h,code in ps:
        for t,u,kind in [(a,c,ends if code else direct),(b,h,ends if code else direct)]+(
                [((a+b)//2,(c+h)//2,raw)] if code else []):
            for x,y,z,_ in e.gs:
                s=rates(x,y,z,t)
                arg=s*Fraction(u*u,Q*Q)
                if arg in kind: continue
                kind.add(arg)
                red=arg if arg<32 else arg/16
                points.setdefault(red,(s,u,arg))
    def reduce_args(xs): return {z if z<32 else z/16 for z in xs}
    center=reduce_args(raw)
    if len(raw)!=data['stats']['unique_center_exp']: raise ValueError('center count')
    # Include all distinct arguments from the eight selected centers, then
    # fill to 384 from the reduced union including both box endpoints.
    chosen={}
    for i in selected[:8]:
        a,b,c,h,_=ps[i]
        t,u=(a+b)//2,(c+h)//2
        for x,y,z,_ in e.gs:
            s=rates(x,y,z,t)
            arg=s*Fraction(u*u,Q*Q)
            chosen[arg if arg<32 else arg/16]=s,u,arg
    needed=len(chosen)
    for r in spread(sorted(set(points)-chosen.keys()),384-needed): chosen[r]=points[r]
    initial=len(points)
    added=set()
    for a,b,c,h,_ in extras:
        for t,u in [(a,c),(b,h)]:
            for x,y,z,_ in e.gs:
                s=rates(x,y,z,t)
                r=s*Fraction(u*u,Q*Q)
                added.add(r if r<32 else r/16)
    name=tier+'Anchors'
    text=pre(name,'AnchorCore')
    entries=[]
    for r,(s,u,z) in chosen.items():
        lo,hi=envelope(r)
        entries.append(lit((pnt(s,u),lo,hi)))
    for i in range(0,len(entries),32):
        text+=f'def data{i} : List Entry := [\n'+',\n'.join(entries[i:i+32])+']\n'
        text+=f'theorem ok{i} : data{i}.all Entry.check = true := by decide +kernel\n'
    save(name,text)
    goal,_,target,strict=tiers[tier]
    spec='T1A' if tier=='T1B' else tier
    name=spec+'Budget'
    if tier!='T1B':
        head=f"""import {NS}.M1IntWitness
set_option autoImplicit false
set_option maxHeartbeats 2400000
open MeasureTheory Set PerdewSunSchurPSD PerdewSunSchurPSD.MellinInterval
open {NS}.HermiteTaylor
namespace {NS}.{name}
noncomputable section
"""
        if tier!='T1A':
            head+=candidate(e)
        head+=f"""
theorem budget_exact : alpha + c0 witness +
    4*Real.pi*(∫ x in Ioi (0:ℝ), x^2*(profile firstKnot knots x/x)) ≤ {target} :=
  budget_ok.trans (by norm_num [budget])

theorem strict_target : ({target} : ℝ) < {strict} := by norm_num
end
end {NS}.{name}
"""
        dest=W/(name+'.lean')
        if not dest.exists() or dest.read_text()!=head: dest.write_text(head)
    write(W/(tier+'.input.json'),dict(tier=tier,degree=d,goal=goal,witness=data['witness'],
        target=target,strict_target=strict,upper_exact=str(e.cost),spec=name,profile_scale=Q,
        knots=e.k,heights=e.h,stats=data['stats'],interior_direct_count=len(dr),
        zero_touching=zero,heavy=heavy,selected=selected,reuse=reuse,
        refined_direct_parents=split,refined_direct_total=len(ps)-len(ids)+len(extras)-len(split),leaves=[ps[i][-1].count('0') for i in selected],
        direct_batch=[dr[0],*spread(dr,3)],center_raw=len(raw),center_reduced=len(center),
        box_reduced=len(reduce_args(ends)),direct_reduced=len(reduce_args(direct)),nominal_anchors=initial,N_anchors=len(set(points)|added),
        raw_center_ge32=sum(z>=32 for z in raw),selected_center_unique=needed,
        anchor_units=len(chosen),anchor_ge32=sum(z>=32 for _,_,z in chosen.values())))

def row(i,j,p):
    m=4+i
    length=1+max(r for k,r in p)
    pos=neg=0
    for (k,r),v in p.items():
        a,b=divmod(v,S)
        if b or abs(a)>=1<<140: raise ValueError('coefficient')
        sh=(k+r*(m+1))*320
        if a>=0: pos+=a<<sh
        else: neg-=a<<sh
    return lit([i,j,factorial(i)*factorial(j),length,pos,neg])

def tables(d):
    e=Engine('1.0999')
    name='Gram'+str(d)
    text=pre(name,'Jet2DCore')
    for idx,g in enumerate(e.gs):
        rs=[[],[]]
        for (i,j),p in derivatives(g[3],d+1):
            rs[int(i+j>d)].append(row(i,j,p))
        text+=f'def g{idx} : Table := '+lit([lit(g[:3]),*['[\n'+',\n'.join(rows)+']' for rows in rs]])+'\n'
    text+='def tabs : List Table := ['+','.join('g'+str(i) for i in range(len(e.gs)))+']\n'
    save(name,text)

def compile_input(name):
    return build(name,W/(name+'.lean'))

if __name__=='__main__':
    tier=sys.argv[1]
    d=tiers[tier][1]
    inventory(tier)
    mods=[tier+'Anchors']
    if tier!='T1B': mods+=[tier+'Budget']
    if tier in ('T1A','T1B'):
        tables(d)
        mods+=['Gram'+str(d)]
    with ThreadPoolExecutor(3) as pool:
        results=list(pool.map(compile_input,mods))
    sys.exit(int(any(x['exit'] for x in results)))
