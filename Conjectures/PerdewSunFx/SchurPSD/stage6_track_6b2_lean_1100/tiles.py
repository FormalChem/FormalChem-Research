"""Generate checkable integer enclosures. Coefficients are outputs, never jet inputs."""
from inputs import *
from importlib.util import spec_from_file_location, module_from_spec
from high_degree import fmpz_mat, transform

spec=spec_from_file_location('benchSign',PROBE/'shard.py')
sign=module_from_spec(spec)
spec.loader.exec_module(sign)

def mul(l,h,a,b):
    return l*(a if l>=0 else b),h*(b if h>=0 else a)

def domain(g,t0,t1,u0,u1,n):
    a,b,c,_=g
    s=rates(a,b,c,t0)
    v=rates(a,b,c,t1)
    z=s*Fraction(u0*u0,Q*Q)
    y=v*Fraction(u1*u1,Q*Q)
    k=1 if z<32 else 16
    j=1 if y<32 else 16
    lo=Fraction(envelope(y/j)[0],S)**j
    hi=Fraction(envelope(z/k)[1],S)**k
    rad=[((lo*Q*z**r).__floor__(),(hi*Q*y**r).__ceil__()) for r in range(n)]
    wl=b*t0*t0*Q//(a*Q*Q+b*t0*t0)
    wh=up(b*t1*t1*Q,a*Q*Q+b*t1*t1)
    @lru_cache(None)
    def ang(m,k):
        return (wl**k*(Q-wh)**(m-k)//Q**(m-1),up(wh**k*(Q-wl)**(m-k),Q**(m-1)))
    def ev(i,j,p,x,y):
        co=[[0,0] for r in rad]
        for (k,r),v0 in p.items():
            v0//=S
            l,h=mul(v0,v0,*ang(i+4,k))
            co[r][0]+=l
            co[r][1]+=h
        vals=[mul(*c,*r) for c,r in zip(co,rad)]
        k=j//2
        l=pref(s)[0]*int(s*Q)**k*(Q if j%2 else u0)
        h=pref(v)[1]*(v*Q).__ceil__()**k*(Q if j%2 else u1)
        den=8*S*factorial(i)*factorial(j)*Q**(3+k+j)*(t0*t1)**i
        a,b=mul(sum(r[0] for r in vals),sum(r[1] for r in vals),l,h)
        a,b=mul(a,b,x**i*y**j*t0**i,x**i*y**j*t1**i)
        return a//den,up(b,den)
    return ev

def model(e,d,panel,dt=False):
    a,b,c,h,code=panel
    t,u,x,y=(a+b)//2,(c+h)//2,(b-a)//2,(h-c)//2
    vals={}
    hints=[]
    for g in e.gs:
        a0,b0,c0,_=g
        hints.append(lit([pref(rates(a0,b0,c0,a))[0],*pref(rates(a0,b0,c0,t)),pref(rates(a0,b0,c0,b))[1]]))
        f=domain(g,a,b,c,h,d+6)
        if not dt: ctr=domain(g,t,t,u,u,d+6)
        for (i,j),p in derivatives(g[3],0 if dt else d+1):
            l,r=(f if dt or i+j==d+1 else ctr)(i,j,p,x,y)
            lo,hi=vals.get((i,j),(0,0))
            vals[i,j]=lo+l,hi+r
    hints='[\n'+',\n'.join(hints)+']'
    alpha=e.alpha
    if dt:
        rhs=e.floor(c,h)+a**6*e.floor(a*c//Q,up(b*h,Q))//Q**6
        lhs=max(0,b-alpha*a*(Q+a)*c//Q**3+vals[0,0][1]*S)
        return hints,lhs*b*b<=rhs*Q**2
    base={(0,0):t*Q**3-alpha*t*(Q+t)*u,(1,0):x*Q**3-alpha*x*(Q+2*t)*u,
          (0,1):-alpha*t*(Q+t)*y,(2,0):-alpha*x*x*u,
          (1,1):-alpha*x*(Q+2*t)*y,(2,1):-alpha*x*x*y}
    jet=err=rem=idx=0
    mat=[[0]*(d+1) for _ in range(d+1)]
    for (i,j),(l,r) in vals.items():
        if i+j==d+1:
            rem+=max(abs(l),abs(r))
            continue
        v=base.get((i,j),0)*S
        l+=v//Q**4
        r+=up(v,Q**4)
        err+=r-l
        if not -(1<<95)<=l<1<<95: raise ArithmeticError('96 bits')
        jet+=(l+(1<<95))<<(96*idx)
        mat[i][j]=l
        idx+=1
    mat[0][0]+=rem+err
    den,A,B,split=transform(d)
    it=iter(code)
    def tree(a,b,c,h,z,k):
        if next(it)=='0':
            rhs=e.floor(c,h)+a**6*e.floor(a*c//Q,up(b*h,Q))//Q**6
            gap=min(1<<95,rhs*Q*S//(b*b))*(den<<(d*k))-int(max(z.entries()))
            if gap<0: raise ArithmeticError(('negative margin',gap,k))
            return '.leaf'
        if k%2:
            v=(c+h)//2
            left=tree(a,b,c,v,z*split[0].transpose(),k+1)
            right=tree(a,b,v,h,z*split[1].transpose(),k+1)
        else:
            v=(a+b)//2
            left=tree(a,v,c,h,split[0]*z,k+1)
            right=tree(v,b,c,h,split[1]*z,k+1)
        return '(.fork '+left+' '+right+')'
    treecode=tree(a,b,c,h,A*fmpz_mat(mat)*B,0)
    return hints,jet,err,rem,treecode

def signcore(tier,e,d):
    name=tier+'Sign'
    text=pre(name,'Gram'+str(d))
    text+=sign.HEADER.split('noncomputable section')[1]
    kn=list(zip(e.k,e.h))
    text+=f'\ndef priceFloor (a b : Nat) := floorOn a b 0 {kn[0][1]} [\n  '+',\n  '.join(f'({x},{h})' for x,h in kn[1:])+']\n'
    body,width=sign.generate(d)
    if width!=256: raise ValueError('unexpected lane width')
    text+=body.split('def tailCheck')[0]+'def visit'+body.split('def visit')[1].replace('tailCheck p && ','')
    text+=f"""
def alpha : Nat := {e.alpha}
def tables := Gram{d}.tabs

def direct (b : Box) (hs : List Hints) : Bool :=
  let a := b.a
  let m := b.b
  let c := b.c
  let h := b.h
  let rhs := priceFloor c h + Nat.pow a 6 * priceFloor (a*c/q) (ceilDiv (m*h) q) / Nat.pow q 6
  let bounds := tables.zipWith (fun t u =>
    let dom := domain t.group b u false
    let first := t.center.headD ⟨0,0,1,0,0,0⟩
    (evalRow dom (radial dom 5) first).h) hs
  let high := Int.ofNat m - Int.ofNat (alpha*a*(q+a)*c/(q*q*q)) +
    bounds.foldl Int.add 0 * Int.ofNat M1IntExp.scale
  validData b tables hs && Nat.ble (high.toNat*m*m) (rhs*q*q)
"""
    save(name,text)

def refine(e,d,panel,level=0):
    hs,ok=model(e,d,panel,True)
    if ok:
        yield panel,hs
    else:
        if level>=14: raise ArithmeticError(('direct',panel))
        a,b,c,h,_=panel
        m=(c+h)//2
        n=(a+b)//2
        cuts=[[a,b,c,m,''],[a,b,m,h,'']] if level%2==0 else [[a,n,c,h,''],[n,b,c,h,'']]
        for child in cuts:
            yield from refine(e,d,child,level+1)

def generate(tier):
    e,d,data=inputs(tier)
    meta=load(W/(tier+'.input.json'))
    signcore(tier,e,d)
    ps=data['panels']
    name=tier+'Direct'
    text=pre(name,tier+'Sign')+'open '+tier+'Sign\n'
    checked=[]
    for i in meta['direct_batch']:
        for panel,hs in refine(e,d,ps[i]):
            j=len(checked)
            checked.append(dict(parent=i,box=panel[:4]))
            text+=f'def h{j} : List Hints := {hs}\ntheorem direct{j} : direct {lit(panel[:4])} h{j} = true := by decide +kernel\n'
    write(W/(tier+'.direct.json'),checked)
    save(name,text)
    for j,i in enumerate(meta['selected']):
        panel=ps[i]
        name=tier+'Tile'+str(j)
        hs,jet,err,rem,tree=model(e,d,panel)
        print('tile',i,'error',err,'remainder',rem,flush=True)
        text=pre(name,tier+'Sign')+f"""open {tier}Sign
def hints : List Hints := {hs}
def box : Box := {lit(panel[:4])}
def jet : Nat := {hex(jet)}
def err : Nat := {err}
def rem : Nat := {rem}
def panel : Panel := {lit([*panel[:4],'jet',0,'(rem+err)',tree])}
theorem bounds : jetOK box alpha {d+6} tables hints jet err rem = true := by decide +kernel
theorem controls : checkPanel panel = true := by decide +kernel
"""
        source=meta.get('reuse',{}).get(str(j))
        if source:
            text=f'import {NS}.{source}\n'+text.replace('by decide +kernel',source+'.bounds',1)
        save(name,text)

def wave(tier):
    t0=time.monotonic()
    names=[tier+'Tile'+str(j) for j in range(8)]
    with ThreadPoolExecutor(8) as pool:
        results=list(pool.map(compile_input,names))
    t1=time.monotonic()
    clocks=[load(W/(name+'.clock')) for name in names]
    events=sorted([(x[1],1) for x in clocks if x[1]]+[(x[2],-1) for x in clocks if x[2]])
    write(W/(tier+'.wave.json'),dict(jobs=len(names),wall_s=round(t1-t0,6),
        slots=[r['slot'] for r in results],peak_simultaneous_lean=max(
            (sum(y for _,y in events[:i+1]) for i in range(len(events))),default=0),
        elapsed_including_queue_s=[r['wall_s'] for r in results],
        sampled_lean_intervals_s=[[round(x[1]-t0,6),round(x[2]-t0,6)] if x[1] else None for x in clocks]))
    return results

if __name__=='__main__':
    tier=sys.argv[1]
    generate(tier)
    if len(sys.argv)>2: sys.exit(0)
    if compile_input(tier+'Sign')['exit']: sys.exit(1)
    results=wave(tier)
    with ThreadPoolExecutor(3) as pool:
        results+=list(pool.map(compile_input,[tier+s for s in ['Direct','Tile8','Tile9']]))
    sys.exit(int(any(x['exit'] for x in results)))

def split_batch(name):
    # Build the large ninth-order checks independently of the wave. Their
    # consumers can import the checked arithmetic at the end of the wave.
    path=W/(name+'.lean')
    body=path.read_text()
    part=name+'Data'
    raw=body.replace(NS+'.Gate.'+name,NS+'.Gate.'+part)
    (W/(part+'.lean')).write_text(raw)
    props=re.findall(r'^theorem (\w+) : (.*?) := by decide \+kernel$',body,re.M)
    if len(props)<2: raise ValueError('no check bodies')
    text=pre(name,part)+'open T1BSign '+part+'\n'
    text+='theorem all_checked : '+' ∧\n    '.join('('+p+')' for n,p in props)
    text+=' :=\n  ⟨'+','.join(part+'.'+n for n,p in props)+'⟩\n'
    save(name,text)
