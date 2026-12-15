"""Combined integer Cauchy, Chebyshev truncation, profile and Bernstein probe."""
from bern import ROOT,W,F,R,S,read,profile,cover
import json,sys
from collections import Counter

PRE="""import Init
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DCTProbe
noncomputable section

def R : Nat := 1 <<< 160
def S : Nat := 1 <<< 96
def up (x y : Nat) := (x+y-1)/y
def bias : Nat := 1 <<< 111
def word (z i : Nat) : Int := Int.ofNat ((z >>> (112*i)) % (1 <<< 112)) - Int.ofNat bias
def imin (x y : Int) := if x < y then x else y
inductive Tree where
  | leaf
  | fork (l r : Tree)
inductive Price where
  | segment (x y u v : Nat)
  | branch (cut : Nat) (l r : Price)
structure Line where
  x : Nat
  y : Int
  slope : Int
structure Panel where
  a : Nat
  b : Nat
  c : Nat
  h : Nat
  rt : Nat
  ru : Nat
  env : Nat
  uncertainty : Nat
  root : Nat
  noise : Nat
  direct : Line
  scaled : Line
  d : Nat
  kept : Nat
  omitted : Nat
  tree : Tree

def floorOn (f : Line) (a b : Nat) : Price → Int
  | .segment x y u v =>
    let g := fun z => Int.ofNat ((u*(y-z)+v*(z-x))/(y-x)) - f.y +
      (f.slope*(Int.ofNat f.x-Int.ofNat z)).ediv (Int.ofNat R)
    imin (g a) (g b)
  | .branch cut l r =>
    if b ≤ cut then floorOn f a b l else if cut ≤ a then floorOn f a b r else
    imin (floorOn f a cut l) (floorOn f cut b r)

def cauchy (p : Panel) : Nat :=
  up (4*p.env*Nat.pow (p.b-p.a) 17*S) (R*Nat.pow (4*p.rt) 17) +
  up (24*p.env*Nat.pow (p.h-p.c) 17*S) (R*Nat.pow (4*p.ru) 17) +
  2*p.root + p.noise

-- Absolute values occupy 112 low bits per lane. Summing modulo
-- 2^128 - 1 cannot wrap since 289 * 2^112 < 2^128 - 1.
def wordBase : Nat := 1 <<< 128
def okMask : Nat := (((1 <<< (289*128))-1)/(wordBase-1)) * ((1 <<< 112)-1)
def tailOK (p : Panel) : Bool :=
  Nat.beq (p.omitted &&& okMask) p.omitted &&
  Nat.blt (289*(1 <<< 112)) (wordBase-1)
def loss (p : Panel) := cauchy p + p.omitted % (wordBase-1)
"""

def cheb(d):
    w=64*((115+2*d*11+2*(d+1).bit_length()+63)//64)
    s=f"""
def mask{d} : Nat := (((1 <<< {w*(d+1)**2})-1)/((1 <<< {w})-1)) <<< {w-1}
def sign{d} (jet l r m n : Nat) (offset : Int) : Bool :=
  let X := Int.ofNat (1 <<< {w})
  let Y := Int.ofNat (1 <<< {w*(d+1)})
  let u := (Int.ofNat l - 256) + (Int.ofNat r - 256)*X
  let v := (Int.ofNat m - 256) + (Int.ofNat n - 256)*Y
  let s := 256*(1+X)
  let t := 256*(1+Y)
"""
    for m,a,b in [('x','u','s'),('y','v','t')]:
        s+=f'  let {m}H0 : Int := 1\n  let {m}H1 := {a}\n'
        for i in range(2,d+1):
            s+=f'  let {m}H{i} := 2*{a}*{m}H{i-1} - {b}*{b}*{m}H{i-2}\n'
        for i in range(d+1):
            s+=f'  let {m}{i} := {m}H{i}'+f' * {b}'*(d-i)+'\n'
    for j in range(d+1):
        s+=f'  let row{j} := '+' + '.join(f'word jet {i*(d+1)+j} * x{i}' for i in range(d+1))+'\n'
    s+='  let delta := (offset*x0 - row0)*y0 - '+' - '.join(f'row{j}*y{j}' for j in range(1,d+1))+'\n'
    s+=f"""  Nat.ble offset.natAbs bias &&
    Nat.blt ({(d+1)**2+1} * bias * Nat.pow 1536 {2*d}) (1 <<< {w-1}) &&
    Nat.beq ((delta + Int.ofNat mask{d}).toNat &&& mask{d}) mask{d}
"""
    return s

POST="""
def visit (p : Panel) (l r m n : Nat) (vertical : Bool) : Tree → Bool
  | .leaf =>
    let a := p.a + (p.b-p.a)*l/512
    let b := p.a + (p.b-p.a)*r/512
    let c := p.c + (p.h-p.c)*m/512
    let h := p.c + (p.h-p.c)*n/512
    let u := floorOn p.direct c h prices
    let v := floorOn p.scaled (a*c/R) (up (b*h) R) prices
    let s := if v < 0 then b else a
    let total := u + (Int.ofNat (Nat.pow s 6) * v).ediv (Int.ofNat (Nat.pow R 6))
    let gap := (total*Int.ofNat S).ediv (Int.ofNat R) - Int.ofNat (loss p)
    if p.d == 2 then sign2 p.kept l r m n gap else
    if p.d == 4 then sign4 p.kept l r m n gap else
    p.d == 6 && sign6 p.kept l r m n gap
  | .fork t u =>
    if vertical then
      let mid := (m+n)/2
      Nat.blt m mid && visit p l r m mid false t && visit p l r mid n false u
    else
      let mid := (l+r)/2
      Nat.blt l mid && visit p l mid m n true t && visit p mid r m n true u

def check (p : Panel) : Bool :=
  Nat.blt 0 p.a && Nat.blt p.a p.b && Nat.ble p.b R && Nat.blt p.c p.h &&
  Nat.ble p.h (768*R) && Nat.beq ((p.b-p.a)%512) 0 && Nat.beq ((p.h-p.c)%512) 0 &&
  Nat.blt 0 p.rt && Nat.ble (2*p.rt) p.a && Nat.blt 0 p.ru &&
  (Nat.ble (2*p.ru) p.c || (Nat.ble (500*p.ru) R && Nat.ble (2*800*p.ru*p.ru) (R*R))) &&
  Nat.ble p.uncertainty (p.root*p.root) && tailOK p && visit p 0 512 0 512 true p.tree

def checkShard (ps : List Panel) := !ps.isEmpty && ps.all check
"""
def lean(n):return hex(n) if n>=0 else '(-'+hex(-n)+')'
def price(points):
    if len(points)==2:
        (x,u),(y,v)=points
        return '(.segment '+' '.join(map(lean,[x,y,u,v]))+')'
    i=len(points)//2
    return f'(.branch {lean(points[i][0])}\n{price(points[:i+1])}\n{price(points[i:])})'

def build(name,filename,ns):
    z=json.loads((W/(name+'.json')).read_text())
    f=profile(z)
    pts=[(int(F(x)*R),int(F(y)*R)) for x,y in zip(z['knots'],z['h'])]
    pr='\ndef prices : Price := '+price(pts)+'\n'
    out=PRE+pr+''.join(cheb(i) for i in [2,4,6])+POST
    rows=json.loads((W/(name+'.bern.json')).read_text())
    ps=sorted(read(name),key=lambda p:p['box'])
    cases=[]
    indices=[]
    ds=Counter()
    for d,n in zip([2,4,6],ns):
        cand=sorted([e for e in rows if e['degree']==d],key=lambda e:e['leaves'])
        if n>len(cand):raise ArithmeticError('sample')
        for k in range(n):
            e=cand[-1] if filename.endswith('Heavy') else cand[(2*k+1)*len(cand)//(2*n)]
            indices.append(e['index'])
            p=ps[e['index']]
            a=cover(p,d,f,keep=True)
            if a['leaves']!=e['leaves']:raise ValueError(e)
            ds[d]+=a['leaves']
            keep=[x for i,x in enumerate(p['cs']) if max(divmod(i,17))<=d]
            omit=[abs(x) for i,x in enumerate(p['cs']) if max(divmod(i,17))>d]
            if max(map(abs,p['cs']))>=1<<111:raise ValueError('magnitude')
            jet=sum((x+(1<<111))<<(112*i) for i,x in enumerate(keep))
            tail=sum(x<<(128*i) for i,x in enumerate(omit))
            line=lambda r:'⟨'+','.join(map(lean,p[r]))+'⟩'
            fields=[*map(lean,p['box']+p['params']),line('direct'),line('scaled'),str(d),lean(jet),lean(tail),a['depth']]
            cases.append('⟨'+','.join(fields)+'⟩')
    out+='\ndef data : List Panel := [\n'+',\n'.join(cases)+']\n'
    out+='theorem shard_ok : checkShard data = true := by decide +kernel\n#print axioms shard_ok\nend\nend DCTProbe\n'
    (W/(filename+'.lean')).write_text(out)
    meta=dict(input_name=name,degree_panels=dict(zip([2,4,6],ns)),degree_leaves=dict(ds),leaves=sum(ds.values()),panels=len(cases),panel_indices=indices)
    (W/(filename+'.json')).write_text(json.dumps(meta,allow_nan=False)+'\n')
    print(meta,flush=True)
if __name__=='__main__':
    build(sys.argv[1],sys.argv[2],list(map(int,sys.argv[3:])))
