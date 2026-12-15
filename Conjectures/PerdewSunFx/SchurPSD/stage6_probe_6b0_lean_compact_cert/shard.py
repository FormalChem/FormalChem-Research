"""Generate an Init-only check for actual Stage 5 Hermite models. Only writes in .work."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent
WORK=ROOT/'.work'
sys.path.insert(0,str(ROOT.parent/'stage5_track_5c_lean_1100/cover'))
from high_degree import Cover, TRACK, arb, Q, S, ceil_arb, up, fmpz_mat, transform
from shard import leaves

def lit(x): return hex(int(x))
def pack(xs,w):
    if not all(0<=x<(1<<w) for x in xs): raise ArithmeticError('word range')
    return sum(x<<(i*w) for i,x in enumerate(xs))

HEADER="""import Init
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace M1Bench
noncomputable section

def field (z w i : Nat) := (z >>> (w*i)) &&& ((1 <<< w)-1)
def scale : Nat := 1 <<< 160
def ceilDiv (x d : Nat) := (x + d - 1)/d
def clip (x y : Nat) := if x < y then x else y
def floorOn (a b x v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (y,w)::rest =>
    if y ≤ a then floorOn a b y w rest else
    let atPoint := fun z => (v*(y-z)+w*(z-x))/(y-x)
    if b ≤ y then clip (atPoint a) (atPoint b)
    else clip (atPoint a) (floorOn y b y w rest)

inductive Tree where
  | leaf
  | fork (left right : Tree)

structure Panel where
  a : Nat
  b : Nat
  c : Nat
  h : Nat
  jet : Nat
  deriv : Nat
  allowance : Nat
  tree : Tree
"""
def generate(d):
    # sign mask. Each lane's signed polynomial coefficient has abs value
    # < (d+1)^2 * 2^97 * (2*128)^(2*d), because each linear factor has
    # coefficient l1 norm <= 256. Use a strict check as well as coordinate bounds.
    width=((101+16*d+2*d.bit_length()+63)//64)*64
    N=(d+1)**2
    bias=1<<95
    items=[(i,j) for i in range(d+1) for j in range(d+1-i)]
    out=[f"""
def lane : Nat := 1 <<< {width}
def mask : Nat := (((1 <<< {width*N})-1)/(lane-1)) <<< {width-1}
def bias : Nat := 1 <<< 95
def coeff (z i : Nat) : Int := Int.ofNat (field z 96 i) - Int.ofNat bias
def signCheck (jet rem rhs l r m n : Nat) : Bool :=
  let X : Int := Int.ofNat lane
  let Y : Int := Int.ofNat (1 <<< {width*(d+1)})
  let u := (Int.ofNat l - 128) + (Int.ofNat r - 128)*X
  let v := (Int.ofNat m - 128) + (Int.ofNat n - 128)*Y
  let s := 128*(1+X)
  let t := 128*(1+Y)
  let offset := Int.ofNat rhs - Int.ofNat rem
"""]
    for k in range(d+1):
        for f,g,h in [('x','u','s'),('y','v','t')]:
            out.append(f'  let {f}{k} := '+(' * '.join([g]*k+[h]*(d-k)))+'\n')
    for j in range(d+1):
        a=[f'(coeff jet {items.index((i,j))} * x{i})' for i in range(d+1-j)]
        out.append('  let row'+str(j)+' := '+' + '.join(a)+'\n')
    out.append('  let delta := (offset * x0 - row0) * y0 - '+' - '.join(f'row{j} * y{j}' for j in range(1,d+1))+'\n')
    # Offset is bounded by bias and c_ij by bias. Anti-carry checked in Init.
    out.append(f"""  Nat.ble l r && Nat.ble r 256 && Nat.ble m n && Nat.ble n 256 &&
    Nat.ble rhs bias && Nat.ble rem bias &&
    Nat.blt ({len(items)+2} * (2*bias) * Nat.pow 256 {2*d}) (lane/2) &&
    Nat.beq ((delta + Int.ofNat mask).toNat &&& mask) mask

def tailCheck (p : Panel) : Bool :=
  let x := (p.b-p.a)/2
  let y := (p.h-p.c)/2
  let z := p.deriv
  let total := """)
    out.append(' +\n    '.join(f'(field z 256 {i} * Nat.pow x {i} * Nat.pow y {d+1-i})' for i in range(d+2)))
    out.append(f"""
  Nat.ble total (p.allowance <<< {160*(d+1)+48})

def visit (p : Panel) (l r m n : Nat) (horizontal : Bool) : Tree → Bool
  | .leaf =>
    let a := p.a + (p.b-p.a)*l/256
    let b := p.a + (p.b-p.a)*r/256
    let c := p.c + (p.h-p.c)*m/256
    let h := p.c + (p.h-p.c)*n/256
    let v := priceFloor c h
    let w := priceFloor (a*c/scale) (ceilDiv (b*h) scale)
    let f := v + (Nat.pow a 6 * w) / Nat.pow scale 6
    let rhs := clip bias ((f <<< 240)/(b*b))
    signCheck p.jet p.allowance rhs l r m n
  | .fork t u =>
    if horizontal then
      let mid := (l+r)/2
      Nat.blt l mid && visit p l mid m n false t && visit p mid r m n false u
    else
      let mid := (m+n)/2
      Nat.blt m mid && visit p l r m mid true t && visit p l r mid n true u

def checkPanel (p : Panel) : Bool :=
  Nat.blt 0 p.a && Nat.blt p.a p.b && Nat.ble p.b scale && Nat.blt p.c p.h &&
  Nat.beq ((p.b-p.a)%256) 0 && Nat.beq ((p.h-p.c)%256) 0 &&
  tailCheck p && visit p 0 256 0 256 true p.tree
""")
    return ''.join(out),width

def model(f,panel):
    a,b,c,h,code=panel
    p,r=f.model(a,b,c,h)
    p[0][0]-=sum(r) # leaves the enclosure of center-coefficient rounding
    der=[ceil_arb(v.abs_upper()*(1<<128)) for v in f.radial(a,b,c,h,True)]
    d=f.d
    x,y=(b-a)//2,(h-c)//2
    allowance=up(sum(q*x**i*y**(d+1-i) for i,q in enumerate(der)),1<<(160*(d+1)+48))
    js=[p[i][j] for i in range(d+1) for j in range(d+1-i)]
    jet=pack([x+(1<<95) for x in js],96)
    tail=pack(der,256)
    it=iter(code)
    def tree():
        if next(it)=='0':return '.leaf'
        return '(.fork '+tree()+' '+tree()+')'
    t=tree()
    # Evaluate independently with ordinary exact matrices before compilation.
    p[0][0]+=allowance
    den,A,B,split=transform(d)
    def verify(a,b,c,h,depth,z):
        if next(it)=='0':
            rhs=f.e.floor(c,h)+a**6*f.e.floor(a*c//Q,up(b*h,Q))//Q**6
            md=min(1<<95,rhs*S*Q//(b*b))
            if md*(den<<(d*depth)) < int(max(z.entries())):raise ArithmeticError('gap')
            return
        if depth%2:
            k=(c+h)//2
            verify(a,b,c,k,depth+1,z*split[0].transpose())
            verify(a,b,k,h,depth+1,z*split[1].transpose())
        else:
            k=(a+b)//2
            verify(a,k,c,h,depth+1,split[0]*z)
            verify(k,b,c,h,depth+1,split[1]*z)
    it=iter(code)
    verify(a,b,c,h,0,A*fmpz_mat(p)*B)
    return '⟨'+','.join(map(lit,[a,b,c,h,jet,tail,allowance]))+','+t+'⟩'

def build(name,d,limit,mode):
    data=json.loads((TRACK/'cover'/f'1.0999_d{d}.json').read_text())
    f=Cover(d,'1.0999')
    panels=[(i,x) for i,x in enumerate(data['panels']) if x[-1]]
    if mode=='spread':
        # Stratify by subtree count; sample each bin at evenly spaced positions.
        panels.sort(key=lambda a:len(a[1][-1]))
        panels=[panels[(2*i+1)*len(panels)//(2*limit)] for i in range(limit)]
    elif mode=='heavy':
        panels=sorted(panels,key=lambda a: -len(a[1][-1]))
        panels=[next(z for z in panels if z[1][-1].count('0')<=limit)]
    elif mode=='first': panels=panels[:limit]
    rendered=[model(f,x) for i,x in panels]
    body,w=generate(d)
    kn=list(zip(f.e.k,f.e.h))
    header=HEADER+f'\ndef priceFloor (a b : Nat) := floorOn a b 0 {kn[0][1]} [\n  '+',\n  '.join(f'({x},{h})' for x,h in kn[1:])+']\n'
    footer="""
def checkShard (ps : List Panel) : Bool := !ps.isEmpty && ps.all checkPanel
theorem shard_ok : checkShard data = true := by decide +kernel
#print axioms shard_ok
end
end M1Bench
"""
    (WORK/(name+'.lean')).write_text(header+body+'\ndef data : List Panel := [\n'+',\n'.join(rendered)+']\n'+footer)
    stats=dict(name=name,degree=d,mode=mode,panels=len(panels),leaves=sum(x[-1].count('0') for _,x in panels),
        max_depth=max(l[-1] for _,x in panels for l in leaves(x,d)),panel_indices=[i for i,x in panels],
        lane_bits=w,carry_bound_bits=(((d+1)*(d+2)//2+2)*(1<<96)*256**(2*d)).bit_length(),
        controls=(d+1)**2,jet_terms=(d+1)*(d+2)//2)
    (WORK/(name+'.json')).write_text(json.dumps(stats,allow_nan=False)+'\n')
    print(stats,flush=True)
if __name__=='__main__': build(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
