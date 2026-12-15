"""Re-encode the Stage 5 Hermite dense full-center jet sample without individual Int literals."""
import re,sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
W=ROOT/'.work'

template="""import Init
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CompactRows
noncomputable section

structure Block where
  a : Nat
  b : Nat
  k : Nat
  w : Nat
  l : Nat
  rows : Nat

def unpack (z w i : Nat) := (z >>> (w*i)) % (1 <<< w)
def signed (z w i : Nat) : Int :=
  Int.ofNat (unpack z w i) - Int.ofNat (1 <<< (w-1))

def horner (a b w z : Nat) : Nat → Int
  | 0 => 0
  | k+1 => signed z w 0 * Int.ofNat (Nat.pow b k) +
    Int.ofNat a * horner a b w (z >>> w) k

def checkRow (g : Block) (i : Nat) : Bool :=
  let z := g.rows >>> (((g.k+1)*g.w+g.l)*i)
  let den := unpack z g.w g.k
  let lo := signed (z >>> ((g.k+1)*g.w)) g.l 0
  let d := Int.ofNat (den * Nat.pow g.b (g.k-1))
  let n := Int.ofNat (1 <<< 80) * horner g.a g.b g.w z g.k
  Nat.blt 0 den && decide (lo*d ≤ n) && decide (n ≤ (lo+1)*d)

def checkGroup (g : Block) : Bool :=
  Nat.blt 0 g.b && Nat.blt 0 g.k && Nat.blt 0 g.w && Nat.blt 0 g.l &&
    (List.range 28).all (checkRow g)

def data : List Block := [
"""
def generate(goal,name):
    src='M1IntJetD6R7G'+goal+'.lean'
    s=(ROOT.parent/'stage5_track_5c_lean_1100/proto'/src).read_text()
    groups=re.findall(r'def g(\d+) : List Row := \[(.*?)\]\ntheorem ok\d+ : check (\d+) (\d+) (\d+)',s,re.S)
    if len(groups)!=24: raise ValueError(src)
    ds=[]
    lengths=[]
    packed=0
    for i,row,a,b,n in groups:
        rs=[([int(z) for z in c.split(',')],int(x),int(y)) for c,x,y in re.findall(r'⟨\[(.*?)\],(\d+),(-?\d+)⟩',row)]
        if len(rs)!=int(n) or len(rs)!=28: raise ValueError(i)
        k=max(len(c) for c,_,_ in rs)
        w=max(max(v.bit_length()+1 for c,_,_ in rs for v in c),max(x.bit_length() for c,x,_ in rs))
        l=max(y.bit_length()+1 for c,_,y in rs)
        z=0
        for j,(c,den,lo) in enumerate(rs):
            lengths.append(len(c))
            v=sum((u+(1<<(w-1)))<<(w*r) for r,u in enumerate(c+[0]*(k-len(c))))
            v+=den<<(w*k)
            v+=(lo+(1<<(l-1)))<<(w*(k+1))
            z+=v<<((w*(k+1)+l)*j)
        packed+=k*len(rs)
        ds.append(f'⟨{a},{b},{k},{w},{l},{hex(z)}⟩')
    out=template+',\n'.join(ds)+"""]
def checkShard (gs : List Block) : Bool :=
  Nat.beq gs.length 24 && gs.all checkGroup

theorem rows_ok : checkShard data = true := by decide +kernel
#print axioms rows_ok
end
end CompactRows
"""
    (W/(name+'.lean')).write_text(out)
    split=template.split('def data : List Block')[0]
    for i,m in enumerate(ds):
        split+=f'def g{i} : Block := {m}\ntheorem ok{i} : checkGroup g{i} = true := by decide +kernel\n#print axioms ok{i}\n'
    (W/('Split'+goal+'.lean')).write_text(split+'end\nend CompactRows\n')
    meta=dict(source=src,groups=24,rows=len(lengths),coefficients=sum(lengths),padded_coefficients=packed)
    (W/(name+'.json')).write_text(json.dumps(meta,allow_nan=False)+'\n')
    print(meta)
if __name__=='__main__': generate(*sys.argv[1:])
