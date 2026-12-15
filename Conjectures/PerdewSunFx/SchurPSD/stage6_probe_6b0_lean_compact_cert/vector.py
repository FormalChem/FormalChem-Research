"""Evaluate 28 actual Stage 5 Hermite rows together at a common denominator."""
import json,re,sys
from pathlib import Path
from math import lcm
ROOT=Path(__file__).resolve().parent
W=ROOT/'.work'
pre="""import Init
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace VectorRows
noncomputable section

-- Space 32 consecutive words w bits wide at intervals of b bits.
-- At step k the lower k words of each group stay put.
def scatter (w b k x : Nat) : Nat :=
  let q := (((1 <<< (32*b))-1)/((1 <<< (2*k*b))-1))*((1 <<< (k*w))-1)
  (x &&& q) + (((x >>> (k*w)) &&& q) <<< (k*b))

def stretch (w b x : Nat) : Nat :=
  let step := scatter w b
  step 1 (step 2 (step 4 (step 8 (step 16 x))))

structure Packet where
  a : Nat
  b : Nat
  den : Nat
  width : Nat
  lowWidth : Nat
  lane : Nat
  predictions : Nat
  columns : List Nat

def homogeneous (a b : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => c * Nat.pow b cs.length + a * homogeneous a b cs

def check (p : Packet) : Bool :=
  let n := p.columns.length-1
  let w := p.width
  let e := p.lowWidth
  let u := p.lane
  let ones := ((1 <<< (28*u))-1)/((1 <<< u)-1)
  let mask := ones <<< (u-1)
  let pow := Nat.pow p.b n
  let limit := p.den*pow
  let bound := (1 <<< (w+80)) * Nat.pow (p.a+p.b) n + limit*((1 <<< e) + 1)
  let num := homogeneous p.a p.b (p.columns.map (stretch w u))
  let offset := homogeneous p.a p.b (List.replicate (n+1) (1 <<< (w-1)))
  let prediction := stretch e u p.predictions
  let L := (num <<< 80) + ((ones*limit) <<< (e-1))
  let H := ((offset*ones) <<< 80) + prediction*limit
  Nat.blt 0 p.b && Nat.blt 0 p.den && Nat.blt 0 w && Nat.blt 0 e &&
    Nat.ble w u && Nat.ble e u && !p.columns.isEmpty &&
    Nat.blt p.predictions (1 <<< (28*e)) &&
    p.columns.all (fun c => Nat.blt c (1 <<< (28*w))) &&
    Nat.blt bound (1 <<< (u-1)) &&
    Nat.beq ((mask + L - H) &&& mask) mask &&
    Nat.beq ((mask + H + ones*limit - L) &&& mask) mask

"""
def build(goal,name,panels=0,chunk=0):
    s=(ROOT.parent/'stage5_track_5c_lean_1100/proto'/('M1IntJetD6R7G'+goal+'.lean')).read_text()
    groups=re.findall(r'def g(\d+) : List Row := \[(.*?)\]\ntheorem ok\d+ : check (\d+) (\d+) (\d+)',s,re.S)
    if len(groups)!=24: raise ValueError('groups')
    out=pre
    if panels:
        sys.path.insert(0,str(ROOT.parent/'stage5_track_5c_lean_1100/cover'))
        from high_degree import TRACK,Q,F,Cover,derivatives
        from jet import row as getrow,arguments
        f=Cover(6,'1.0999')
        ps=json.loads((TRACK/'cover/1.0999_d6.json').read_text())['panels']
        ids=[j for j,p in enumerate(ps) if p[-1]]
        selected=[ids[(2*j+1)*len(ids)//(2*panels)] for j in range(panels)]
        groups=[]
        for ix in selected:
            a,b,c,h,_=ps[ix]
            t,u,x,y=[F(q,2*Q) for q in (a+b,c+h,b-a,h-c)]
            for g,z in zip(f.e.gs,arguments(f.e,(a+b)//2,(c+h)//2)):
                vals=','.join(getrow(g,i,j,poly,t,u,x,y) for (i,j),poly in derivatives(g[3],6))
                groups.append((len(groups),vals,z.numerator,z.denominator,28))
        out=out.replace('  columns : List Nat','  degree : Nat\n  words : Nat').replace(
            '  let n := p.columns.length-1','  let n := p.degree').replace(
            '  let num := homogeneous p.a p.b (p.columns.map (stretch w u))',
            '  let col := fun i => (p.words >>> (28*w*i)) % (1 <<< (28*w))\n  let num := homogeneous p.a p.b ((List.range (n+1)).map (fun i => stretch w u (col i)))').replace(
            ' && !p.columns.isEmpty','').replace('    p.columns.all (fun c => Nat.blt c (1 <<< (28*w))) &&',
            '    Nat.blt p.words (1 <<< ((n+1)*28*w)) &&')
        if chunk:
            out=out.replace('  words : Nat', '  pieces : List Nat\n\ndef Packet.words (p : Packet) : Nat :=\n  p.pieces.foldr (fun z acc => z + (acc <<< ('+str(28*chunk)+' * p.width))) 0')
    meta=[]
    for i,row,a,b,n in groups:
        rs=[([int(z) for z in c.split(',')],int(x),int(y)) for c,x,y in re.findall(r'⟨\[(.*?)\],(\d+),(-?\d+)⟩',row)]
        if len(rs)!=28: raise ValueError(i)
        a,b=int(a),int(b)
        D=lcm(*(x for _,x,_ in rs))
        d=max(len(c)-1 for c,_,_ in rs)
        w=max((v*(D//x)).bit_length()+1 for c,x,_ in rs for v in c)
        e=max(y.bit_length()+1 for _,_,y in rs)
        bound=(1<<(w+80))*(a+b)**d + D*(2**e+1)*b**d
        u=bound.bit_length()+1
        def pack(xs,k):
            return sum((v+2**(k-1))<<(k*j) for j,v in enumerate(xs))
        v=pack([y for _,_,y in rs],e)
        cols=[pack([c[k]*(D//x) if k<len(c) else 0 for c,x,_ in rs],w) for k in range(d+1)]
        if panels:
            words=sum(vv<<(j*w*28) for j,vv in enumerate(cols))
            pieces=hex(words)
            if chunk:
                gap=28*w*chunk
                pieces='['+','.join(hex((words>>(k*gap))%2**gap) for k in range((len(cols)+chunk-1)//chunk))+']'
            out+=f'def p{i} : Packet := ⟨{a},{b},{D},{w},{e},{u},{hex(v)},{d},{pieces}⟩\n'
        else:
            out+=f'def p{i} : Packet := ⟨{a},{b},{D},{w},{e},{u},{hex(v)},['+',\n'.join(map(hex,cols))+']⟩\n'
        out+=f'theorem ok{i} : check p{i} = true := by decide +kernel\n#print axioms ok{i}\n'
        meta.append(dict(index=int(i),degree=d,coefficient_bits=w,lane_bits=u,den_bits=D.bit_length()))
    (W/(name+'.lean')).write_text(out+'end\nend VectorRows\n')
    if panels: meta=dict(panels=selected,packets=meta)
    (W/(name+'.json')).write_text(json.dumps(meta,allow_nan=False)+'\n')
if __name__=='__main__':build(sys.argv[1],sys.argv[2],*map(int,sys.argv[3:]))
