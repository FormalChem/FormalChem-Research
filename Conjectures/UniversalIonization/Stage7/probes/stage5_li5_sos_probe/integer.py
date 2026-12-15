from compact import *
import re
GRID=10**12
CELLS=[list(map(Q,line.split(','))) for line in re.findall(r'⟨([^⟩]+)⟩',FAST.read_text().split('def screenCells : List Cell := ')[1].split('def checkQuadratic')[0])]
MOM=[(b,lam,lam/(2*d)) for b,d,lam in zip(geo.B_MOM,geo.D_MOM,geo.RATE)]+[(Q(0),Q(0),Q(0))]
S=math.lcm(GRID,*[q.denominator for c in CELLS+MOM for q in c])
def int_core():
    cells=[(int(l*100),int(h*100),int(m*S),int(t*S)) for l,h,m,t in CELLS]
    mom=[(int(b*100),int(l*S),int(j*S)) for b,l,j in MOM]
    return compact_source().split('def rat ')[0]+f"""
def scaleS : Int := {S}
def loGrid : Int := {GRID}
def cells : List (Int × Int × Int × Int) := {cells}
def moments (i : Nat) : Int × Int × Int :=
  if i=0 then {mom[0]} else if i=1 then {mom[1]} else {mom[2]}
"""+r"""
def lower (i : Nat) (d W l h slope floor : Int) : Bool :=
  let D := d*100
  let (B,A,J) := moments i
  let b := B*d
  let a := A*W
  let j := J*W*sq D
  let low := floor * (scaleS / loGrid) * W * sq D
  cells.all fun (x,y,m,t) =>
    let r := max (x*d) (l*100)
    let s := min (y*d) (h*100)
    let p := (slope*scaleS-m*W)*D
    let c := -(t*W*sq D)-low
    let f := fun z => p*z+c
    let g := fun z => f z + a*sq (z-b)-j
    let v := max b r
    decide (s < r) ||
      ((decide (b ≤ r) || (decide (0 ≤ f r) && decide (0 ≤ f (min s b)))) &&
        (decide (s < v) || (decide (0 ≤ g v) && decide (0 ≤ g s) &&
          (decide (a = 0) || decide (-p < 2*a*(v-b)) || decide (2*a*(s-b) < -p) ||
            decide (sq p ≤ 4*a*(f b-j))))))
def sum5 (f : Nat → Int) := f 0+f 1+f 2+f 3+f 4
def dot (v : Nat → Int) (off rows i j : Nat) :=
  ((List.range rows).map fun t => v (off+5*t+i)*v (off+5*t+j)).sum
def check (d W : Int) (w rowsU rowsV : Nat) (covers : List Nat) (floors : Nat) : Bool :=
  let z := readZ w
  let l := fun i => z (2*i)
  let h := fun i => z (2*i+1)
  let K := fun i j => if i=j then 0 else z (10+idx (min i j) (max i j))
  let s := fun i => z (20+i)
  let u := fun k => z (25+3*k)
  let y := fun k => z (26+3*k)
  let m := fun k => z (27+3*k)
  let U := dot z 55 rowsU
  let V := dot z (55+5*rowsU) rowsV
  let C := 8*sq (h 0*h 1*h 2*h 3*h 4)
  let c := fun i => C/(8*sq (h i))*(2*sq (h i)+5*sq d)
  let constant := -(sum5 fun i => c i * ((sum5 fun j => sq (K i j))+sq (s i))+C*(U i i+V i i))
  let slope := fun i => -3*W+((pairs.map fun (j,k) =>
     if i=j then u (idx j k) else if i=k then y (idx j k) else 0).sum)
  let total := (constant + C*W*(pairs.map fun (i,j) => m (idx i j)).sum)*loGrid +
    C*W*W*sum5 (readZ floors)
  decide (0 < d) && decide (0 < W) && (covers.length == 10) &&
    (ids.all fun i => decide (0 ≤ l i ∧ l i ≤ h i ∧ 0 < h i ∧ h i ≤ 700*d) &&
       lower i d W (l i) (h i) (slope i) (readZ floors i)) &&
    decide (77*C*W*W*loGrid ≤ 2*total) &&
    ((pairs.zip covers).all fun ((i,j),coverData) =>
      let k := idx i j
      let g := -2*(c i*(W-s i)+c j*(W-s j))*K i j -
        2*sum5 (fun t => c t*K t i*K t j) - 2*C*U i j
      let b := C*V i j
      let red : Int := Nat.gcd (C*W).natAbs (Nat.gcd g.natAbs b.natAbs)
      let scale := C*W/red
      cover (checkSeg (l i) (h i) (l j) (h j) d (scale*W)
        (u k*scale) (y k*scale) (m k*scale)
        (g/red) (b/red)) coverData 0 1024)
end Probe
"""
def enrich(r):
    d,W,w,*_=r['args'].split()
    d=int(d);W=int(W);w=int(w,16)
    def z(i):
        a=(w>>(64*i))%(1<<64)
        return a//2 if a%2==0 else -(a//2)-1
    slope=[Q(-3)]*5
    for k,(i,j) in enumerate(geo.PAIRS):
        slope[i]+=Q(z(25+3*k),W);slope[j]+=Q(z(26+3*k),W)
    vals=[math.floor(GRID*geo.min_1d_q(i,Q(z(2*i),d),Q(z(2*i+1),d),slope[i])) for i in range(5)]
    words=[2*x if x>=0 else -2*x-1 for x in vals]
    if max(words)>=2**64:raise ValueError('floor overflow')
    return dict(r,args=r['args']+' '+hex(sum(a<<(64*i) for i,a in enumerate(words))))
if __name__=='__main__':
    rec=[enrich(r) for r in json.loads((HERE/'compactInputs.json').read_bytes())[:int(sys.argv[1])]]
    print(len(CELLS),MOM,S,flush=True)
    bench(rec,'integer'+str(len(rec)),int_core())
