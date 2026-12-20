import FiniteChecks

namespace RefinedBMV.AllNCubicFinite

/-- Balanced evaluation factors out the common T power before merging rows. -/
def mergeRows (t : Int) (a b : Nat × Int) : Nat × Int :=
  let k := min a.1 b.1
  (k, a.2*t^(a.1-k) + b.2*t^(b.1-k))

def treeRows (s t : Int) : Nat → List Term → Nat × Int
  | 0, ts => (0,rows 1 s t 0 0 ts)
  | _+1, [] => (0,0)
  | _+1, [e] => (e.t,e.weight*s^e.s)
  | fuel+1, e::f::es =>
    let ts := e::f::es
    let k := ts.length/2
    mergeRows t (treeRows s t fuel (ts.take k)) (treeRows s t fuel (ts.drop k))

def Form.tree (s t : Int) : Form → Int
  | .terms _ ts =>
    let (k,v) := treeRows s t (ts.length.log2+2) ts
    v*t^k
  | .add a b => a.tree s t+b.tree s t
  | .sub a b => a.tree s t-b.tree s t
  | .mul a b => a.tree s t*b.tree s t
  | .scale k a => k*a.tree s t
  | .pow a n => (a.tree s t)^n

/-- Split the last products into packed v-row blocks of width M.
The low and high columns each include the appropriate half of the
low-by-low product. Their signed difference reconstructs A*B-P² exactly. -/
def productBand (high : Bool) (M a b p : Int) : Int :=
  let a0 := a%M
  let b0 := b%M
  let p0 := p%M
  let a1 := a/M
  let b1 := b/M
  let p1 := p/M
  if high then
    (a0*b0)/M-(p0*p0)/M + a0*b1+a1*b0-2*p0*p1 + M*(a1*b1-p1*p1)
  else (a0*b0)%M-(p0*p0)%M

def bandSlots (n : Nat) :=
  let d := (square n).deg
  (d/2+1)*(d+1)

def bandDigits (w slots : Nat) (x : Int) : Bool :=
  let base := (1:Nat) <<< (w+1)
  let mask := (((1:Nat) <<< ((w+1)*slots))-1)/(base-1)*((1:Nat) <<< w)
  decide (0 ≤ x) && (x.toNat &&& mask == 0)

def bandCheck (n : Nat) (high : Bool) : Bool :=
  let f := square n
  let d := f.deg
  let w := f.bound.log2+1
  let r := d+1
  let base : Int := (2:Nat)^(w+1)
  let s := 1+base
  let t := s+base^r
  let dz := (z n).tree s t
  let dh := (h n).tree s t
  let dp := (reduced n).tree s t
  let cut := bandSlots n
  let M : Int := (1:Nat) <<< ((w+1)*cut)
  let val := productBand high M (dz*dh) (dz*dh*dh) dp
  if high then bandDigits w (d*r+d+1-cut) val
  else decide (val < M) && bandDigits w cut val

end RefinedBMV.AllNCubicFinite
