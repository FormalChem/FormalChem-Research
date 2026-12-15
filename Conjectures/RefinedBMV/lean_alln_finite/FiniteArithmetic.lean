import Std

namespace RefinedBMV.AllNCubicFinite

structure Term where
  weight : Int
  c : Nat
  s : Nat
  t : Nat
deriving Repr

inductive Form where
  | terms (degree : Nat) (ts : List Term)
  | add (a b : Form)
  | sub (a b : Form)
  | mul (a b : Form)
  | scale (coeff : Int) (a : Form)
  | pow (a : Form) (n : Nat)
deriving Inhabited

namespace Form

def deg : Form → Nat
  | .terms d _ => d
  | .add a _ | .sub a _ | .scale _ a => a.deg
  | .mul a b => a.deg+b.deg
  | .pow a n => a.deg*n

def valid : Form → Bool
  | .terms d ts => ts.all fun t => t.c+t.s+t.t == d
  | .add a b | .sub a b => a.valid && b.valid && a.deg == b.deg
  | .mul a b => a.valid && b.valid
  | .scale _ a | .pow a _ => a.valid

def val (c s t : Int) : Form → Int
  | .terms _ ts => (ts.map fun e => e.weight * c^e.c * s^e.s * t^e.t).sum
  | .add a b => a.val c s t + b.val c s t
  | .sub a b => a.val c s t - b.val c s t
  | .mul a b => a.val c s t * b.val c s t
  | .scale k a => k * a.val c s t
  | .pow a n => (a.val c s t)^n

/-- Absolute coefficient sum after C,S,T become C,C+u,C+u+v. -/
def bound : Form → Nat
  | .terms _ ts => (ts.map fun e => e.weight.natAbs * 2^e.s * 3^e.t).sum
  | .add a b | .sub a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound
  | .scale k a => k.natAbs * a.bound
  | .pow a n => a.bound^n

def euler (tAxis : Bool) : Form → Form
  | .terms d ts => .terms d (ts.map fun e => {e with weight := e.weight * (if tAxis then e.t else e.s : Nat)})
  | .add a b => .add (euler tAxis a) (euler tAxis b)
  | .sub a b => .sub (euler tAxis a) (euler tAxis b)
  | .mul a b => .add (.mul (euler tAxis a) b) (.mul a (euler tAxis b))
  | .scale k a => .scale k (euler tAxis a)
  | .pow a n => if n == 0 then .terms 0 [] else .scale n (.mul (.pow a (n-1)) (euler tAxis a))

end Form

def triangle (n : Nat) : List (Nat × Nat) :=
  (List.range (n+1)).flatMap fun k => (List.range (k+1)).map fun j => (k,j)

def rootIndex (n : Nat) := if n % 3 == 0 then 1 else 3

inductive Slice where | full | left | right

def sliceTerm (a : Slice) (w : Int) (i j k : Nat) : Term :=
  match a with
  | .full => ⟨w,i,j,k⟩
  | .left => ⟨w,i+j,0,k⟩
  | .right => ⟨w,0,i+j,k⟩

def kernelForm (n r : Nat) (a : Slice) : Form :=
  let mid := r*n/3
  let body := (triangle n).map fun (k,j) => sliceTerm a 1 (r*(k-j)) (r*j) (r*(n-k))
  .terms (r*n) (sliceTerm a (-((((n+1)*(n+2)/2) : Nat) : Int)) mid mid mid :: body)

def zForm (m : Nat) (d : Form) : Form :=
  .sub (.add (.scale (-4) ((d.euler false).euler true))
    (.scale (2*m) (.add (d.euler false) (d.euler true)))) (.scale ((m:Int)^2) d)

def pForm (m : Nat) (q : Form) : Form :=
  let qs := q.euler false
  let qt := q.euler true
  .sub (.add (.sub (.mul qs qt) (.scale 2 (.mul q (qs.euler true))))
    (.scale m (.mul q (.add qs qt)))) (.scale ((m:Int)^2) (.pow q 2))

/-- Coefficients of the diagonal divided by (T-U)^2, from the low end in T. -/
def diagResidual (n r : Nat) (right : Bool) : Form :=
  let m := r*n
  let mid := m/3
  let raw (i : Nat) : Int :=
    (if i%r == 0 then (n+1-i/r : Nat) else 0) -
    (if i == mid then (((n+1)*(n+2)/2) : Int) else 0)
  .terms (m-2) ((List.range (m-1)).map fun k =>
    let h := ((List.range (k+1)).map fun i => ((k+1-i : Nat):Int) * raw i).sum
    if right then ⟨h,0,m-2-k,k⟩ else ⟨h,m-2-k,0,k⟩)

def gapForm : Form :=
  .mul (.terms 1 [⟨1,0,0,1⟩,⟨-1,1,0,0⟩]) (.terms 1 [⟨1,0,0,1⟩,⟨-1,0,1,0⟩])

/-- Euler product rule for Q = g² h, with g³ divided out of P. -/
def reducedP (m : Nat) (g h : Form) : Form :=
  let gs := g.euler false
  let gt := g.euler true
  let hs := h.euler false
  let ht := h.euler true
  let linear := Form.add (.mul gs (.mul h ht)) (.mul gt (.mul h hs))
  let second := Form.mul g (.sub (.mul hs ht) (.scale 2 (.mul h (hs.euler true))))
  let first := Form.add (.scale 2 (.mul (.pow h 2) (.add gs gt))) (.mul g (.mul h (.add hs ht)))
  .sub (.add (.sub second (.add (.scale 2 linear) (.scale 4 (.mul (gs.euler true) (.pow h 2)))))
    (.scale m first)) (.scale ((m:Int)^2) (.mul g (.pow h 2)))

def guard (w k : Nat) : Nat := ((2^((w+1)*k)-1)/(2^(w+1)-1))*2^w

def signedDigits (w slots : Nat) (x : Int) : Bool :=
  decide (0 ≤ x) && (x.toNat &&& guard w slots == 0)

end RefinedBMV.AllNCubicFinite
