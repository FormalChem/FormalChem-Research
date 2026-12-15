import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PerdewSunSchurPSD
namespace Contrast

/-- Rational arithmetic with a positive denominator stored as its predecessor.
Only additions need reduction to keep the Bernstein coefficients small. -/
structure Q where
  num : Int
  pred : Nat

def Q.den (x : Q) := x.pred + 1
def Q.ofInt (n : Int) : Q := ⟨n, 0⟩
def Q.reduce (n : Int) (d : Nat) : Q :=
  let g := n.natAbs.gcd d
  ⟨n / (g : Int), d / g - 1⟩

instance (n : Nat) : OfNat Q n := ⟨Q.ofInt n⟩
instance : Neg Q := ⟨fun x => ⟨-x.num, x.pred⟩⟩
instance : Add Q := ⟨fun x y =>
  Q.reduce (x.num * y.den + y.num * x.den) (x.den * y.den)⟩
instance : Sub Q := ⟨fun x y => x + -y⟩
instance : Mul Q := ⟨fun x y => ⟨x.num * y.num, x.den * y.den - 1⟩⟩
instance : Pow Q Nat := ⟨fun x n => ⟨x.num ^ n, x.den ^ n - 1⟩⟩
def Q.inv (x : Q) : Q :=
  match x.num with
  | .ofNat 0 => 0
  | .ofNat (n+1) => ⟨x.den, n⟩
  | .negSucc n => ⟨-(x.den : Int), n⟩
instance : Div Q := ⟨fun x y => x * y.inv⟩

def Q.le (x y : Q) := decide (x.num * y.den ≤ y.num * x.den)
def Q.abs (x : Q) := if x.le 0 then -x else x
def Q.posPart (x : Q) := if x.le 0 then 0 else x
def Q.nearest (x : Q) : Int := (2*x.num + x.den) / (2*(x.den : Int))
def Q.round (x : Q) : Q := Q.ofInt (x * 10^14).nearest / 10^14

def nine (f : Nat → Q) : Q :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8)))))))

def row (a b c d e f g h i : Q) : Nat → Q
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h | _ => i

def basis (i : Nat) : Nat → Q
  | 0 => row 1 1 1 1 1 1 1 1 1 i
  | 1 => row (-1/2) (-3/8) (-1/4) (-1/8) 0 (1/8) (1/4) (3/8) (1/2) i
  | 2 => row (1/4) (1/8) (1/28) (-1/56) (-1/28) (-1/56) (1/28) (1/8) (1/4) i
  | 3 => row (-1/8) (-1/32) (1/112) (3/224) 0 (-3/224) (-1/112) (1/32) (1/8) i
  | 4 => row (1/16) 0 (-1/112) 0 (3/560) 0 (-1/112) 0 (1/16) i
  | 5 => row (-1/32) (1/128) (1/448) (-3/896) 0 (3/896) (-1/448) (-1/128) (1/32) i
  | 6 => row (1/64) (-1/128) (1/448) (1/896) (-1/448) (1/896) (1/448) (-1/128) (1/64) i
  | 7 => row (-1/128) (3/512) (-1/256) (1/512) 0 (-1/512) (1/256) (-3/512) (1/128) i
  | _ => row (1/256) (-1/256) (1/256) (-1/256) (1/256) (-1/256) (1/256) (-1/256) (1/256) i

def sinPoly (z : Q) : Q := z^1 / 1 - z^3 / 6 + z^5 / 120 - z^7 / 5040 + z^9 / 362880 - z^11 / 39916800 + z^13 / 6227020800 - z^15 / 1307674368000 + z^17 / 355687428096000 - z^19 / 121645100408832000 + z^21 / 51090942171709440000 - z^23 / 25852016738884976640000 + z^25 / 15511210043330985984000000 - z^27 / 10888869450418352160768000000 + z^29 / 8841761993739701954543616000000

def piCenter : Q := 314159265358979323846 / 10^20
def shift (b : Bool) (n : Int) : Q := (if b then 1/2 else 0) - 2*Q.ofInt n

structure Sample where
  turns : Int
  z : Q
  value : Q

def sample (x : Q) (b : Bool) : Sample :=
  let n := ((x + (if b then 1/2 else 0)*piCenter)/(2*piCenter)).nearest
  let z := (x + shift b n * piCenter).round
  ⟨n, z, (sinPoly z).round⟩

def sampleOK (x : Q) (b : Bool) : Bool :=
  let s := sample x b
  let d := shift b s.turns
  ((x + d*piCenter - s.z).abs + d.abs / 10^20 +
    s.z.abs^30 / 265252859812191058636308480000000 + (sinPoly s.z - s.value).abs).le (1/10^12)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def phase (j : Nat) (s c : Q) : Q :=
  match j % 4 with
  | 0 => s | 1 => c | 2 => -s | _ => -c

structure Model where
  coeff : Nat → Q
  error : Q

def Model.add (p q : Model) : Model :=
  ⟨fun j => p.coeff j + q.coeff j, p.error + q.error⟩

def base (a h : Q) : Model :=
  ⟨row (1/2 - 9/13*(a+h/2)) (-(9/13)*h) 0 0 0 0 0 0 0, 0⟩

def atom (a h : Q) (p : Q × Q) : Model :=
  let k := p.1
  let w := p.2
  let x := k*(a+h/2)
  let s := (sample x false).value
  let c := (sample x true).value
  ⟨fun j => (w/k) * (k*h)^j / Q.ofInt (factorial j) * phase j s c,
    w/k * ((k*h/2)^9 / 362880 +
      nine fun j => (k*h/2)^j / Q.ofInt (factorial j) * (1/10^12))⟩

def model (a h : Q) (l : List (Q × Q)) : Model :=
  l.foldr (fun p q => (atom a h p).add q) (base a h)

def Model.upper (p : Model) (a h : Q) : Q :=
  h * nine fun i =>
    ((nine fun j => p.coeff j * basis i j) + p.error).posPart *
      ((a+h*Q.ofInt (i+1 : Nat)/10)/9)

end Contrast

open Contrast

def cellOKFor (l : List (Q × Q)) (c : Q × Q × Nat) : Bool :=
  let a := c.1
  let h := c.2.1 - a
  (l.all fun p => sampleOK (p.1*(a+h/2)) false && sampleOK (p.1*(a+h/2)) true) &&
    ((model a h l).upper a h).le (Q.ofInt c.2.2 / 10^12)

/-- Stage 3 variable-contact witness, with frequencies and weights in that order. -/
def contrastAtoms : List (Q × Q) := [
  (8637513/1000000, 1729441/500000),
  (12725307/1000000, 675771/100000),
  (987431/62500, 5464993/1000000),
  (1147451/62500, 916491/100000),
  (548287/25000, 10434861/1000000),
  (24334803/1000000, 292803/62500),
  (26518791/1000000, 7335221/1000000),
  (179031/6250, 2784737/500000),
  (31767531/1000000, 7703451/1000000),
  (1416519/40000, 4337397/1000000),
  (4702827/125000, 456213/200000),
  (40900399/1000000, 2398061/1000000),
  (5623639/125000, 57597/62500),
  (48057451/1000000, 181479/1000000),
  (25445067/500000, 57493/500000),
  (56869243/1000000, 34439/1000000),
  (60095249/1000000, 20237/1000000),
  (62815703/1000000, 27339/1000000),
  (2067297/31250, 1523/125000)]

/-- Each triple stores the two endpoints and the area upper bound in units of 10⁻¹². -/
def contrastCells : List (Q × Q × Nat) := [
  (0, 3/64, 2633173910),
  (3/64, 3/32, 10415207385),
  (3/32, 9/64, 10363782252),
  (9/64, 3/16, 3701739418),
  (3/16, 27/128, 261258793),
  (27/128, 57/256, 14805035),
  (57/256, 15/64, 281450),
  (15/64, 9/32, 45562467),
  (9/32, 39/128, 15297166),
  (39/128, 81/256, 956796),
  (81/256, 21/64, 0),
  (21/64, 3/8, 4347237),
  (3/8, 51/128, 1070896),
  (51/128, 27/64, 0),
  (27/64, 15/32, 929444),
  (15/32, 33/64, 78370),
  (33/64, 9/16, 529413),
  (9/16, 39/64, 109731),
  (39/64, 21/32, 264887),
  (21/32, 45/64, 96101),
  (45/64, 3/4, 75398),
  (3/4, 51/64, 66857),
  (51/64, 27/32, 9146),
  (27/32, 57/64, 120576),
  (57/64, 15/16, 0),
  (15/16, 63/64, 319028),
  (63/64, 33/32, 0),
  (33/32, 135/128, 0),
  (135/128, 69/64, 149982),
  (69/64, 9/8, 0),
  (9/8, 75/64, 0),
  (75/64, 303/256, 0),
  (303/256, 153/128, 0),
  (153/128, 39/32, 0),
  (39/32, 21/16, 0),
  (21/16, 45/32, 0),
  (45/32, 93/64, 0),
  (93/64, 189/128, 0),
  (189/128, 3/2, 0),
  (3/2, 51/32, 0),
  (51/32, 27/16, 0),
  (27/16, 57/32, 0),
  (57/32, 15/8, 0),
  (15/8, 63/32, 0),
  (63/32, 33/16, 0),
  (33/16, 69/32, 0),
  (69/32, 9/4, 0),
  (9/4, 75/32, 0),
  (75/32, 153/64, 0),
  (153/64, 309/128, 0),
  (309/128, 621/256, 0),
  (621/256, 2487/1024, 0),
  (2487/1024, 1245/512, 77679),
  (1245/512, 39/16, 0),
  (39/16, 81/32, 0),
  (81/32, 21/8, 0),
  (21/8, 45/16, 0),
  (45/16, 3, 0),
  (3, 99/32, 0),
  (99/32, 51/16, 0),
  (51/16, 27/8, 0),
  (27/8, 57/16, 0),
  (57/16, 15/4, 0),
  (15/4, 63/16, 0),
  (63/16, 33/8, 0),
  (33/8, 69/16, 0),
  (69/16, 9/2, 0),
  (9/2, 75/16, 0),
  (75/16, 39/8, 0),
  (39/8, 81/16, 0),
  (81/16, 21/4, 0),
  (21/4, 87/16, 0),
  (87/16, 45/8, 0),
  (45/8, 93/16, 0),
  (93/16, 6, 0)]

theorem contrast_dimensions : contrastAtoms.length = 19 ∧ contrastCells.length = 75 := by
  decide +kernel

/-- Check each cell separately so kernel normalization can release its cache between cells. -/
private theorem prepend_checked {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : p x = true) (t : xs.all p = true) : (x :: xs).all p = true := by
  rw [List.all_cons, h, t]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 100000000 in
theorem contrast_cells_checked : contrastCells.all (cellOKFor contrastAtoms) = true := by
  unfold contrastCells
  iterate 75
    apply prepend_checked
    · decide +kernel
  rfl

end PerdewSunSchurPSD
