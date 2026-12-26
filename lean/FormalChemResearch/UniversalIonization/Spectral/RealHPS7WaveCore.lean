module

public import Init

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.HPS7Wave

/-- Exact fractions. Arithmetic does not reduce common factors. -/
structure Q where
  n : Int
  d : Nat
  pos : 0 < d := by decide

instance (n : Nat) : OfNat Q n := ⟨⟨n, 1, by decide⟩⟩
instance : Add Q := ⟨fun a b => ⟨a.n*b.d+b.n*a.d, a.d*b.d, Nat.mul_pos a.pos b.pos⟩⟩
instance : Neg Q := ⟨fun a => ⟨-a.n, a.d, a.pos⟩⟩
instance : Sub Q := ⟨fun a b => a + -b⟩
instance : Mul Q := ⟨fun a b => ⟨a.n*b.n, a.d*b.d, Nat.mul_pos a.pos b.pos⟩⟩

def Q.inv (a : Q) : Q :=
  match a.n with
  | .ofNat 0 => 0
  | .ofNat (n+1) => ⟨a.d, n+1, Nat.zero_lt_succ _⟩
  | .negSucc n => ⟨-(a.d:Int), n+1, Nat.zero_lt_succ _⟩

instance : Div Q := ⟨fun a b => a * b.inv⟩

def Q.ceil (a : Q) : Int := -((-a.n).ediv a.d)

structure Term where
  degree : Fin 4
  rate : Q
  frequency : Q
  coefficient : Q

abbrev Code := Int × Int
abbrev Row := Nat × Nat
abbrev Step := Fin 6 × Row

def six (a b c d e f : Row) (j : Fin 6) : Row :=
  match j.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

structure Entry where
  term : Term
  weight : Int
  rotations : Fin 6 → Row

/-- Consecutive entries of equal degree and weight sign. Their expansion
is checked against the entry list before applying the soundness theorem. -/
structure Block where
  degree : Fin 4
  negative : Bool
  weights : List Nat

def signed (negative : Bool) (n : Int) := if negative then -n else n

def Block.expand (v : Block) : List (Fin 4 × Int) :=
  v.weights.map fun (w : Nat) => (v.degree, signed v.negative w)

structure Params where
  kappa : Q
  total : Q
  slow : Q
  fast : Q
  entries : List Entry
  blocks : List Block

def scale : Int := 1099511627776

/-- Fixed-point Taylor enclosure of exp, followed by repeated squaring.
Only the input to the enclosure needs the canonical numerator and denominator. -/
def halve (p q : Int) (fuel k : Nat) : Nat × Int :=
  match fuel with
  | 0 => (k, q)
  | n+1 => if 4 * p.natAbs ≤ q.toNat then (k,q) else halve p (2*q) n (k+1)

def roundUp (a b : Int) : Int := -((-a).ediv b)

def mulInterval (lo hi p q : Int) : Code :=
  if 0 ≤ p then ((lo*p).ediv q, roundUp (hi*p) q)
  else ((hi*p).ediv q, roundUp (lo*p) q)

def taylor (p q : Int) : Nat → Code × Code
  | 0 => ((scale,scale),(scale,scale))
  | n+1 =>
    let (t,s) := taylor p q n
    let v := mulInterval t.1 t.2 p (q*(n+1 : Nat))
    (v, (s.1 + v.1, s.2 + v.2))

def baseExp (p q : Int) : Code :=
  let (t,s) := taylor p q 10
  let m := max (t.1.natAbs : Int) (t.2.natAbs : Int)
  let rem := roundUp (2*m*p.natAbs) (q*11)
  (max 0 (s.1-rem), s.2+rem)

def squareInterval (v : Code) : Code :=
  ((v.1*v.1).ediv scale, roundUp (v.2*v.2) scale)

def squares : Nat → Code → Code
  | 0, v => v
  | n+1, v => squares n (squareInterval v)

def upperExp (x : Q) : Q :=
  let g := x.n.natAbs.gcd x.d
  let p := x.n / g
  let q := x.d / g
  if 4*p.natAbs ≤ 2^20*q then
    let (k,d) := halve p q 20 0
    ⟨(squares k (baseExp p d)).2, 1099511627776, by decide⟩
  else 1

/-- Each component occupies 42 bits with a bias of 2^40. -/
def bias : Nat := 1099511627776

def first : Option Row → Row
  | none => (2*bias,bias)
  | some p => (p.1 % 4398046511104, p.2 % 4398046511104)

def rest : Option Row → Option Row
  | none => none
  | some p => some (p.1/4398046511104, p.2/4398046511104)

def distance (a b : Nat) : Nat := a-b + (b-a)

/-- The coordinates of the rotation and both rows are biased by 2^40.
Expand the complex product before differencing so all operands are natural. -/
def transition (a b r : Row) : Bool :=
  let x := a.1
  let y := a.2
  let u := r.1
  let v := r.2
  let re := distance ((b.1+x+u)*bias + y*v) ((bias+y+v)*bias + x*u)
  let im := distance ((b.2+x+y+u+v)*bias) (3*bias*bias + x*v + y*u)
  decide (re + im ≤ 6597069766656)

def moves (h : Fin 6) : List Entry → Option Row → Option Row → Bool
  | [], _, _ => true
  | v::vs, a, b => transition (first a) (first b) (v.rotations h) &&
      moves h vs (rest a) (rest b)

/-- Subdivide the cubic Bernstein form at the midpoint, clearing a factor 8. -/
structure Cubic where
  a : Int
  b : Int
  c : Int
  d : Int

def Cubic.left (p : Cubic) : Cubic :=
  ⟨8*p.a, 4*(p.a+p.b), 2*(p.a+2*p.b+p.c), p.a+3*p.b+3*p.c+p.d⟩

def Cubic.right (p : Cubic) : Cubic :=
  ⟨p.a+3*p.b+3*p.c+p.d, 2*(p.b+2*p.c+p.d), 4*(p.c+p.d), 8*p.d⟩

def Cubic.check (p : Cubic) (m : Int) : Nat → Bool
  | 0 => decide (m ≤ p.a ∧ m ≤ p.b ∧ m ≤ p.c ∧ m ≤ p.d)
  | n+1 =>
    if decide (m ≤ p.a ∧ m ≤ p.b ∧ m ≤ p.c ∧ m ≤ p.d) then true
    else decide (m ≤ p.a ∧ m ≤ p.d) && p.left.check (8*m) n && p.right.check (8*m) n

def polynomial (a b c d : Int) : Cubic :=
  ⟨3*a-3*b+3*c-3*d, 3*a-b-3*c+9*d, 3*a+b-3*c-9*d, 3*a+3*b+3*c+3*d⟩

/-- Dot product on base-2^42 digits, before removing the common bias. -/
def dot : List Nat → Nat → Nat
  | [], _ => 0
  | w::ws, x => w*(x%4398046511104) + dot ws (x/4398046511104)

def weighted (ws : List Nat) (x : Option Nat) : Int :=
  let shift := ws.sum * bias
  match x with
  | none => shift
  | some r => (dot ws r : Int) - shift

def skipDigits (n : Nat) (x : Option Nat) : Option Nat :=
  x.map fun r => r / 4398046511104^n

def sums : List Block → Option Nat → Fin 4 → Int
  | [], _, _ => 0
  | v::vs, x, l =>
    (if v.degree = l then signed v.negative (weighted v.weights x) else 0) +
      sums vs (skipDigits v.weights.length x) l

def endpoint (c : Params) (pen e : Q) (p : Option Row) : Bool :=
  let target := 32985348833280000000000 * (pen+e*c.total-(1-c.kappa)/2)
  let z := sums c.blocks (p.map Prod.fst)
  (polynomial (z 0) (z 1) (z 2) (z 3)).check target.ceil 16

/-- The radius and accumulated rounding error are measured in fixed units.
The previous row is carried across every boundary, including shard boundaries. -/
structure State where
  index : Nat
  count : Nat
  row : Option Row
  deriving DecidableEq

def radius (i : Nat) : Q := ⟨3*i, 8192, by decide⟩

def error (i : Nat) : Q :=
  (⟨i, 1, by decide⟩ : Q) * (1/1000000000 + 6/1099511627776)

def advance (s : State) (h : Fin 6) (b : Row) : State :=
  ⟨s.index + 2^h.val, s.count+1, some b⟩

def penalty (c : Params) (i : Nat) (h : Fin 6) : Q :=
  let x := radius i
  let δ := radius (2^h.val)
  (c.slow * upperExp (-2*x) + c.fast * upperExp (-(69/20)*x)) * (δ*δ) / 8

def checkWaveCell (c : Params) (s : State) (h : Fin 6) (b : Row) : Bool :=
  let pen := penalty c s.index h
  moves h c.entries s.row (some b) &&
    endpoint c pen (error s.count) s.row &&
    endpoint c pen (error (s.count+1)) (some b)

def checkWavePart (c : Params) (s t : State) : List Step → Bool
  | [] => decide (s = t)
  | (h,b)::xs => checkWaveCell c s h b && checkWavePart c (advance s h b) t xs

theorem checkWavePart_append {c : Params} {s t u : State} {xs ys : List Step}
    (h : checkWavePart c s t xs = true) (g : checkWavePart c t u ys = true) :
    checkWavePart c s u (xs ++ ys) = true := by
  induction xs generalizing s with
  | nil =>
    have e : s = t := of_decide_eq_true h
    exact e.symm ▸ g
  | cons x xs ih =>
    obtain ⟨j,b⟩ := x
    simp only [List.cons_append, checkWavePart, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

end AtomicIonization.Unconditional.HPS7Wave
