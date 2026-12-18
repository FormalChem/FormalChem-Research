import Lean.Elab.Term
namespace RefinedBMV.Phase5R5

/- Read hexadecimal bytes in groups of fifteen digits to keep the parser's
accumulator small. Only the resulting natural numeral enters the expression. -/
open Lean Elab Term in
elab "digits " data:str : term => do
  let mut v := 0
  let mut w := 0
  let mut n := 0
  for byte in data.getString.toUTF8 do
    let c := byte.toNat
    let d ← if 48 ≤ c && c ≤ 57 then pure (c-48)
      else if 97 ≤ c && c ≤ 102 then pure (c-87)
      else throwError "expected lowercase hexadecimal digits"
    w := w * 16 + d
    n := n+1
    if n == 15 then
      v := v * 1152921504606846976 + w
      w := 0
      n := 0
  return mkRawNatLit (v * 16^n + w)

structure Knot where
  a : Int
  b : Int

structure Strip where
  a : Int
  b : Int
  payload : Nat

structure AffineSource where
  width : Nat
  xs : List Knot
  ys : List Strip

/-- Split a word into two blocks at every level. At depth zero the entire
remaining word must fit below the midpoint, including any extra high lanes. -/
def laneCheck (base half : Nat) : Nat → Nat → Bool
  | 0, z => Nat.ble z (half - 1)
  | k + 1, z =>
    let b := Nat.pow base (Nat.pow 2 k)
    Nat.beq z 0 || (laneCheck base half k (Nat.mod z b) &&
      laneCheck base half k (Nat.div z b))

structure Word where
  key : Nat
  pos : Nat
  neg : Nat

def wordStep (x y : Word) : Word :=
  if Nat.ble x.key y.key then
    ⟨y.key, Nat.mul y.pos (y.key-x.key), Nat.mul y.neg (y.key-x.key)⟩
  else
    ⟨y.key, Nat.mul y.neg (x.key-y.key), Nat.mul y.pos (x.key-y.key)⟩

def wordSweep (B d : Nat) : Nat → List Word → Bool
  | _, [] => true
  | 0, _::_ => false
  | k+1, x::xs =>
    let p := xs.foldl (fun s y => Nat.add s y.pos) x.pos
    let q := xs.foldl (fun s y => Nat.add s y.neg) x.neg
    Nat.ble q p && laneCheck B (B/2) d (Nat.sub p q) &&
      wordSweep B d k (xs.map (wordStep x))

def spread (A B : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,v => Nat.add (Nat.mod v A) (Nat.mul B (spread A B n (Nat.div v A)))

def offset (w B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(w-1) + B * offset w B n

def keyOf (B K : Nat) (a b : Int) := (a * (B:Int) + (a+b) + K).toNat

def Strip.key (B K : Nat) (y : Strip) := keyOf B K y.a y.b

def multiplier (B K : Nat) (pre : List Strip) (y : Strip) : Nat :=
  pre.foldl (fun w x => Nat.mul w (Nat.sub (y.key B K) (x.key B K))) 1

def weightedData (B K : Nat) (pre ys : List Strip) :=
  ys.map fun y => (y.payload,multiplier B K pre y)

def extract (w B v : Nat) : Nat :=
  let A := Nat.pow 2 w
  let z := offset w A 13
  if Nat.beq v z then spread A B 13 z else spread A B 13 v

def rawColumn (w B i : Nat) (data : List (Nat × Nat)) : Nat :=
  let A := Nat.pow 2 w
  let m := Nat.pow A 13
  let shift := Nat.pow m i
  data.foldl (fun z y =>
    let v := Nat.mod (Nat.div y.1 shift) m
    Nat.add z (Nat.mul y.2 (extract w B v))) 0

def biasColumn (w B : Nat) (data : List (Nat × Nat)) : Nat :=
  Nat.mul (offset w B 13) (data.foldl (fun a y => Nat.add a y.2) 0)

def directWords (s : AffineSource) (B K : Nat) (pre ys : List Strip) : List Word :=
  let data := weightedData B K pre ys
  let q := biasColumn s.width B data
  s.xs.zipIdx.map fun (x,i) =>
    let p := rawColumn s.width B i data
    ⟨keyOf B K x.a x.b, p-q, q-p⟩

def keyOK (B K : Nat) (a b : Int) : Bool :=
  Nat.ble (a.natAbs + (a+b).natAbs) K && decide (0 ≤ a * (B:Int) + (a+b) + K)

def directCheck (s : AffineSource) (k B K depth : Nat) : Bool :=
  let pre := s.ys.take k
  let ys := s.ys.drop k
  let pivot := match ys with
    | [] => 0
    | y::_ => y.key B K
  Nat.ble 2 B &&
    s.xs.all (fun x => keyOK B K x.a x.b) &&
    s.ys.all (fun y => keyOK B K y.a y.b) &&
    pre.all (fun x => Nat.ble (x.key B K) pivot) &&
    ys.all (fun y => Nat.ble pivot (y.key B K)) &&
    Nat.ble (2 * (s.xs.length * (ys.length * (13 * 2^s.width * (2*K+1)^pre.length))) *
      (2*K+1)^s.xs.length + 1) B &&
    wordSweep B depth s.xs.length (directWords s B K pre ys)

end RefinedBMV.Phase5R5
