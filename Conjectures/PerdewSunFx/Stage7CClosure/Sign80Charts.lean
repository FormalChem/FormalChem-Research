import Stage7CClosure.Sign80Grid
import Stage7CClosure.PhaseStrip

namespace Stage7C.Sign80.Packed
open Phase Phase.Vector
set_option exponentiation.threshold 4096
set_option maxRecDepth 32768

def prices (a b : Nat) (d : Data) (j k : Nat) :=
  let c := (d.lo:Rat)/2^17
  let e := (d.cell.hi:Rat)/2^17
  Factored.line c e d.sd d.yd (segments.drop j) &&
  Factored.line (a/2^31*c) (b/2^31*e) d.ss d.ys (segments.drop k)

def side (a b : Nat) : List Data → List (Nat × Nat) → Bool
  | [],[] => true
  | d::ds,(j,k)::ks =>
    prices a b d j k && onNet d.panel && Nat.ble d.cell.err d.cell.negTop && side a b ds ks
  | _,_ => false

def ValidRow (a b : Nat) (ds : List Data) (i : Nat) : Prop :=
  ∃ (v : Matrices) (w : Row), agrees (argT a b i) v = true ∧
    admissible (argT a b i) = true ∧ verified (rounded (restore (argT a b i) v)) w = true ∧
    batch w i ds = true

theorem eight {f : Nat → Bool}
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true) :
    each f 8 = true := by
  simp only [each,h0,h1,h2,h3,h4,h5,h6,h7,Bool.and_true]

theorem batch_append {w : Row} {i : Nat} {xs ys : List Data}
    (h : batch w i xs = true) (g : batch w i ys = true) : batch w i (xs ++ ys) = true := by
  rw [batch,List.all_append]; exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

theorem side_append {a b : Nat} {xs ys : List Data} {is js : List (Nat × Nat)}
    (h : side a b xs is = true) (g : side a b ys js = true) : side a b (xs++ys) (is++js) = true := by
  induction xs generalizing is with
  | nil => cases is <;> simp_all [side]
  | cons x xs ih =>
    cases is with
    | nil => simp [side] at h
    | cons i is =>
      rcases i with ⟨j,k⟩
      rw [List.cons_append,List.cons_append,side,Bool.and_eq_true]
      rw [side,Bool.and_eq_true] at h
      exact ⟨h.1,ih h.2⟩

/- Unpack 52-bit fractional controls into the existing 112-bit
collocation format. The kernel checks both the net and its samples. -/
open Lean Elab Term Meta in
elab "net80% " n:num : term => do
  let word := n.getNat
  let xs := (List.range 17).map fun i => mkRawNatLit <|
    (List.range 17).foldr (fun j r => (r <<< 160) + (limb word 64 (17*i+j) <<< 60)) 0
  mkArrayLit (Lean.mkConst ``Nat) xs

end Stage7C.Sign80.Packed
