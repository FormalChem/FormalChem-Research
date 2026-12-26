module

public import FormalChemResearch.PerdewSunFx.RadialTable

public section
namespace FormalChemResearch.PerdewSunFx.D128


set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Axis

abbrev Pair := ℤ × ℤ

/-- Solve the two real equations for the next coefficient of
(32768 - i(c+h t)) F' = (32768 + i(c+h t)) F. -/
@[expose] def rotate (e : PanelEdge) (p z : Pair) : Pair :=
  let c := center e
  let d := 32768^2 + c^2
  let l := 32768*p.1-c*p.2-radius e*z.2
  let r := 32768*p.2+c*p.1+radius e*z.1
  ((32768*l-c*r)/d,(32768*r+c*l)/d)

@[expose] def sweep (e : PanelEdge) : Pair → List Pair → List Pair
  | _, [] => []
  | z, p::xs =>
    let q := rotate e p z
    q :: sweep e (p.1+q.1,p.2+q.2) xs

@[expose] def stepCharge (e : PanelEdge) (xs ys : List Pair) :=
  let a := xs[60]?.getD (0,0)
  let b := ys[60]?.getD (0,0)
  244 + (radius e * ((a.1+b.1).natAbs + (a.2+b.2).natAbs) + 32767)/32768

@[expose] def rotateRows (e : PanelEdge) : ℕ → List Pair × ℕ
  | 0 => ((2^79,0)::List.replicate 60 (0,0),0)
  | n+1 =>
    let s := rotateRows e n
    let u := sweep e (0,0) s.1
    (u,s.2+stepCharge e s.1 u)

@[expose] def angleOK (e : PanelEdge) := decide ((rotateRows e 258).2 ≤ 100000)

theorem sweep_length (e : PanelEdge) (z : Pair) (xs : List Pair) :
    (sweep e z xs).length = xs.length := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp [sweep,ih]

theorem rows_length (e : PanelEdge) (n : ℕ) : (rotateRows e n).1.length = 61 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rotateRows,sweep_length,ih]

theorem charge_mono (e : PanelEdge) : Monotone fun n => (rotateRows e n).2 := by
  apply monotone_nat_of_le_succ
  intro n
  simp [rotateRows]

end Axis

end FormalChemResearch.PerdewSunFx.D128
