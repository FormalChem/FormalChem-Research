module

public import FormalChemResearch.RefinedBMV.Stream.Bounds

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Stream
open Newton Radix

abbrev Slice := List (ℕ × ℤ)

def horizontal (B : ℕ) (xs : List ℕ) : Line → ℤ
  | [] => 0
  | (x,p)::t => product (rate B (ix 18 x)) xs * poly (B+51) p + horizontal B xs t

def row (B : ℕ) (xs : Axis) (s : MatrixData) : Slice :=
  let rs := xs.map (rate B)
  s.map fun e => (e.1,horizontal B rs e.2)

def lineSize (l : Line) := (l.map fun t => size t.2).sum
def budget (s : MatrixData) := (s.map fun t => lineSize t.2).sum

def safe (s : MatrixData) := (s.all fun z =>
  small (ix 14 z.1) && z.2.all fun a => small (ix 18 a.1) && Nat.ble a.2.length 10)
  && Nat.ble (budget s) (2^128)

theorem horizontal_bound (f : Format) (M : ℝ) (xs : Axis) (i : ℕ) (l : Line)
    (hx : xs.all small = true)
    (hl : ∀ z ∈ l, small (ix 18 z.1) = true ∧ z.2.length ≤ 10) :
    Bound f M (horizontal (base f.bits) ((xs.take i).map (rate (base f.bits))) l)
      (lineValue M xs i l) (i+10) (lineSize l * 1024^i) := by
  induction l with
  | nil => exact zero_bound _ _ _ _
  | cons a l ih =>
    rcases a with ⟨x,p⟩
    obtain ⟨ha,hb⟩ := hl (x,p) (by simp)
    have ht : (xs.take i).all small = true := List.all_eq_true.mpr fun a h =>
      List.all_eq_true.mp hx a (List.mem_of_mem_take h)
    have head := (product_bound f M ha ht).mul (poly_bound f M p)
    have hle : (xs.take i).length ≤ i := List.length_take_le _ _
    have hh := head.mono (Nat.add_le_add hle hb)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 1024) hle))
    have g := hh.add (ih fun z hz => hl z (by simp [hz]))
    simp only [horizontal,lineValue,List.map_cons,List.sum_cons,lineSize,add_mul]
    simp only [max_self,lineValue] at g
    simpa only [axisFn,pivot,← List.map_take,List.map_map,Function.comp_def,
      mul_comm (polynomial (51+M) p),mul_comm (size p),lineSize] using g

end FormalChemResearch.RefinedBMV.Stream
