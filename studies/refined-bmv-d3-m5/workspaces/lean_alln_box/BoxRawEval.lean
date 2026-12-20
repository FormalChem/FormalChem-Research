import BoxRawPacking
import BoxPolyBounds

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private theorem prefix_eval (b : ℤ) (d : ℕ) (z : ℕ → ℤ) :
    (boxIntPrefix d z).eval b = boxAxisPack b d z := by
  simp [boxIntPrefix,boxAxisPack,eval_finsetSum]

private theorem prefix_majorizes (d : ℕ) (z : ℕ → ℤ) :
    BoxMajorizes (boxIntPrefix d (fun j => |z j|)) (boxIntPrefix d z) := by
  intro i
  by_cases h : i ≤ d <;> simp [box_int_prefix_coeff,h]

private noncomputable def absPlane (a : BoxAtom) (kb lb k d l : ℕ) :=
  let p := boxIntPrefix d (fun i => |boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep i|)
  let q := boxIntPrefix d (fun j => |boxAxisInt a.qThirds lb l a.qDegree a.qStep j|)
  C |a.weight| * ((p*q)*X^a.epsDegree)

private theorem plane_majorizes (a : BoxAtom) (kb lb k d l : ℕ) :
    BoxMajorizes (absPlane a kb lb k d l) (a.intPlane kb lb k d l) :=
  box_majorizes_mul (box_majorizes_const _) (box_majorizes_mul
    (box_majorizes_mul (prefix_majorizes _ _) (prefix_majorizes _ _)) (box_majorizes_X_pow _))

private theorem atom_eval (a : BoxAtom) (b : ℤ) (stride kb lb k d : ℕ) :
    (boxPackQ stride lb (a.intPlane kb lb k d)).eval b = a.rawPacked b stride kb lb k d := by
  simp [boxPackQ,BoxAtom.intPlane,BoxAtom.rawPacked,prefix_eval,mul_sum,eval_finsetSum] <;>
    first | rfl | (apply sum_congr rfl; intro i _; ring)

private theorem atom_abs_eval (a : BoxAtom) (stride kb lb k d : ℕ) :
    (boxPackQ stride lb (absPlane a kb lb k d)).eval 1 = a.rawMass kb lb k d := by
  simp only [boxPackQ,BoxAtom.rawMass,absPlane,eval_finsetSum,eval_mul,eval_C,eval_X,
    eval_pow,one_pow,mul_one,prefix_eval,boxAxisPack,boxAxisMass]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def boxSourcePoly (s : List BoxAtom) (stride kb lb k d : ℕ) : Polynomial ℤ :=
  (s.map (fun a => boxPackQ stride lb (a.intPlane kb lb k d))).sum

theorem box_source_poly_eval (s : List BoxAtom) (b : ℤ) (stride kb lb k d : ℕ) :
    (boxSourcePoly s stride kb lb k d).eval b = boxEvalRaw s b stride kb lb k d := by
  induction s with
  | nil => simp [boxSourcePoly,boxEvalRaw]
  | cons a t ih =>
    change (boxPackQ stride lb (a.intPlane kb lb k d) + boxSourcePoly t stride kb lb k d).eval b = _
    rw [eval_add,atom_eval,ih]; rfl

theorem box_source_poly_mass (s : List BoxAtom) (stride kb lb k d n : ℕ) :
    (∑ i ∈ range (n+1), |(boxSourcePoly s stride kb lb k d).coeff i|) ≤ boxBoundRaw s kb lb k d := by
  let M (a : BoxAtom) := boxPackQ stride lb (absPlane a kb lb k d)
  have major (a : BoxAtom) : BoxMajorizes (M a) (boxPackQ stride lb (a.intPlane kb lb k d)) :=
    box_majorizes_sum _ _ _ fun i _ => box_majorizes_mul (plane_majorizes a kb lb k d i) (box_majorizes_X_pow _)
  have sm (t : List BoxAtom) : BoxMajorizes (t.map M).sum (boxSourcePoly t stride kb lb k d) := by
    induction t with
    | nil => intro i; simp [boxSourcePoly]
    | cons a t ih => exact box_majorizes_add (major a) ih
  have em (t : List BoxAtom) : (t.map M).sum.eval 1 = boxBoundRaw t kb lb k d := by
    induction t with
    | nil => simp [boxBoundRaw]
    | cons a t ih =>
      change (M a + (t.map M).sum).eval 1 = _
      rw [eval_add,ih,show (M a).eval 1 = a.rawMass kb lb k d from atom_abs_eval ..]
      rfl
  exact (box_majorant_bounds_prefix_mass (sm s) n).trans_eq (em s)

/-- A carry-free exact source check for a complete beta row. Both the integer
evaluation and its mass factor into separate beta kernels and q kernels. -/
theorem box_raw_lane (s : List BoxAtom) (b h : ℤ) (stride kb lb k d l j : ℕ)
    (hl : l ≤ lb) (hj : j ≤ d) (hr : d < stride)
    (hd : ∀ a ∈ s, 2*d+a.epsDegree < stride)
    (hb : 0 < b) (hb₁ : boxBoundRaw s kb lb k d ≤ h)
    (hb₂ : boxBoundRaw s kb lb k d + h < b) :
    boxPackedDigit b h (stride*l+j) (boxEvalRaw s b stride kb lb k d) = boxRaw s kb lb k l j := by
  rw [← box_source_poly_eval]
  refine (box_packed_digit (boxSourcePoly s stride kb lb k d) b h hb _ ?_).trans
    (box_raw_packed_coeff _ _ _ _ _ _ _ _ hl hj hr hd)
  intro i _
  have z := (single_le_sum (s := range (i+1)) (f := fun j => |(boxSourcePoly s stride kb lb k d).coeff j|)
    (fun j _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self i))).trans (box_source_poly_mass s stride kb lb k d i)
  have hz := abs_le.mp z
  omega

end
end RefinedBMV.AllNCubic.Interior
