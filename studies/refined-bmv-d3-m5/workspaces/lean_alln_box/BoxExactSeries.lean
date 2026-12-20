import BoxOuter
import BoxRawInput

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

private theorem full_axis (r : ℤ) (cap k h u d j : ℕ) (hk : k ≤ d) :
    (boxIntPrefix d (boxAxisInt r cap k h u)).coeff j = boxAxisInt r cap k h u j := by
  rw [box_int_prefix_coeff]
  by_cases hj : j ≤ d
  · simp [hj]
  · simp [hj,boxAxisInt,show ¬j+h ≤ k by omega]

private theorem full_atom (a : BoxAtom) (kb lb k d l j : ℕ) (hk : k ≤ d) (hl : l ≤ d) :
    (a.intPlane kb lb k d l).coeff j = a.raw kb lb k l j := by
  simp only [BoxAtom.intPlane,coeff_C_mul,coeff_mul_X_pow',BoxAtom.raw]
  by_cases h : a.epsDegree ≤ j
  · simp only [h,ite_true,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,full_axis _ _ _ _ _ _ _ hk,
      full_axis _ _ _ _ _ _ _ hl]
  · simp [h]

theorem box_full_integer_poly (s : List BoxAtom) (kb lb k d l : ℕ) (hk : k≤kb) (hl : l≤lb)
    (hkd : k≤d) (hld : l≤d) :
    (boxPlaneInt s kb lb k d l).map (Int.castRingHom ℚ) =
      C (boxAxisScale kb k*boxAxisScale lb l) * (boxAtomsPoly s k l).comp (C 22 * X) := by
  ext j
  rw [coeff_map,coeff_C_mul,comp_C_mul_X_coeff]
  have H (t : List BoxAtom) : (boxPlaneInt t kb lb k d l).coeff j = boxRaw t kb lb k l j := by
    induction t with
    | nil => simp [boxPlaneInt,boxRaw]
    | cons a t ih =>
      simpa only [boxPlaneInt,boxRaw,List.map_cons,List.sum_cons,coeff_add,full_atom a kb lb k d l j hkd hld]
        using congrArg (a.raw kb lb k l j + ·) ih
  rw [H]
  change (boxRaw s kb lb k l j:ℚ) = _
  rw [box_raw_sound s kb lb k l j hk hl]
  ring

def boxReadOuter (x : ℝ) (p : BoxOuter) (l : ℕ) : ℝ :=
  Polynomial.eval₂ (Int.castRingHom ℝ) x (p.coeff l)

theorem box_read_input (s : List BoxAtom) (kb lb d k l : ℕ) (hk : k≤kb) (hl : l≤lb)
    (hkd : k≤d) (hld : l≤d) (e : ℝ) :
    boxReadOuter e (boxOuterInput s kb lb d k) l =
      (boxAxisScale kb k*boxAxisScale lb l:ℚ)*evalRat (boxAtomsPoly s k l) (22*e) := by
  have h := congrArg (fun p : Polynomial ℚ => evalRat p e)
    (box_full_integer_poly s kb lb k d l hk hl hkd hld)
  simp only [boxReadOuter,boxOuterInput,box_column_coeff,hl,ite_true]
  have hm : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := Subsingleton.elim _ _
  simpa [evalRat,aeval_def,eval₂_map,eval₂_comp,hm] using h

end
end RefinedBMV.AllNCubic.Interior
