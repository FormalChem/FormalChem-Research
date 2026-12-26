module

public import FormalChemResearch.PerdewSunFx.ResidualTree

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Coarse
open Reciprocal Partition

@[expose] def low (p : Panel) :=
  min (min (min p.c₀ p.c₁) (min p.c₂ p.c₃)) (min p.c₄ p.c₅)

@[expose] def floorOn (l h u v : ℕ) : ℕ → List Panel → ℕ
  | _,[] => 10^36
  | a,p::ps =>
    let rest := floorOn l h u v p.right ps
    if l*10^9 ≤ p.right*v ∧ a*u ≤ h*10^9 then min (low p) rest else rest

private theorem low_bound (p : Panel) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (low p:ℝ)/10^36 ≤ quintic p x := by
  apply quintic_floor _ _ _ hx.1 hx.2
  all_goals exact_mod_cast (by unfold low; omega)

theorem spline_bound (ps : List Panel) {l h u v a n : ℕ} {t : ℝ}
    (ok : accumulate a n ps = some (lastKnot,numerator))
    (ht : node a < t) (hu : t ≤ node lastKnot)
    (hl : (l:ℝ) ≤ t*v) (hh : t*u ≤ (h:ℝ)) :
    (floorOn l h u v a ps:ℝ) / 10^36 ≤ spline a ps t := by
  induction ps generalizing a n with
  | nil =>
    simp [accumulate] at ok
    exact ((not_lt.mpr hu) (ok.1 ▸ ht)).elim
  | cons p ps ih =>
    rw [spline,floorOn]
    by_cases he : t ≤ node p.right
    · have left := hl.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg v))
      have right := (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg u)).trans hh
      unfold node at left right
      have hc : l*10^9 ≤ p.right*v ∧ a*u ≤ h*10^9 := by
        constructor
        · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at left
          exact_mod_cast left
        · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at right
          exact_mod_cast right
      rw [ite_eq_left hc,piece,Set.indicator_of_mem
        (show t ∈ Set.Ioc (node a) (node p.right) from ⟨ht,he⟩)]
      refine le_add_of_le_of_nonneg ?_ (spline_nonneg _ _ _)
      have hd := sub_pos.mpr (ht.trans_le he)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _))
        (by positivity)).trans (low_bound p _ ⟨div_nonneg (sub_nonneg.mpr ht.le) hd.le,
          (div_le_one hd).mpr (by linarith only [he])⟩)
    · rw [accumulate] at ok
      split at ok
      · have hb := ih ok (lt_of_not_ge he)
        refine le_add_of_nonneg_of_le (piece_nonneg _ _ _) (le_trans ?_ hb)
        split
        · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)
        · exact le_rfl
      · contradiction

theorem chart_bound {l h u v : ℕ} {t : ℝ} (ht : 0 < t) (hu : t ≤ node lastKnot)
    (hl : (l:ℝ) ≤ t*v) (hh : t*u ≤ (h:ℝ)) :
    (floorOn l h u v 0 panels:ℝ) / 10^36 ≤ chart tailCap lastKnot panels t := by
  rw [chart,Set.indicator_of_notMem (show t ∉ Set.Ioi (node lastKnot) from not_lt.mpr hu),
    add_zero]
  exact spline_bound panels profile_mass.2 (by simpa [node] using ht) hu hl hh

end Coarse

end FormalChemResearch.PerdewSunFx.D128
