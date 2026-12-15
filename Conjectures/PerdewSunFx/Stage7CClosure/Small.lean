import Stage7CClosure.SmallYukawa
import Stage7CClosure.SmallHermite
import Stage7CClosure.RationalCover

noncomputable section
namespace Stage7C
open PerdewSunSchurPSD6

theorem scaled_panel {num den D a : ℕ} (hd : 0 < den) (hD : (0:ℝ) < D)
    (hc : den * (4*D + 2*2^25*a) ≤ num * (4*D) * (2^25)^3) :
    tSmall^2 * (tSmall + 2 * (a / (4 * (D:ℝ)))) ≤ (num : ℝ) / den := by
  have h := (Nat.cast_le (α := ℝ)).mpr hc
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h
  have hd' : (0:ℝ) < den := by exact_mod_cast hd
  unfold tSmall
  field_simp
  linarith only [h]

theorem scaled_allowance (hi x y D : ℕ) (hD : (0:ℝ) < D) :
    3 * (hi : ℝ) * x / D + 1 / 2 + ((y : ℝ) / 4 + 1 / 2) =
      ((4*3*hi*x + (y+4)*D : ℕ) : ℝ) / (4 * (D:ℝ)) := by
  push_cast
  field_simp
  ring

theorem panel_ok {lo : ℕ} {w : Window} (hc : panelCheck lo w = true) :
    tSmall^2 * (tSmall + 2 *
      s7SmallScaleSpecBound certificate tSmall (location lo) (location w.hi)) ≤ w.floor := by
  simp only [panelCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hu : location w.hi ≤ 768 := (div_le_iff₀ unit_pos).mpr (by exact_mod_cast hc.1.2)
  have hh := add_le_add (small_e lo w.hi hu) (small_y lo w.hi hu)
  rw [scaled_allowance _ _ _ _ hermDen_pos] at hh
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg tSmall)).trans
    (scaled_panel hc.1.1 hermDen_pos hc.2)

def panel (w : Window) : S7RadialPanel := ⟨location w.hi, w.floor⟩

theorem checked_panels {lo : ℕ} {ws : List Window}
    (hf : Floors profile lo ws) (hc : allPanels lo ws = true) :
    S7SmallScaleFrom certificate tSmall 768 profile (location lo) (ws.map panel) := by
  induction ws generalizing lo with
  | nil =>
    rw [Floors] at hf
    rw [List.map_nil, S7SmallScaleFrom, hf, location, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_right₀ _ unit_pos.ne']
  | cons w ws ih =>
    rw [Floors] at hf
    rw [allPanels, Bool.and_eq_true] at hc
    rw [List.map_cons, S7SmallScaleFrom]
    exact ⟨⟨location_mono hf.1, hf.2.1, panel_ok hc.1⟩, ih hf.2.2 hc.2⟩

theorem small : S7SmallScalePartitionOK certificate spec.small profile (windows.map panel) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have he : (spec.small.t0 : ℝ) = tSmall := by
    change (threshold : ℝ) = _
    norm_num [threshold,tSmall]
  have hu : (spec.small.Uslab : ℝ) = 768 := by
    change ((768:ℚ):ℝ) = _
    norm_num
  rw [he, hu, ← show location 0 = 0 by simp [location]]
  exact checked_panels floors panels_ok

end Stage7C
