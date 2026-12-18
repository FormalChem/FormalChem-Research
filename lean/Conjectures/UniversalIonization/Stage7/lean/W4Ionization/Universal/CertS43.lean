import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part1
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part2
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part3
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CertS43Part4
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.CoulombLower

namespace W4Ionization.Universal

open MeasureTheory
open scoped ENNReal

def pathS43 : List WaveStep :=
  pathS43_1 ++ (pathS43_2 ++ (pathS43_3 ++ pathS43_4))

private theorem gridPass : checkWaveGrid (94657/100000) entriesS43 pathS43 = true := by
  unfold checkWaveGrid pathS43
  rw [entriesS43_valid, Bool.true_and, curvS43_eq, absWeightS43_eq]
  exact checkWavePath_append pathS43_1_ok
    (checkWavePath_append pathS43_2_ok
      (checkWavePath_append pathS43_3_ok pathS43_4_ok))

def certS43 : ThreeChannelCert := .grid
  { exponent := 43/10, kappa := 94657/100000, dictionary := dictionaryS43,
    waves := entriesS43, path := pathS43 }

theorem check_s43 : check3ChCert certS43 = true := by
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨tailS43_ok, termsS43_ok⟩, gridPass⟩

theorem residual_s43_nonneg (u t : ℝ) (hu : 0 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual (43/10) (94657/100000) dictionaryS43 u t :=
  check3ChCert_sound check_s43 u t hu ht

theorem residual_s43_tail (u t : ℝ) (hu : 3 ≤ u) (ht : |t| ≤ 1) :
    0 ≤ scaledResidual (43/10) (94657/100000) dictionaryS43 u t :=
  residual_s43_nonneg u t (by linarith) ht

theorem discrete_truncated_s43 {ι : Type*} [Fintype ι] (u w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : ι → Direction) (hx : ∀ i, directionDot (x i) (x i) = 1) :
    ∑ i, ∑ j, w i*w j*(((94657/100000:ℚ):ℝ)*Real.cosh ((((43/10:ℚ):ℝ)-1)*|u i-u j|)) ≤
      ∑ i, ∑ j, w i*w j*threeChannelKernel ((43/10:ℚ):ℝ) |u i-u j| (directionDot (x i) (x j)) :=
  discrete_three_channel_bound certS43 check_s43 dictionaryS43_valid u w hw x hx

theorem measure_truncated_s43 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (x : α → Direction) (hx : ∀ a, directionDot (x a) (x a) = 1)
    (hk : Integrable (truncatedDifference (43/10) (94657/100000) u w x) (μ.prod μ))
    (hd : Integrable (fun a => truncatedDifference (43/10) (94657/100000) u w x (a,a)) μ) :
    0 ≤ ∫ p, truncatedDifference (43/10) (94657/100000) u w x p ∂(μ.prod μ) :=
  measure_three_channel_bound μ certS43 check_s43 dictionaryS43_valid u w hw x hx hk hd

theorem beta3D_s43_ge : (94657 / 100000 : ℝ≥0∞) ≤ beta3D (43 / 10) := by
  have h := beta3D_ge_of_three_channel (s := (43 / 10 : ℚ)) (κ := (94657 / 100000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dictionaryS43 residual_s43_nonneg dictionaryS43_valid
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h
  exact h

end W4Ionization.Universal
