import PerdewSunSchurPSD6Cert.SoundJet
import PerdewSunSchurPSD6Cert.SoundAnchor
import PerdewSunSchurPSD6Cert.SoundBernstein
set_option autoImplicit false
open Set MeasureTheory PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor

theorem interior_subset_cover {t u : ℝ}
    (ht : t ∈ Ioc axis 1) (hu : u ∈ Ioo originRadius 58) :
    (t,u) ∈ (Icc (1/4294967296 : ℝ) 1 ×ˢ Icc (0:ℝ) 64) := by
  exact ⟨⟨le_trans (by norm_num [axis]) ht.1.le,ht.2⟩,
    ⟨le_trans (by norm_num [originRadius]) hu.1.le,hu.2.le.trans (by norm_num)⟩⟩

theorem positive_radial_segment {c h u s : ℝ}
    (hc : 0 ≤ c) (hw : c < h) (hu : u ∈ Ioo originRadius 58)
    (hs : s ∈ Icc (0:ℝ) 1) :
    0 < (c+h)/2+s*(u-(c+h)/2) := by
  apply positive_path (by linarith) _ hs
  rw [add_sub_cancel]
  exact lt_trans (by norm_num [originRadius]) hu.1

theorem strict_of_positive_moment {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {E C K : ℝ}
    (hint : Integrable f μ) (hpos : 0 < ∫ x, f x ∂μ)
    (hC : C < K) (he : E ≤ C * ∫ x, f x ∂μ) :
    E < K * ∫ x, f x ∂μ ∧ Integrable (fun x => K*f x) μ :=
  ⟨he.trans_lt (mul_lt_mul_of_pos_right hC hpos),hint.const_mul _⟩

end PerdewSunSchurPSD6Cert.HermiteTaylor
