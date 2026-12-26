module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Mean
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenAngular

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open LiAngular HydrogenAngular

theorem li_lowPart_smooth {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {v : Orb} (hv : (v : Space → ℂ) =ᵐ[volume] f) :
    (lowPart v : Space → ℂ) =ᵐ[volume] part zeroMode f ∧
    (highPart v : Space → ℂ) =ᵐ[volume] remainder 1 f := by
  let w := (part_mem zeroMode hf hc).toLp _
  have hw : (w : Space → ℂ) =ᵐ[volume] part zeroMode f := (part_mem zeroMode hf hc).coeFn_toLp
  have hl : lowPart v = w := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (radial_of_test ⟨(profile zeroMode hf hc).val,hw⟩) ?_
    rw [radialSpace,Submodule.orthogonal_closure]
    suffices Submodule.span ℂ LiAngular.radialTests ≤ (ℂ ∙ (v-w))ᗮ by
      exact (Submodule.mem_orthogonal _ _).mpr fun y hy =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (this hy)
    apply Submodule.span_le.mpr
    rintro y ⟨g,hg⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    have hm := (memLp_congr_ae hg).mp (Lp.memLp y)
    have hv' : ⟪y,v⟫_ℂ = ∫ r, conj (g r) * (profile zeroMode hf hc).val r ∂dr := by
      rw [orb_inner,← orbital_overlap zeroMode hm hf hc]
      apply integral_congr_ae
      filter_upwards [hg,hv] with x h1 h2
      rw [h1,h2]
      rfl
    have hw' : ⟪y,w⟫_ℂ = ∫ r, conj (g r) * (profile zeroMode hf hc).val r ∂dr := by
      have he := orbital_pair zeroMode zeroMode hm (orbital_test_mem zeroMode (profile zeroMode hf hc))
      rw [ite_eq_left rfl] at he
      rw [orb_inner,← he]
      apply integral_congr_ae
      filter_upwards [hg,hw] with x h1 h2
      rw [h1,h2]
      rfl
    rw [inner_sub_right,hv',hw',sub_self]
  rw [hl]
  refine ⟨hw,?_⟩
  change ((v-lowPart v : Orb) : Space → ℂ) =ᵐ[volume] _
  rw [hl]
  filter_upwards [hv,hw,Lp.coeFn_sub v w] with x hx hy hz
  simp only [hz,Pi.sub_apply,hx,hy,remainder,below_one,Finset.sum_singleton]

/-- The reduced profile on a ray is r times the angular coefficient. -/
theorem li_centrifugal (l : ℕ) (hl : 1 ≤ l) {p : ℝ → ℂ}
    (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    radialForm 0 (fun r => r • p r) +
      (∫ r, ‖r • p r‖^2 / r^2 ∂dr) ≤ radialForm l (fun r => r • p r) := by
  have he : ∀ᵐ r ∂dr, ‖r • p r‖^2 / r^2 = ‖p r‖^2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    change 0 < r at hr
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_div_cancel_left₀ _ (by positivity)]
  have hi : Integrable (fun r => ‖p r‖^2) dr :=
    (hp.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).norm.integrable_sq.integrableOn
  rw [← rayCost_form _ hp hc,← rayCost_form _ hp hc,integral_congr_ae he,
    ← integral_add (rayCost_integrable 0 hp hc) hi]
  apply integral_mono ((rayCost_integrable 0 hp hc).add hi) (rayCost_integrable l hp hc)
  intro r
  have hm := weight_mono hl
  simp only [Pi.add_apply,rayCost]
  norm_num [spectralWeight] at hm ⊢
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖p r‖)]

theorem li_mode_decomposition {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    f = part zeroMode f + remainder 1 f ∧
    (∫ x, ‖f x‖^2) = (∫ x, ‖part zeroMode f x‖^2) + (∫ x, ‖remainder 1 f x‖^2) ∧
    radialForm 0 (profile zeroMode hf hc).val +
      (∫ s : Sphere, radialForm 1 (tailProfile 1 hf hc s).val ∂surface) ≤ HydrogenAngular.form f := by
  refine ⟨?_,?_,?_⟩
  · simpa only [below_one,Finset.sum_singleton] using spatial_decomposition 1 f
  · simpa only [below_one,Finset.sum_singleton] using spatial_mass 1 hf hc
  simpa only [below_one,Finset.sum_singleton] using! form_lower 1 hf hc

end
end AtomicIonization.Unconditional
