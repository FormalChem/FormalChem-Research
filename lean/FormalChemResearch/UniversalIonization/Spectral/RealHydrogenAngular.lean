module

public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenAngular.Part02

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open MeasureTheory Filter Set OAI.CoulombAtom
open scoped ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
namespace HydrogenAngular
section Physical
variable {f : Space → ℂ}
theorem spatial_mass (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖f x‖^2) =
      (∑ a ∈ below M, ∫ x, ‖part a f x‖^2) + (∫ x, ‖remainder M f x‖^2) := by
  simp_rw [fun a => part_mass a hf hc]
  exact mass_decomposition M hf hc

-- Complete the square before integrating in the direction variable.
theorem ray_lower (M : ℕ) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ r : ℝ, ‖r • p r‖^2 ∂dr) ≤
      radialForm M (fun r => r • p r) := by
  let k := (M : ℝ)+1
  let B := fun r : ℝ => (r^2 / k - M*r)/2 * ‖p r‖^2
  have hs : ContDiff ℝ 1 B := by
    have h : ContDiff ℝ ∞ (fun r : ℝ => (r^2 / k - M*r)/2) := by fun_prop
    exact (h.mul (hp.norm_sq ℂ)).of_le (by simp)
  have hb : HasCompactSupport B := HasCompactSupport.intro hc.isCompact fun r hr => by
    simp [B,image_eq_zero_of_notMem_tsupport hr]
  have h := hb.integral_Ioi_deriv_eq hs 0
  rw [show B 0 = 0 by simp [B],neg_zero] at h
  have hi : Integrable (deriv B) dr :=
    ((hs.continuous_deriv le_rfl).integrable_of_hasCompactSupport hb.deriv).integrableOn
  have hm : Integrable (fun r : ℝ => ‖r • p r‖^2) dr :=
    (((continuous_id.smul hp.continuous).memLp_of_hasCompactSupport (μ := volume)
      (p := 2) (hc.smul_left (f := id))).norm.integrable_sq).integrableOn
  rw [← rayCost_form M hp hc, ← integral_const_mul]
  conv_rhs => rw [← add_zero (∫ r, rayCost M p r ∂dr),← h,← integral_add
    (rayCost_integrable M hp hc) hi]
  refine integral_mono (hm.const_mul _) ((rayCost_integrable M hp hc).add hi) fun r => ?_
  have hd := (hp.differentiable (by simp) r).hasDerivAt
  have hB : HasDerivAt B ((2*r/k - M)/2 * ‖p r‖^2 +
      (r^2 / k - M*r)/2 * (2 * ⟪p r,deriv p r⟫_ℝ)) r := by
    have h₁ : HasDerivAt (fun t : ℝ => (t^2/k-M*t)/2) ((2*r/k-M)/2) r := by
      simpa using ((((hasDerivAt_id' r).pow 2).div_const k).sub
        ((hasDerivAt_id' r).const_mul (M : ℝ))).div_const 2
    exact h₁.mul hd.norm_sq
  have hsq := sq_nonneg ‖(r/k-M) • p r + r • deriv p r‖
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right] at hsq
  change -(1 / (2 * k^2)) * ‖r • p r‖^2 ≤ rayCost M p r + deriv B r
  rw [hB.deriv]
  simp only [rayCost,spectralWeight,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hsq ⊢
  have hk' : 0 < k := by unfold k; positivity
  field_simp at hsq ⊢
  unfold k at hsq ⊢
  linarith only [hsq]

theorem remainder_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ x, ‖remainder M f x‖^2) ≤
      ∫ s : Sphere, radialForm M (tailProfile M hf hc s).val ∂surface := by
  have hi := (high_mass_integrable M hf hc).integral_prod_left
  have hj := (high_cost_integrable M hf hc).integral_prod_left
  have he (s : Sphere) : radialForm M (tailProfile M hf hc s).val =
      ∫ r, rayCost M (high M f s) r ∂dr :=
    (rayCost_form _ (high_smooth M hf s) (high_compact M s hc)).symm
  rw [remainder_mass M hf hc,← integral_const_mul]
  simp_rw [he]
  refine integral_mono (hi.const_mul _) hj fun s => ?_
  exact (ray_lower M (high_smooth M hf s) (high_compact M s hc)).trans_eq (he s)

theorem hydrogen_lower (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑ a ∈ below M, radialForm a.1 (profile a hf hc).val) +
      -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ x, ‖remainder M f x‖^2) ≤ form f :=
  (add_le_add le_rfl (remainder_lower M hf hc)).trans (form_lower M hf hc)

end Physical

/-- Summing the radial inequalities leaves exactly the losses from the low channels. -/
theorem projected {f : Space → ℂ} (M : ℕ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (loss : Label → ℝ)
    (h : ∀ a ∈ below M, -(1 / (2 * ((M : ℝ)+1)^2)) *
      (∫ r, ‖(profile a hf hc).val r‖^2 ∂dr) ≤ radialForm a.1 (profile a hf hc).val + loss a) :
    -(1 / (2 * ((M : ℝ)+1)^2)) * (∫ x, ‖f x‖^2) ≤
      form f + ∑ a ∈ below M, loss a := by
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib] at hh
  rw [mass_decomposition M hf hc,mul_add,Finset.mul_sum]
  linarith only [hh,hydrogen_lower M hf hc]

theorem form_eq {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    form f = (∑ i, ∫ x, ‖lineDeriv ℝ f x (spaceDirections i)‖^2) / 2 -
      ∫ x, ‖f x‖^2 / ‖x‖ := by
  have h (i : I) (_ : i ∈ Finset.univ) : Integrable (fun x => ‖d i f x‖^2) :=
    (((d_smooth i hf).continuous.memLp_of_hasCompactSupport (μ := volume)
      (p := 2) (hc.fderiv_apply ℝ (spaceDirections i))).norm.integrable_sq)
  unfold form kinetic potential
  rw [integral_finsetSum _ h]
  have he (x : Space) (i : I) : lineDeriv ℝ f x (spaceDirections i) = d i f x :=
    (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp only [he]

end HydrogenAngular

end
end AtomicIonization.Unconditional
