module

public import FormalChemResearch.PerdewSunFx.Envelope
public import FormalChemResearch.PerdewSunFx.Slice

public section
namespace FormalChemResearch.PerdewSunFx.Envelope

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory Set Real Sharp

noncomputable section

@[expose] def profile (α : ℝ) (g : ℝ → ℝ) (r : ℝ) := g (α*r) / (2*r)

theorem profile_budget {α : ℝ} (ha : 0 < α) (g : ℝ → ℝ)
    (hi : IntegrableOn (fun r => r*g r) (Ioi 0)) :
    Integrable (fun z : Space => profile α g ‖z‖) ∧
      (∫ z : Space, profile α g ‖z‖) = 2*π*(∫ r in Ioi (0:ℝ), r*g r)/α^2 := by
  let h := fun r : ℝ => g r / (2*r)
  have he (r : ℝ) : h r * r^2 = r*g r / 2 := by
    by_cases hr : r = 0
    · simp [hr]
    unfold h
    field_simp
  have hj : Integrable (fun z : Space => h ‖z‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Space)]
    simp only [show Module.finrank ℝ Space = 3 by simp [Space], smul_eq_mul,
      show (3:ℕ)-1 = 2 by decide, mul_comm (_^2) (h _), he]
    exact hi.div_const 2
  have hmass := integral_radial h
  simp_rw [he] at hmass
  rw [integral_div] at hmass
  have eq (z : Space) : profile α g ‖z‖ = α * h ‖α • z‖ := by
    rw [norm_smul, norm_of_nonneg ha.le]
    unfold profile h
    rw [show 2*(α*‖z‖) = α*(2*‖z‖) by ring, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne']
  simp_rw [eq]
  refine ⟨(hj.comp_smul ha.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun z : Space => h ‖z‖) α (hR := ha.le), hmass, smul_eq_mul,
    show Module.finrank ℝ Space = 3 by simp [Space]]
  field_simp
  ring

@[expose] def liftKernel (α : ℝ) (G : ℝ → ℝ → ℝ) (a b r : ℝ) :=
  G (α*a*r) (α*b*r) / (2*r)

theorem control_lift {α : ℝ} (ha : 0 < α) (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (control : ∀ x y, 0 < x → 0 < y →
      2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y)
    (a b r : ℝ) (ha' : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    2*a^3*b^3*(1/(2*r) + liftKernel α G a b r - α/2*(a+b)) ≤
      a^7*profile α g (a*r) + b^7*profile α g (b*r) := by
  have h := control (α*b*r) (α*a*r) (by positivity) (by positivity)
  unfold liftKernel profile
  rw [← mul_assoc α a r, ← mul_assoc α b r]
  apply le_of_mul_le_mul_left _ (show 0 < 2*r*(α*r)^6 by positivity)
  convert h using 1 <;> field_simp <;> ring

/-- The analytic input remaining after the radial integral is separated. -/
@[expose] def PositiveCorrection (α : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ {n : ℕ} (v : Fin n → Space → ℂ) (w : Fin n → ℝ), Pauli v w →
    Integrable (fun x => density v x ^ (4/3 : ℝ)) →
    let K := fun p : Pairs =>
      liftKernel α G (localScale v p.1) (localScale v p.2) ‖p.1-p.2‖
    AEMeasurable K volume ∧ Integrable (fun p => K p * hole v p) ∧
      0 ≤ ∫ p, K p * hole v p

theorem exchange_of_control {α : ℝ} (ha : 0 < α) (g : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (hn : ∀ x, 0 ≤ x → 0 ≤ g x) (hg : Measurable g)
    (hi : IntegrableOn (fun x => x * g x) (Ioi 0))
    (hs : ∀ x y, G x y = G y x)
    (control : ∀ x y, 0 < x → x ≤ y →
      2*x^3*y^3*(1 + G y x - x - y) ≤ x^6*g x + y^6*g y)
    (positive : PositiveCorrection α G) :
    ExchangeBound (ENNReal.ofReal (α + 2*π*(∫ r in Ioi (0:ℝ), r*g r)/α^2)) := by
  obtain ⟨hint,hval⟩ := profile_budget ha g hi
  rw [← hval]
  refine exchange_of_envelope ha (profile α g)
    (fun r hr => div_nonneg (hn _ (mul_nonneg ha.le hr)) (by positivity))
    (by unfold profile; fun_prop) hint (liftKernel α G) (control_lift ha g G ?_) positive
  intro x y hx hy
  rcases le_total x y with h|h
  · exact control x y hx h
  · rw [hs y x]
    convert control y x hy h using 1 <;> ring

end
end FormalChemResearch.PerdewSunFx.Envelope
