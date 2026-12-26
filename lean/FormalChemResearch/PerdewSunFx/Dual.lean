module

public import FormalChemResearch.PerdewSunFx.Hole

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory

noncomputable section

variable {n : ℕ} (φ : Fin n → Space → ℂ)
  (price : Space → ℝ) (F : Space × Space → ℝ)

@[expose] def charge (p : Space × Space) : ℝ := price p.1 * hole φ p

@[expose] def excess (p : Space × Space) : ℝ :=
  density φ p.1 * density φ p.2 *
    max (1 / (2 * ‖p.1 - p.2‖) + F p - (price p.1 + price p.2) / 2) 0

theorem dual_pointwise (p : Space × Space) :
    coulombIntegrand φ p + 2 * (F p * hole φ p) ≤
    charge φ price p + charge φ price p.swap + 2 * excess φ price F p := by
  let t := 1 / (2 * ‖p.1 - p.2‖) + F p - (price p.1 + price p.2) / 2
  have hn : 0 ≤ hole φ p := sq_nonneg _
  have h := (mul_le_mul_of_nonneg_left (le_max_left t 0) hn).trans
    (mul_le_mul_of_nonneg_right (hole_le φ p) (le_max_right t 0))
  have he : coulombIntegrand φ p = hole φ p / ‖p.1 - p.2‖ := rfl
  rw [he, charge, charge, hole_swap, Prod.fst_swap, excess]
  dsimp [t] at h
  simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
  linarith only [h]

/-- The marginal estimate is needed only almost everywhere. -/
theorem integrated_charge
    (hm : ∀ᵐ x, (∫ y, hole φ (x,y)) ≤ density φ x)
    (hp : ∀ x, 0 ≤ price x) (hi : Integrable (charge φ price))
    (hb : Integrable (fun x => price x * density φ x)) :
    (∫ p, charge φ price p) ≤ ∫ x, price x * density φ x := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  refine integral_mono_ae hi.integral_prod_left hb ?_
  filter_upwards [hm] with x hx
  simp only [charge, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hx (hp x)

/-- Integrated Schur–Bochner master bound for finite orbital families.
Occupations can be absorbed into the orbitals by square-root weights. -/
theorem master_dual
    (hm : ∀ᵐ x, (∫ y, hole φ (x,y)) ≤ density φ x)
    (hp : ∀ x, 0 ≤ price x) (hi : Integrable (charge φ price))
    (hb : Integrable (fun x => price x * density φ x))
    (hf : Integrable (fun p => F p * hole φ p))
    (hs : 0 ≤ ∫ p, F p * hole φ p)
    (hr : Integrable (excess φ price F)) (he : Integrable (coulombIntegrand φ)) :
    -fockExchange φ ≤ (∫ x, price x * density φ x) + ∫ p, excess φ price F p := by
  have hc := integrated_charge φ price hm hp hi hb
  have hi' : Integrable (fun p : Space × Space => charge φ price p.swap) := by
    rw [Measure.volume_eq_prod] at hi ⊢
    exact hi.swap
  have hh := integral_mono (he.add (hf.const_mul 2))
    ((hi.add hi').add (hr.const_mul 2)) (dual_pointwise φ price F)
  have heq : -fockExchange φ = (∫ p, coulombIntegrand φ p) / 2 := by
    rw [← exchangeMass_toReal φ he, exchangeMass, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ← integral_eq_lintegral_of_nonneg_ae _ he.aestronglyMeasurable]
    exact Filter.Eventually.of_forall fun p => by unfold coulombIntegrand; positivity
  rw [heq]
  rw [integral_add' he (hf.const_mul 2), integral_add' (hi.add hi') (hr.const_mul 2),
    integral_add' hi hi', integral_const_mul, integral_const_mul] at hh
  have hswap : (∫ p : Space × Space, charge φ price p.swap) = ∫ p, charge φ price p := by
    rw [Measure.volume_eq_prod, integral_prod_swap]
  linarith only [hh, hswap, hs, hc]

end
end FormalChemResearch.PerdewSunFx
