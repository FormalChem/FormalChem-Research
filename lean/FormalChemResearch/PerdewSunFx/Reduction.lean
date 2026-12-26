module

public import FormalChemResearch.PerdewSunFx.Spectral
public import FormalChemResearch.PerdewSunFx.Dual

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory
open scoped ENNReal

theorem moment_finite_iff (ρ : Space → ℝ≥0∞) (hm : AEMeasurable ρ volume) :
    (∫⁻ x, ρ x ^ (4/3 : ℝ)) ≠ ∞ ↔
      (∀ᵐ x, ρ x < ∞) ∧ Integrable (fun x => (ρ x).toReal ^ (4/3 : ℝ)) := by
  have h : AEMeasurable (fun x => ρ x ^ (4/3 : ℝ)) volume :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm
  have e (x : Space) : ρ x ^ (4/3 : ℝ) ≠ ∞ ↔ ρ x < ∞ := by
    simp [ENNReal.rpow_eq_top_iff, lt_top_iff_ne_top, show (0 : ℝ) < 4/3 by norm_num,
      show ¬ (4/3 : ℝ) < 0 by norm_num]
  constructor
  · intro hf
    refine ⟨(ae_lt_top' h hf).mono (fun x hx => (e x).mp hx.ne), ?_⟩
    simpa only [ENNReal.toReal_rpow] using integrable_toReal_of_lintegral_ne_top h hf
  · rintro ⟨hρ,hi⟩
    apply (integrable_toReal_iff h (hρ.mono fun x hx => (e x).mpr hx)).mp
    simpa only [ENNReal.toReal_rpow] using hi

variable {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ}

theorem Pauli.density_measurable (h : Pauli φ ν) : AEMeasurable (density φ) volume := by
  have hi (i : Fin n) : Integrable (fun x => ‖φ i x‖^2) := by
    simpa [sq] using (h.transition i i).norm
  exact (integrable_finsetSum _ (fun i _ => hi i)).aemeasurable

/-- A price and correction witness. The residual contributes only its
positive part, and neither the target exchange bound nor its finiteness
is a field of this structure. -/
structure DualWitness (φ : Fin n → Space → ℂ) (C : ℝ) where
  price : Space → ℝ
  kernel : Space × Space → ℝ
  nonneg : ∀ x, 0 ≤ price x
  charge_int : Integrable (charge φ price)
  price_int : Integrable (fun x => price x * density φ x)
  kernel_int : Integrable (fun p => kernel p * hole φ p)
  positive : 0 ≤ ∫ p, kernel p * hole φ p
  excess_int : Integrable (excess φ price kernel)
  budget : (∫ x, price x * density φ x) + (∫ p, excess φ price kernel p) ≤
    C * ∫ x, density φ x ^ (4/3 : ℝ)

theorem DualWitness.integrable {C : ℝ} (w : DualWitness φ C) (hp : Pauli φ ν) :
    Integrable (coulombIntegrand φ) := by
  have hs : Integrable (fun p : Space × Space => charge φ w.price p.swap) := by
    have hi := w.charge_int
    rw [Measure.volume_eq_prod] at hi ⊢
    exact hi.swap
  apply (((w.charge_int.add hs).add (w.excess_int.const_mul 2)).sub
    (w.kernel_int.const_mul 2)).mono' hp.coulomb_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ coulombIntegrand φ p by
      unfold coulombIntegrand; positivity)]
    exact le_sub_iff_add_le.mpr (dual_pointwise φ w.price w.kernel p)

theorem DualWitness.fock_bound {C : ℝ} (w : DualWitness φ C) (hp : Pauli φ ν) :
    -fockExchange φ ≤ C * ∫ x, density φ x ^ (4/3 : ℝ) :=
  (master_dual φ w.price w.kernel (Filter.Eventually.of_forall hp.marginal)
    w.nonneg w.charge_int w.price_int w.kernel_int w.positive w.excess_int
    (w.integrable hp)).trans w.budget

theorem exchange_of_dual {C : ℝ} (hc : 0 < C)
    (witness : ∀ {k : ℕ} (u : Fin k → Space → ℂ) (v : Fin k → ℝ), Pauli u v →
      Integrable (fun x => density u x ^ (4/3 : ℝ)) → Nonempty (DualWitness u C)) :
    ExchangeBound (ENNReal.ofReal C) := by
  intro k u v hp
  by_cases hf : finiteMoment u = ∞
  · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top
  have he (x : Space) : (ENNReal.ofReal (density u x)) ^ (4/3 : ℝ) =
      ENNReal.ofReal (density u x ^ (4/3 : ℝ)) :=
    (ENNReal.ofReal_rpow_of_nonneg (density_nonneg u x) (by norm_num))
  unfold finiteMoment at hf ⊢
  simp_rw [he] at hf ⊢
  have hn : 0 ≤ᵐ[volume] (fun x => density u x ^ (4/3 : ℝ)) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (density_nonneg u x) _
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hp.density_measurable.pow_const (4/3 : ℝ)).aestronglyMeasurable hn).mp hf
  obtain ⟨w⟩ := witness u v hp hi
  have hu := w.integrable hp
  have hne : exchangeMass u ≠ ∞ := by
    unfold exchangeMass
    rw [← ofReal_integral_eq_lintegral_ofReal hu (Filter.Eventually.of_forall
      fun p => by unfold coulombIntegrand; positivity)]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_toReal hne, exchangeMass_toReal u hu]
  exact ENNReal.ofReal_le_ofReal (w.fock_bound hp)

end FormalChemResearch.PerdewSunFx
