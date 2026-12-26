module

public import FormalChemResearch.PerdewSunFx.ExchangeTransfer
public import FormalChemResearch.PerdewSunFx.FullReplay

public section

namespace FormalChemResearch.PerdewSunFx.D128

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory
open scoped ENNReal InnerProductSpace

theorem certified_residuals : residuals :=
  Blocks.reduce (Blocks.remaining_of_packets
    (Blocks.include_coarse Blocks.coarse_all Blocks.packets_valid packets_paid))

theorem margins (inv : Bool) (k : ℕ) (b : Partition.Box) (h : Leaf inv k b) : Paid inv b :=
  all_paid certified_residuals inv k b h

/-- The same constant applies at every finite rank. -/
theorem exchange : ExchangeBound (ENNReal.ofReal budget) :=
  exchange_of_margins margins

theorem global_bound :
    ∃ C : ℝ, ExchangeBound (ENNReal.ofReal C) ∧ C < 1.091996806736 ∧
      C / (2 : ℝ)^(1/3 : ℝ) < 0.867 ∧ C / dirac < 1.174 :=
  ⟨budget, exchange, thresholds⟩

theorem certified_constants :
    ExchangeBound (ENNReal.ofReal budget) ∧ budget < 1.091996806736 ∧
    budget / (2 : ℝ)^(1/3 : ℝ) < 0.866718439880 ∧ budget / dirac < 1.173526710847 :=
  ⟨exchange, thresholds.1, normalizations.1.trans_le (by norm_num),
    normalizations.2.trans_le (by norm_num)⟩

theorem finite_unpolarized {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ}
    (hp : Pauli φ ν) :
    2 * exchangeMass φ ≤ ENNReal.ofReal (budget / (2:ℝ)^(1/3:ℝ)) *
      (∫⁻ x, (2 * ENNReal.ofReal (density φ x)) ^ (4/3 : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
    (by norm_num) (by norm_num), ENNReal.ofReal_ofNat,
    spin_normalization (fun x => ENNReal.ofReal (density φ x))]
  exact mul_le_mul_right (exchange φ ν hp) 2

theorem fx_lt_1174_unconditional
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 :=
  enhancement_of_margins margins hp hm

theorem spectral (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    spectralMass φ ≤ ENNReal.ofReal budget * spectralMoment φ :=
  spectral_of_packets packets_paid φ ν hp

theorem unpolarized (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    2 * spectralMass φ ≤ ENNReal.ofReal (budget / (2:ℝ)^(1/3:ℝ)) *
      (∫⁻ x, (2 * spectralDensity φ x) ^ (4/3 : ℝ)) :=
  unpolarized_of_packets packets_paid φ ν hp

/-- Summability of the orbital masses suffices for the trace-class transfer. -/
theorem trace_class (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val))
    (ht : Summable (fun i => ∫ x, ‖φ i x‖ ^ 2)) :
    spectralMass φ ≤ ENNReal.ofReal budget * spectralMoment φ := by
  have hi (i : ℕ) : Integrable (fun x => ‖φ i x‖ ^ 2) := by
    let j : Fin (i+1) := ⟨i, by omega⟩
    simpa [truncate, j, sq] using ((hp (i+1)).transition j j).norm
  exact trace_transfer φ _ hi ht (fun n => (hp n).coulomb_measurable) fun n =>
    (exchange _ _ (hp n)).trans (mul_le_mul_right (truncated_moment_le φ n) _)

theorem spectral_ratio {φ : ℕ → Space → ℂ}
    (h : spectralMass φ ≤ ENNReal.ofReal budget * spectralMoment φ)
    (hm : 0 < (spectralMoment φ).toReal) :
    (spectralMass φ).toReal / (dirac * (spectralMoment φ).toReal) < 1.174 := by
  have hf : spectralMoment φ ≠ ∞ := by
    intro he
    rw [he,ENNReal.toReal_top] at hm
    exact lt_irrefl _ hm
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal positive_budget.le] at hb
  have hd : 0 < dirac := by unfold dirac; positivity
  rw [div_lt_iff₀ (mul_pos hd hm),← mul_assoc]
  exact hb.trans_lt (mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp thresholds.2.2) hm)

theorem spectral_fx_lt_1174 (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val))
    (hm : 0 < (spectralMoment φ).toReal) :
    (spectralMass φ).toReal / (dirac * (spectralMoment φ).toReal) < 1.174 :=
  spectral_ratio (spectral φ ν hp) hm

/-- For compact positive contractions the bound is on the weighted
spectral representation. It remains meaningful at infinite moment. -/
theorem compact (T : Orbital →L[ℂ] Orbital) (ht : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x, (⟪x, T x⟫_ℂ).re ∈ Set.Icc 0 (‖x‖^2)) :
    ∃ (κ : Type) (_ : Encodable κ) (e : HilbertBasis κ ℂ Orbital) (v : κ → ℝ),
      (∀ i, v i ∈ Set.Icc (0 : ℝ) 1 ∧ T (e i) = (v i : ℂ) • e i) ∧
      spectralMass (weighted e v) ≤ ENNReal.ofReal budget * spectralMoment (weighted e v) ∧
      2 * spectralMass (weighted e v) ≤ ENNReal.ofReal (budget / (2:ℝ)^(1/3:ℝ)) *
        (∫⁻ x, (2 * spectralDensity (weighted e v) x) ^ (4/3 : ℝ)) ∧
      (0 < (spectralMoment (weighted e v)).toReal →
        (spectralMass (weighted e v)).toReal /
          (dirac * (spectralMoment (weighted e v)).toReal) < 1.174) := by
  obtain ⟨κ,hκ,e,v,he,hv⟩ := compact_of_packets packets_paid T ht hs hp
  exact ⟨κ,hκ,e,v,he,hv,unpolarized (weighted e v) (occupation v)
    (weighted_pauli e v (fun i => (he i).1)),spectral_ratio hv⟩

end FormalChemResearch.PerdewSunFx.D128
