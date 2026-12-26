module

public import FormalChemResearch.PerdewSunFx.Balance
public import FormalChemResearch.PerdewSunFx.Candidates
public import FormalChemResearch.PerdewSunFx.ResidualTree
public import FormalChemResearch.PerdewSunFx.Sub120.Interior
public import FormalChemResearch.PerdewSunFx.Gram128
public import FormalChemResearch.PerdewSunFx.Grid128
public import FormalChemResearch.PerdewSunFx.Grid512
public import FormalChemResearch.PerdewSunFx.N2
public import FormalChemResearch.PerdewSunFx.Operators
public import FormalChemResearch.PerdewSunFx.Reduction
public import FormalChemResearch.PerdewSunFx.Scalar
public import FormalChemResearch.PerdewSunFx.SchurPSD
public import FormalChemResearch.PerdewSunFx.Sharp.Results
public import FormalChemResearch.PerdewSunFx.Slice
public import FormalChemResearch.PerdewSunFx.Trial

public import FormalChemResearch.PerdewSunFx.FirstRoot
public import FormalChemResearch.PerdewSunFx.SimpleRoots
public import FormalChemResearch.PerdewSunFx.CoarseRoots
public import FormalChemResearch.PerdewSunFx.LeafCounts
public import FormalChemResearch.PerdewSunFx.ProfileLeaf

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory
open scoped ENNReal

theorem spin_normalization (ρ : Space → ℝ≥0∞) (C : ℝ≥0∞) :
    C / (2 : ℝ≥0∞)^(1/3 : ℝ) * (∫⁻ x, (2 * ρ x)^(4/3 : ℝ)) =
      2 * (C * ∫⁻ x, ρ x ^ (4/3 : ℝ)) := by
  have h : (2 : ℝ≥0∞) ^ (4/3 : ℝ) = 2 * (2 : ℝ≥0∞) ^ (1/3 : ℝ) := by
    rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num, ENNReal.rpow_add _ _ (by simp) (by simp),
      ENNReal.rpow_one]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4/3)]
  rw [lintegral_const_mul' _ _ (by finiteness), h, ← mul_assoc, mul_comm 2
    ((2 : ℝ≥0∞) ^ (1/3 : ℝ)), ← mul_assoc, ENNReal.div_mul_cancel (by positivity)
      (by finiteness), mul_comm C, mul_assoc]

theorem unpolarized_of_finite {C : ℝ≥0∞} (hc : C ≠ 0) (h : ExchangeBound C)
    (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    2 * spectralMass φ ≤ C / (2 : ℝ≥0∞)^(1/3 : ℝ) *
      (∫⁻ x, (2 * spectralDensity φ x) ^ (4/3 : ℝ)) := by
  rw [spin_normalization]
  exact mul_le_mul_right (countable_of_finite φ hc h ν hp) 2

theorem enhancement_of_dual {n : ℕ} (φ : Fin n → Space → ℂ) (ν : Fin n → ℝ)
    (hp : Pauli φ ν) (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ))
    (w : DualWitness φ D512.budget) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 :=
  enhancement_of_bound hm (w.fock_bound hp)

/-- Finiteness follows from the extended exchange bound itself whenever
the denominator of the enhancement factor is positive. -/
theorem fock_of_exchange {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ}
    {C : ℝ} (hc : 0 ≤ C) (bound : ExchangeBound (ENNReal.ofReal C))
    (hp : Pauli φ ν) (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    Integrable (coulombIntegrand φ) ∧
    -fockExchange φ ≤ C * ∫ x, density φ x ^ (4/3 : ℝ) := by
  have hi : Integrable (fun x => density φ x ^ (4/3 : ℝ)) := by
    by_contra h
    exact hm.ne' (integral_undef h)
  have he (x : Space) : (ENNReal.ofReal (density φ x)) ^ (4/3 : ℝ) =
      ENNReal.ofReal (density φ x ^ (4/3 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (density_nonneg φ x) (by norm_num)
  have hb := bound φ ν hp
  unfold finiteMoment at hb
  simp_rw [he] at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    fun x => Real.rpow_nonneg (density_nonneg φ x) _), ← ENNReal.ofReal_mul hc] at hb
  have hf := (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hu : Integrable (coulombIntegrand φ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hp.coulomb_measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by unfold coulombIntegrand; positivity)).mp
    intro ht
    apply hf
    rw [exchangeMass, ht, div_eq_mul_inv, ENNReal.top_mul (by simp)]
  refine ⟨hu, ?_⟩
  rw [← exchangeMass_toReal φ hu]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hc hm.le))

theorem D128.enhancement_of_control
    (h : ∀ x y, 0 < x → x ≤ y →
      2*x^3*y^3*(1 + D128.G y x - x - y) ≤ x^6*D128.g x + y^6*D128.g y)
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 := by
  have hc : 0 ≤ D128.budget := by
    unfold D128.budget D128.objective D128.alpha D128.tailCap
    positivity
  have hd : 0 < dirac := by unfold dirac; positivity
  rw [div_lt_iff₀ (mul_pos hd hm), ← mul_assoc]
  exact (fock_of_exchange hc (D128.exchange_of_control_inequality h) hp hm).2.trans_lt
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp D128.enhancement_budget) hm)

theorem Sub120.enhancement_of_interior
    (h : ∀ x y, 0 < x → x ≤ y → y < 2 → x^3*y^3*(1 - x - y + Sub120.G y x) ≤
      x^6*Sub120.curve (0,657925) Sub120.knots x + y^6*Sub120.curve (0,657925) Sub120.knots y)
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) ≤ 2997917 / 2500000 := by
  have hc : 0 ≤ Sub120.coefficient := by
    rw [Sub120.coefficient, Sub120.cost_integral.2]
    unfold Sub120.price
    positivity
  have hd : 0 < dirac := by unfold dirac; positivity
  rw [div_le_iff₀ (mul_pos hd hm), ← mul_assoc]
  exact (fock_of_exchange hc (Sub120.exchange_of_interior h) hp hm).2.trans
    (mul_le_mul_of_nonneg_right Sub120.coefficient_enhancement hm.le)

theorem Sub120.enhancement
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) ≤ 2997917 / 2500000 :=
  Sub120.enhancement_of_interior Sub120.interior hp hm

theorem Sub120.polarized : ExchangeBound (ENNReal.ofReal (2789639 / 2500000)) := by
  intro n u ν hp
  exact (Sub120.exchange u ν hp).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal Sub120.coefficient_polarized) _)

theorem Sub120.coefficient_pos : 0 < Sub120.coefficient := by
  rw [Sub120.coefficient, Sub120.cost_integral.2]
  unfold Sub120.price
  positivity

theorem Sub120.spectral (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    spectralMass φ ≤ ENNReal.ofReal Sub120.coefficient * spectralMoment φ :=
  countable_of_finite φ (ENNReal.ofReal_pos.mpr Sub120.coefficient_pos).ne'
    Sub120.exchange ν hp

theorem Sub120.unpolarized (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    2 * spectralMass φ ≤ ENNReal.ofReal (1107069 / 1250000) *
      (∫⁻ x, (2 * spectralDensity φ x) ^ (4/3 : ℝ)) := by
  refine (unpolarized_of_finite (ENNReal.ofReal_pos.mpr Sub120.coefficient_pos).ne'
    Sub120.exchange φ ν hp).trans ?_
  apply mul_le_mul_left
  have h := ENNReal.ofReal_le_ofReal Sub120.coefficient_unpolarized
  rw [ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
    (by norm_num) (by norm_num), ENNReal.ofReal_ofNat] at h
  exact h

theorem D128.enhancement_of_margins (h : ∀ inv k c, D128.Leaf inv k c → D128.Paid inv c)
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 := by
  have hc : 0 ≤ D128.budget := by
    unfold D128.budget D128.objective D128.alpha D128.tailCap
    positivity
  have hd : 0 < dirac := by unfold dirac; positivity
  rw [div_lt_iff₀ (mul_pos hd hm), ← mul_assoc]
  exact (fock_of_exchange hc (D128.exchange_of_margins h) hp hm).2.trans_lt
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp D128.enhancement_budget) hm)

/-- Only the grid signs for the non-tail leaves remain in this reduction. -/
theorem D128.enhancement_of_residuals (hs : D128.residuals)
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 :=
  D128.enhancement_of_margins (D128.all_paid hs) hp hm

open scoped InnerProductSpace

namespace D128

theorem thresholds : budget < 1.091996806736 ∧
    budget / (2 : ℝ)^(1/3 : ℝ) < 0.867 ∧ budget / dirac < 1.174 :=
  ⟨budget_lt.trans_le (by norm_num),normalizations.1.trans (by norm_num),enhancement_budget⟩

theorem positive_budget : 0 < budget := by
  unfold budget objective alpha tailCap
  positivity

theorem exchange_of_packets (h : Blocks.Pending Blocks.packets) :
    ExchangeBound (ENNReal.ofReal budget) :=
  exchange_of_margins (all_paid (Blocks.reduce (Blocks.remaining_of_packets
    (Blocks.include_coarse Blocks.coarse_all Blocks.packets_valid h))))

theorem spectral_of_packets (h : Blocks.Pending Blocks.packets)
    (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    spectralMass φ ≤ ENNReal.ofReal budget * spectralMoment φ :=
  countable_of_finite φ (ENNReal.ofReal_pos.mpr positive_budget).ne'
    (exchange_of_packets h) ν hp

theorem unpolarized_of_packets (h : Blocks.Pending Blocks.packets)
    (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    2 * spectralMass φ ≤ ENNReal.ofReal (budget / (2:ℝ)^(1/3:ℝ)) *
      (∫⁻ x, (2 * spectralDensity φ x) ^ (4/3 : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
    (by norm_num) (by norm_num), ENNReal.ofReal_ofNat]
  exact unpolarized_of_finite (ENNReal.ofReal_pos.mpr positive_budget).ne'
    (exchange_of_packets h) φ ν hp

theorem compact_of_packets (h : Blocks.Pending Blocks.packets)
    (T : Orbital →L[ℂ] Orbital) (ht : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x, (⟪x, T x⟫_ℂ).re ∈ Set.Icc 0 (‖x‖^2)) :
    ∃ (κ : Type) (_ : Encodable κ) (e : HilbertBasis κ ℂ Orbital) (v : κ → ℝ),
      (∀ i, v i ∈ Set.Icc (0 : ℝ) 1 ∧ T (e i) = (v i : ℂ) • e i) ∧
      spectralMass (weighted e v) ≤ ENNReal.ofReal budget * spectralMoment (weighted e v) :=
  compact_of_finite (ENNReal.ofReal_pos.mpr positive_budget).ne' (exchange_of_packets h) T ht hs hp

theorem enhancement_of_packets (h : Blocks.Pending Blocks.packets)
    {n : ℕ} {φ : Fin n → Space → ℂ} {ν : Fin n → ℝ} (hp : Pauli φ ν)
    (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ)) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 :=
  enhancement_of_residuals (Blocks.reduce (Blocks.remaining_of_packets
    (Blocks.include_coarse Blocks.coarse_all Blocks.packets_valid h))) hp hm

end D128

end FormalChemResearch.PerdewSunFx
