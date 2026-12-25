module

public import FormalChem.QuantumChemistry.CoordinateScaling.Dilation
public import Chemlib.QuantumChemistry.SpinHalf
public import Chemlib.QuantumChemistry.SlaterDeterminant
public import Chemlib.QuantumChemistry.VariationalPrinciple
public import Mathlib.MeasureTheory.Integral.Prod

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open Chemlib.QuantumChemistry SpinHalf SlaterDeterminant VariationalPrinciple
open MeasureTheory
open scoped ENNReal

noncomputable section

variable {n : ℕ} (φ : Fin n → Space → ℂ)

@[expose] def density (x : Space) : ℝ := ∑ i, ‖φ i x‖ ^ 2

theorem density_nonneg (x : Space) : 0 ≤ density φ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem kernel_diagonal (x : Space) : exchangeKernel φ x x = density φ x := by
  simp [exchangeKernel, density, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem dilation_invariance {a : ℝ} (ha : 0 < a) (C : ℝ) :
    (∫ x, density (fun i => scaleOrbital a (φ i)) x) = (∫ x, density φ x) ∧
    hartree (density (fun i => scaleOrbital a (φ i))) = a * hartree (density φ) ∧
    (diracExchange C (density (fun i => scaleOrbital a (φ i))) ≤
      fockExchange (fun i => scaleOrbital a (φ i)) ↔
      diracExchange C (density φ) ≤ fockExchange φ) := by
  have h : density (fun i => scaleOrbital a (φ i)) = scale a (density φ) := by
    funext x
    simp [density, scaleOrbital, scale, mul_pow,
      Real.sq_sqrt (pow_nonneg ha.le 3), Finset.mul_sum]
  rw [h, scale_mass ha, hartree_scale ha, diracExchange_scale ha C _ (density_nonneg φ),
    fockExchange_scale ha, mul_le_mul_iff_right₀ ha]
  exact ⟨rfl, rfl, Iff.rfl⟩

theorem rank_one (u : Space → ℂ) :
    -fockExchange (fun _ : Fin 1 => u) = hartree (fun x => ‖u x‖ ^ 2) := by
  simp [fockExchange, hartree, exchangeKernel, mul_pow, neg_div]

@[expose] def coulombIntegrand (p : Space × Space) : ℝ :=
  ‖exchangeKernel φ p.1 p.2‖ ^ 2 / ‖p.1 - p.2‖

@[expose] def exchangeMass : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (coulombIntegrand φ p)) / 2

theorem exchangeMass_toReal (h : Integrable (coulombIntegrand φ)) :
    (exchangeMass φ).toReal = -fockExchange φ := by
  have hn (p : Space × Space) : 0 ≤ coulombIntegrand φ p := by
    unfold coulombIntegrand
    positivity
  rw [exchangeMass, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn) h.aestronglyMeasurable]
  simp only [fockExchange, coulombPair, neg_div, neg_neg]
  congr 1
  exact integral_prod (μ := volume) (ν := volume) _ h

variable (u : Fin 2 → Space → ℂ)

theorem pure_overlap (x y : Space) (hx : density u x = 1) (hy : density u y = 1) :
    2 * ‖exchangeKernel u x y‖ ^ 2 =
      1 + dot (blochVector (fun i => u i x)) (blochVector (fun i => u i y)) := by
  rw [← Complex.normSq_eq_norm_sq]
  apply overlap_normSq_eq_bloch
  · simpa [IsPureState, Complex.normSq_eq_norm_sq, density] using hx
  · simpa [IsPureState, Complex.normSq_eq_norm_sq, density] using hy

theorem slater_swap (x v : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    ‖amplitude ℂ (x ∘ Equiv.swap 0 1) v‖ ^ 2 = ‖amplitude ℂ x v‖ ^ 2 := by
  rw [electron_exchange (𝕜 := ℂ) x v (by decide : (0 : Fin 2) ≠ 1), norm_neg]

theorem exchangeGram_lower [Nonempty (Fin n)] (x : Fin n → Space)
    (ψ : EuclideanSpace ℂ (Fin n)) (hψ : ψ ≠ 0) :
    ∃ h : (Matrix.of fun i j => exchangeKernel φ (x i) (x j)).IsHermitian,
      groundEnergy _ h ≤ rayleigh (Matrix.of fun i j => exchangeKernel φ (x i) (x j)) ψ := by
  have h : (Matrix.of fun i j => exchangeKernel φ (x i) (x j)).IsHermitian := by
    ext i j
    simp [exchangeKernel, mul_comm]
  exact ⟨h, rayleigh_ge_groundEnergy _ h ψ hψ⟩

end
end FormalChemResearch.PerdewSunFx
