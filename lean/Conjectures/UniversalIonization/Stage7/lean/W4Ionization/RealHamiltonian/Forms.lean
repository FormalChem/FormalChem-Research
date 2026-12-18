import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Model
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombRadii.Model

namespace W4Ionization.RealHamiltonian

open OAI OAI.CoulombAtom MeasureTheory
open scoped ContDiff

theorem admissible_iff {N : ℕ} (ψ : FormVector N) :
    FormAdmissible ψ ↔ NeutralAtom.FormDomain ψ.value ψ.gradient ∧
      NeutralAtom.normSquared ψ.value = 1 := by
  have hw : (∀ s i a (φ : Configuration N → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ψ.value s x * Complex.ofReal (lineDeriv ℝ φ x (direction i a))) =
        -(∫ x, ψ.gradient s i a x * (φ x : ℂ))) ↔
      NeutralAtom.HasWeakGradient ψ.value ψ.gradient := by
    constructor <;> intro h s i a φ hφ hc <;>
      simpa only [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
        direction, NeutralAtom.coordinateDirection, mul_comm] using h s i a φ hφ hc
  constructor
  · rintro ⟨hv, hg, hd, ha, hn, hnuc, hp⟩
    refine ⟨⟨ha, hw.mp hd, hv, hg, ?_, ?_⟩, hn⟩
    · intro s i
      simpa only [div_eq_inv_mul] using hnuc s i
    · intro s i j hij
      simpa only [div_eq_inv_mul] using hp s i j hij.ne
  · rintro ⟨⟨ha, hd, hv, hg, hnuc, hp⟩, hn⟩
    refine ⟨hv, hg, hw.mpr hd, ha, hn, ?_, ?_⟩
    · intro s i
      simpa only [div_eq_inv_mul] using hnuc s i
    · intro s i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · simpa only [div_eq_inv_mul] using hp s i j h
      · simpa only [div_eq_inv_mul] using
          (show Integrable (fun x : Configuration N => ‖x i - x j‖⁻¹ * ‖ψ.value s x‖ ^ 2) by
            convert hp s j i h using 1
            ext x
            rw [norm_sub_rev (x i) (x j)])

theorem formEnergy_eq_neutral (Z : ℕ) {N : ℕ} (ψ : FormVector N)
    (hd : FormAdmissible ψ) :
    formEnergy Z ψ = NeutralAtom.energy Z ψ.value ψ.gradient := by
  classical
  let v (s : Spins N) (x : Configuration N) := ‖ψ.value s x‖ ^ 2
  let nuc (s : Spins N) (i : Fin N) (x : Configuration N) := v s x / ‖x i‖
  let pair (s : Spins N) (i j : Fin N) (x : Configuration N) :=
    if i < j then v s x / ‖x i - x j‖ else 0
  have hn s i : Integrable (nuc s i) := hd.2.2.2.2.2.1 s i
  have hp s i j : Integrable (pair s i j) := by
    by_cases h : i < j
    · simpa only [pair, ite_eq_left h, v] using hd.2.2.2.2.2.2 s i j h.ne
    · simp only [pair, ite_eq_right h]
      exact (MemLp.zero (ε := ℝ) (μ := volume) (p := 2)).norm.integrable_sq.congr (by simp)
  have hpot s x : NeutralAtom.coulombPotential Z x * v s x =
      -(Z : ℝ) * (∑ i, nuc s i x) + ∑ i, ∑ j, pair s i j x := by
    simp only [NeutralAtom.coulombPotential, add_mul, mul_assoc, Finset.sum_mul,
      Finset.sum_filter, ite_mul, zero_mul, div_eq_inv_mul, nuc, pair]
  have hpair s i j : (∫ x, pair s i j x) =
      if i < j then ∫ x, v s x / ‖x i - x j‖ else 0 := by
    by_cases h : i < j <;> simp [pair, h]
  have hsum s : (∫ x, NeutralAtom.coulombPotential Z x * v s x) =
      -(Z : ℝ) * (∑ i, ∫ x, nuc s i x) + ∑ i, ∑ j, ∫ x, pair s i j x := by
    simp_rw [hpot]
    rw [integral_add ((integrable_finsetSum _ fun i _ => hn s i).const_mul _)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hp s i j),
      integral_const_mul, integral_finsetSum _ (fun i _ => hn s i),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hp s i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hp s _ j)]
  unfold NeutralAtom.energy formEnergy
  change _ = _ + ∑ s, ∫ x, NeutralAtom.coulombPotential Z x * v s x
  simp_rw [hsum, hpair]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul, sub_eq_add_neg, add_assoc, nuc, v]

end W4Ionization.RealHamiltonian
