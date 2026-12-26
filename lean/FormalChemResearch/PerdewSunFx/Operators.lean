module

public import FormalChemResearch.PerdewSunFx.Compact
public import FormalChemResearch.PerdewSunFx.Spectral
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.L2Space

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

abbrev Orbital := Lp ℂ 2 (volume : Measure Space)

variable {ι : Type} [Encodable ι] (b : HilbertBasis ι ℂ Orbital) (ν : ι → ℝ)

def weighted (n : ℕ) (x : Space) : ℂ :=
  match Encodable.decode₂ ι n with
  | none => 0
  | some i => (Real.sqrt (ν i) : ℂ) * b i x

def occupation (n : ℕ) : ℝ :=
  match Encodable.decode₂ ι n with
  | none => 0
  | some i => ν i

theorem weighted_eq (i : ι) (x : Space) :
    weighted b ν (Encodable.encode i) x = (Real.sqrt (ν i) : ℂ) * b i x := by
  simp [weighted]

private theorem weighted_prod (m n : ℕ) (i j : ι) (hi : Encodable.decode₂ ι m = some i)
    (hj : Encodable.decode₂ ι n = some j) :
    (fun x => weighted b ν m x * star (weighted b ν n x)) =
      fun x => ((Real.sqrt (ν i) : ℂ) * Real.sqrt (ν j)) * ⟪b j x, b i x⟫_ℂ := by
  funext x
  simp [weighted, hi, hj, RCLike.inner_apply]
  ring

theorem weighted_pauli (hv : ∀ i, ν i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Pauli (truncate (weighted b ν) n) (fun i => occupation ν i.val) := by
  classical
  constructor
  · intro i
    unfold occupation
    split
    · simp
    · exact hv _
  · intro i j
    unfold truncate
    cases hi : Encodable.decode₂ ι i.val with
    | none => simp [weighted, hi]
    | some a =>
      cases hj : Encodable.decode₂ ι j.val with
      | none => simp [weighted, hj]
      | some c =>
        rw [weighted_prod b ν _ _ a c hi hj]
        exact (L2.integrable_inner (𝕜 := ℂ) (b c) (b a)).const_mul _
  · intro i j
    unfold truncate
    cases hi : Encodable.decode₂ ι i.val with
    | none => simp [weighted, occupation, hi]
    | some a =>
      cases hj : Encodable.decode₂ ι j.val with
      | none =>
        have hne : i ≠ j := by rintro rfl; rw [hi] at hj; contradiction
        simp [weighted, hj, hne]
      | some c =>
        rw [weighted_prod b ν _ _ a c hi hj, integral_const_mul, ← L2.inner_def,
          orthonormal_iff_ite.mp b.orthonormal]
        by_cases h : i = j
        · subst j
          rw [hi] at hj
          cases hj
          simp [occupation, hi, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hv a).1]
        · have hne : c ≠ a := by
            rintro rfl
            apply h
            exact Fin.ext ((Encodable.decode₂_eq_some.mp hi).symm.trans
              (Encodable.decode₂_eq_some.mp hj))
          simp [h, hne]

theorem compact_of_finite {C : ℝ≥0∞} (hc : C ≠ 0) (bound : ExchangeBound C)
    (T : Orbital →L[ℂ] Orbital) (ht : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x, (⟪x, T x⟫_ℂ).re ∈ Set.Icc 0 (‖x‖^2)) :
    ∃ (κ : Type) (_ : Encodable κ) (e : HilbertBasis κ ℂ Orbital) (v : κ → ℝ),
      (∀ i, v i ∈ Set.Icc (0 : ℝ) 1 ∧ T (e i) = (v i : ℂ) • e i) ∧
      spectralMass (weighted e v) ≤ C * spectralMoment (weighted e v) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  obtain ⟨κ,hκ,e,v,h⟩ := compact_spectral_basis T ht hs hp
  let := Encodable.ofCountable κ
  exact ⟨κ, inferInstance, e, v, h, countable_of_finite _ hc bound (occupation v)
    (weighted_pauli e v (fun i => (h i).1))⟩

end
end FormalChemResearch.PerdewSunFx
