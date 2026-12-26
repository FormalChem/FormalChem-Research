module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Strict
public import FormalChemResearch.UniversalIonization.Spectral.RealEigenstate

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian

attribute [local irreducible] E fermionGraph fermionGraphValue graphFormVector coulombFormOperator

theorem real_he3_not_hasEigenLeThreshold : ¬ HasEigenLeThreshold 2 3 := by
  intro h
  obtain ⟨e, he, F, hn, hF⟩ := normalized_threshold_eigenstate h
  have hne : fermionGraphValue 3 F ≠ 0 := by
    intro hz
    simp [hz] at hn
  rw [Nat.cast_ofNat] at hF
  have hs := real_he3_strict_form F hne
  rw [hn, mul_one, ← coulombFormOperator_inner, hF F, he_inner_one hn,
    mul_one, Complex.ofReal_re] at hs
  exact he.not_gt hs

end AtomicIonization.Unconditional
