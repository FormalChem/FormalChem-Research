import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7Strict
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealEigenstate

namespace W4Ionization.Unconditional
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

end W4Ionization.Unconditional
