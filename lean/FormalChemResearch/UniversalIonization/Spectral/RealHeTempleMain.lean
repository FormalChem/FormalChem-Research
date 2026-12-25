module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe22Trial

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace
open AtomicIonization.Unconditional
open AtomicIonization.Unconditional.Hylleraas

theorem AtomicIonization.Unconditional.real_he_temple_lower :
    -(1451869 / 500000 : ℝ) ≤ AtomicIonization.RealHamiltonian.E 2 2 := by
  have h := real_he_temple_form he22_norm he22_energy separator he22_weakImage
  rw [he22_variance] at h
  exact temple.trans h

theorem AtomicIonization.Unconditional.real_he_22_upper :
    AtomicIonization.RealHamiltonian.E 2 2 ≤ -(2903723928250691 / 1000000000000000 : ℝ) :=
  (he_rayleigh_lower he22_norm he22_energy).trans rayleigh

set_option maxHeartbeats 600000 in
theorem AtomicIonization.Unconditional.real_he_ground_simple_and_close :
    ∃ Φ : OAI.CoulombAtom.fermionGraph 2,
      ‖OAI.CoulombAtom.fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧
      AtomicIonization.Unconditional.WeakEigen 2 (AtomicIonization.RealHamiltonian.E 2 2) Φ ∧
      (∀ G : OAI.CoulombAtom.fermionGraph 2,
        ⟪OAI.CoulombAtom.fermionGraphValue 2 Φ, OAI.CoulombAtom.fermionGraphValue 2 G⟫_ℂ = 0 →
        -(5 / 2 : ℝ) * ‖OAI.CoulombAtom.fermionGraphValue 2 G‖ ^ 2 ≤
          OAI.CoulombAtom.formEnergy 2 (OAI.CoulombAtom.graphFormVector G)) ∧
      ‖OAI.CoulombAtom.fermionGraphValue 2 Φ - AtomicIonization.Unconditional.he22NormalizedValue‖ ≤ (3 / 500 : ℝ) := by
  obtain ⟨Φ,hn,he,hf,_,hd⟩ := real_he_ground_phase_distance he22_norm he22_energy
    separator real_he_temple_lower
  exact ⟨Φ,hn,he,hf,le_of_sq_le_sq (hd.trans phase_distance) (by norm_num)⟩
