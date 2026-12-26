module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6

@[expose] public section
set_option warningAsError false

/-! Rational upper certificate, with the equatorial vertices first. -/

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ7
noncomputable section

theorem lj3d_n7_energy_eq_general (X : Config 7) :
    ljEnergy X = LJ2DSeparationAndWitness.ljEnergy 3 7 X := rfl

theorem minimizer_iff_general (X : Config 7) :
    Minimizer X ↔ GeneralSoundnessKernel.CollisionFree X ∧
      ∀ Y : Config 7, GeneralSoundnessKernel.CollisionFree Y →
        LJ2DSeparationAndWitness.ljEnergy 3 7 X ≤ LJ2DSeparationAndWitness.ljEnergy 3 7 Y :=
  Iff.rfl

abbrev upper : ℝ := -1650538416801/100000000000

theorem pairs7 : unorderedPairs 7 =
    {(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)} := by
  decide +kernel

theorem relabel (a b : Fin 7) (hij : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 7), σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Fin 7) a
  refine ⟨(Equiv.swap 1 (τ b)).trans τ, ?_, ?_⟩
  · have hn : 0 ≠ τ b := by
      intro ht
      have := congrArg τ ht
      simp [τ] at this
      exact hij this
    simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 7) ≠ 1) hn, τ]
  · simp [τ]

def witness : Config 7 :=
  ![![85188298/100000000, 0, 0],
    ![26324632/100000000, 81018886/100000000, 0],
    ![26324632/100000000, -81018886/100000000, 0],
    ![-68918781/100000000, 50072425/100000000, 0],
    ![-68918781/100000000, -50072425/100000000, 0],
    ![0, 0, 51126020/100000000],
    ![0, 0, -51126020/100000000]]

set_option maxHeartbeats 8000000 in
theorem lj3d_n7_witness :
    CollisionFree witness ∧ -165053841681/10000000000 < ljEnergy witness ∧
      ljEnergy witness < upper := by
  refine ⟨(collisionFree_iff_pair_positive _).mpr ?_, ?_⟩
  · simp only [pairs7, Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      norm_num [sqDist,witness,Fin.sum_univ_three]
  · norm_num [ljEnergy,pairs7,witness,sqDist,Fin.sum_univ_three,ljPair,upper]

end
end Pure3DLJ7
