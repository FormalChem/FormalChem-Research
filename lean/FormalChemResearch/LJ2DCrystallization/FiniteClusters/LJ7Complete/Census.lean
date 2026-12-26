module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Masks

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
namespace Seven
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Census_canonical (X : Config 2 7) (hf : CollisionFree X) (he : ljEnergy 2 7 X ≤ U7)
    (hm : ∀ σ : Perm, mask X ≤ mask (X ∘ σ)) :
    mask X ∈ representatives ∧ mask X ∈ survivors := by
  suffices h : mask X ∈ representatives ∧
      ( (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat ≤ 3 →
        (edge X 0 1).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat ≤ 3 →
        (edge X 0 2).toNat+(edge X 1 2).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat ≤ 3 →
        (edge X 0 3).toNat+(edge X 1 3).toNat+(edge X 2 3).toNat+(edge X 3 4).toNat+(edge X 3 5).toNat+(edge X 3 6).toNat ≤ 3 →
        (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat ≤ 8 →
        mask X ∈ survivors) from
    ⟨h.1, h.2 (delete0_6 X hf he) (delete1_6 X hf he) (delete2_6 X hf he) (delete3_6 X hf he) (delete0_4 X hf he)⟩
  refine census (edge X 4 5) (edge X 4 6) (edge X 5 6) ?_ ?_ (edge X 3 4) (edge X 3 5) (edge X 3 6) ?_ ?_ ?_ (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) ?_ ?_ ?_ ?_ ?_ (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 2 3) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) at a
    rw [symmetry X 4 6,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))))))))))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))))))))))))))
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))))))
  · have a := hm ((Equiv.swap 5 6).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))))))
  · have a := hm ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 2 3] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 3 4,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 0 2) (edge X 0 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 1 2) (edge X 1 4) (edge X 3 6) (edge X 3 5) (edge X 3 2) (edge X 3 4) (edge X 6 5) (edge X 6 2) (edge X 6 4) (edge X 5 2) (edge X 5 4) (edge X 2 4) at a
    rw [symmetry X 2 3,symmetry X 5 6,symmetry X 2 6,symmetry X 4 6,symmetry X 2 5,symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a)))))))))))
  · have a := hm ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 1 2] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 2 3,symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 2 3,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))))
    change mask X ≤ code (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 2 3) (edge X 2 1) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 1) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) at a
    rw [symmetry X 1 2,symmetry X 1 3,symmetry X 4 6,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 3 4,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 0 3) (edge X 0 4) (edge X 0 1) (edge X 0 2) (edge X 0 6) (edge X 0 5) (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 3 6) (edge X 3 5) (edge X 4 1) (edge X 4 2) (edge X 4 6) (edge X 4 5) (edge X 1 2) (edge X 1 6) (edge X 1 5) (edge X 2 6) (edge X 2 5) (edge X 6 5) at a
    rw [symmetry X 1 3,symmetry X 2 3,symmetry X 1 4,symmetry X 2 4,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 0 1) (edge X 0 4) (edge X 0 5) (edge X 0 3) (edge X 0 2) (edge X 0 6) (edge X 1 4) (edge X 1 5) (edge X 1 3) (edge X 1 2) (edge X 1 6) (edge X 4 5) (edge X 4 3) (edge X 4 2) (edge X 4 6) (edge X 5 3) (edge X 5 2) (edge X 5 6) (edge X 3 2) (edge X 3 6) (edge X 2 6) at a
    rw [symmetry X 3 4,symmetry X 2 4,symmetry X 3 5,symmetry X 2 5,symmetry X 2 3] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 1 2,symmetry X 4 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 5 6] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 2 3] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have a := hm ((Equiv.swap 2 6).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 2) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 2) (edge X 6 3) (edge X 6 4) (edge X 6 5) (edge X 6 2) (edge X 3 4) (edge X 3 5) (edge X 3 2) (edge X 4 5) (edge X 4 2) (edge X 5 2) at a
    rw [symmetry X 3 6,symmetry X 4 6,symmetry X 5 6,symmetry X 2 6,symmetry X 2 3,symmetry X 2 4,symmetry X 2 5] at a
    unfold mask code at a
    exact (dropBit (dropBit (dropBit (dropBit (dropBit (dropBit a))))))
  · have b := budget X he
    norm_num [pairs7] at b
    simpa only [add_assoc] using b
  · have a := hm ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 0 1] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 3 4,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 2 3,symmetry X 4 5] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 3 4] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 2) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 2 3,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 0 1,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 1 2,symmetry X 4 5] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 1 2,symmetry X 3 4] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 2 3).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 3) (edge X 1 2) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 2) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 2 3] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 1 0) (edge X 1 3) (edge X 1 2) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 0 3) (edge X 0 2) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 3 2) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 0 1,symmetry X 2 3,symmetry X 4 5] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 2 1) (edge X 2 0) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 1 0) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 0 2,symmetry X 0 1,symmetry X 3 4,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 2 1) (edge X 2 0) (edge X 2 5) (edge X 2 6) (edge X 2 3) (edge X 2 4) (edge X 1 0) (edge X 1 5) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 0 5) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 5 6) (edge X 5 3) (edge X 5 4) (edge X 6 3) (edge X 6 4) (edge X 3 4) at a
    rw [symmetry X 1 2,symmetry X 0 2,symmetry X 0 1,symmetry X 3 5,symmetry X 4 5,symmetry X 3 6,symmetry X 4 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ code (edge X 3 2) (edge X 3 5) (edge X 3 0) (edge X 3 1) (edge X 3 6) (edge X 3 4) (edge X 2 5) (edge X 2 0) (edge X 2 1) (edge X 2 6) (edge X 2 4) (edge X 5 0) (edge X 5 1) (edge X 5 6) (edge X 5 4) (edge X 0 1) (edge X 0 6) (edge X 0 4) (edge X 1 6) (edge X 1 4) (edge X 6 4) at a
    rw [symmetry X 2 3,symmetry X 0 3,symmetry X 1 3,symmetry X 0 2,symmetry X 1 2,symmetry X 0 5,symmetry X 1 5,symmetry X 4 5,symmetry X 4 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 0 3) (edge X 0 4) (edge X 0 2) (edge X 0 1) (edge X 0 5) (edge X 0 6) (edge X 3 4) (edge X 3 2) (edge X 3 1) (edge X 3 5) (edge X 3 6) (edge X 4 2) (edge X 4 1) (edge X 4 5) (edge X 4 6) (edge X 2 1) (edge X 2 5) (edge X 2 6) (edge X 1 5) (edge X 1 6) (edge X 5 6) at a
    rw [symmetry X 2 3,symmetry X 1 3,symmetry X 2 4,symmetry X 1 4,symmetry X 1 2] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 5) (edge X 1 6) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 5) (edge X 0 6) (edge X 2 4) (edge X 2 3) (edge X 2 5) (edge X 2 6) (edge X 4 3) (edge X 4 5) (edge X 4 6) (edge X 3 5) (edge X 3 6) (edge X 5 6) at a
    rw [symmetry X 0 1,symmetry X 3 4] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 2 3) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 4 5] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 5) (edge X 0 6) (edge X 0 3) (edge X 0 4) (edge X 2 1) (edge X 2 5) (edge X 2 6) (edge X 2 3) (edge X 2 4) (edge X 1 5) (edge X 1 6) (edge X 1 3) (edge X 1 4) (edge X 5 6) (edge X 5 3) (edge X 5 4) (edge X 6 3) (edge X 6 4) (edge X 3 4) at a
    rw [symmetry X 1 2,symmetry X 3 5,symmetry X 4 5,symmetry X 3 6,symmetry X 4 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 6) (edge X 0 5) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 6) (edge X 2 5) (edge X 1 3) (edge X 1 4) (edge X 1 6) (edge X 1 5) (edge X 3 4) (edge X 3 6) (edge X 3 5) (edge X 4 6) (edge X 4 5) (edge X 6 5) at a
    rw [symmetry X 1 2,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 2 4).trans ((Equiv.swap 1 5).trans (Equiv.refl (Fin 7))))
    change mask X ≤ code (edge X 0 5) (edge X 0 4) (edge X 0 3) (edge X 0 2) (edge X 0 1) (edge X 0 6) (edge X 5 4) (edge X 5 3) (edge X 5 2) (edge X 5 1) (edge X 5 6) (edge X 4 3) (edge X 4 2) (edge X 4 1) (edge X 4 6) (edge X 3 2) (edge X 3 1) (edge X 3 6) (edge X 2 1) (edge X 2 6) (edge X 1 6) at a
    rw [symmetry X 4 5,symmetry X 3 5,symmetry X 2 5,symmetry X 1 5,symmetry X 3 4,symmetry X 2 4,symmetry X 1 4,symmetry X 2 3,symmetry X 1 3,symmetry X 1 2] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 6).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 0 6) (edge X 0 5) (edge X 0 4) (edge X 0 3) (edge X 0 2) (edge X 0 1) (edge X 6 5) (edge X 6 4) (edge X 6 3) (edge X 6 2) (edge X 6 1) (edge X 5 4) (edge X 5 3) (edge X 5 2) (edge X 5 1) (edge X 4 3) (edge X 4 2) (edge X 4 1) (edge X 3 2) (edge X 3 1) (edge X 2 1) at a
    rw [symmetry X 5 6,symmetry X 4 6,symmetry X 3 6,symmetry X 2 6,symmetry X 1 6,symmetry X 4 5,symmetry X 3 5,symmetry X 2 5,symmetry X 1 5,symmetry X 3 4,symmetry X 2 4,symmetry X 1 4,symmetry X 2 3,symmetry X 1 3,symmetry X 1 2] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 4) (edge X 1 3) (edge X 1 6) (edge X 1 5) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 0 6) (edge X 0 5) (edge X 2 4) (edge X 2 3) (edge X 2 6) (edge X 2 5) (edge X 4 3) (edge X 4 6) (edge X 4 5) (edge X 3 6) (edge X 3 5) (edge X 6 5) at a
    rw [symmetry X 0 1,symmetry X 3 4,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ code (edge X 2 3) (edge X 2 1) (edge X 2 0) (edge X 2 6) (edge X 2 4) (edge X 2 5) (edge X 3 1) (edge X 3 0) (edge X 3 6) (edge X 3 4) (edge X 3 5) (edge X 1 0) (edge X 1 6) (edge X 1 4) (edge X 1 5) (edge X 0 6) (edge X 0 4) (edge X 0 5) (edge X 6 4) (edge X 6 5) (edge X 4 5) at a
    rw [symmetry X 1 2,symmetry X 0 2,symmetry X 1 3,symmetry X 0 3,symmetry X 0 1,symmetry X 4 6,symmetry X 5 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 2 6).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 1 0) (edge X 1 6) (edge X 1 3) (edge X 1 5) (edge X 1 4) (edge X 1 2) (edge X 0 6) (edge X 0 3) (edge X 0 5) (edge X 0 4) (edge X 0 2) (edge X 6 3) (edge X 6 5) (edge X 6 4) (edge X 6 2) (edge X 3 5) (edge X 3 4) (edge X 3 2) (edge X 5 4) (edge X 5 2) (edge X 4 2) at a
    rw [symmetry X 0 1,symmetry X 3 6,symmetry X 5 6,symmetry X 4 6,symmetry X 2 6,symmetry X 2 3,symmetry X 4 5,symmetry X 2 5,symmetry X 2 4] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 6).trans ((Equiv.swap 0 5).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ code (edge X 5 6) (edge X 5 3) (edge X 5 4) (edge X 5 2) (edge X 5 1) (edge X 5 0) (edge X 6 3) (edge X 6 4) (edge X 6 2) (edge X 6 1) (edge X 6 0) (edge X 3 4) (edge X 3 2) (edge X 3 1) (edge X 3 0) (edge X 4 2) (edge X 4 1) (edge X 4 0) (edge X 2 1) (edge X 2 0) (edge X 1 0) at a
    rw [symmetry X 3 5,symmetry X 4 5,symmetry X 2 5,symmetry X 1 5,symmetry X 0 5,symmetry X 3 6,symmetry X 4 6,symmetry X 2 6,symmetry X 1 6,symmetry X 0 6,symmetry X 2 3,symmetry X 1 3,symmetry X 0 3,symmetry X 2 4,symmetry X 1 4,symmetry X 0 4,symmetry X 1 2,symmetry X 0 2,symmetry X 0 1] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 1).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ code (edge X 1 3) (edge X 1 0) (edge X 1 2) (edge X 1 5) (edge X 1 6) (edge X 1 4) (edge X 3 0) (edge X 3 2) (edge X 3 5) (edge X 3 6) (edge X 3 4) (edge X 0 2) (edge X 0 5) (edge X 0 6) (edge X 0 4) (edge X 2 5) (edge X 2 6) (edge X 2 4) (edge X 5 6) (edge X 5 4) (edge X 6 4) at a
    rw [symmetry X 0 1,symmetry X 0 3,symmetry X 2 3,symmetry X 4 5,symmetry X 4 6] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 2 5).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 1) (edge X 0 5) (edge X 0 3) (edge X 0 4) (edge X 0 2) (edge X 0 6) (edge X 1 5) (edge X 1 3) (edge X 1 4) (edge X 1 2) (edge X 1 6) (edge X 5 3) (edge X 5 4) (edge X 5 2) (edge X 5 6) (edge X 3 4) (edge X 3 2) (edge X 3 6) (edge X 4 2) (edge X 4 6) (edge X 2 6) at a
    rw [symmetry X 3 5,symmetry X 4 5,symmetry X 2 5,symmetry X 2 3,symmetry X 2 4] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 1 2).trans (Equiv.refl (Fin 7)))
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 2 1) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6) at a
    rw [symmetry X 1 2] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 5).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 2).trans (Equiv.refl (Fin 7)))))
    change mask X ≤ code (edge X 2 3) (edge X 2 0) (edge X 2 1) (edge X 2 5) (edge X 2 4) (edge X 2 6) (edge X 3 0) (edge X 3 1) (edge X 3 5) (edge X 3 4) (edge X 3 6) (edge X 0 1) (edge X 0 5) (edge X 0 4) (edge X 0 6) (edge X 1 5) (edge X 1 4) (edge X 1 6) (edge X 5 4) (edge X 5 6) (edge X 4 6) at a
    rw [symmetry X 0 2,symmetry X 1 2,symmetry X 0 3,symmetry X 1 3,symmetry X 4 5] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 5 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 6).trans ((Equiv.swap 0 5).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ code (edge X 5 6) (edge X 5 3) (edge X 5 0) (edge X 5 4) (edge X 5 1) (edge X 5 2) (edge X 6 3) (edge X 6 0) (edge X 6 4) (edge X 6 1) (edge X 6 2) (edge X 3 0) (edge X 3 4) (edge X 3 1) (edge X 3 2) (edge X 0 4) (edge X 0 1) (edge X 0 2) (edge X 4 1) (edge X 4 2) (edge X 1 2) at a
    rw [symmetry X 3 5,symmetry X 0 5,symmetry X 4 5,symmetry X 1 5,symmetry X 2 5,symmetry X 3 6,symmetry X 0 6,symmetry X 4 6,symmetry X 1 6,symmetry X 2 6,symmetry X 0 3,symmetry X 1 3,symmetry X 2 3,symmetry X 1 4,symmetry X 2 4] at a
    unfold mask code at a
    exact a
  · have a := hm ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 6).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 3).trans (Equiv.refl (Fin 7)))))))
    change mask X ≤ code (edge X 3 5) (edge X 3 6) (edge X 3 1) (edge X 3 2) (edge X 3 0) (edge X 3 4) (edge X 5 6) (edge X 5 1) (edge X 5 2) (edge X 5 0) (edge X 5 4) (edge X 6 1) (edge X 6 2) (edge X 6 0) (edge X 6 4) (edge X 1 2) (edge X 1 0) (edge X 1 4) (edge X 2 0) (edge X 2 4) (edge X 0 4) at a
    rw [symmetry X 1 3,symmetry X 2 3,symmetry X 0 3,symmetry X 1 5,symmetry X 2 5,symmetry X 0 5,symmetry X 4 5,symmetry X 1 6,symmetry X 2 6,symmetry X 0 6,symmetry X 4 6,symmetry X 0 1,symmetry X 0 2] at a
    unfold mask code at a
    exact a

end Seven

theorem lj7_global_minimizer_census (X : Config 2 7) (h : GlobalMinimizer (ljEnergy 2 7) X) :
    ∃ σ : Seven.Perm, GlobalMinimizer (ljEnergy 2 7) (X ∘ σ) ∧
      Seven.mask (X ∘ σ) ∈ Seven.representatives ∧ Seven.mask (X ∘ σ) ∈ Seven.survivors := by
  obtain ⟨σ,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Seven.Perm => Seven.mask (X ∘ σ)) Finset.univ_nonempty
  have m : GlobalMinimizer (ljEnergy 2 7) (X ∘ σ) :=
    ⟨fun _ _ ne => h.1 _ _ (σ.injective.ne ne),fun Z hz =>
      (Seven.invariant X σ ljPair (by norm_num [ljPair])).trans_le (h.2 Z hz)⟩
  have e := lj7_minimum_upper _ m
  have c := Seven._ljp_Conjectures_MorseAnd2DLJ_LJ7Complete_Census_canonical _ m.1 e (fun τ => hm (τ.trans σ) (Finset.mem_univ _))
  exact ⟨σ,m,c⟩

end
end MorseAnd2DLJ
