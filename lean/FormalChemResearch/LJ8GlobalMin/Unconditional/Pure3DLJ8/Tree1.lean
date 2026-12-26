module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.TreeReplay

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8SparseGraphExclusion
namespace Pure3DLJ8

theorem edge0 : ∀ i j : Fin 8, i ≠ j →
    ((1:ℕ).testBit (edgeIndex i j) = true ↔ (i,j) = (0,1) ∨ (i,j) = (1,0)) := by
  decide +kernel

/-- Mask one has two terminal boxes in v2. The sparse graph certificate
excludes their union using two slabs of the weak distance. -/
theorem exclude_mask1 (X : Config 8) (hf : CollisionFree X) (hs : Stationary X)
    (he : ljEnergy X ≤ U8) (hm : HasMask X 1) : False := by
  have iff0 (i j : Fin 8) (ne : i ≠ j) := (hm i j ne).trans (edge0 i j ne)
  have sep : Separated X := by
    apply sparse_separation hs hf he
    intro i j k l ij ki kj li lj hk hl
    have a := (iff0 j k kj.symm).mp hk
    have b := (iff0 i l li.symm).mp hl
    simp only [Prod.mk.injEq] at a b
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases b with b|b <;> simp_all
  have w := (iff0 0 1 (by decide)).mpr (.inl rfl)
  have h := lj8_one_weak_a_minus_excluded X 0 1 (by decide)
    ⟨weak_bound w (sep 0 1 (by decide)).le, by
      simpa [diameterSq] using (lj8_sublevel_diameter_bound X hf he 0 1).le⟩
    (fun i j ne a b => strong_box sep ne (fun hw => ((iff0 i j ne).mp hw).elim a b))
  exact h.not_ge (by simpa [witnessUpper,U8] using he)

end Pure3DLJ8
