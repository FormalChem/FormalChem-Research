module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Order398
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Boxes

@[expose] public section
set_option warningAsError false

/-! Symmetry reduction for mask 398. A single maximization puts the two
interchangeable pairs of distances and the interchangeable triple in order. -/

open LJ8SoundnessKernel Finset
namespace Pure3DLJ8.Replay
noncomputable section

def Preserves (σ : Equiv.Perm (Fin 8)) : Prop :=
  ∀ i j, (398:ℕ).testBit (edgeIndex (σ i) (σ j)) = (398:ℕ).testBit (edgeIndex i j)

def score (X : Config 8) : ℝ :=
  sqDist X 0 2 + 2 * sqDist X 0 5 + sqDist X 0 6

theorem ordered_of_max {Y : Config 8}
    (h : ∀ τ, Preserves τ → score (Y ∘ τ) ≤ score Y) : Ordered Y := by
  have swap23 := h (Equiv.swap 2 3) (by unfold Preserves; decide +kernel)
  have swap56 := h (Equiv.swap 5 6) (by unfold Preserves; decide +kernel)
  have swap67 := h (Equiv.swap 6 7) (by unfold Preserves; decide +kernel)
  change sqDist Y 0 3 + 2*sqDist Y 0 5 + sqDist Y 0 6 ≤ score Y at swap23
  change sqDist Y 0 2 + 2*sqDist Y 0 6 + sqDist Y 0 5 ≤ score Y at swap56
  change sqDist Y 0 2 + 2*sqDist Y 0 5 + sqDist Y 0 7 ≤ score Y at swap67
  unfold score at *
  constructor <;> linarith

theorem order398 (X : Config 8) (hm : HasMask X 398) :
    ∃ σ : Equiv.Perm (Fin 8), HasMask (X ∘ σ) 398 ∧ Ordered (X ∘ σ) := by
  classical
  let s := univ.filter Preserves
  have hne : s.Nonempty := ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  obtain ⟨σ,hσ,hmax⟩ := exists_max_image s (fun σ => score (X ∘ σ)) hne
  have p := (mem_filter.mp hσ).2
  refine ⟨σ,?_,ordered_of_max ?_⟩
  · intro i j ne
    change Weak X (σ i) (σ j) ↔ _
    rw [hm _ _ (σ.injective.ne ne),p]
  intro τ ht
  apply hmax (τ.trans σ)
  apply mem_filter.mpr
  exact ⟨mem_univ _,fun i j => (p (τ i) (τ j)).trans (ht i j)⟩

theorem cutOverlap {a b : ℤ} {q : ℝ} (l h : ℤ) (hl : l ≤ h) (r : Range a b q) :
    Range a h q ∨ Range l b q := by
  rcases cut h r with r|r
  · exact .inl r
  exact .inr ⟨(show (l:ℝ) ≤ h by exact_mod_cast hl).trans r.1,r.2⟩

end
end Pure3DLJ8.Replay
