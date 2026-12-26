module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ8.Census.Levels

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel LJ8RigidityUniqueness Finset
namespace Pure3DLJ8.Census
noncomputable section

def Represents (s : Finset Pair) (σ : Perm) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → (ordered (σ i) (σ j) ∈ s ↔ m.testBit (edgeIndex i j) = true)

theorem ordered_perm (σ : Perm) (x y a b : V) :
    ordered (σ x) (σ y) = ordered (σ a) (σ b) ↔ ordered x y = ordered a b := by
  have eq (i j k l : V) : ordered i j = ordered k l ↔
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
    revert i j k l
    decide +kernel
  simp only [eq,Equiv.apply_eq_iff_eq]

theorem complete
    (steps : ∀ n, n < 10 → Step (level n) (level (n+1)) 0 (level n).size)
    (s : Finset Pair) (hs : ∀ p ∈ s, p.1 < p.2) (bound : s.card ≤ 10) :
    ∃ (σ : Perm) (m : ℕ), m ∈ (level s.card).masks ∧ Represents s σ m := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Equiv.refl _,0,by decide +kernel,?_⟩
    intro i j _
    simp
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp] at bound ⊢
    obtain ⟨σ,m,hmem,rep⟩ := ih (fun p h => hs p (mem_insert_of_mem h)) (by omega)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
    have hlt := hs p (mem_insert_self p s)
    let a := σ.symm p.1
    let b := σ.symm p.2
    have hab : a ≠ b := σ.symm.injective.ne hlt.ne
    have hpair : ordered (σ a) (σ b) = p := by
      simp [ordered,a,b,min_eq_left hlt.le,max_eq_right hlt.le]
    have hz : ((level s.card).read i).testBit (edgeIndex a b) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      exact hp (hpair ▸ (rep _ _ hab).mpr he)
    obtain ⟨j,hj,τ,hτ⟩ := steps s.card bound i (Nat.zero_le _) (List.mem_range.mp hi)
      (edgeIndex a b) (edge_lt a b) hz
    refine ⟨τ.trans σ,_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
    intro x y ne
    rw [Equiv.trans_apply,Equiv.trans_apply,mem_insert,hτ x y ne,Nat.testBit_or,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,← rep _ _ (τ.injective.ne ne),
      edge_eq _ _ _ _ hab (τ.injective.ne ne),← ordered_perm σ a b,hpair]
    tauto

theorem weak_has {X : Config 8} {σ : Perm} {m : ℕ} (r : Represents (weakEdges X) σ m) :
    HasMask (X ∘ σ) m := by
  intro i j ne
  exact (ordered_weak X (σ i) (σ j) (σ.injective.ne ne)).symm.trans (r i j ne)

theorem candidate_change {X : Config 8} (h : HasMask X 304679) :
    ∃ τ : Perm, weakMask (X ∘ τ) = 153240326 := by
  obtain ⟨τ,ht⟩ := matches_sound
    (show matchesMask 304679 153240326 202881892066028 = true by decide +kernel)
  refine ⟨τ,(weakMask_eq_iff (by decide)).mpr ?_⟩
  intro i j ne
  rw [ht i j ne]
  exact h _ _ (τ.injective.ne ne)

end
end Pure3DLJ8.Census
