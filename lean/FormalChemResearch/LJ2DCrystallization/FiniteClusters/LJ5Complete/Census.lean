module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
namespace Five

def code (a b c d e f g h i j : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat +
    64*g.toNat + 128*h.toNat + 256*i.toNat + 512*j.toNat

def edge (X : Config 2 5) (i j : Fin 5) : Bool :=
  decide (-(1:ℝ)/10 ≤ ljPair (sqDist X i j))

def mask (X : Config 2 5) : Nat :=
  code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 1 2)
    (edge X 1 3) (edge X 1 4) (edge X 2 3) (edge X 2 4) (edge X 3 4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_census : ∀ a b c d e f g h i j : Bool,
    a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+g.toNat+h.toNat+i.toNat+j.toNat ≤ 3 →
    ¬(a = true ∧ b = true ∧ c = true) →
    let n := code a b c d e f g h i j;
    n ≤ code a b d c e g f i h j →
    n ≤ code a c b d f e g h j i →
    n ≤ code a d c b g f e j i h →
    n ≤ code b a c d e h i f g j →
    n ≤ code c b a d h f j e i g →
    n ≤ code d b c a i j g h e f →
    n ≤ code a e f g b c d h i j →
    n ≤ code e b h i a f g c d j →
    n ≤ code f h c j e a g b i d →
    n ≤ code g i j d e f a h b c →
    n ≤ code a g e f d b c i j h →
    n ∈ ([0,1,3,19,20,21,28] : List Nat) := by
  decide +kernel

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry (X : Config 2 5) (i j : Fin 5) : edge X j i = edge X i j := by
  unfold edge
  rw [Five.sym X i j]

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_budget (X : Config 2 5) (he : ljEnergy 2 5 X ≤ -717802375449/100000000000) :
    (∑ p ∈ unorderedPairs 5, (edge X p.1 p.2).toNat) ≤ 3 := by
  have h (p : Fin 5 × Fin 5) (_ : p ∈ unorderedPairs 5) :
      (9:ℝ)/10 * (edge X p.1 p.2).toNat ≤ ljPair (sqDist X p.1 p.2) + 1 := by
    unfold edge
    by_cases e : -(1:ℝ)/10 ≤ ljPair (sqDist X p.1 p.2) <;> simp only [e, decide_true,decide_false] <;> norm_num <;> linarith [ljPair_ge_neg_one (sqDist X p.1 p.2)]
  have b := Finset.sum_le_sum h
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,unordered_pairs_card] at b
  unfold ljEnergy at he
  norm_num [Nat.choose] at b
  by_contra! hn
  have hn' : (4:ℝ) ≤ ∑ p ∈ unorderedPairs 5, ((edge X p.1 p.2).toNat : ℝ) := by
    exact_mod_cast (show 4 ≤ ∑ p ∈ unorderedPairs 5, (edge X p.1 p.2).toNat from hn)
  linarith

theorem _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_noStar (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000) :
    ¬(edge X 0 1 = true ∧ edge X 0 2 = true ∧ edge X 0 3 = true) := by
  rintro ⟨a,b,c⟩
  simp only [edge,decide_eq_true_eq] at a b c
  have t := lj4_subcluster_lower (fun i => X i.succ) (fun _ _ h => hf _ _ (Fin.succ_injective _ |>.ne h))
  norm_num [ljEnergy,Pilot.pairs4,pairs5] at he t
  change -(5073420859/1000000000) ≤ ljPair (sqDist X 1 2) + (ljPair (sqDist X 1 3) +
    (ljPair (sqDist X 1 4) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) +
      ljPair (sqDist X 3 4))))) at t
  linarith [ljPair_ge_neg_one (sqDist X 0 4)]

set_option maxHeartbeats 2000000 in
theorem canonical (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000)
    (hm : ∀ σ : Perm, mask X ≤ mask (X ∘ σ)) :
    mask X ∈ ([0,1,3,19,20,21,28] : List Nat) := by
  have b := _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_budget X he
  norm_num [pairs5] at b
  unfold mask
  apply _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_census
  · simpa only [add_assoc] using b
  · exact _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_noStar X hf he
  · have t := hm (Equiv.swap 3 4)
    change mask X ≤ code (edge X 0 1) (edge X 0 2) (edge X 0 4) (edge X 0 3) (edge X 1 2)
      (edge X 1 4) (edge X 1 3) (edge X 2 4) (edge X 2 3) (edge X 4 3) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 3 4] at t
    exact t
  · have t := hm (Equiv.swap 2 3)
    change mask X ≤ code (edge X 0 1) (edge X 0 3) (edge X 0 2) (edge X 0 4) (edge X 1 3)
      (edge X 1 2) (edge X 1 4) (edge X 3 2) (edge X 3 4) (edge X 2 4) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 3] at t
    exact t
  · have t := hm (Equiv.swap 2 4)
    change mask X ≤ code (edge X 0 1) (edge X 0 4) (edge X 0 3) (edge X 0 2) (edge X 1 4)
      (edge X 1 3) (edge X 1 2) (edge X 4 3) (edge X 4 2) (edge X 3 2) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 3] at t
    exact t
  · have t := hm (Equiv.swap 1 2)
    change mask X ≤ code (edge X 0 2) (edge X 0 1) (edge X 0 3) (edge X 0 4) (edge X 2 1)
      (edge X 2 3) (edge X 2 4) (edge X 1 3) (edge X 1 4) (edge X 3 4) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 2] at t
    exact t
  · have t := hm (Equiv.swap 1 3)
    change mask X ≤ code (edge X 0 3) (edge X 0 2) (edge X 0 1) (edge X 0 4) (edge X 3 2)
      (edge X 3 1) (edge X 3 4) (edge X 2 1) (edge X 2 4) (edge X 1 4) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 2] at t
    exact t
  · have t := hm (Equiv.swap 1 4)
    change mask X ≤ code (edge X 0 4) (edge X 0 2) (edge X 0 3) (edge X 0 1) (edge X 4 2)
      (edge X 4 3) (edge X 4 1) (edge X 2 3) (edge X 2 1) (edge X 3 1) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 3] at t
    exact t
  · have t := hm (Equiv.swap 0 1)
    change mask X ≤ code (edge X 1 0) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 0 2)
      (edge X 0 3) (edge X 0 4) (edge X 2 3) (edge X 2 4) (edge X 3 4) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 1] at t
    exact t
  · have t := hm (Equiv.swap 0 2)
    change mask X ≤ code (edge X 2 1) (edge X 2 0) (edge X 2 3) (edge X 2 4) (edge X 1 0)
      (edge X 1 3) (edge X 1 4) (edge X 0 3) (edge X 0 4) (edge X 3 4) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 1] at t
    exact t
  · have t := hm (Equiv.swap 0 3)
    change mask X ≤ code (edge X 3 1) (edge X 3 2) (edge X 3 0) (edge X 3 4) (edge X 1 2)
      (edge X 1 0) (edge X 1 4) (edge X 2 0) (edge X 2 4) (edge X 0 4) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 3, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 2] at t
    exact t
  · have t := hm (Equiv.swap 0 4)
    change mask X ≤ code (edge X 4 1) (edge X 4 2) (edge X 4 3) (edge X 4 0) (edge X 1 2)
      (edge X 1 3) (edge X 1 0) (edge X 2 3) (edge X 2 0) (edge X 3 0) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 1 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 3 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 2, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 3] at t
    exact t
  · have t := hm ((Equiv.swap 0 1).trans ((Equiv.swap 2 4).trans (Equiv.swap 2 3)))
    change mask X ≤ code (edge X 1 0) (edge X 1 4) (edge X 1 2) (edge X 1 3) (edge X 0 4)
      (edge X 0 2) (edge X 0 3) (edge X 4 2) (edge X 4 3) (edge X 2 3) at t
    rw [_ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 0 1, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 2 4, _ljp_Conjectures_MorseAnd2DLJ_LJ5Complete_Census_symmetry X 3 4] at t
    exact t

end Five

theorem lj5_sublevel_census (X : Config 2 5) (hf : CollisionFree X)
    (he : ljEnergy 2 5 X ≤ -717802375449/100000000000) :
    ∃ σ : Equiv.Perm (Fin 5), Five.mask (X ∘ σ) ∈ ([0,1,3,19,20,21,28] : List Nat) := by
  obtain ⟨σ,_,hm⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Five.Perm => Five.mask (X ∘ σ)) Finset.univ_nonempty
  refine ⟨σ,Five.canonical _ (fun _ _ h => hf _ _ (σ.injective.ne h))
    ((Five.invariant X σ ljPair (by norm_num [ljPair])).trans_le he) ?_⟩
  exact fun τ => hm (τ.trans σ) (Finset.mem_univ _)

end
end MorseAnd2DLJ
