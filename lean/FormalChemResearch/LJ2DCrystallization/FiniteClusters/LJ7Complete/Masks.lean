module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Enumeration
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete.Attainment

@[expose] public section

set_option synthInstance.maxSize 100000

open GeneralSoundnessKernel LJ2DSeparationAndWitness GeneralRigidityUniqueness
namespace MorseAnd2DLJ
noncomputable section
namespace Seven
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def edge (X : Config 2 7) (i j : Fin 7) : Bool :=
  decide (-(1:ℝ)/10 ≤ ljPair (sqDist X i j))

def mask (X : Config 2 7) : Nat :=
  code (edge X 0 1) (edge X 0 2) (edge X 0 3) (edge X 0 4) (edge X 0 5) (edge X 0 6) (edge X 1 2) (edge X 1 3) (edge X 1 4) (edge X 1 5) (edge X 1 6) (edge X 2 3) (edge X 2 4) (edge X 2 5) (edge X 2 6) (edge X 3 4) (edge X 3 5) (edge X 3 6) (edge X 4 5) (edge X 4 6) (edge X 5 6)

theorem symmetry (X : Config 2 7) (i j : Fin 7) : edge X j i = edge X i j := by
  unfold edge
  rw [Seven.sym X i j]

theorem budget (X : Config 2 7) (he : ljEnergy 2 7 X ≤ U7) :
    (∑ p ∈ unorderedPairs 7, (edge X p.1 p.2).toNat) ≤ 9 := by
  have h (p : Fin 7 × Fin 7) (_ : p ∈ unorderedPairs 7) :
      (9:ℝ)/10 * (edge X p.1 p.2).toNat ≤ ljPair (sqDist X p.1 p.2) + 1 := by
    unfold edge
    by_cases e : -(1:ℝ)/10 ≤ ljPair (sqDist X p.1 p.2) <;> simp only [e, decide_true,decide_false] <;> norm_num <;> linarith [ljPair_ge_neg_one (sqDist X p.1 p.2)]
  have b := Finset.sum_le_sum h
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,unordered_pairs_card] at b
  unfold ljEnergy U7 at he
  norm_num [Nat.choose] at b
  by_contra! hn
  have hn' : (10:ℝ) ≤ ∑ p ∈ unorderedPairs 7, ((edge X p.1 p.2).toNat : ℝ) := by
    exact_mod_cast (show 10 ≤ ∑ p ∈ unorderedPairs 7, (edge X p.1 p.2).toNat from hn)
  linarith


theorem charge (X : Config 2 7) (i j : Fin 7) :
    (9:ℝ)/10 * (edge X i j).toNat ≤ ljPair (sqDist X i j) + 1 := by
  unfold edge
  by_cases e : -(1:ℝ)/10 ≤ ljPair (sqDist X i j) <;>
    simp only [e,decide_true,decide_false] <;> norm_num <;> linarith [ljPair_ge_neg_one (sqDist X i j)]

theorem delete0_6 (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7) : (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat ≤ 3 := by
  let f : Fin 6 → Fin 7 := ![1,2,3,4,5,6]
  have inj : Function.Injective f := by
    intro i j
    unfold f; fin_cases i <;> fin_cases j <;> decide
  have t := lj6_subcluster_lower (X ∘ f) (fun _ _ e => hf _ _ (inj.ne e))
  norm_num [ljEnergy,Six.pairs6] at t
  change -(187165487/20000000) ≤ ljPair (sqDist X 1 2) + (ljPair (sqDist X 1 3) + (ljPair (sqDist X 1 4) + (ljPair (sqDist X 1 5) + (ljPair (sqDist X 1 6) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 2 6) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 3 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6))))))))))))))) at t
  norm_num [ljEnergy,pairs7,U7] at he
  by_contra! hn
  have l : (4:ℝ) ≤ (((edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat from hn)
  push_cast at l
  linarith only [he,l,t,charge X 0 1,charge X 0 2,charge X 0 3,charge X 0 4,charge X 0 5,charge X 0 6]

theorem delete1_6 (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7) : (edge X 0 1).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat ≤ 3 := by
  let f : Fin 6 → Fin 7 := ![0,2,3,4,5,6]
  have inj : Function.Injective f := by
    intro i j
    unfold f; fin_cases i <;> fin_cases j <;> decide
  have t := lj6_subcluster_lower (X ∘ f) (fun _ _ e => hf _ _ (inj.ne e))
  norm_num [ljEnergy,Six.pairs6] at t
  change -(187165487/20000000) ≤ ljPair (sqDist X 0 2) + (ljPair (sqDist X 0 3) + (ljPair (sqDist X 0 4) + (ljPair (sqDist X 0 5) + (ljPair (sqDist X 0 6) + (ljPair (sqDist X 2 3) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 2 6) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 3 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6))))))))))))))) at t
  norm_num [ljEnergy,pairs7,U7] at he
  by_contra! hn
  have l : (4:ℝ) ≤ (((edge X 0 1).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ (edge X 0 1).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat from hn)
  push_cast at l
  linarith only [he,l,t,charge X 0 1,charge X 1 2,charge X 1 3,charge X 1 4,charge X 1 5,charge X 1 6]

theorem delete2_6 (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7) : (edge X 0 2).toNat+(edge X 1 2).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat ≤ 3 := by
  let f : Fin 6 → Fin 7 := ![0,1,3,4,5,6]
  have inj : Function.Injective f := by
    intro i j
    unfold f; fin_cases i <;> fin_cases j <;> decide
  have t := lj6_subcluster_lower (X ∘ f) (fun _ _ e => hf _ _ (inj.ne e))
  norm_num [ljEnergy,Six.pairs6] at t
  change -(187165487/20000000) ≤ ljPair (sqDist X 0 1) + (ljPair (sqDist X 0 3) + (ljPair (sqDist X 0 4) + (ljPair (sqDist X 0 5) + (ljPair (sqDist X 0 6) + (ljPair (sqDist X 1 3) + (ljPair (sqDist X 1 4) + (ljPair (sqDist X 1 5) + (ljPair (sqDist X 1 6) + (ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 3 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6))))))))))))))) at t
  norm_num [ljEnergy,pairs7,U7] at he
  by_contra! hn
  have l : (4:ℝ) ≤ (((edge X 0 2).toNat+(edge X 1 2).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ (edge X 0 2).toNat+(edge X 1 2).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat from hn)
  push_cast at l
  linarith only [he,l,t,charge X 0 2,charge X 1 2,charge X 2 3,charge X 2 4,charge X 2 5,charge X 2 6]

theorem delete3_6 (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7) : (edge X 0 3).toNat+(edge X 1 3).toNat+(edge X 2 3).toNat+(edge X 3 4).toNat+(edge X 3 5).toNat+(edge X 3 6).toNat ≤ 3 := by
  let f : Fin 6 → Fin 7 := ![0,1,2,4,5,6]
  have inj : Function.Injective f := by
    intro i j
    unfold f; fin_cases i <;> fin_cases j <;> decide
  have t := lj6_subcluster_lower (X ∘ f) (fun _ _ e => hf _ _ (inj.ne e))
  norm_num [ljEnergy,Six.pairs6] at t
  change -(187165487/20000000) ≤ ljPair (sqDist X 0 1) + (ljPair (sqDist X 0 2) + (ljPair (sqDist X 0 4) + (ljPair (sqDist X 0 5) + (ljPair (sqDist X 0 6) + (ljPair (sqDist X 1 2) + (ljPair (sqDist X 1 4) + (ljPair (sqDist X 1 5) + (ljPair (sqDist X 1 6) + (ljPair (sqDist X 2 4) + (ljPair (sqDist X 2 5) + (ljPair (sqDist X 2 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6))))))))))))))) at t
  norm_num [ljEnergy,pairs7,U7] at he
  by_contra! hn
  have l : (4:ℝ) ≤ (((edge X 0 3).toNat+(edge X 1 3).toNat+(edge X 2 3).toNat+(edge X 3 4).toNat+(edge X 3 5).toNat+(edge X 3 6).toNat : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ (edge X 0 3).toNat+(edge X 1 3).toNat+(edge X 2 3).toNat+(edge X 3 4).toNat+(edge X 3 5).toNat+(edge X 3 6).toNat from hn)
  push_cast at l
  linarith only [he,l,t,charge X 0 3,charge X 1 3,charge X 2 3,charge X 3 4,charge X 3 5,charge X 3 6]

theorem delete0_4 (X : Config 2 7) (hf : CollisionFree X)
    (he : ljEnergy 2 7 X ≤ U7) : (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat ≤ 8 := by
  let f : Fin 4 → Fin 7 := ![3,4,5,6]
  have inj : Function.Injective f := by
    intro i j
    unfold f; fin_cases i <;> fin_cases j <;> decide
  have t := lj4_subcluster_lower (X ∘ f) (fun _ _ e => hf _ _ (inj.ne e))
  norm_num [ljEnergy,Pilot.pairs4] at t
  change -(5073420859/1000000000) ≤ ljPair (sqDist X 3 4) + (ljPair (sqDist X 3 5) + (ljPair (sqDist X 3 6) + (ljPair (sqDist X 4 5) + (ljPair (sqDist X 4 6) + (ljPair (sqDist X 5 6)))))) at t
  norm_num [ljEnergy,pairs7,U7] at he
  by_contra! hn
  have l : (9:ℝ) ≤ (((edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat : ℕ) : ℝ) := by
    exact_mod_cast (show 9 ≤ (edge X 0 1).toNat+(edge X 0 2).toNat+(edge X 0 3).toNat+(edge X 0 4).toNat+(edge X 0 5).toNat+(edge X 0 6).toNat+(edge X 1 2).toNat+(edge X 1 3).toNat+(edge X 1 4).toNat+(edge X 1 5).toNat+(edge X 1 6).toNat+(edge X 2 3).toNat+(edge X 2 4).toNat+(edge X 2 5).toNat+(edge X 2 6).toNat from hn)
  push_cast at l
  linarith only [he,l,t,charge X 0 1,charge X 0 2,charge X 0 3,charge X 0 4,charge X 0 5,charge X 0 6,charge X 1 2,charge X 1 3,charge X 1 4,charge X 1 5,charge X 1 6,charge X 2 3,charge X 2 4,charge X 2 5,charge X 2 6]

theorem dropBit {a b : Bool} {x y : Nat}
    (h : a.toNat + 2*x ≤ b.toNat + 2*y) : x ≤ y := by
  have : b.toNat ≤ 1 := by cases b <;> decide
  omega

end Seven
end
end MorseAnd2DLJ
