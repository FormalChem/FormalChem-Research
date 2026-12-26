module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters.Simplex

@[expose] public section
set_option warningAsError false

open LJ8SoundnessKernel
namespace Pure3DSubclusters
noncomputable section
open Finset

abbrev Pair := Fin 5 × Fin 5
abbrev Weights := Fin 5 → ℝ
def tip : Pair := (0,1)
def rest := (unorderedPairs 5).erase tip
def q (X : Config 5) (p : Pair) := sqDist X p.1 p.2
def w (z : Weights) (p : Pair) := z p.1 * z p.2

theorem split (f : Pair → ℝ) :
    ∑ p ∈ unorderedPairs 5, f p = (∑ p ∈ rest, f p) + f tip :=
  (sum_erase_add _ f (by decide : tip ∈ unorderedPairs 5)).symm

theorem rest_sum (f : Pair → ℝ) : ∑ p ∈ rest, f p =
    f (0,2) + f (0,3) + f (0,4) + f (1,2) + f (1,3) + f (1,4) +
    f (2,3) + f (2,4) + f (3,4) := by
  rw [show rest = {(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)} by decide]
  simp [add_assoc]

theorem twice (f : Fin 5 → Fin 5 → ℝ)
    (hs : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = 2 * ∑ p ∈ unorderedPairs 5, f p.1 p.2 := by
  have aux (i : Fin 5) : ∑ j, f i j =
      (∑ j, if i < j then f i j else 0) + ∑ j, if j < i then f j i else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hd]
    · simp [h, not_lt_of_gt h, hs i j]
  simp_rw [aux]
  rw [sum_add_distrib, sum_comm (f := fun i j => if j < i then f j i else 0)]
  simp only [unorderedPairs, sum_filter, Fintype.sum_prod_type, two_mul]

theorem sorted (X : Config 5) (hx : CollisionFree X) :
    ∃ Y : Config 5, CollisionFree Y ∧ ljEnergy Y = ljEnergy X ∧
      (∀ p ∈ unorderedPairs 5, q Y p ≤ q Y tip) ∧
      ∃ σ : Equiv.Perm (Fin 5), Y = X ∘ σ := by
  obtain ⟨⟨i,j⟩,hij,hm⟩ := exists_max_image (unorderedPairs 5) (q X) ⟨tip,by decide⟩
  have hn : i ≠ j := (mem_filter.mp hij).2.ne
  let τ := Equiv.swap 0 i
  let σ := (Equiv.swap 1 (τ.symm j)).trans τ
  have hj : τ.symm j ≠ 0 := by
    rw [Ne, Equiv.symm_apply_eq]
    simpa [τ] using hn.symm
  have e0 : σ 0 = i := by
    change τ (Equiv.swap 1 (τ.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm]
    simp [τ]
  have e1 : σ 1 = j := by simp [σ]
  refine ⟨X ∘ σ, fun i j h => hx _ _ (σ.injective.ne h), ?_, ?_, σ, rfl⟩
  · let F (Z : Config 5) (i j : Fin 5) := ljPair (sqDist Z i j)
    have ht (Z : Config 5) : ∑ i, ∑ j, F Z i j = 2 * ljEnergy Z :=
      twice (F Z) (fun i j => congrArg ljPair (sq_symm Z i j)) (by simp [F,sqDist,ljPair])
    apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
    rw [← ht, ← ht]
    change (∑ i, ∑ j, F X (σ i) (σ j)) = _
    simp_rw [Equiv.sum_comp σ]
    exact Equiv.sum_comp σ (fun i => ∑ j, F X i j)
  · rintro ⟨a,b⟩ hp
    change sqDist X (σ a) (σ b) ≤ sqDist X (σ 0) (σ 1)
    rw [e0,e1]
    rcases lt_or_gt_of_ne (σ.injective.ne (show a ≠ b from (mem_filter.mp hp).2.ne)) with h | h
    · exact hm (σ a,σ b) (mem_filter.mpr ⟨mem_univ _,h⟩)
    · rw [sq_symm]
      exact hm (σ b,σ a) (mem_filter.mpr ⟨mem_univ _,h⟩)

structure Stress (X : Config 5) (z : Weights) : Prop where
  zero : ∑ i, z i = 0
  unit : ∑ i, (z i)^2 = 1
  null : ∑ p ∈ unorderedPairs 5, q X p * w z p = 0

theorem stress_null (X : Config 5) (z : Weights) (hz : ∑ i, z i = 0)
    (hm : ∀ k, ∑ i, z i * X i k = 0) :
    ∑ p ∈ unorderedPairs 5, q X p * w z p = 0 := by
  have aux (k : Fin 3) : ∑ i, ∑ j, (X i k - X j k)^2 * (z i * z j) = 0 := by
    have e (i j : Fin 5) : (X i k - X j k)^2 * (z i * z j) =
        (z i * (X i k)^2) * z j + z i * (z j * (X j k)^2) -
          2 * (z i * X i k) * (z j * X j k) := by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz, hm, mul_zero,
      zero_add, sub_zero, ← sum_mul, zero_mul]
  have h := twice (fun i j => sqDist X i j * (z i * z j))
    (fun i j => by rw [sq_symm, mul_comm (z i)]) (by simp [sqDist])
  simp only [sqDist, sum_mul] at h
  rw [show (∑ i, ∑ j, ∑ k, (X i k - X j k)^2 * (z i * z j)) = 0 from by
    simp only [Fin.sum_univ_three, sum_add_distrib, aux, add_zero]] at h
  simpa [q,w,sqDist,sum_mul] using h.symm

theorem stress_exists (X : Config 5) : ∃ z, Stress X z := by
  let v (i : Fin 5) : ℝ × (Fin 3 → ℝ) := (1, X i)
  have dep : ¬LinearIndependent ℝ v := by
    intro h
    have hh := h.fintype_card_le_finrank
    norm_num [Module.finrank_prod, v] at hh
  obtain ⟨u,hu,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have h0 := congrArg Prod.fst hu
  have h1 := congrArg Prod.snd hu
  simp [v, Fin.sum_univ_succ] at h0 h1
  have hpos : 0 < ∑ j, (u j)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  let z : Weights := fun j => u j / Real.sqrt (∑ k, (u k)^2)
  have hz : ∑ j, z j = 0 := by simp [z, ← sum_div, Fin.sum_univ_succ, h0]
  refine ⟨z,hz,?_,stress_null X z hz ?_⟩
  · simp only [z,div_pow,Real.sq_sqrt hpos.le, ← sum_div,div_self hpos.ne']
  · intro k
    have hk := congrFun h1 k
    simp at hk
    simp [z,div_mul_eq_mul_div,← sum_div, Fin.sum_univ_succ,hk]

end
end Pure3DSubclusters
