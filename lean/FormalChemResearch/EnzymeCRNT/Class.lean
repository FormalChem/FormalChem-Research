module

public import FormalChemResearch.EnzymeCRNT.Flux

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics FormalChem.Dynamics.GlobalAttractor.Persistence
open scoped Fin.CommRing

variable {m r : ℕ} [NeZero m] {σ : Assignment m r} {x y : Species m r → ℝ}

theorem conservation_weights (hc : IsConservationLaw (cycleNetwork σ) x) :
    x = weight σ (x (.inl 0)) (fun a => x (.inr (.inr a))) := by
  let E (i) := (σ i).elim 0 (fun a => x (.inr (.inr a)))
  have eq (i : Fin m) (j : Fin 3) :=
    hc (channel i j)
  have b (i : Fin m) : x (.inr (.inl i)) = x (.inl i) + E i := by
    have h := eq i 0
    simp only [ReactionNetwork.rxnVec,source_eq,target_eq] at h
    unfold E
    cases hi : σ i <;>
      norm_num [endpoint,hi,Pi.single_apply,mul_sub,mul_add,mul_ite,
        Finset.sum_sub_distrib,Finset.sum_add_distrib] at h ⊢ <;> linarith
  have c (i : Fin m) : x (.inl (i+1)) + E i = x (.inr (.inl i)) := by
    have h := eq i 2
    simp only [ReactionNetwork.rxnVec,source_eq,target_eq] at h
    unfold E
    cases hi : σ i <;>
      norm_num [endpoint,hi,Pi.single_apply,mul_sub,mul_add,mul_ite,
        Finset.sum_sub_distrib,Finset.sum_add_distrib] at h ⊢ <;> linarith
  have aux (n : ℕ) : x (.inl (n : Fin m)) = x (.inl 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_right_cancel ((c n).trans (b n))).trans ih
  have all (i : Fin m) : x (.inl i) = x (.inl 0) := by simpa using aux i.val
  funext z
  rcases z with i | i | a
  · exact all i
  · rw [b,all]; rfl
  · rfl

def total (x : Species m r → ℝ) := ∑ i : Fin m, (x (.inl i) + x (.inr (.inl i)))

def inventory (σ : Assignment m r) (x : Species m r → ℝ) (a : Fin r) :=
  enzymeLoad σ x a + x (.inr (.inr a))

omit [NeZero m] in
theorem weight_dot (σ : Assignment m r) (x : Species m r → ℝ) (s : ℝ) (e : Fin r → ℝ) :
    weight σ s e ⬝ᵥ x = s * total x + ∑ a, e a * inventory σ x a := by
  have he (i : Fin m) : (σ i).elim (0 : ℝ) e * x (.inr (.inl i)) =
      ∑ a, e a * (if σ i = some a then x (.inr (.inl i)) else 0) := by
    cases h : σ i <;> simp [mul_ite]
  simp only [dotProduct,Fintype.sum_sum_type,weight,total,inventory,enzymeLoad,
    add_mul,he,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin r)))]
  abel

theorem stoich_of_totals (hs : total y = total x) (he : inventory σ y = inventory σ x) :
    y-x ∈ (cycleNetwork σ).stoichSubspace := by
  by_contra h
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  obtain ⟨w,rfl⟩ := (dotProductEquiv ℝ (Species m r)).surjective f
  have hc : IsConservationLaw (cycleNetwork σ) w := by
    intro j
    have hm : (dotProductEquiv ℝ _ w) ((cycleNetwork σ).rxnVec j) ∈
        (cycleNetwork σ).stoichSubspace.map (dotProductEquiv ℝ _ w) :=
      ⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
    rw [hz] at hm
    exact hm
  apply hf
  change w ⬝ᵥ (y-x) = 0
  rw [dotProduct_sub,conservation_weights hc,weight_dot,weight_dot,hs,he,sub_self]
