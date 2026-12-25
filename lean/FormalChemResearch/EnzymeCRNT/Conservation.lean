module

public import FormalChemResearch.EnzymeCRNT.Descent

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT
open Chemlib.Kinetics
open FormalChem.Dynamics.GlobalAttractor.Persistence

variable {m r : ℕ} [NeZero m] (σ : Assignment m r)

def channel (i : Fin m) (j : Fin 3) := finProdFinEquiv (i,j)

theorem source_eq (i : Fin m) (j : Fin 3) :
    (cycleNetwork σ).complexVec ((cycleNetwork σ).source (channel i j)) =
      endpoint σ (i, if j = 0 then 0 else 1) := by
  simp only [cycleNetwork, channel, Equiv.symm_apply_apply, label]

theorem target_eq (i : Fin m) (j : Fin 3) :
    (cycleNetwork σ).complexVec ((cycleNetwork σ).target (channel i j)) =
      endpoint σ (i, if j = 1 then 0 else if j = 2 then 2 else 1) := by
  simp only [cycleNetwork, channel, Equiv.symm_apply_apply, label]

def weight (s : ℝ) (e : Fin r → ℝ) : Species m r → ℝ
  | .inl _ => s
  | .inr (.inl i) => s + (σ i).elim 0 e
  | .inr (.inr a) => e a

theorem endpoint_weight (s : ℝ) (e : Fin r → ℝ) (i : Fin m) (j : Fin 3) :
    ∑ z, weight σ s e z * (endpoint σ (i,j) z : ℝ) = s + (σ i).elim 0 e := by
  fin_cases j <;> cases h : σ i <;>
    norm_num [endpoint, h, Pi.single_apply, mul_ite, Finset.sum_add_distrib, mul_add, weight]

theorem weight_conserved (s : ℝ) (e : Fin r → ℝ) :
    IsConservationLaw (cycleNetwork σ) (weight σ s e) := by
  intro j
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  change ∑ z, weight σ s e z * (cycleNetwork σ).rxnVec (channel i t) z = 0
  simp only [ReactionNetwork.rxnVec, source_eq, target_eq, mul_sub, Finset.sum_sub_distrib,
    endpoint_weight, sub_self]

omit [NeZero m] in
theorem weight_positive : IsPos (weight σ 1 (fun _ => 1)) := by
  rintro (i | i | a)
  · exact zero_lt_one
  · cases h : σ i <;> norm_num [weight,h]
  · exact zero_lt_one

variable {σ} {Z : Finset (Species m r)}

private theorem indicator_pos (p : Prop) [Decidable p] : (0 < if p then 1 else (0 : ℕ)) ↔ p := by
  split <;> simp_all

theorem siphon_release (h : (cycleNetwork σ).IsSiphon Z) (i : Fin m)
    (h₁ : Sum.inl i ∈ Z ∨ ∃ a, σ i = some a ∧ Sum.inr (.inr a) ∈ Z) :
    Sum.inr (.inl i) ∈ Z := by
  specialize h (channel i 1)
  rw [source_eq,target_eq] at h
  cases he : σ i <;>
    norm_num [endpoint, he, Pi.single_apply, indicator_pos] at h h₁ <;>
    aesop

theorem siphon_bind (h : (cycleNetwork σ).IsSiphon Z) (i : Fin m)
    (hi : Sum.inr (.inl i) ∈ Z) :
    Sum.inl i ∈ Z ∨ ∃ a, σ i = some a ∧ Sum.inr (.inr a) ∈ Z := by
  specialize h (channel i 0)
  rw [source_eq,target_eq] at h
  cases he : σ i <;>
    norm_num [endpoint, he, Pi.single_apply, indicator_pos] at h ⊢ <;>
    aesop

theorem siphon_catalysis (h : (cycleNetwork σ).IsSiphon Z) (i : Fin m)
    (hi : Sum.inl (i+1) ∈ Z) : Sum.inr (.inl i) ∈ Z := by
  specialize h (channel i 2)
  rw [source_eq,target_eq] at h
  cases he : σ i <;>
    norm_num [endpoint, he, Pi.single_apply, indicator_pos] at h <;>
    aesop

open scoped Fin.CommRing
theorem cycle_noCriticalSiphons (σ : Assignment m r) : NoCriticalSiphons (cycleNetwork σ) := by
  intro Z hn h
  by_cases he : ∃ a, Sum.inr (Sum.inr a) ∈ Z
  · obtain ⟨a,ha⟩ := he
    refine ⟨weight σ 0 (Pi.single a 1), ⟨weight_conserved σ _ _, ?_, ?_⟩, ?_⟩
    · rintro (i | i | b)
      · exact le_rfl
      · cases hi : σ i <;> simp [weight,hi,Pi.single_apply]; split <;> norm_num
      · simp [weight,Pi.single_apply]
        split <;> norm_num
    · intro hz
      have := congrFun hz (.inr (.inr a))
      simp [weight] at this
    · rintro (i | i | b) hi
      · rfl
      · cases hi' : σ i with
        | none => simp [weight,hi']
        | some b =>
          have hb : b ≠ a := by
            rintro rfl
            exact hi (siphon_release h i (.inr ⟨b,hi',ha⟩))
          simp [weight,hi',hb]
      · have hb : b ≠ a := by rintro rfl; exact hi ha
        simp [weight,hb]
  push Not at he
  have bind (i) (hi : Sum.inr (Sum.inl i) ∈ Z) : Sum.inl i ∈ Z :=
    (siphon_bind h i hi).resolve_right (by rintro ⟨a,_,ha⟩; exact he a ha)
  obtain ⟨j,hj⟩ : ∃ i, Sum.inl i ∈ Z := by
    obtain ⟨i | i | a,hi⟩ := hn
    · exact ⟨i,hi⟩
    · exact ⟨i,bind i hi⟩
    · exact (he a hi).elim
  have all (i : Fin m) : Sum.inl i ∈ Z := by
    have aux (n : ℕ) : Sum.inl (j - (n : Fin m)) ∈ Z := by
      induction n with
      | zero => simpa using hj
      | succ n ih =>
        apply bind
        apply siphon_catalysis h
        rw [Nat.cast_succ, ← sub_sub, sub_add_cancel]
        exact ih
    simpa using aux (j-i).val
  refine ⟨weight σ 1 0, ⟨weight_conserved σ _ _, ?_, ?_⟩, ?_⟩
  · rintro (i | i | a)
    · exact zero_le_one
    · cases hi : σ i <;> simp [weight,hi]
    · exact le_rfl
  · intro hz
    have := congrFun hz (.inl j)
    simp [weight] at this
  · rintro (i | i | a) hi
    · exact (hi (all i)).elim
    · exact (hi (siphon_release h i (.inl (all i)))).elim
    · rfl
