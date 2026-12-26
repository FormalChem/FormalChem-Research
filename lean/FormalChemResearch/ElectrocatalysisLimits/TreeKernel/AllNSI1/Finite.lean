module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: strong induction on vertex count.
-/

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1.Weights

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
open Finset Function
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {P : V → V → V}

theorem csf_induction (ht : RowsTree P) (hc : CSF P) :
    (∃ L, Wins P L) ∧ (support P).card ≤ 2 * Fintype.card V - 2 := by
  induction hnV : Fintype.card V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨C,hm⟩ := pref_acyclic_exists_edmondsModule ht (csf_pref_acyclic ht hc)
        (by omega)
      have hsize := C.size
      have hle := card_le_univ C.c
      have he := C.card
      obtain ⟨⟨L,hL⟩,hcard⟩ := ih (Fintype.card C.Q) (by omega)
        (shrink_rows ht hm) (shrink_csf ht hm hc) rfl
      refine ⟨⟨_,lift_wins ht hc.pair hm hL.onSupport⟩,?_⟩
      rw [support_card_contract ht hc.pair hm]
      omega
    · have hsub (x y : V) : x = y := by
        by_contra h
        have h' := (one_lt_card (s := (univ : Finset V))).mpr
          ⟨x,mem_univ _,y,mem_univ _,h⟩
        rw [card_univ] at h'
        omega
      refine ⟨⟨fun _ _ => 0,fun _ => rfl,fun _ _ _ h =>
        (h (funext fun _ => hsub _ _)).elim⟩, ?_⟩
      have he : support P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun a ha => (mem_support.mp ha).ne ht (hsub _ _)
      simp [he]

variable {H : V → V → Prop}

def Valid (H : V → V → Prop) (r : V) (p : V → V) :=
  Tree r p ∧ ∀ x, x ≠ r → H x (p x)

def Family (H : V → V → Prop) (P : V → V → V) := ∀ r, Valid H r (P r)

def counts (P : V → V → V) (a : V × V) :=
  (univ.filter fun r => decide (a.1 ≠ r ∧ P r a.1 = a.2)).card

def Unique (H : V → V → Prop) (P : V → V → V) :=
  ∀ R, Family H R → counts R = counts P → R = P

def weight (W : V → V → ℝ) (r : V) (p : V → V) :=
  ∏ v ∈ univ.erase r, W v (p v)

def Dominant (H : V → V → Prop) (P : V → V → V) :=
  ∃ W : V → V → ℝ, (∀ x y, H x y → 0 < W x y) ∧
    ∀ r p, Valid H r p → p ≠ P r → weight W r p < weight W r (P r)

theorem unique_csf (h : Family H P) (hu : Unique H P) : CSF P := by
  classical
  intro I _ a ha e _ S hs hm i x hx
  let b := Equiv.ofInjective a ha
  let f := Equiv.Perm.extendDomain e.symm b
  have fe (j) : f (a (e j)) = a j := by
    have he := Equiv.Perm.extendDomain_apply_image e.symm b (e j)
    rw [Equiv.symm_apply_apply] at he
    exact he
  have fo (v) (hv : v ∉ Set.range a) : f v = v :=
    Equiv.Perm.extendDomain_apply_not_subtype e.symm b hv
  have fs (v) (hv : v ∈ S) : f v = v := fo v (by rintro ⟨j,rfl⟩; exact hs j hv)
  let R := fun r => mix S (P r) (P (f r))
  have hr : Family H R := by
    intro r
    constructor
    · by_cases hv : r ∈ Set.range a
      · obtain ⟨j,rfl⟩ := hv
        obtain ⟨k,rfl⟩ := e.surjective j
        unfold R
        rw [fe]
        exact hm k
      simpa [R, fo _ hv, show mix S (P r) (P r) = P r by ext; simp [mix]] using (h r).1
    intro v hv
    by_cases hv' : v ∈ S
    · have hn : v ≠ f r := fun he => hv (f.injective ((fs v hv').trans he))
      simpa [R, mix, hv'] using (h (f r)).2 v hn
    simpa [R, mix, hv'] using (h r).2 v hv
  have heq : counts R = counts P := by
    funext ⟨v,w⟩
    unfold counts
    by_cases hv : v ∈ S
    · have aux (r) : v ≠ f r ↔ v ≠ r := by
        rw [← fs v hv, f.injective.ne_iff, fs v hv]
      apply card_bij (fun r _ => f r)
      · intro r hr'
        simpa [R,mix,hv,aux] using hr'
      · exact fun _ _ _ _ h => f.injective h
      intro r hr'
      obtain ⟨j,rfl⟩ := f.surjective r
      exact ⟨j,by simpa [R,mix,hv,aux] using hr',rfl⟩
    simp [R,mix,hv]
  have eq := congrFun (congrFun (hu R hr heq) (a (e i))) x
  simpa [R, mix, hx, fe] using eq

theorem wins_dominant (ht : RowsTree P) {L : V → V → ℤ} (hw : Wins P L) : Dominant H P := by
  let W := fun x y => Real.exp (L x y)
  have eq (r p) (h : Tree r p) : weight W r p = Real.exp (total L p) := by
    rw [total, ← add_sum_erase _ _ (mem_univ r), h.fixed, hw.1, zero_add,
      Int.cast_sum, Real.exp_sum]
    rfl
  refine ⟨W,fun _ _ _ => Real.exp_pos _,fun r p hp hn => ?_⟩
  rw [eq r p hp.1, eq r (P r) (ht r), Real.exp_lt_exp, Int.cast_lt]
  exact hw.2 r p hp.1 hn

theorem product_counts (W : V → V → ℝ) (P : V → V → V) :
    (∏ r, weight W r (P r)) = ∏ a : V × V, W a.1 a.2 ^ counts P a := by
  let f (r : V) (a : V × V) :=
    if decide (a.1 ≠ r ∧ P r a.1 = a.2) then W a.1 a.2 else 1
  have eq (r) : weight W r (P r) = ∏ a, f r a := by
    rw [Fintype.prod_prod_type, weight]
    have he : univ.erase r = univ.filter fun v => v ≠ r := by ext; simp
    rw [he, prod_filter]
    apply prod_congr rfl
    intro v _
    by_cases h : v = r <;> simp [f,h]
  simp_rw [eq]
  rw [prod_comm]
  exact prod_congr rfl fun a _ => by simp only [f, counts, ← prod_filter, prod_const]

theorem dominant_unique (hd : Dominant H P) : Unique H P := by
  obtain ⟨W, hw, hd⟩ := hd
  intro R hr he
  by_contra hn
  obtain ⟨r,hne⟩ := not_forall.mp (mt funext hn)
  have hlt : (∏ i, weight W i (R i)) < ∏ i, weight W i (P i) := by
    refine prod_lt_prod₀ (fun i _ => prod_pos fun v hv =>
      hw _ _ ((hr i).2 v (mem_erase.mp hv).1)) ?_ ⟨r,mem_univ _,hd _ _ (hr _) hne⟩
    intro i _
    by_cases h' : R i = P i
    · rw [h']
    exact (hd _ _ (hr _) h').le
  rw [product_counts, product_counts, he] at hlt
  exact lt_irrefl _ hlt

/-- The graph need not be assumed strongly connected. The given family
supplies a path to every root. -/
theorem finite_si1 (h : Family H P) :
    (Unique H P ↔ Dominant H P) ∧ (Unique H P ↔ CSF P) ∧
    (Unique H P → (support P).card ≤ 2 * Fintype.card V - 2) := by
  have ht : RowsTree P := fun r => (h r).1
  have hd (hc : CSF P) : Dominant H P := by
    obtain ⟨L,hw⟩ := (csf_induction ht hc).1
    exact wins_dominant ht hw
  exact ⟨⟨fun hu => hd (unique_csf h hu),dominant_unique⟩,
    ⟨unique_csf h, fun hc => dominant_unique (hd hc)⟩,
    fun hu => (csf_induction ht (unique_csf h hu)).2⟩

end
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
