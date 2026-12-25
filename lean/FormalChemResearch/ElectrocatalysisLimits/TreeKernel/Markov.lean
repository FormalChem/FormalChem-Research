module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.Colex

/-!
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Markov chain tree theorem: balanced flux identity, strictly accretive tree
Laplacian, stationary law uniqueness and log-response differentiation.
-/

@[expose] public section

open scoped BigOperators
open Function Relation

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

theorem iterate_hits_of_agree {A : Type*} {p q : A → A} {s : A → Prop}
    {r x : A} {k : ℕ} (hx : s x) (hk : (p^[k]) x = r)
    (h : ∀ v, s v → v ≠ r → q v = p v ∧ s (p v)) :
    ∃ j, (q^[j]) x = r := by
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases he : x = r
    · exact ⟨0, he⟩
    · obtain ⟨j, hj⟩ := ih (h x hx he).2 (by simpa only [iterate_succ_apply] using hk)
      exact ⟨j + 1, by rw [iterate_succ_apply, (h x hx he).1, hj]⟩

/-- A cycle vertex can be made the root by deleting its outgoing arc. -/
def onCycle (H : Fin N → Fin N) (r : Fin N) : Prop :=
  ∀ x, ((update H r r)^[N]) x = r

/-- A successor map with graph arcs everywhere and a single directed cycle. -/
abbrev Unicyclic (G : Fin N → Fin N → Prop) :=
  {H : Fin N → Fin N // (∀ x, G x (H x)) ∧ ∃ r, onCycle H r}

theorem onCycle_iff (H : Fin N → Fin N) (r : Fin N) :
    onCycle H r ↔ ∀ x, ∃ k, (H^[k]) x = r := by
  constructor
  · intro h x
    exact iterate_hits_of_agree (s := fun _ => True) trivial (h x)
      (fun v _ hv => ⟨(update_of_ne hv r H).symm, trivial⟩)
  · intro h x
    obtain ⟨k, hk⟩ := h x
    exact iterate_eq_fixed_of_exists (update_self r r H)
      (iterate_hits_of_agree (s := fun _ => True) trivial hk
        (fun v _ hv => ⟨update_of_ne hv r H, trivial⟩))

theorem restoreRoot {r u : Fin N} (T : RootedTree G r) :
    update (update T.parent r u) r r = T.parent := by
  rw [update_idem]
  exact (congrArg (update T.parent r) T.root_fixed.symm).trans (update_eq_self r T.parent)

theorem addRootArc_onCycle {r u : Fin N} (T : RootedTree G r) :
    onCycle (update T.parent r u) r := by
  intro x
  rw [restoreRoot T]
  exact T.reaches_root x

def addRootArc {r u : Fin N} (T : RootedTree G r) (hu : G r u) : Unicyclic G := by
  refine ⟨update T.parent r u, fun x => ?_, r, addRootArc_onCycle T⟩
  by_cases hx : x = r
  · simpa [hx] using hu
  · simpa only [update_of_ne hx] using T.valid_edge x hx

def removeRootArc (H : Unicyclic G) {r : Fin N} (hr : onCycle H.val r) :
    RootedTree G r where
  parent := update H.val r r
  root_fixed := update_self r r H.val
  valid_edge x hx := by simpa only [update_of_ne hx] using H.property.1 x
  reaches_root := hr

/-- Adding a root arc is inverse to deleting the marked cycle arc. -/
def bijection_tree_arc_unicyclic (G : Fin N → Fin N → Prop) :
    (Σ r : Fin N, RootedTree G r × {u : Fin N // G r u}) ≃
      (Σ H : Unicyclic G, {r : Fin N // onCycle H.val r}) where
  toFun x := ⟨addRootArc x.2.1 x.2.2.property, x.1, addRootArc_onCycle x.2.1⟩
  invFun x := ⟨x.2.val, removeRootArc x.1 x.2.property, x.1.val x.2.val, x.1.property.1 x.2.val⟩
  left_inv := by
    rintro ⟨r, T, u, hu⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact RootedTree.ext (restoreRoot (u := u) T)
    · apply Subtype.ext
      change update T.parent r u r = u
      exact update_self r u T.parent
  right_inv := by
    rintro ⟨H, r, hr⟩
    have h : addRootArc (removeRootArc H hr) (H.property.1 r) = H := by
      apply Subtype.ext
      change update (update H.val r r) r (H.val r) = H.val
      rw [update_idem, update_eq_self]
    have hc (x : Fin N) :
        onCycle (addRootArc (removeRootArc H hr) (H.property.1 r)).val x ↔
          onCycle H.val x := by rw [h]
    refine Sigma.ext h ((Subtype.heq_iff_coe_eq hc).mpr ?_)
    rfl

def cyclePerm (H : Unicyclic G) : Equiv.Perm {r : Fin N // onCycle H.val r} := by
  let f (r : {r : Fin N // onCycle H.val r}) : {r : Fin N // onCycle H.val r} :=
    ⟨H.val r, (onCycle_iff H.val _).mpr fun x => by
      obtain ⟨k, hk⟩ := (onCycle_iff H.val r).mp r.property x
      exact ⟨k + 1, by rw [iterate_succ_apply', hk]⟩⟩
  have hsurj : Surjective f := by
    intro r
    obtain ⟨k, hk⟩ := (onCycle_iff H.val r).mp r.property (H.val r)
    refine ⟨⟨(H.val^[k]) r, (onCycle_iff H.val _).mpr fun x => ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨j, hj⟩ := (onCycle_iff H.val r).mp r.property x
      exact ⟨k + j, by rw [iterate_add_apply, hj]⟩
    · change H.val ((H.val^[k]) r) = r.val
      exact (iterate_succ_apply' H.val k r.val).symm.trans ((iterate_succ_apply H.val k r.val).trans hk)
  exact Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

def uniWeight (W : Fin N → Fin N → ℝ) (H : Unicyclic G) : ℝ :=
  ∏ x, W x (H.val x)

theorem uniWeight_addRootArc (W : Fin N → Fin N → ℝ) {r u : Fin N}
    (T : RootedTree G r) (hu : G r u) :
    uniWeight W (addRootArc T hu) = treeWeight W T * W r u := by
  change (∏ x, W x (update T.parent r u x)) = _
  rw [← Finset.prod_erase_mul Finset.univ (fun x => W x (update T.parent r u x))
    (Finset.mem_univ r), update_self]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.mem_erase.mp hx).1]

section Sums

variable (G) [DecidableRel G]

instance : DecidablePred (fun H : Fin N → Fin N => (∀ x, G x (H x)) ∧
    ∃ r, onCycle H r) := fun H =>
  inferInstanceAs (Decidable ((∀ x, G x (H x)) ∧ ∃ r, ∀ x, ((update H r r)^[N]) x = r))

instance : Fintype (Unicyclic G) :=
  inferInstanceAs (Fintype {H : Fin N → Fin N // (∀ x, G x (H x)) ∧ ∃ r, onCycle H r})

instance (H : Fin N → Fin N) : DecidablePred (onCycle H) :=
  fun r => inferInstanceAs (Decidable (∀ x, ((update H r r)^[N]) x = r))

omit [DecidableRel G] in
/-- One step around the unique cycle permutes its vertices. -/
theorem cycle_telescopes (H : Unicyclic G) (v : Fin N → ℝ) :
    ∑ r : {r : Fin N // onCycle H.val r}, (v r - v (H.val r)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (cyclePerm H) (fun r => v r.val)).symm

theorem sum_tree_arc (W : Fin N → Fin N → ℝ)
    (f : (Fin N → Fin N) → Fin N → ℝ) :
    (∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
      treeWeight W T * W r u * f (update T.parent r u) r) =
    ∑ H : Unicyclic G, uniWeight W H * ∑ r : {r // onCycle H.val r}, f H.val r := by
  let g (x : Σ H : Unicyclic G, {r // onCycle H.val r}) :=
    uniWeight W x.1 * f x.1.val x.2.val
  calc
    _ = ∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
          g (bijection_tree_arc_unicyclic G ⟨r, T, u⟩) := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro T _
        apply Finset.sum_congr rfl
        intro u _
        change _ = uniWeight W (addRootArc T u.property) * f (update T.parent r u) r
        rw [uniWeight_addRootArc]
    _ = ∑ x, g (bijection_tree_arc_unicyclic G x) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun r _ =>
        (Fintype.sum_prod_type (fun y => g (bijection_tree_arc_unicyclic G ⟨r, y⟩))).symm
    _ = ∑ x, g x := Equiv.sum_comp (bijection_tree_arc_unicyclic G) g
    _ = _ := by rw [Fintype.sum_sigma]; simp only [g, Finset.mul_sum]

/-- The unnormalized stationary flow on an arc. -/
def balFlux (W : Fin N → Fin N → ℝ) (a b : Fin N) : ℝ :=
  if G a b then treeSum G W a * W a b else 0

/-- The adjoint observable associated with a vertex potential. -/
def adjObs (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ u, balFlux G W r u * (v r - v u)

theorem adjObs_eq (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (r : Fin N) :
    adjObs G W v r = treeSum G W r * ∑ u : {u // G r u}, W r u * (v r - v u) := by
  simp only [adjObs, balFlux, Finset.mul_sum]
  rw [← Finset.sum_subtype (Finset.univ.filter (G r)) (by simp)
    (fun u => treeSum G W r * (W r u * (v r - v u))), Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by by_cases h : G r u <;> simp [h, mul_assoc]

theorem sum_adjObs_eq_zero (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    ∑ r, adjObs G W v r = 0 := by
  calc
    _ = ∑ r, ∑ T : RootedTree G r, ∑ u : {u // G r u},
          treeWeight W T * W r u * (v r - v (update T.parent r u r)) := by
        simp only [adjObs_eq, treeSum, Finset.sum_mul, update_self]
        exact Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun T _ => by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ H : Unicyclic G, uniWeight W H * ∑ r : {r // onCycle H.val r},
          (v r - v (H.val r)) := sum_tree_arc G W (fun H r => v r - v (H r))
    _ = 0 := by simp only [cycle_telescopes, mul_zero, Finset.sum_const_zero]

/-- The rooted-tree flux has equal incoming and outgoing mass at each vertex. -/
theorem balFlux_stationary (W : Fin N → Fin N → ℝ) (i : Fin N) :
    (∑ j, balFlux G W j i) = ∑ j, balFlux G W i j := by
  classical
  let v (r : Fin N) : ℝ := if r = i then 1 else 0
  have h := sum_adjObs_eq_zero G W v
  simp only [adjObs, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  rw [Finset.sum_comm] at h
  simpa [v, ← Finset.sum_mul] using h.symm


end Sums
end
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]

theorem balFlux_nonneg_of_rates (W : Fin N → Fin N → ℝ)
    (hW : ∀ a b, G a b → 0 ≤ W a b) (a b : Fin N) : 0 ≤ balFlux G W a b := by
  by_cases hab : G a b
  · rw [balFlux, ite_eq_left hab]
    exact mul_nonneg (Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun x hx =>
      hW _ _ (T.valid_edge x (Finset.mem_erase.mp hx).1)) (hW _ _ hab)
  · simp [balFlux, hab]

theorem sum_balFlux_potential_eq_zero (W : Fin N → Fin N → ℝ) (φ : Fin N → ℝ) :
    (∑ a, ∑ b, balFlux G W a b * (φ a - φ b)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, balFlux_stationary G W]

/-- The quadratic form of the balanced Laplacian is half the directed edge energy. -/
theorem balLaplacian_quadratic_eq (W : Fin N → Fin N → ℝ) (v : Fin N → ℝ) :
    (∑ r, v r * adjObs G W v r) =
      (1 / 2 : ℝ) * ∑ a, ∑ b, balFlux G W a b * (v a - v b)^2 := by
  have hzero : (∑ a, adjObs G W (fun r => v r ^ 2) a) = 0 :=
    sum_balFlux_potential_eq_zero G W (fun a => v a ^ 2)
  have hexpand :
      2 * (∑ r, v r * adjObs G W v r) =
        (∑ a, ∑ b, balFlux G W a b * (v a - v b)^2) +
          ∑ a, adjObs G W (fun r => v r ^ 2) a := by
    simp only [adjObs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hzero, add_zero] at hexpand
  linarith only [hexpand]

/-- On a strongly connected graph with positive arc rates, the quadratic form
is nonnegative and vanishes exactly for constant vertex potentials. -/
theorem balLaplacian_strictly_accretive (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (v : Fin N → ℝ) :
    0 ≤ (∑ r, v r * adjObs G W v r) ∧
      ((∑ r, v r * adjObs G W v r) = 0 ↔ ∀ a b, v a = v b) := by
  rw [balLaplacian_quadratic_eq]
  have hterm (a b : Fin N) : 0 ≤ balFlux G W a b * (v a - v b)^2 :=
    mul_nonneg (balFlux_nonneg_of_rates G W (fun x y he => (hW x y he).le) a b) (sq_nonneg _)
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hterm a b), ?_⟩
  constructor
  · intro hz
    have hsum := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have harc (a b : Fin N) (hab : G a b) : v a = v b := by
      have ha := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => Finset.sum_nonneg fun y _ => hterm x y)).mp hsum a (Finset.mem_univ a)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm a y)).mp ha b
        (Finset.mem_univ b)
      have hflux : 0 < balFlux G W a b := by
        rw [balFlux, ite_eq_left hab]
        exact mul_pos (treeSum_pos_of_connected G W hConn hW a) (hW a b hab)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hb).resolve_left hflux.ne'))
    intro a b
    have hp := hConn a b
    induction hp with
    | refl => rfl
    | tail _ he ih => exact ih.trans (harc _ _ he)
  · intro hv
    simp [sub_eq_zero.mpr (hv _ _)]

end
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel
open Relation Finset
noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ)

/-- Restrict the rate table to graph arcs. -/
def arcRate (i j : Fin N) : ℝ := if G i j then W i j else 0

/-- Row generator. A self-loop cancels from the diagonal. -/
def generator (i j : Fin N) : ℝ :=
  arcRate G W i j - if i = j then ∑ k, arcRate G W i k else 0

theorem generator_row_sum (i : Fin N) : ∑ j, generator G W i j = 0 := by
  simp [generator, sum_sub_distrib]

theorem generator_offDiag (hW : ∀ i j, G i j → 0 ≤ W i j)
    {i j : Fin N} (h : i ≠ j) :
    generator G W i j = arcRate G W i j ∧ 0 ≤ generator G W i j := by
  simp only [generator, ite_eq_right h, sub_zero, true_and]
  unfold arcRate
  split
  · exact hW _ _ ‹_›
  · exact le_rfl

theorem treeSum_balance (i : Fin N) :
    (∑ j, treeSum G W j * arcRate G W j i) =
      ∑ j, treeSum G W i * arcRate G W i j := by
  simpa [arcRate, balFlux, mul_ite] using balFlux_stationary G W i

theorem master_iff (p : Fin N → ℝ) (i : Fin N) :
    (∑ j, p j * generator G W j i) = 0 ↔
    (∑ j, p j * arcRate G W j i) = ∑ j, p i * arcRate G W i j := by
  simp [generator, mul_sub, sum_sub_distrib, mul_ite, sub_eq_zero, mul_sum]

theorem steadyState_generator (i : Fin N) :
    ∑ j, steadyState G W j * generator G W j i = 0 := by
  rw [master_iff]
  simpa only [steadyState, div_mul_eq_mul_div, ← sum_div] using
    congrArg (fun x => x / ∑ r, treeSum G W r) (treeSum_balance G W i)

theorem partition_pos_of_tree (hW : ∀ i j, G i j → 0 ≤ W i j)
    {r : Fin N} (T : RootedTree G r) (ht : 0 < treeWeight W T) :
    0 < ∑ i, treeSum G W i := by
  have hn (i : Fin N) (U : RootedTree G i) : 0 ≤ treeWeight W U :=
    prod_nonneg fun j hj => hW _ _ (U.valid_edge j (mem_erase.mp hj).1)
  exact ht.trans_le ((single_le_sum (f := treeWeight W) (fun U _ => hn r U)
    (mem_univ T)).trans (single_le_sum (f := treeSum G W)
      (fun i _ => sum_nonneg fun U _ => hn i U) (mem_univ r)))

/-- A single positive tree gives normalization, even for a reducible chain. -/
theorem steadyState_probability (hW : ∀ i j, G i j → 0 ≤ W i j)
    {r : Fin N} (T : RootedTree G r) (ht : 0 < treeWeight W T) :
    (∀ i, 0 ≤ steadyState G W i) ∧ ∑ i, steadyState G W i = 1 := by
  have hz := partition_pos_of_tree G W hW T ht
  refine ⟨fun i => div_nonneg (sum_nonneg fun U _ => prod_nonneg fun j hj =>
    hW _ _ (U.valid_edge j (mem_erase.mp hj).1)) hz.le, ?_⟩
  simp only [steadyState, ← sum_div, div_self hz.ne']

/-- For a stationary vector, its density relative to the tree sums has
zero energy in the balanced Laplacian. -/
theorem density_energy (p : Fin N → ℝ)
    (hp : ∀ i, ∑ j, p j * generator G W j i = 0)
    (ht : ∀ i, 0 < treeSum G W i) :
    let v := fun i => p i / treeSum G W i
    ∑ i, v i * adjObs G W v i = 0 := by
  intro v
  have hv (i j : Fin N) : v i * balFlux G W i j = p i * arcRate G W i j := by
    simp [v, balFlux, arcRate, mul_ite, ← mul_assoc, div_mul_cancel₀ _ (ht i).ne']
  simp only [adjObs, mul_sum, ← mul_assoc, hv, mul_sub, sum_sub_distrib, sub_eq_zero]
  conv_rhs => rw [sum_comm]
  simp only [← sum_mul, (master_iff G W p _).mp (hp _)]

/-- The unique normalized left null vector is strictly positive. -/
theorem markov_tree [NeZero N] (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) :
    (∀ i, 0 < steadyState G W i) ∧ (∑ i, steadyState G W i) = 1 ∧
    (∀ i, ∑ j, steadyState G W j * generator G W j i = 0) ∧
    ∀ p : Fin N → ℝ, (∑ i, p i) = 1 →
      (∀ i, ∑ j, p j * generator G W j i = 0) → p = steadyState G W := by
  have ht := treeSum_pos_of_connected G W hc hw
  have hz : 0 < ∑ i, treeSum G W i := sum_pos (fun i _ => ht i) univ_nonempty
  refine ⟨fun i => div_pos (ht i) hz, sum_steadyState_eq_one ht,
    steadyState_generator G W, ?_⟩
  intro p hn hp
  let v := fun i => p i / treeSum G W i
  have hv := (balLaplacian_strictly_accretive G W hc hw v).2.mp (density_energy G W p hp ht)
  have he (i) : p i = v 0 * treeSum G W i := by
    rw [← hv i 0]
    exact (div_mul_cancel₀ _ (ht i).ne').symm
  simp_rw [he, ← mul_sum] at hn
  funext i
  rw [he, (eq_div_iff hz.ne').mpr hn, steadyState]
  ring

variable {G} {x : ℝ} {K : ℝ → Fin N → Fin N → ℝ} {d : Fin N × Fin N → ℝ}

omit [DecidableRel G] in
theorem weight_deriv {r : Fin N} (T : RootedTree G r)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x) :
    HasDerivAt (fun t => treeWeight (K t) T)
      (treeWeight (K x) T * ∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e) x := by
  have hs : (∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e) =
      ∑ i ∈ univ.erase r, d (i, T.parent i) := by
    rw [Fintype.sum_prod_type, ← filter_ne', sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = r
    · simp [hi]
    · simp [RootedTree.usesEdge, hi, ite_mul]
  rw [hs, mul_sum]
  unfold treeWeight
  convert! HasDerivAt.fun_finsetProd (u := univ.erase r)
    (f := fun i t => K t i (T.parent i)) (f' := fun i => K x i (T.parent i) * d (i,T.parent i))
    (fun i hi => hd i _ (T.valid_edge i (mem_erase.mp hi).1)) using 1
  apply sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ _ hi]

/-- The local condition on K is W' = W d on arcs, allowing arbitrary
differentiable controls, including simultaneous changes of multiple rates. -/
theorem treeSum_hasDerivAt (ht : ∀ i, 0 < treeSum G (K x) i)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x)
    (r : Fin N) :
    HasDerivAt (fun t => treeSum G (K t) r)
      (treeSum G (K x) r * F_vec G (K x) d r) x := by
  rw [F_vec_eq_avg_G, mul_div_cancel₀ _ (ht r).ne']
  exact HasDerivAt.fun_sum fun T _ => weight_deriv T hd

theorem logResponse_hasDerivAt (ht : ∀ i, 0 < treeSum G (K x) i)
    (hd : ∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x)
    (r : Fin N) :
    HasDerivAt (fun t => Real.log (steadyState G (K t) r)) (logResponse G (K x) d r) x := by
  have hz : 0 < ∑ i, treeSum G (K x) i := sum_pos (fun i _ => ht i) ⟨r, mem_univ _⟩
  have hZ := HasDerivAt.fun_sum (u := univ) fun i _ => treeSum_hasDerivAt ht hd i
  have h := ((treeSum_hasDerivAt ht hd r).div hZ hz.ne').log (div_pos (ht r) hz).ne'
  unfold logResponse steadyState
  simp only [div_mul_eq_mul_div, ← sum_div]
  convert! h using 1
  simp only [Pi.div_apply]
  field_simp [(ht r).ne', hz.ne']

/-- Equation (5) with the actual logarithmic derivatives of the rates. -/
theorem ctmc_logResponse (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < K x i j)
    (hk : ∀ i j, G i j → DifferentiableAt ℝ (fun t => K t i j) x)
    (r : Fin N) :
    HasDerivAt (fun t => Real.log (steadyState G (K t) r))
      (logResponse G (K x) (fun e => deriv (fun t => Real.log (K t e.1 e.2)) x) r) x := by
  apply logResponse_hasDerivAt (treeSum_pos_of_connected G (K x) hc hw)
  intro i j hij
  have h := (hk i j hij).hasDerivAt
  rw [(h.log (hw i j hij).ne').deriv, mul_div_cancel₀ _ (hw i j hij).ne']
  exact h

/-- The same response for any normalized stationary solution of the
master equation along a positive rate curve, without a formula for p. -/
theorem stationary_logResponse [NeZero N] (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ t i j, G i j → 0 < K t i j)
    (hk : ∀ i j, G i j → DifferentiableAt ℝ (fun t => K t i j) x)
    (p : ℝ → Fin N → ℝ) (hn : ∀ t, ∑ i, p t i = 1)
    (hp : ∀ t i, ∑ j, p t j * generator G (K t) j i = 0) (r : Fin N) :
    HasDerivAt (fun t => Real.log (p t r))
      (logResponse G (K x) (fun e => deriv (fun t => Real.log (K t e.1 e.2)) x) r) x := by
  have he : p = fun t => steadyState G (K t) :=
    funext fun t => (markov_tree G (K t) hc (hw t)).2.2.2 (p t) (hn t) (hp t)
  rw [he]
  exact ctmc_logResponse hc (hw x) hk r

/-- Multiply precisely one entry by exp t. -/
def scaleEdge (e : Fin N × Fin N) (t : ℝ) (i j : Fin N) : ℝ :=
  if (i,j) = e then W i j * Real.exp t else W i j

theorem scaleEdge_logResponse (hc : ∀ i j, ReflTransGen G i j)
    (hw : ∀ i j, G i j → 0 < W i j) (e : Fin N × Fin N) (r : Fin N) :
    HasDerivAt (fun t => Real.log (steadyState G (scaleEdge W e t) r))
      (P_mat G W r e - ∑ i, steadyState G W i * P_mat G W i e) 0 := by
  let D : Fin N × Fin N → ℝ := fun a => if a = e then 1 else 0
  have h0 : scaleEdge W e 0 = W := by ext i j; simp [scaleEdge]
  have hd (i j) (_ : G i j) : HasDerivAt (fun t => scaleEdge W e t i j)
      (scaleEdge W e 0 i j * D (i,j)) 0 := by
    by_cases h : (i,j) = e
    · simpa [scaleEdge, D, h] using (Real.hasDerivAt_exp 0).const_mul (W i j)
    · simpa [scaleEdge, D, h] using hasDerivAt_const (0 : ℝ) (W i j)
  have ht : ∀ i, 0 < treeSum G (scaleEdge W e 0) i := by
    rw [h0]
    exact treeSum_pos_of_connected G W hc hw
  simpa [h0, logResponse, F_vec, D] using logResponse_hasDerivAt ht hd r

end
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel
