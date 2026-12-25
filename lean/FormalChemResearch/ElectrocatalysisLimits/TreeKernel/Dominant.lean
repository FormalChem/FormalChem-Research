/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Dominant tree families: the integer-certificate definition and the implication
to unique constructability.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.Family
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Vector.Basic

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- A single positive rate vector makes the selected tree strictly heaviest
at every root. -/
def IsDominant (G : Fin N → Fin N → Prop) (α : TreeFamily G) : Prop :=
  ∃ W : Fin N → Fin N → ℝ, (∀ u v, G u v → 0 < W u v) ∧
    ∀ r (T : RootedTree G r), T ≠ α r → treeWeight W T < treeWeight W (α r)

theorem familyWeight_edgeMultiset (W : Fin N → Fin N → ℝ) (α : TreeFamily G) :
    (∏ r, treeWeight W (α r)) = ∏ e : Fin N × Fin N, W e.1 e.2 ^ edgeMultiset α e := by
  classical
  let f (r : Fin N) (e : Fin N × Fin N) : ℝ := if (α r).usesEdge e then W e.1 e.2 else 1
  have htree (r : Fin N) : treeWeight W (α r) = ∏ e, f r e := by
    rw [Fintype.prod_prod_type, treeWeight]
    have he : Finset.univ.erase r = Finset.univ.filter (fun v => v ≠ r) := by ext; simp
    rw [he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v = r
    · simp [f, RootedTree.usesEdge, hv]
    · simp [f, RootedTree.usesEdge, hv]
  simp_rw [htree]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  simp only [f, edgeMultiset, ← Finset.prod_filter, Finset.prod_const]

theorem treeWeight_pos {r : Fin N} {W : Fin N → Fin N → ℝ}
    (hW : ∀ u v, G u v → 0 < W u v) (T : RootedTree G r) : 0 < treeWeight W T :=
  Finset.prod_pos fun _ hv => hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)

theorem IsDominant.isUniquelyConstructable {α : TreeFamily G} (hα : IsDominant G α) :
    IsUniquelyConstructable G α := by
  classical
  obtain ⟨W, hW, hmax⟩ := hα
  intro β hmult
  by_contra hne
  have hex : ∃ r, β r ≠ α r := by simpa only [funext_iff, not_forall] using hne
  have hlt : (∏ r, treeWeight W (β r)) < ∏ r, treeWeight W (α r) := by
    refine Finset.prod_lt_prod₀ (fun r _ => treeWeight_pos hW _) (fun r _ => ?_) ?_
    · by_cases h : β r = α r
      · simp [h]
      · exact (hmax r _ h).le
    · obtain ⟨r, hr⟩ := hex
      exact ⟨r, Finset.mem_univ _, hmax r _ hr⟩
  rw [familyWeight_edgeMultiset, familyWeight_edgeMultiset, hmult] at hlt
  exact (lt_irrefl _) hlt

theorem isDominant_implies_unique {α : TreeFamily G} (hα : IsDominant G α) :
    IsUniquelyConstructable G α :=
  hα.isUniquelyConstructable

end

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

variable {N : ℕ} {G : Fin N → Fin N → Prop}

/-- One integer log-rate vector for all roots, with margin at least one. -/
def IntegerDominates (σ : TreeFamily G) (L : Fin N → Fin N → ℤ) : Prop :=
  ∀ r (T : RootedTree G r), T ≠ σ r →
    (∑ v ∈ Finset.univ.erase r, L v (T.parent v)) + 1 ≤
      ∑ v ∈ Finset.univ.erase r, L v ((σ r).parent v)

theorem IntegerDominates.isDominant {σ : TreeFamily G} {L : Fin N → Fin N → ℤ}
    (h : IntegerDominates σ L) : IsDominant G σ := by
  let W (u v : Fin N) := Real.exp (L u v)
  have weight {r} (T : RootedTree G r) :
      treeWeight W T = Real.exp ((∑ v ∈ Finset.univ.erase r, L v (T.parent v) : ℤ) : ℝ) := by
    rw [Int.cast_sum, Real.exp_sum]
    rfl
  refine ⟨W, fun _ _ _ => Real.exp_pos _, fun r T hT => ?_⟩
  rw [weight, weight, Real.exp_lt_exp, Int.cast_lt]
  exact Int.lt_of_add_one_le (h r T hT)

/-- Enumerate a dependent product, rejecting incompatible pairs as soon as both
coordinates are known. The seed only supplies values at unvisited coordinates. -/
def assignments {X : Fin N → Type} (seed : ∀ r, X r) (choices : ∀ r, List (X r))
    (ok : ∀ r, X r → ∀ s, X s → Bool) : List (Fin N) → List (∀ r, X r)
  | [] => [seed]
  | r :: rs => (assignments seed choices ok rs).flatMap fun f =>
      (choices r).flatMap fun i =>
        if rs.all (fun s => ok r i s (f s)) then [Function.update f r i] else []

theorem mem_assignments {X : Fin N → Type} (seed : ∀ r, X r) (choices : ∀ r, List (X r))
    (ok : ∀ r, X r → ∀ s, X s → Bool) (f : ∀ r, X r) (hc : ∀ r, f r ∈ choices r)
    (ho : ∀ r s, ok r (f r) s (f s) = true) :
    f ∈ assignments seed choices ok (List.finRange N).reverse := by
  have aux (rs : List (Fin N)) :
      ∃ g ∈ assignments seed choices ok rs, ∀ s ∈ rs, g s = f s := by
    induction rs with
    | nil => exact ⟨seed, by simp [assignments], by simp⟩
    | cons r rs ih =>
      obtain ⟨g, hg, he⟩ := ih
      have ht : rs.all (fun s => ok r (f r) s (g s)) = true :=
        List.all_eq_true.mpr fun s hs => by rw [he s hs]; exact ho r s
      refine ⟨Function.update g r (f r), ?_, ?_⟩
      · rw [assignments]
        exact List.mem_flatMap.mpr ⟨g, hg, List.mem_flatMap.mpr ⟨f r, hc r, by simp [ht]⟩⟩
      · intro s hs
        by_cases h : s = r
        · subst s; rw [Function.update_self]
        rw [Function.update_of_ne h, he s ((List.mem_cons.mp hs).resolve_left h)]
  obtain ⟨g, hg, he⟩ := aux (List.finRange N).reverse
  exact (show g = f from funext fun s => he s (by simp)) ▸ hg

abbrev Rows (n : ℕ) := Fin n → List (Vector (Fin n) n)

namespace Rows

variable (P : Rows N)

abbrev Id (r : Fin N) := Fin (P r).length
abbrev Index := ∀ r, P.Id r

def parents (r : Fin N) (i : P.Id r) : Fin N → Fin N := ((P r).get i).get

abbrev Valid (G : Fin N → Fin N → Prop) :=
  ∀ r i, P.parents r i r = r ∧ (∀ v, v ≠ r → G v (P.parents r i v)) ∧
    ∀ v, ((P.parents r i)^[N]) v = r

abbrev Distinct := ∀ r (i j : P.Id r), (∀ v, P.parents r i v = P.parents r j v) → i = j

def tree (hv : P.Valid G) (r : Fin N) (i : P.Id r) : RootedTree G r :=
  ⟨P.parents r i, (hv r i).1, (hv r i).2.1, (hv r i).2.2⟩

def family (hv : P.Valid G) (x : P.Index) : TreeFamily G := fun r => P.tree hv r (x r)

theorem family_injective (hv : P.Valid G) (hd : P.Distinct) :
    Function.Injective (P.family hv) := by
  intro x y h
  exact funext fun r => hd r _ _ (congrFun (congrArg RootedTree.parent (congrFun h r)))

variable (G) [DecidableRel G]

def choices (r u : Fin N) : List (Fin N) :=
  (List.finRange N).filter fun v => if u = r then decide (v = r) else decide (G u v)

/-- Search over all parent maps allowed by the graph, then check reachability. -/
def search (r : Fin N) : List (Vector (Fin N) N) :=
  let ps := assignments (fun _ => r) (choices G r) (fun _ _ _ _ => true) (List.finRange N).reverse
  (ps.filter fun p => decide (∀ v, (p^[N]) v = r)).map Vector.ofFn

theorem tree_surjective (hv : P.Valid G) (hc : ∀ r, search G r = P r) (r : Fin N) :
    Function.Surjective (P.tree hv r) := by
  intro T
  have hm (u : Fin N) : T.parent u ∈ choices G r u := by
    by_cases hu : u = r
    · subst u; simp [choices, T.root_fixed]
    · simp [choices, hu, T.valid_edge u hu]
  have ht : Vector.ofFn T.parent ∈ search G r :=
    List.mem_map.mpr ⟨T.parent, List.mem_filter.mpr
      ⟨mem_assignments _ _ _ _ hm (fun _ _ => rfl), decide_eq_true T.reaches_root⟩, rfl⟩
  rw [hc, List.mem_iff_get] at ht
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, RootedTree.ext ?_⟩
  funext v
  change ((P r).get i).get v = T.parent v
  rw [hi]
  exact Vector.getElem_ofFn v.isLt

end Rows

/-- A convenient executable presentation of the signed sum. -/
def logScore (L : Fin N → Fin N → ℤ) (r : Fin N) (p : Fin N → Fin N) : ℤ :=
  ((List.finRange N).map fun v => if v = r then 0 else L v (p v)).sum

theorem logScore_eq (L : Fin N → Fin N → ℤ) (r : Fin N) (p : Fin N → Fin N) :
    logScore L r p = ∑ v ∈ Finset.univ.erase r, L v (p v) := by
  have he : Finset.univ.erase r = Finset.univ.filter (fun v => v ≠ r) := by ext; simp
  rw [logScore, ← List.sum_toFinset _ (List.nodup_finRange N), List.toFinset_finRange,
    he, Finset.sum_filter]
  simp only [ne_eq, ite_not]

namespace Rows

variable (P : Rows N) {q : ℕ} (x : Fin q → P.Index) (L : Fin q → Fin N → Fin N → ℤ)

abbrev Margins (r : Fin N) := ∀ (k : Fin q) (j : P.Id r), j ≠ x k r →
  logScore (L k) r (P.parents r j) + 1 ≤ logScore (L k) r (P.parents r (x k r))

theorem integerDominates [DecidableRel G] (hv : P.Valid G) (hc : ∀ r, search G r = P r)
    (hs : ∀ r, P.Margins x L r) (k : Fin q) : IntegerDominates (P.family hv (x k)) (L k) := by
  intro r T hT
  obtain ⟨j, rfl⟩ := P.tree_surjective G hv hc r T
  have hj : j ≠ x k r := fun he => hT (congrArg (P.tree hv r) he)
  simpa only [logScore_eq, family, tree] using hs r k j hj

end Rows

/-- Each column stores one nibble per certificate, first certificate at the low end. -/
def digit (column k : ℕ) : ℕ := column / 16 ^ k % 16

/-- A signed coefficient is stored with bias 3. -/
def normalAt (columns : Vector (Vector ℕ N) N) (k : ℕ) (u v : Fin N) : ℤ :=
  (digit ((columns.get u).get v) k : ℤ) - 3

def Rows.indexAt (P : Rows N) (hp : ∀ r, 0 < (P r).length)
    (columns : Vector ℕ N) (k : ℕ) : P.Index :=
  fun r => ⟨digit (columns.get r) k % (P r).length, Nat.mod_lt _ (hp r)⟩

/-- Used only to certify distinctness by checking neighboring ranks. -/
def Rows.rank (P : Rows N) (x : P.Index) : ℕ :=
  (List.finRange N).foldl (fun z r => 16 * z + (x r).val) 0

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel
