/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Spanning-tree kernel: rooted arborescences, tree sums, edge-marginal response
vectors and the spanning-tree existence theorem.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

/-- An arborescence whose edges point toward the root. The root's parent
is a fixed point of the parent map and does not represent an edge. -/
@[ext]
structure RootedTree {N : ℕ} (G : Fin N → Fin N → Prop) (r : Fin N) where
  parent : Fin N → Fin N
  root_fixed : parent r = r
  valid_edge : ∀ v, v ≠ r → G v (parent v)
  reaches_root : ∀ v, (parent^[N]) v = r

variable {N : ℕ} {G : Fin N → Fin N → Prop} {r : Fin N}

namespace RootedTree

instance : DecidableEq (RootedTree G r) := fun T S =>
  decidable_of_iff (T.parent = S.parent) ⟨RootedTree.ext, congrArg RootedTree.parent⟩

def parentEquiv :
    RootedTree G r ≃
      {p : Fin N → Fin N // p r = r ∧ (∀ v, v ≠ r → G v (p v)) ∧
        (∀ v, (p^[N]) v = r)} where
  toFun T := ⟨T.parent, T.root_fixed, T.valid_edge, T.reaches_root⟩
  invFun p := ⟨p, p.property.1, p.property.2.1, p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableRel G] : Fintype (RootedTree G r) :=
  Fintype.ofEquiv _ parentEquiv.symm

def usesEdge (T : RootedTree G r) (e : Fin N × Fin N) : Bool :=
  decide (e.1 ≠ r ∧ T.parent e.1 = e.2)

@[simp] theorem usesEdge_root (T : RootedTree G r) (v : Fin N) :
    T.usesEdge (r, v) = false := by simp [usesEdge]

end RootedTree

abbrev TreeFamily (G : Fin N → Fin N → Prop) := ∀ r, RootedTree G r

instance [DecidableRel G] : Fintype (TreeFamily G) :=
  inferInstanceAs (Fintype (∀ r, RootedTree G r))

def edgeMultiset (σ : TreeFamily G) (e : Fin N × Fin N) : ℕ :=
  (Finset.univ.filter fun r => (σ r).usesEdge e).card

def IsUniquelyConstructable (G : Fin N → Fin N → Prop) (α : TreeFamily G) : Prop :=
  ∀ σ : TreeFamily G, edgeMultiset σ = edgeMultiset α → σ = α

noncomputable section

def treeWeight (W : Fin N → Fin N → ℝ) (T : RootedTree G r) : ℝ :=
  ∏ v ∈ Finset.univ.erase r, W v (T.parent v)

variable (G) [DecidableRel G]

def treeSum (W : Fin N → Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ T : RootedTree G r, treeWeight W T

def steadyState (W : Fin N → Fin N → ℝ) (r : Fin N) : ℝ :=
  treeSum G W r / ∑ k, treeSum G W k

def P_mat (W : Fin N → Fin N → ℝ) (r : Fin N) (e : Fin N × Fin N) : ℝ :=
  (∑ T : RootedTree G r, if T.usesEdge e then treeWeight W T else 0) / treeSum G W r

variable {G}

def M_mat (σ : TreeFamily G) (r : Fin N) (e : Fin N × Fin N) : ℝ :=
  if (σ r).usesEdge e then 1 else 0

def G_factor (d : Fin N × Fin N → ℝ) (σ : TreeFamily G) (r : Fin N) : ℝ :=
  ∑ e, M_mat σ r e * d e

variable (G)

def F_vec (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (r : Fin N) : ℝ :=
  ∑ e, P_mat G W r e * d e

/-- The centered log response in Eq. (5). -/
def logResponse (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) (r : Fin N) : ℝ :=
  F_vec G W d r - ∑ k, steadyState G W k * F_vec G W d k

/-- Convex weights supported on the uniquely constructable families. -/
def UniqueWeights (θ : TreeFamily G → ℝ) : Prop :=
  (∀ σ, 0 ≤ θ σ) ∧ (∀ σ, ¬ IsUniquelyConstructable G σ → θ σ = 0) ∧ (∑ σ, θ σ = 1)

/-- The tree-edge marginals lie in the hull of the unique-family incidence matrices. -/
def ConjectureA (W : Fin N → Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
    ∀ r e, P_mat G W r e = ∑ σ, θ σ * M_mat σ r e

/-- Equation (6) with one choice of weights for every perturbation. -/
def ConjectureB (W : Fin N → Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
    ∀ d r, logResponse G W d r =
      ∑ σ, θ σ * (G_factor d σ r - ∑ k, steadyState G W k * G_factor d σ k)

/-- Equation (6) for a fixed perturbation. -/
def ConjectureC (W : Fin N → Fin N → ℝ) (d : Fin N × Fin N → ℝ) : Prop :=
  ∃ θ : TreeFamily G → ℝ, UniqueWeights G θ ∧
    ∀ r, logResponse G W d r =
      ∑ σ, θ σ * (G_factor d σ r - ∑ k, steadyState G W k * G_factor d σ k)

/-- Covariance with respect to a normalized weight vector `π`. -/
def covariance (π Q H : Fin N → ℝ) : ℝ :=
  ∑ r, π r * Q r * (H r - ∑ k, π k * H k)

end


/-- An orbit on `Fin N` that reaches a fixed point does so within `N` steps. -/
theorem iterate_eq_fixed_of_exists {N : ℕ} {p : Fin N → Fin N} {r v : Fin N}
    (hr : p r = r) (h : ∃ k, (p^[k]) v = r) : (p^[N]) v = r := by
  classical
  let k := Nat.find h
  have hk : (p^[k]) v = r := Nat.find_spec h
  have hle : k ≤ N := by
    by_contra! hlt
    have hinj : Function.Injective (fun i : Fin (N + 1) => (p^[i.val]) v) := by
      intro i j hij
      apply Fin.ext
      by_contra hne
      wlog hltij : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      have hj := j.isLt
      have hjk : k - j.val + j.val = k := by omega
      have he := congrArg (p^[k - j.val]) hij
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hjk, hk] at he
      have := Nat.find_min' h he
      change k ≤ k - j.val + i.val at this
      omega
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  calc
    _ = (p^[N - k + k]) v := congrArg (fun j => (p^[j]) v) (Nat.sub_add_cancel hle).symm
    _ = r := by rw [Function.iterate_add_apply, hk, Function.iterate_fixed hr]

inductive PathTo {N : ℕ} (G : Fin N → Fin N → Prop) (r : Fin N) :
    ℕ → Fin N → Prop
  | nil : PathTo G r 0 r
  | cons {u v : Fin N} {k : ℕ} : G u v → PathTo G r k v → PathTo G r (k + 1) u

theorem exists_pathTo {N : ℕ} {G : Fin N → Fin N → Prop} {r v : Fin N}
    (h : Relation.ReflTransGen G v r) : ∃ k, PathTo G r k v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .nil⟩
  | head he _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .cons he hk⟩

/-- Choose a parent along a shortest path to obtain a spanning in-tree at every root. -/
theorem trees_of_strongly_connected {N : ℕ} {G : Fin N → Fin N → Prop}
    (hG : ∀ u v, Relation.ReflTransGen G u v) (r : Fin N) : Nonempty (RootedTree G r) := by
  classical
  let distance (v : Fin N) := Nat.find (exists_pathTo (hG v r))
  have hpath (v : Fin N) : PathTo G r (distance v) v := Nat.find_spec (exists_pathTo (hG v r))
  have hstep (v : Fin N) (hv : v ≠ r) :
      ∃ u, G v u ∧ distance u < distance v := by
    have he : ∃ k, PathTo G r k v ∧ k = distance v := ⟨_, hpath v, rfl⟩
    obtain ⟨k, hp, hk⟩ := he
    cases hp with
    | nil => exact (hv rfl).elim
    | @cons _ u k he ht =>
      exact ⟨u, he, by
        have hh := Nat.find_min' (exists_pathTo (hG u r)) ht
        change distance u ≤ _ at hh
        omega⟩
  let p (v : Fin N) := if hv : v = r then r else (hstep v hv).choose
  have hp : p r = r := by simp [p]
  have hparent (v : Fin N) (hv : v ≠ r) : G v (p v) ∧ distance (p v) < distance v := by
    simpa only [p, dite_eq_right hv] using (hstep v hv).choose_spec
  have hreach (v : Fin N) : ∃ k, (p^[k]) v = r := by
    generalize hd : distance v = d
    induction d using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases hv : v = r
      · exact ⟨0, hv⟩
      · obtain ⟨k, hk⟩ := ih (distance (p v)) ((hparent v hv).2.trans_eq hd) (p v) rfl
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  exact ⟨⟨p, hp, fun v hv => (hparent v hv).1,
    fun v => iterate_eq_fixed_of_exists hp (hreach v)⟩⟩

theorem treeSum_pos_of_connected {N : ℕ} (G : Fin N → Fin N → Prop) [DecidableRel G]
    (W : Fin N → Fin N → ℝ)
    (hConn : ∀ a b, Relation.ReflTransGen G a b) (hW : ∀ a b, G a b → 0 < W a b)
    (a : Fin N) : 0 < treeSum G W a := by
  obtain ⟨T⟩ := trees_of_strongly_connected hConn a
  exact Finset.sum_pos (fun U _ => Finset.prod_pos fun b hb =>
    hW _ _ (U.valid_edge b (Finset.mem_erase.mp hb).1)) ⟨T, Finset.mem_univ _⟩


variable {N : ℕ} {G : Fin N → Fin N → Prop} [DecidableRel G] {W : Fin N → Fin N → ℝ}

theorem F_vec_eq_avg_G (d : Fin N × Fin N → ℝ) (r : Fin N) :
    F_vec G W d r =
      (∑ T : RootedTree G r, treeWeight W T *
        (∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e)) / treeSum G W r := by
  unfold F_vec P_mat
  simp only [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro e _
  cases T.usesEdge e <;> simp

theorem sum_steadyState_eq_one [NeZero N] (hW : ∀ r, 0 < treeSum G W r) :
    (∑ r, steadyState G W r) = 1 := by
  have hpos : 0 < ∑ r, treeSum G W r :=
    Finset.sum_pos (fun r _ => hW r) ⟨0, Finset.mem_univ 0⟩
  simpa only [steadyState, ← Finset.sum_div] using div_self hpos.ne'

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel
