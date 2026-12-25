/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Family weights, multiset classes and the exposed-class uniqueness criterion.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

noncomputable section

variable {N : ℕ} (G : Fin N → Fin N → Prop)

def familyWeight (W : Fin N → Fin N → ℝ) (σ : TreeFamily G) : ℝ :=
  ∏ e : Fin N × Fin N, W e.1 e.2 ^ edgeMultiset σ e

theorem familyWeight_eq_prod_treeSum (W : Fin N → Fin N → ℝ) (σ : TreeFamily G) :
    familyWeight G W σ = ∏ r, treeWeight W (σ r) := by
  let f (r : Fin N) (e : Fin N × Fin N) := if (σ r).usesEdge e then W e.1 e.2 else 1
  have ht (r : Fin N) : treeWeight W (σ r) = ∏ e, f r e := by
    have he : Finset.univ.erase r = Finset.univ.filter (fun v => v ≠ r) := by ext; simp
    rw [Fintype.prod_prod_type, treeWeight, he, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v = r <;> simp [f, RootedTree.usesEdge, hv]
  simp_rw [ht]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  simp only [f, edgeMultiset, ← Finset.prod_filter, Finset.prod_const]

theorem familyWeight_eq_of_edgeMultiset_eq (W : Fin N → Fin N → ℝ) {σ τ : TreeFamily G}
    (h : edgeMultiset σ = edgeMultiset τ) : familyWeight G W σ = familyWeight G W τ := by
  simp only [familyWeight, h]

variable [DecidableRel G] (W : Fin N → Fin N → ℝ)

theorem sum_familyWeight : ∑ σ, familyWeight G W σ = ∏ r, treeSum G W r := by
  simp_rw [familyWeight_eq_prod_treeSum]
  exact (Fintype.prod_sum fun _ T => treeWeight W T).symm

def familyProb (σ : TreeFamily G) : ℝ :=
  familyWeight G W σ / ∏ r, treeSum G W r

theorem familyProb_eq_of_edgeMultiset_eq {σ τ : TreeFamily G}
    (h : edgeMultiset σ = edgeMultiset τ) : familyProb G W σ = familyProb G W τ := by
  rw [familyProb, familyProb, familyWeight_eq_of_edgeMultiset_eq G W h]

theorem sum_familyProb (hZ : ∀ r, 0 < treeSum G W r) : ∑ σ, familyProb G W σ = 1 := by
  unfold familyProb
  rw [← Finset.sum_div, sum_familyWeight]
  exact div_self (Finset.prod_pos (fun i _ => hZ i)).ne'

theorem familyProb_nonneg (hW : ∀ u v, G u v → 0 < W u v) (σ : TreeFamily G) :
    0 ≤ familyProb G W σ := by
  have ht (r : Fin N) (T : RootedTree G r) : 0 ≤ treeWeight W T :=
    Finset.prod_nonneg fun _ hv => (hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1)).le
  rw [familyProb, familyWeight_eq_prod_treeSum]
  exact div_nonneg (Finset.prod_nonneg fun r _ => ht r _)
    (Finset.prod_nonneg fun r _ => Finset.sum_nonneg fun T _ => ht r T)

theorem treeSum_pos (hW : ∀ u v, G u v → 0 < W u v) (hG : Nonempty (TreeFamily G))
    (r : Fin N) : 0 < treeSum G W r := by
  obtain ⟨σ⟩ := hG
  exact Finset.sum_pos (fun T _ =>
    Finset.prod_pos fun _ hv => hW _ _ (T.valid_edge _ (Finset.mem_erase.mp hv).1))
    ⟨σ r, Finset.mem_univ _⟩

/-- Insert a single score factor at the distinguished root in the product of tree sums. -/
theorem F_vec_eq_sum_familyProb (hZ : ∀ r, 0 < treeSum G W r)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    F_vec G W d r = ∑ σ, familyProb G W σ * G_factor d σ r := by
  let f (k : Fin N) (T : RootedTree G k) : ℝ :=
    (treeWeight W T / treeSum G W k) *
      (if k = r then ∑ e, (if T.usesEdge e then (1 : ℝ) else 0) * d e else 1)
  have hsum (k : Fin N) : (∑ T, f k T) = if k = r then F_vec G W d r else 1 := by
    by_cases hk : k = r
    · subst k
      simp only [f, ite_true, div_mul_eq_mul_div, ← Finset.sum_div, F_vec_eq_avg_G]
    · simp only [f, ite_eq_right hk, mul_one, ← Finset.sum_div]
      exact div_self (hZ k).ne'
  have hprod (σ : TreeFamily G) : ∏ k, f k (σ k) = familyProb G W σ * G_factor d σ r := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      familyProb, familyWeight_eq_prod_treeSum, Finset.prod_div_distrib, G_factor, M_mat]
  simpa only [hsum, hprod, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using Fintype.prod_sum f

def classOf (m : Fin N × Fin N → ℕ) : Finset (TreeFamily G) :=
  Finset.univ.filter fun σ => edgeMultiset σ = m

@[simp] theorem mem_classOf {m : Fin N × Fin N → ℕ} {σ : TreeFamily G} :
    σ ∈ classOf G m ↔ edgeMultiset σ = m := by simp [classOf]

/-- Only occupied classes occur in the mixture. -/
def classes : Finset (Fin N × Fin N → ℕ) :=
  (Finset.univ : Finset (TreeFamily G)).image edgeMultiset

theorem sum_classes (f : TreeFamily G → ℝ) :
    ∑ m ∈ classes G, ∑ σ ∈ classOf G m, f σ = ∑ σ, f σ :=
  Finset.sum_fiberwise_of_maps_to (fun _ h => Finset.mem_image_of_mem edgeMultiset h) f

def classMass (m : Fin N × Fin N → ℕ) : ℝ := ∑ σ ∈ classOf G m, familyProb G W σ

def classAvg (m : Fin N × Fin N → ℕ) (d : Fin N × Fin N → ℝ) (r : Fin N) : ℝ :=
  (∑ σ ∈ classOf G m, G_factor d σ r) / (classOf G m).card

theorem classMass_nonneg (hW : ∀ u v, G u v → 0 < W u v) (m : Fin N × Fin N → ℕ) :
    0 ≤ classMass G W m := Finset.sum_nonneg fun σ _ => familyProb_nonneg G W hW σ

theorem sum_classMass (hZ : ∀ r, 0 < treeSum G W r) :
    ∑ m ∈ classes G, classMass G W m = 1 :=
  (sum_classes G (familyProb G W)).trans (sum_familyProb G W hZ)

theorem classMass_eq (σ : TreeFamily G) :
    classMass G W (edgeMultiset σ) =
      (classOf G (edgeMultiset σ)).card * familyProb G W σ := by
  unfold classMass
  rw [Finset.sum_congr rfl (fun τ hτ =>
    familyProb_eq_of_edgeMultiset_eq G W ((mem_classOf G).mp hτ)), Finset.sum_const, nsmul_eq_mul]

/-- Proposition 1, grouped by the fibers of the multiset map. -/
theorem F_vec_eq_sum_classMass (hZ : ∀ r, 0 < treeSum G W r)
    (d : Fin N × Fin N → ℝ) (r : Fin N) :
    F_vec G W d r = ∑ m ∈ classes G, classMass G W m * classAvg G m d r := by
  rw [F_vec_eq_sum_familyProb G W hZ, ← sum_classes G]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
  have hc : (↑(classOf G (edgeMultiset σ)).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨σ, (mem_classOf G).mpr rfl⟩).ne'
  rw [classMass_eq, classAvg, mul_comm _ (familyProb G W σ), mul_assoc,
    mul_div_cancel₀ _ hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ hτ => congrArg (· * G_factor d τ r)
    (familyProb_eq_of_edgeMultiset_eq G W ((mem_classOf G).mp hτ))

end

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

variable {N : ℕ} {G : Fin N → Fin N → Prop}

def swapFamily (σ τ : TreeFamily G) (s : Fin N) : TreeFamily G :=
  Function.update σ s (τ s)

def incidence {s : Fin N} (T : RootedTree G s) (e : Fin N × Fin N) : ℕ :=
  if T.usesEdge e then 1 else 0

theorem edgeMultiset_update (σ : TreeFamily G) (s : Fin N) (T : RootedTree G s)
    (e : Fin N × Fin N) :
    edgeMultiset (Function.update σ s T) e + incidence (σ s) e =
      edgeMultiset σ e + incidence T e := by
  have splitRoot (τ : TreeFamily G) :
      edgeMultiset τ e = incidence (τ s) e +
        ∑ i ∈ Finset.univ.erase s, incidence (τ i) e := by
    rw [Finset.add_sum_erase _ (fun i => incidence (τ i) e) (Finset.mem_univ s),
      edgeMultiset, Finset.card_filter]
    rfl
  have he : (∑ i ∈ Finset.univ.erase s, incidence (Function.update σ s T i) e) =
      ∑ i ∈ Finset.univ.erase s, incidence (σ i) e :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [splitRoot, splitRoot σ, he, Function.update_self]
  omega

theorem edgeMultiset_swapFamily_ne {σ τ : TreeFamily G} {s : Fin N} (hs : σ s ≠ τ s) :
    edgeMultiset (swapFamily σ τ s) ≠ edgeMultiset σ := by
  intro h
  apply hs
  apply RootedTree.ext
  funext v
  by_cases hv : v = s
  · subst v
    rw [(σ s).root_fixed, (τ s).root_fixed]
  have he := edgeMultiset_update σ s (τ s) (v, (τ s).parent v)
  rw [← show swapFamily σ τ s = Function.update σ s (τ s) from rfl, h] at he
  simpa [incidence, RootedTree.usesEdge, hv] using Nat.add_left_cancel he

variable (G) [DecidableRel G]

/-- Both endpoints are family multisets different from the original multiset. -/
theorem exists_swap_midpoint (m : Fin N × Fin N → ℕ) (h : 2 ≤ (classOf G m).card) :
    ∃ α β : TreeFamily G, edgeMultiset α ≠ m ∧ edgeMultiset β ≠ m ∧
      ∀ e, edgeMultiset α e + edgeMultiset β e = m e + m e := by
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.mp h
  rw [mem_classOf] at hσ hτ
  obtain ⟨s, hs⟩ : ∃ s, σ s ≠ τ s := by
    exact not_forall.mp fun he => hne (funext he)
  refine ⟨swapFamily σ τ s, swapFamily τ σ s,
    fun he => edgeMultiset_swapFamily_ne hs (he.trans hσ.symm),
    fun he => edgeMultiset_swapFamily_ne hs.symm (he.trans hτ.symm), ?_⟩
  intro e
  have ha := edgeMultiset_update σ s (τ s) e
  have hb := edgeMultiset_update τ s (σ s) e
  rw [hσ] at ha
  rw [hτ] at hb
  unfold swapFamily
  omega

noncomputable def realMultiset (m : Fin N × Fin N → ℕ) (e : Fin N × Fin N) : ℝ := m e

/-- Proposition 2 in the convex-geometric sense. -/
theorem not_mem_extremePoints_of_class_card_ge_two (m : Fin N × Fin N → ℕ)
    (h : 2 ≤ (classOf G m).card) :
    realMultiset m ∉ (convexHull ℝ
      (Set.range fun σ : TreeFamily G => realMultiset (edgeMultiset σ))).extremePoints ℝ := by
  obtain ⟨α, β, ha, _, he⟩ := exists_swap_midpoint G m h
  intro hv
  have hm : realMultiset m ∈ openSegment ℝ (realMultiset (edgeMultiset α))
      (realMultiset (edgeMultiset β)) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext e
    have hc : (edgeMultiset α e : ℝ) + edgeMultiset β e = (m e : ℝ) + m e := by
      exact_mod_cast he e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realMultiset]
    linarith
  have heq := hv.2 (subset_convexHull ℝ _ ⟨α, rfl⟩) (subset_convexHull ℝ _ ⟨β, rfl⟩) hm
  exact ha (funext fun e => Nat.cast_injective (R := ℝ) (congrFun heq e))

noncomputable def score (ℓ : Fin N × Fin N → ℝ) (m : Fin N × Fin N → ℕ) : ℝ :=
  ∑ e, ℓ e * m e

/-- Proposition 2 in the strict supporting-functional formulation. -/
theorem not_isVertex_of_class_card_ge_two (m : Fin N × Fin N → ℕ)
    (h : 2 ≤ (classOf G m).card) :
    ¬ ∃ ℓ : Fin N × Fin N → ℝ, ∀ σ : TreeFamily G,
      edgeMultiset σ ≠ m → score ℓ (edgeMultiset σ) < score ℓ m := by
  obtain ⟨α, β, ha, hb, he⟩ := exists_swap_midpoint G m h
  rintro ⟨ℓ, hℓ⟩
  have heq : score ℓ (edgeMultiset α) + score ℓ (edgeMultiset β) = score ℓ m + score ℓ m := by
    unfold score
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, he]
  exact (add_lt_add (hℓ α ha) (hℓ β hb)).ne heq

theorem unique_of_exposed_class (σ : TreeFamily G) (ℓ : Fin N × Fin N → ℝ)
    (h : ∀ τ : TreeFamily G, edgeMultiset τ ≠ edgeMultiset σ →
      score ℓ (edgeMultiset τ) < score ℓ (edgeMultiset σ)) : IsUniquelyConstructable G σ := by
  intro τ he
  by_contra hne
  exact not_isVertex_of_class_card_ge_two G _ (Finset.one_lt_card.mpr
    ⟨τ, (mem_classOf G).mpr he, σ, (mem_classOf G).mpr rfl, hne⟩) ⟨ℓ, h⟩

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel
