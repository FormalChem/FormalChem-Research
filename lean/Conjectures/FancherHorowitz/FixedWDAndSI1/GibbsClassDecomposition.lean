import Conjectures.FancherHorowitz.GeneralTheorems
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! The product law on rooted trees and its pushforward to edge multisets. -/

namespace FancherHorowitz.FixedWDAndSI1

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

end FancherHorowitz.FixedWDAndSI1
