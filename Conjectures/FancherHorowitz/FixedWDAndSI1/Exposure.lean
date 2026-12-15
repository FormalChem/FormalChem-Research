import Conjectures.FancherHorowitz.FixedWDAndSI1.BoundaryLimits
import Conjectures.FancherHorowitz.CactusClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Strict maximization over the product of root classes is equivalent to
strict maximization in each coordinate, with the very same normal. -/

namespace FancherHorowitz.FixedWDAndSI1

noncomputable section

variable {N : ℕ} {G : Fin N → Fin N → Prop} (ℓ : Fin N × Fin N → ℝ)

def treeScore {r : Fin N} (T : RootedTree G r) : ℝ :=
  ∑ v ∈ Finset.univ.erase r, ℓ (v, T.parent v)

theorem exp_treeScore {r : Fin N} (T : RootedTree G r) :
    Real.exp (treeScore ℓ T) = treeWeight (fun u v => Real.exp (ℓ (u,v))) T :=
  Real.exp_sum _ _

theorem score_eq_sum_treeScore (σ : TreeFamily G) :
    score ℓ (edgeMultiset σ) = ∑ r, treeScore ℓ (σ r) := by
  apply Real.exp_injective
  rw [Real.exp_sum]
  simp_rw [exp_treeScore]
  simpa only [one_mul, familyWeight_eq_prod_treeSum] using (familyWeight_exp G ℓ 1 σ).symm

theorem strict_family_iff_per_root (σ : TreeFamily G) :
    (∀ τ : TreeFamily G, τ ≠ σ → score ℓ (edgeMultiset τ) < score ℓ (edgeMultiset σ)) ↔
      ∀ r (T : RootedTree G r), T ≠ σ r → treeScore ℓ T < treeScore ℓ (σ r) := by
  simp_rw [score_eq_sum_treeScore]
  constructor
  · intro h r T hT
    let τ := Function.update σ r T
    have hr : τ r = T := Function.update_self _ _ _
    have hne : τ ≠ σ := fun he => hT (hr.symm.trans (congrFun he r))
    have ht := h τ hne
    have he : (∑ k ∈ Finset.univ.erase r, treeScore ℓ (τ k)) =
        ∑ k ∈ Finset.univ.erase r, treeScore ℓ (σ k) := by
      exact Finset.sum_congr rfl fun k hk => congrArg (treeScore ℓ)
        (Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _)
    rw [← Finset.add_sum_erase _ (fun k => treeScore ℓ (τ k)) (Finset.mem_univ r),
      ← Finset.add_sum_erase _ (fun k => treeScore ℓ (σ k)) (Finset.mem_univ r), he, hr] at ht
    exact lt_of_add_lt_add_right ht
  · intro h τ hne
    obtain ⟨r, hr⟩ : ∃ r, τ r ≠ σ r := not_forall.mp fun he => hne (funext he)
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨r, Finset.mem_univ _, h r _ hr⟩
    by_cases hk : τ k = σ k
    · exact le_of_eq (congrArg (treeScore ℓ) hk)
    · exact (h k _ hk).le

/-- The existing positive-rate definition is equivalent to exposure even if
the comparison only excludes other multisets. Proposition 2 removes ties. -/
theorem isDominant_iff_exposed [DecidableRel G] (σ : TreeFamily G) :
    IsDominant G σ ↔ ∃ l : Fin N × Fin N → ℝ, ∀ τ : TreeFamily G,
      edgeMultiset τ ≠ edgeMultiset σ → score l (edgeMultiset τ) < score l (edgeMultiset σ) := by
  constructor
  · rintro ⟨W, hw, hmax⟩
    let l (e : Fin N × Fin N) := Real.log (W e.1 e.2)
    have he {r} (T : RootedTree G r) : Real.exp (treeScore l T) = treeWeight W T := by
      rw [exp_treeScore]
      exact Finset.prod_congr rfl fun v hv =>
        Real.exp_log (hw _ _ (T.valid_edge v (Finset.mem_erase.mp hv).1))
    have hr (r) (T : RootedTree G r) (ht : T ≠ σ r) : treeScore l T < treeScore l (σ r) := by
      rw [← Real.exp_lt_exp, he, he]
      exact hmax r T ht
    exact ⟨l, fun τ hn => (strict_family_iff_per_root l σ).mpr hr τ
      (fun h => hn (congrArg edgeMultiset h))⟩
  · rintro ⟨l, hl⟩
    have hu := unique_of_exposed_class G σ l hl
    have hr := (strict_family_iff_per_root l σ).mp fun τ hn => hl τ fun he => hn (hu τ he)
    refine ⟨fun u v => Real.exp (l (u,v)), fun _ _ _ => Real.exp_pos _, fun r T ht => ?_⟩
    rw [← exp_treeScore, ← exp_treeScore, Real.exp_lt_exp]
    exact hr r T ht

end

end FancherHorowitz.FixedWDAndSI1
