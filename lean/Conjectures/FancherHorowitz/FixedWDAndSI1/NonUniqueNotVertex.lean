import Conjectures.FancherHorowitz.FixedWDAndSI1.GibbsClassDecomposition
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.NormNum

/-! Swapping one root in both directions gives a two-point midpoint certificate. -/

namespace FancherHorowitz.FixedWDAndSI1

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

end FancherHorowitz.FixedWDAndSI1
