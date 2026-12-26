module

public import FormalChemResearch.FancherHorowitz.Hierarchy

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Chemlib.Foundations.MatrixTree
open scoped Classical

variable {V E : Type} (G : Graph V E) [Fintype V] [Fintype E]

def rescale (τ : V → ℝ) (W : E → ℝ) (e : E) := τ (G.tail e) * W e

omit [Fintype E] in
theorem rescale_mass (hl : ∀ e, G.tail e ≠ G.head e) (τ : V → ℝ) (W : E → ℝ)
    {r : V} {T : Finset E} (ht : Tree G r T) :
    massOf (rescale G τ W) T = (∏ a ∈ univ.erase r, τ a) * massOf W T := by
  unfold massOf rescale
  rw [prod_mul_distrib]
  congr 1
  apply prod_bij (fun e _ => G.tail e)
  · intro e he
    exact mem_erase.mpr ⟨fun h => (tree_rows G hl ht _).1 e he h rfl, mem_univ _⟩
  · intro e he f hf h
    exact (tree_rows G hl ht _).2 e he h f hf rfl
  · intro a ha
    obtain ⟨e, he, h, _⟩ := ht.1 {a} (Set.singleton_nonempty _) (mem_erase.mp ha).1.symm
    exact ⟨e, he, h⟩
  exact fun _ _ => rfl

theorem rescale_treeSum (hl : ∀ e, G.tail e ≠ G.head e) (τ : V → ℝ)
    (W : E → ℝ) (r : V) :
    treeSum G (rescale G τ W) r = (∏ a ∈ univ.erase r, τ a) * treeSum G W r := by
  unfold treeSum
  rw [mul_sum]
  exact sum_congr rfl fun _ h => rescale_mass G hl τ W (mem_filter.mp h).2

theorem exit_invariance (hl : ∀ e, G.tail e ≠ G.head e) (τ : V → ℝ)
    (ht : ∀ a, 0 < τ a) (W : E → ℝ) :
    marginal G (rescale G τ W) = marginal G W := by
  ext r e
  unfold marginal
  rw [rescale_treeSum G hl]
  have h : (∏ a ∈ univ.erase r, τ a) ≠ 0 := (prod_pos fun i _ => ht i).ne'
  conv_rhs => rw [← mul_div_mul_left _ _ h, mul_sum]
  congr 1
  apply sum_congr rfl
  intro T hT
  rw [rescale_mass G hl τ W (mem_filter.mp hT).2, mul_assoc]

theorem flux_gauge (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W : E → ℝ) (hp : ∀ e, 0 < W e) :
    marginal G (flux G W) = marginal G W ∧ Circulation G (flux G W) ∧
      ∀ r, treeSum G (flux G W) r = ∏ a, treeSum G W a := by
  refine ⟨exit_invariance G hl _ (treeSum_pos G hs W hp) W, tree_flux G hs hl W hp, ?_⟩
  intro r
  exact (rescale_treeSum G hl (treeSum G W) W r).trans
    (prod_erase_mul _ _ (mem_univ r))

end FormalChemResearch.FancherHorowitz
