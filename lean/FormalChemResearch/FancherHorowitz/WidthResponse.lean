module

public import FormalChemResearch.FancherHorowitz.Width
public import FormalChemResearch.FancherHorowitz.MasterEquation
public import FormalChemResearch.FancherHorowitz.Multigraph

@[expose] public section
namespace FormalChemResearch.FancherHorowitz
open Chemlib.Foundations.MatrixTree FiniteGraph Matrix
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] (G : Graph (Fin n) E)
  (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
  (ht : HasTreewidthLeTwo (underlyingUndir (Arc G)))

include hs hl ht

theorem conjectures_treewidthLeTwo (w : E → ℝ) (hp : ∀ e, 0 < w e) :
    ∃ θ : Family G → ℝ, (∀ F, 0 ≤ θ F) ∧ ∑ F, θ F = 1 ∧
      RatesA G w θ ∧ (∀ z, RatesB G w θ z) ∧ ∀ d, FixedC G w d :=
  multigraph_threshold G hs hl (.inr (hasTreewidthLeTwo_underlyingUndir_iff.mp ht)) w hp

variable [NeZero n]
theorem observable_bound_treewidthLeTwo (w d : E → ℝ) (hp : ∀ e, 0 < w e) (Q : Fin n → ℝ) :
    let π := law G w
    ∃ L U : Family G, observable π Q (center π (factors L.val d)) ≤
      observable π Q (center π (response G w d)) ∧
      observable π Q (center π (response G w d)) ≤ observable π Q (center π (factors U.val d)) := by
  obtain ⟨_,_,_,_,_,hc⟩ := conjectures_treewidthLeTwo G hs hl ht w hp
  have h := (conjectureC_iff_eq8 _ _ _ (stationary G hs hl w hp).1).mp (hc d)
  obtain ⟨L,hL⟩ := h (-Q)
  obtain ⟨U,hU⟩ := h Q
  refine ⟨L,U,?_,hU⟩
  simpa [observable,dotProduct,mul_neg,neg_mul] using hL

theorem ctmc_observable_bound_treewidthLeTwo (K : ℝ → E → ℝ) (x : ℝ)
    (hp : ∀ e, 0 < K x e) (hk : ∀ e, DifferentiableAt ℝ (fun t => K t e) x) (Q : Fin n → ℝ) :
    let π := law G (K x)
    let y := fun i => deriv (fun t => Real.log (law G (K t) i)) x
    ∃ L U : Family G, observable π Q (center π (factors L.val (rateSlope K x))) ≤
      observable π Q y ∧ observable π Q y ≤ observable π Q (center π (factors U.val (rateSlope K x))) := by
  dsimp only
  rw [funext fun i => (ctmc_logResponse G hs hp hk i).deriv]
  exact observable_bound_treewidthLeTwo G hs hl ht _ _ hp Q
end FormalChemResearch.FancherHorowitz
