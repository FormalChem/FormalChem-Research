module

public import FormalChemResearch.FancherHorowitz.ClassCenter
public import FormalChemResearch.FancherHorowitz.Uncentered
public import FormalChemResearch.FancherHorowitz.Cactus
public import FormalChemResearch.FancherHorowitz.WidthResponse
public import FormalChemResearch.FancherHorowitz.CycleRay
public import FormalChemResearch.FancherHorowitz.Relay
public import FormalChemResearch.FancherHorowitz.Monochrome
public import FormalChemResearch.FancherHorowitz.Multigraph
public import FormalChemResearch.FancherHorowitz.Benchmarks
public import FormalChemResearch.FancherHorowitz.SingleSource
public import FormalChemResearch.FancherHorowitz.FiveState
public import FormalChemResearch.FancherHorowitz.Interfaces
public import FormalChemResearch.FancherHorowitz.ArcMixture
public import FormalChemResearch.FancherHorowitz.BoundedHead
public import FormalChemResearch.FancherHorowitz.Gauge
public import FormalChemResearch.FancherHorowitz.Gray
public import FormalChemResearch.FancherHorowitz.Multilevel
public import FormalChemResearch.FancherHorowitz.Permutation
public import FormalChemResearch.FancherHorowitz.Witness
public import FormalChemResearch.FancherHorowitz.Certificates.Assembly
public import FormalChemResearch.FancherHorowitz.Certificates.Chamber
public import FormalChemResearch.FancherHorowitz.Certificates.Exposure

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Chemlib.Foundations.MatrixTree

variable {V E : Type} [Fintype V] [Nonempty V] [Fintype E] (G : Graph V E)
open scoped Classical

theorem fixed_iff_eq8 (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) :
    FixedC G W d ↔ ∀ Q, ∃ F : Family G,
      observable (law G W) Q (center (law G W) (response G W d)) ≤
      observable (law G W) Q (center (law G W) (factors F.val d)) :=
  conjectureC_iff_eq8 _ _ _ (stationary G hs hl W hp).1

theorem cycle_aligned_bound (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (v b : V → ℝ) (d : E → ℝ) (hd : Aligned G v (d - b ∘ G.tail)) :
    GlobalAdjoint G v d :=
  (global_iff_mixed G hs hl v d).mpr (multilevel G hs hl v b d hd)

theorem sparse_obstruction (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (h : ¬ FixedC G W d) :
    ∃ v p, Circulation G p ∧ Independent G v p ∧
      (support p).card ≤ 2 * Fintype.card V - 2 ∧
      ∀ F : Family G, energy G p v d F.val < 0 := by
  rw [fixed_iff_adjoint G hs hl W d hp] at h
  push Not at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨p, hq, _, hi, hn, _, he⟩ :=
    sparse_reduction G v d _ (tree_flux G hs hl W hp)
  refine ⟨v, p, hq, hi, hn, fun F => (he (factors F.val d)).trans_lt ?_⟩
  exact lt_of_not_ge fun h' => (not_le.mpr (hv F)) ((adjoint_gap G hs hl W d hp v _).mpr h')

end FormalChemResearch.FancherHorowitz

namespace FormalChemResearch.FancherHorowitz
open Chemlib.Foundations.MatrixTree
open scoped Classical

theorem eq8_le_five {n : ℕ} [NeZero n] {E : Type} [Fintype E] (G : Graph (Fin n) E)
    (hn : n ≤ 5) (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (Q : Fin n → ℝ) :
    ∃ F : Family G, observable (law G W) Q (center (law G W) (response G W d)) ≤
      observable (law G W) Q (center (law G W) (factors F.val d)) :=
  (fixed_iff_eq8 G hs hl W d hp).mp (conjectureC_le_five G hn hs hl W d hp) Q

end FormalChemResearch.FancherHorowitz

namespace FormalChemResearch.FancherHorowitz
open Chemlib.Foundations.MatrixTree
open scoped Classical

/-- On a multigraph, cyclic exchanges detect all ambiguity after excluding
the simultaneous use of two different channels with the same endpoints. -/
theorem channel_si1 {V E : Type} [Fintype V] (G : Graph V E)
    (hl : ∀ e, G.tail e ≠ G.head e) (F : V → Finset E) (P : V → V → V)
    (ht : ∀ r, Tree G r (F r)) (hd : ∀ r, Describes G r (F r) (P r)) :
    UniqueFamily G F ↔
      (∀ ⦃e f⦄, e ∈ channels F → f ∈ channels F →
        G.tail e = G.tail f → G.head e = G.head f → e = f) ∧ Exchange.SwapFree P := by
  constructor
  · intro h
    exact ⟨fun _ _ he hf => no_parallel G h hd he hf,unique_swap_free G h hd⟩
  rintro ⟨hs,hc⟩
  have hr : Exchange.RootedRows P := fun r => (rooted_iff G (hd r)).mp (ht r)
  obtain ⟨L,hL⟩ := (Exchange.csf_induction hr hc).1
  exact dominant_unique G F (channel_dominance G hl ht (fun he hf => hs he hf) hd hL)

theorem eq8_noK4Minor {n : ℕ} [NeZero n] {E : Type} [Fintype E]
    (G : Graph (Fin n) E) (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (hm : FiniteGraph.NoK4Minor (FiniteGraph.underlyingUndir (Arc G)))
    (W d : E → ℝ) (hp : ∀ e, 0 < W e) (Q : Fin n → ℝ) :
    ∃ F : Family G, observable (law G W) Q (center (law G W) (response G W d)) ≤
      observable (law G W) Q (center (law G W) (factors F.val d)) := by
  obtain ⟨_,_,_,_,_,hc⟩ := multigraph_threshold G hs hl (.inr hm) W hp
  exact (fixed_iff_eq8 G hs hl W d hp).mp (hc d) Q

end FormalChemResearch.FancherHorowitz
