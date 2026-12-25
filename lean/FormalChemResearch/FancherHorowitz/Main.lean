module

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
