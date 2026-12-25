module

public import FormalChemResearch.FancherHorowitz.NativeHull
public import FormalChemResearch.FancherHorowitz.Threshold

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Chemlib.Foundations.MatrixTree FiniteGraph
open scoped Classical

variable {n : ℕ} {E : Type} [Fintype E] (G : Graph (Fin n) E)

set_option maxHeartbeats 1000000 in
/-- One probability measure, independent of the data and of the centering root. -/
theorem multigraph_threshold (hs : Strong G) (hl : ∀ e, G.tail e ≠ G.head e)
    (bound : n ≤ 4 ∨ NoK4Minor (underlyingUndir (FormalChemResearch.FancherHorowitz.Arc G)))
    (w : E → ℝ) (hp : ∀ e, 0 < w e) :
    ∃ θ : Family G → ℝ, (∀ F, 0 ≤ θ F) ∧ ∑ F, θ F = 1 ∧
      RatesA G w θ ∧ (∀ z, RatesB G w θ z) ∧ ∀ d, FixedC G w d := by
  let M : Network n E := ⟨G,hl⟩
  have hc : ∀ a b, Relation.ReflTransGen M.underlying a b :=
    (strong_iff_reachable G).mp hs
  have hpos : ∀ a b, M.underlying a b → 0 < M.aggRate w a b :=
    fun _ _ h => Network.aggRate_pos hp h
  have hh : StrictHull M.underlying (M.aggRate w) := by
    rcases bound with hn | hm
    · exact (small_state_hulls hn M.underlying_loopless hc _ hpos).1
    exact conjectureADom_noK4Minor M.underlying_loopless hc hm _ hpos
  obtain ⟨θ,hn,ht,ha,hb⟩ := native_hull (multiConjectureADom_of_underlying M w hp hh)
  refine ⟨θ,hn,ht,ha,hb,ratesA_to_C G w θ hn ?_ ha⟩
  refine Eq.trans ?_ ht
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp

end FormalChemResearch.FancherHorowitz
