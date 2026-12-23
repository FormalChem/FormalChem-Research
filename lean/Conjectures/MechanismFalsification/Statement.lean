import Conjectures.MechanismFalsification.Defs
import Conjectures.MechanismFalsification.Transport
import Conjectures.MechanismFalsification.FrumkinCurvature
import Conjectures.MechanismFalsification.FrumkinEnvelope
import Conjectures.MechanismFalsification.ReactantOrders
import Conjectures.MechanismFalsification.Selectivity
import Conjectures.MechanismFalsification.TreeResponse
import Conjectures.MechanismFalsification.CTMCTreeBridge

/-!
# Mechanism Falsification from Macroscopic Electrocatalytic Curves — Unified Entry

This barrel module re-exports all eight Lean 4.36 formalization modules for the
parameter-free experimental mechanism falsification framework:

* `Conjectures.MechanismFalsification.Defs` — Reversible multi-reactant unicyclic
  kinetics (`ReactantCycleParams`), boundary-layer log-concentration map, and
  directional second derivatives (`hessianQuad`).
* `Conjectures.MechanismFalsification.Transport` — Theorem A: joint concavity of
  `log(fluxAt)` (`unicyclic_logFlux_jointlyConcave`), smooth `hF2`-free coupled
  boundary-layer curvature No-Go (`unicyclic_coupled_curvature_nonpos_of_smooth`,
  `unicyclic_coupled_curvature_identity_of_smooth`, `kl_curvature_nonpos`,
  `const_order_transport_curvature_nonpos`), abstract signed reactant/product
  boundary-layer curvature nonpositivity (`product_accumulation_curvature_nonpos`),
  and uncompensated ohmic-drop conservatism (`ohmic_curvature_identity`,
  `ohmic_positive_curvature_implies_kinetic_positive`).
* `Conjectures.MechanismFalsification.FrumkinCurvature` — Theorem B: repulsive
  Frumkin No-Go (`frumkin_repulsive_curvature_neg`), exact quasi-equilibrium
  and two-step attractive positive-curvature thresholds including end-to-end
  implicit-function `deriv` verification (`frumkin_qe_threshold_iff`,
  `frumkin_twostep_threshold_iff`, `deriv2_log_twoStepFlux_eq_twoStepCurvature`,
  `frumkin_twostep_threshold_iff_deriv`,
  `frumkin_twostep_no_positive_curvature_of_eq_deriv`),
  and peak-curvature cubic lower bound on `|g|` (`frumkin_gamma_lower_bound_of_peak`).
* `Conjectures.MechanismFalsification.FrumkinEnvelope` — Theorem B3: exact maximum
  on the open coverage interval (`frumkinMmax_isGreatest`) and endpoint behavior.
  This entry proves unique inversion for every positive peak (`frumkinMmax_existsUnique`).
* `Conjectures.MechanismFalsification.ReactantOrders` — Theorem C1: RDS-free
  reaction-order–transfer-coefficient cone coupling (`unicyclic_order_alpha_coupling`).
* `Conjectures.MechanismFalsification.Selectivity` — Theorem C2: parallel-path
  selectivity slope box for both unit-electron (`selectivity_slope_box_bound`)
  and general nonnegative step electron counts `n_i ≥ 0`
  (`alphaApp_envelope_general`, `selectivity_slope_box_bound_general`,
  `selectivity_slope_box_bound_general_unit`), plus explicit positive-curvature
  escape (`parallel_paths_escape_unicyclic_nogo`).
* `Conjectures.MechanismFalsification.TreeResponse` — Theorem C3: linear-network
  spanning-tree flux box (`F_vec_mem_tree_box`), ray derivative variance identity and
  Popoviciu bound (`F_vec_ray_hasDerivAt_var`, `F_vec_ray_deriv_le_popoviciu`), and
  all-`N` dominant-family limit bridge (`dominant_family_limit_bridge`).
* `Conjectures.MechanismFalsification.CTMCTreeBridge` — Theorem C3 for the
  stationary master equation (`markovChainTree`, `stationary_response`,
  `singleEdge_source_antitone`, `rayScore_bounds`, `rayScore_dominant_limit`).
  This entry excludes models with an out-of-box response (`c3_excludes_response`).
-/

namespace Conjectures.MechanismFalsification.FrumkinCurvature

open Set Filter
open scoped Topology

/-- The exact B3 equation has a unique solution on the stable physical branch. -/
theorem frumkinMmax_existsUnique {m : ℝ} (hm : 0 < m) :
    ∃! Γ : ℝ, Γ ∈ Ioo 1 4 ∧ frumkinMmax Γ = m := by
  have h4 : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), Γ < 4 := self_mem_nhdsWithin
  have h1 : ∀ᶠ Γ in 𝓝[<] (4 : ℝ), 1 < Γ := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨b, hb, hbl, hbu⟩ :=
    ((frumkinMmax_tendsto_atTop.eventually (eventually_gt_atTop m)).and (h1.and h4)).exists
  have hc : ContinuousOn frumkinMmax (Icc 1 b) :=
    frumkinMmax_continuousOn.mono fun _ h => ⟨h.1, h.2.trans_lt hbu⟩
  obtain ⟨Γ, hΓ, he⟩ := intermediate_value_Ioo hbl.le hc
    (show m ∈ Ioo (frumkinMmax 1) (frumkinMmax b) from ⟨frumkinMmax_one ▸ hm, hb⟩)
  have hg : Γ ∈ Ioo 1 4 := ⟨hΓ.1, hΓ.2.trans hbu⟩
  exact ⟨Γ, ⟨hg, he⟩, fun _ h => frumkinMmax_strictMonoOn.injOn h.1 hg (h.2.trans he.symm)⟩

end Conjectures.MechanismFalsification.FrumkinCurvature

namespace Conjectures.MechanismFalsification.CTMCTreeBridge

open scoped Topology

/-- No positive rate family on the given graph can reproduce a law and a
logarithmic slope outside its C3 box at the prescribed edge sensitivities. -/
theorem c3_excludes_response {N : ℕ} [NeZero N] {G : Fin N → Fin N → Prop}
    [DecidableRel G] (hc : ∀ i j, Relation.ReflTransGen G i j)
    {q : Fin N → ℝ} {d : Fin N × Fin N → ℝ} {r : Fin N} {slope : ℝ}
    (hout : slope ∉ responseBox hc q d r) :
    ¬ ∃ (K : ℝ → Fin N → Fin N → ℝ) (p : ℝ → Fin N → ℝ) (x : ℝ),
      (∀ i j, G i j → 0 < K x i j) ∧
      (∀ i j, G i j → HasDerivAt (fun t => K t i j) (K x i j * d (i,j)) x) ∧
      (∀ᶠ t in 𝓝 x, IsStationary G (K t) (p t)) ∧
      p x = q ∧ HasDerivAt (fun t => Real.log (p t r)) slope x := by
  rintro ⟨K, p, x, hw, hd, hp, rfl, hs⟩
  exact hout (hs.deriv ▸ (stationary_response hc hw hd hp r).2)

end Conjectures.MechanismFalsification.CTMCTreeBridge
