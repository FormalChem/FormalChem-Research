import Conjectures.MechanismFalsification.Defs
import Conjectures.MechanismFalsification.Transport
import Conjectures.MechanismFalsification.FrumkinCurvature
import Conjectures.MechanismFalsification.ReactantOrders
import Conjectures.MechanismFalsification.Selectivity
import Conjectures.MechanismFalsification.TreeResponse

/-!
# Mechanism Falsification from Macroscopic Electrocatalytic Curves — Unified Entry

This barrel module re-exports all six Lean 4.36 formalization modules for the
parameter-free experimental mechanism falsification framework:

* `Conjectures.MechanismFalsification.Defs` — Reversible multi-reactant unicyclic
  kinetics (`ReactantCycleParams`), boundary-layer log-concentration map, and
  directional second derivatives (`hessianQuad`).
* `Conjectures.MechanismFalsification.Transport` — Theorem A: joint concavity of
  `log(fluxAt)` (`unicyclic_logFlux_jointlyConcave`), coupled boundary-layer
  curvature No-Go (`coupled_curvature_identity`, `kl_curvature_nonpositive`,
  `powerLaw_transport_curvature_nonpositive`), and uncompensated ohmic-drop
  conservatism (`ohmic_curvature_identity`, `ohmic_positive_curvature_implies_kinetic_positive`).
* `Conjectures.MechanismFalsification.FrumkinCurvature` — Theorem B: repulsive
  Frumkin No-Go (`frumkin_repulsive_curvature_nonpositive`), exact quasi-equilibrium
  and two-step attractive positive-curvature thresholds (`frumkin_qe_threshold_iff`,
  `frumkin_twostep_threshold_iff`, `frumkin_twostep_no_positive_curvature_of_eq`),
  and peak-curvature cubic lower bound on `|g|` (`frumkin_gamma_lower_bound_of_peak`).
* `Conjectures.MechanismFalsification.ReactantOrders` — Theorem C1: RDS-free
  reaction-order–transfer-coefficient cone coupling (`unicyclic_order_alpha_coupling`).
* `Conjectures.MechanismFalsification.Selectivity` — Theorem C2: parallel-path
  selectivity slope box (`selectivity_slope_box_bound`) and explicit positive-curvature
  escape (`parallel_paths_escape_unicyclic_nogo`).
* `Conjectures.MechanismFalsification.TreeResponse` — Theorem C3: linear-network
  spanning-tree flux box (`F_vec_mem_tree_box`), ray derivative variance identity and
  Popoviciu bound (`F_vec_ray_hasDerivAt_var`, `F_vec_ray_deriv_le_popoviciu`), and
  all-`N` dominant-family limit bridge (`dominant_family_limit_bridge`).
-/
