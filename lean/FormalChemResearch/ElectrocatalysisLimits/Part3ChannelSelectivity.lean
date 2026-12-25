/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: local detailed balance for a single elementary step of a unicyclic mechanism.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part3Selectivity
public import Chemlib.Kinetics.ReversibleClass

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Kinetics Chemlib.Kinetics.ReversibleInterface
open FormalChemResearch.ElectrocatalysisLimits

noncomputable section

variable {m : ℕ} [NeZero m]

/-- A selected elementary step, with overpotential as the state variable. -/
structure Step (m : ℕ) [NeZero m] where
  params : UnicyclicECatParams m
  index : Fin m

local instance : ReversibleInterface (Step m) ℝ where
  domain _ := Set.univ
  fwd s η := s.params.kFwd η s.index
  rev s η := s.params.kRev η s.index
  affinity s η := s.params.n s.index * s.params.f * η - s.params.β * s.params.dG0 s.index
  fwd_pos s η _ := s.params.kFwd_pos η s.index
  rev_pos s η _ := s.params.kRev_pos η s.index
  ratio s η _ := by
    rw [← inv_div, s.params.kRev_div_kFwd, ← Real.exp_neg, neg_sub]

variable (p : UnicyclicECatParams m) (i : Fin m)

/-- The forward/reverse selectivity slope identifies the signed electron factor,
independently of the barrier and transfer coefficient. -/
theorem log_rate_ratio_slope (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.kFwd t i / p.kRev t i)) (p.n i * p.f) η := by
  have h : (fun t => Real.log (p.kFwd t i / p.kRev t i)) =
      fun t => p.n i * p.f * t - p.β * p.dG0 i :=
    funext fun t => affinity_eq_log_ratio (Step.mk p i) t (Set.mem_univ t)
  rw [h]
  simpa using ((hasDerivAt_id' η).const_mul (p.n i * p.f)).sub_const (p.β * p.dG0 i)

/-- Any fitted pair of logarithmic rate slopes must have this difference.
A violation excludes the proposed elementary step even with unknown barriers. -/
theorem fitted_slope_constraint {η aF aR : ℝ}
    (hf : HasDerivAt (fun t => p.kFwd t i) (p.kFwd η i * aF) η)
    (hr : HasDerivAt (fun t => p.kRev t i) (p.kRev η i * aR) η) :
    aF - aR = p.n i * p.f :=
  (hasDerivAt_log_ratio_eq hf hr (p.kFwd_pos η i) (p.kRev_pos η i)).unique
    (log_rate_ratio_slope p i η)

/-- At equal forward and reverse rates, the derivative of the rate difference
is the common rate times the measured log-selectivity slope. -/
theorem rate_difference_response {η : ℝ} (heq : p.kFwd η i = p.kRev η i) :
    HasDerivAt (fun t => p.kFwd t i - p.kRev t i)
      (p.kRev η i * deriv (fun t => Real.log (p.kFwd t i / p.kRev t i)) η) η := by
  rw [(log_rate_ratio_slope p i η).deriv]
  let s := Step.mk p i
  have hz : affinity s η = 0 :=
    (netFlux_eq_zero_iff s η (Set.mem_univ η)).mp (sub_eq_zero.mpr heq)
  have hr : DifferentiableAt ℝ (fun t => p.kRev t i) η := by
    unfold UnicyclicECatParams.kRev Chemlib.Electrochemistry.bvReverse
    fun_prop
  have ha : HasDerivAt (affinity s) (p.n i * p.f) η := by
    change HasDerivAt (fun t => p.n i * p.f * t - p.β * p.dG0 i) _ _
    simpa using ((hasDerivAt_id' η).const_mul (p.n i * p.f)).sub_const (p.β * p.dG0 i)
  exact hasDerivAt_netFlux_at_eq s Filter.univ_mem hz hr.hasDerivAt ha

end

end FormalChemResearch.ElectrocatalysisLimits
