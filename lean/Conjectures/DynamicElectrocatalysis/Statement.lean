/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Top-level theorem statement index for Dynamic / Pulsed Electrocatalysis.

This module re-exports the complete suite of dynamic-electrocatalysis main
theorems under `Conjectures.DynamicElectrocatalysis.Statement`, enabling
single-command native axiom verification and downstream registration. The
locked `Conjectures.ElectrocatalysisGlobalLimits` modules are untouched.
-/
import Conjectures.DynamicElectrocatalysis.SelectivityAndCapacitive

namespace Conjectures.DynamicElectrocatalysis.Statement

open Conjectures.DynamicElectrocatalysis
open scoped BigOperators

noncomputable section

/-! ## §1. Definitions and structures -/

export Conjectures.DynamicElectrocatalysis (PeriodicOccupation FinitePeriodOrbit
  BindingEnergyPulse sabatierG sabatierPrefactor electrolyzerEfficiency
  galvanicNetPower fastAplus fastAminus fastLimitFlux fastUEff fastPhi
  herFlux totalElectronFlux co2FaradaicEfficiency squareWaveAverage bepFwd bepRev
  twoStepKp twoStepKm)

/-! ## §2. Theorem U and Corollary 1 (pure-potential pulsing No-Go) -/

alias sign_propagation_lemma := Conjectures.DynamicElectrocatalysis.sign_propagation_lemma

alias universal_dynamic_envelope_bound := Conjectures.DynamicElectrocatalysis.universal_dynamic_envelope_bound

alias envelope_bound_of_periodicOccupation := Conjectures.DynamicElectrocatalysis.envelope_bound_of_periodicOccupation

alias finitePeriodOrbit_envelope_bound := Conjectures.DynamicElectrocatalysis.finitePeriodOrbit_envelope_bound

alias unicyclicNetFlux_smul := Conjectures.DynamicElectrocatalysis.unicyclicNetFlux_smul

alias pure_potential_pulsing_nogo := Conjectures.DynamicElectrocatalysis.pure_potential_pulsing_nogo

alias pure_potential_pulse_finiteOrbit_nogo := Conjectures.DynamicElectrocatalysis.pure_potential_pulse_finiteOrbit_nogo

alias pure_potential_pulsing_nogo_equal_alpha := Conjectures.DynamicElectrocatalysis.pure_potential_pulsing_nogo_equal_alpha

alias pure_potential_pulsing_nogo_het := Conjectures.DynamicElectrocatalysis.pure_potential_pulsing_nogo_het

/-! ## §3. Corollary 2 (Dauenhauer binding-energy modulation) -/

alias bindingEnergy_envelope_bound := Conjectures.DynamicElectrocatalysis.bindingEnergy_envelope_bound

alias dauenhauer_binding_energy_envelope_bound := Conjectures.DynamicElectrocatalysis.dauenhauer_binding_energy_envelope_bound

alias dauenhauer_two_step_lsr_closed_form := Conjectures.DynamicElectrocatalysis.dauenhauer_two_step_lsr_closed_form

alias dauenhauer_two_step_lsr_envelope_bound := Conjectures.DynamicElectrocatalysis.dauenhauer_two_step_lsr_envelope_bound

alias dauenhauer_two_step_lsr_amplification := Conjectures.DynamicElectrocatalysis.dauenhauer_two_step_lsr_amplification

alias sabatierG_pos := Conjectures.DynamicElectrocatalysis.sabatierG_pos

alias sabatierG_strictMono := Conjectures.DynamicElectrocatalysis.sabatierG_strictMono

alias lsr_sum_delta_eq_zero := Conjectures.DynamicElectrocatalysis.lsr_sum_delta_eq_zero

alias lsr_delta_eq_zero_of_nonneg := Conjectures.DynamicElectrocatalysis.lsr_delta_eq_zero_of_nonneg

alias lsr_delta_eq_zero_of_nonpos := Conjectures.DynamicElectrocatalysis.lsr_delta_eq_zero_of_nonpos

alias lsr_mixed_sign_of_ne_zero := Conjectures.DynamicElectrocatalysis.lsr_mixed_sign_of_ne_zero

alias static_realizable_nogo := Conjectures.DynamicElectrocatalysis.static_realizable_nogo

/-! ## §4. A3 monotonicity and A1 slow-pulse No-Go -/

alias unicyclicNetFlux_mono_of_pointwise_le := Conjectures.DynamicElectrocatalysis.unicyclicNetFlux_mono_of_pointwise_le

alias unicyclicNetFlux_strictMono_of_pointwise_le := Conjectures.DynamicElectrocatalysis.unicyclicNetFlux_strictMono_of_pointwise_le

alias unicyclicNetFlux_strictMono_kFwd := Conjectures.DynamicElectrocatalysis.unicyclicNetFlux_strictMono_kFwd

alias unicyclicNetFlux_strictAnti_kRev := Conjectures.DynamicElectrocatalysis.unicyclicNetFlux_strictAnti_kRev

alias unicyclicNetFlux_fin_one := Conjectures.DynamicElectrocatalysis.unicyclicNetFlux_fin_one

alias weighted_average_le_sup := Conjectures.DynamicElectrocatalysis.weighted_average_le_sup

alias slow_pulse_sabatier_nogo := Conjectures.DynamicElectrocatalysis.slow_pulse_sabatier_nogo

alias slow_pulse_sabatier_nogo_le_etaMax := Conjectures.DynamicElectrocatalysis.slow_pulse_sabatier_nogo_le_etaMax

alias slow_pulse_sabatier_nogo_ceiling := Conjectures.DynamicElectrocatalysis.slow_pulse_sabatier_nogo_ceiling

/-! ## §5. A2 fast-limit ceiling, equality conditions, convexity threshold, Jensen -/

alias fast_limit_sabatier_ceiling := Conjectures.DynamicElectrocatalysis.fast_limit_sabatier_ceiling

alias fast_limit_eq_iff := Conjectures.DynamicElectrocatalysis.fast_limit_eq_iff

alias sabatierG_deriv2_eq := Conjectures.DynamicElectrocatalysis.sabatierG_deriv2_eq

alias sabatierG_deriv2_at_zero := Conjectures.DynamicElectrocatalysis.sabatierG_deriv2_at_zero

alias sabatierG_deriv2_at_uc := Conjectures.DynamicElectrocatalysis.sabatierG_deriv2_at_uc

alias sabatierG_deriv2_strictMono := Conjectures.DynamicElectrocatalysis.sabatierG_deriv2_strictMono

alias sabatierG_strictConvexOn_Ioi := Conjectures.DynamicElectrocatalysis.sabatierG_strictConvexOn_Ioi

alias sabatierG_strictConcaveOn_Ioo := Conjectures.DynamicElectrocatalysis.sabatierG_strictConcaveOn_Ioo

alias sabatierG_strictConvexOn_Ioi_uc := Conjectures.DynamicElectrocatalysis.sabatierG_strictConvexOn_Ioi_uc

alias fast_limit_convexity_threshold := Conjectures.DynamicElectrocatalysis.fast_limit_convexity_threshold

alias sabatierG_jensen_gain := Conjectures.DynamicElectrocatalysis.sabatierG_jensen_gain

alias sabatierG_jensen_gain_strict := Conjectures.DynamicElectrocatalysis.sabatierG_jensen_gain_strict

alias sabatierG_jensen_loss := Conjectures.DynamicElectrocatalysis.sabatierG_jensen_loss

/-! ## §6. C1 selectivity No-Go and D2 capacitive frequency cutoffs -/

alias slow_pulse_co2rr_fe_nogo := Conjectures.DynamicElectrocatalysis.slow_pulse_co2rr_fe_nogo

alias slow_pulse_co2rr_fe_nogo_bv := Conjectures.DynamicElectrocatalysis.slow_pulse_co2rr_fe_nogo_bv

alias electrolyzerEfficiency_mem_Ioo := Conjectures.DynamicElectrocatalysis.electrolyzerEfficiency_mem_Ioo

alias electrolyzer_efficiency_freq_cutoff := Conjectures.DynamicElectrocatalysis.electrolyzer_efficiency_freq_cutoff

alias galvanic_net_power_freq_cutoff := Conjectures.DynamicElectrocatalysis.galvanic_net_power_freq_cutoff

end

end Conjectures.DynamicElectrocatalysis.Statement
