/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Dynamic / pulsed electrocatalysis: selectivity No-Go (C1) and capacitive
efficiency / galvanic net-power frequency cutoffs (D2).

* C1: the slow-pulse Faradaic efficiency is a `D(t)`-weighted average of the
  static Faradaic efficiencies and cannot exceed `max_k FE_ss(η_k)`.
* D2: under the explicit positive-parameter hypotheses, achieving electrolyzer
  energy efficiency `ε ≥ ε_t` implies the square-wave frequency cutoff
  `f ≤ n_tot e J_max (E_thermo / ε_t - E_cell) / (C_dl (ΔE)^2)`; the galvanic /
  fuel-cell mode net-power cutoff is stated separately.
-/
import Conjectures.DynamicElectrocatalysis.MonotonicityAndLimits
import Mathlib.Tactic

namespace Conjectures.DynamicElectrocatalysis

open scoped BigOperators
open Conjectures.ElectrocatalysisGlobalLimits

noncomputable section

/-! ## §1. CO₂RR/HER Faradaic efficiencies and C1 -/

/-- Net HER flux at the closed-form steady state: `k_H⁺ θ_H - k_H⁻ θ_*`. -/
def herFlux (r : CO2RRHERRates) : ℝ := r.kHp * r.steadyH - r.kHm * r.steadyVac

/-- Total electron flux `D = 8 J_C1 + 12 J_C2 + 2 J_HER`. -/
def totalElectronFlux (r : CO2RRHERRates) : ℝ :=
  8 * r.fluxC1 + 12 * r.fluxC2 + 2 * herFlux r

/-- CO₂RR (C1 + C2) Faradaic efficiency `(8 J_C1 + 12 J_C2) / D`. -/
def co2FaradaicEfficiency (r : CO2RRHERRates) : ℝ :=
  (8 * r.fluxC1 + 12 * r.fluxC2) / totalElectronFlux r

/-- **Theorem C1 (slow-pulse CO₂RR Faradaic-efficiency No-Go).** The slow-pulse
Faradaic efficiency is the `D`-weighted (duty-weighted) average of the static
efficiencies `FE_ss(η_k)`, hence is at most `max_k FE_ss(η_k)`.

Here `w k` are the phase duty weights and `D k` the instantaneous total electron
flux `D(η_k)`; the weights `w k * D k` are nonnegative with positive total mass. -/
theorem slow_pulse_co2rr_fe_nogo {ι : Type*} [Fintype ι] [Nonempty ι]
    (w D fe : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hD0 : ∀ k, 0 ≤ D k)
    (hden : 0 < ∑ k, w k * D k) :
    (∑ k, w k * D k * fe k) / (∑ k, w k * D k) ≤
      Finset.univ.sup' Finset.univ_nonempty fe := by
  rw [div_le_iff₀ hden]
  calc ∑ k, w k * D k * fe k
      ≤ ∑ k, w k * D k * Finset.univ.sup' Finset.univ_nonempty fe :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' fe (Finset.mem_univ k))
            (mul_nonneg (hw0 k) (hD0 k))
    _ = (∑ k, w k * D k) * Finset.univ.sup' Finset.univ_nonempty fe := by
        rw [← Finset.sum_mul]
    _ = Finset.univ.sup' Finset.univ_nonempty fe * ∑ k, w k * D k := by rw [mul_comm]

/-- C1 specialized to Butler–Volmer CO₂RR/HER rates: the slow-pulse Faradaic
efficiency `∑ w_k D(η_k) FE(η_k) / ∑ w_k D(η_k)` is bounded by the maximum
static efficiency over the pulse phases. -/
theorem slow_pulse_co2rr_fe_nogo_bv {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : CO2RRBVParams) (w η : ι → ℝ)
    (hw0 : ∀ k, 0 ≤ w k)
    (hD0 : ∀ k, 0 ≤ totalElectronFlux (p.ratesAt (η k)))
    (hden : 0 < ∑ k, w k * totalElectronFlux (p.ratesAt (η k))) :
    (∑ k, w k * totalElectronFlux (p.ratesAt (η k)) *
        co2FaradaicEfficiency (p.ratesAt (η k))) /
        (∑ k, w k * totalElectronFlux (p.ratesAt (η k))) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun k => co2FaradaicEfficiency (p.ratesAt (η k))) :=
  slow_pulse_co2rr_fe_nogo w
    (fun k => totalElectronFlux (p.ratesAt (η k)))
    (fun k => co2FaradaicEfficiency (p.ratesAt (η k))) hw0 hD0 hden

/-! ## §2. Electrolyzer energy efficiency and D2 -/

/-- Under positive parameters with `E_thermo ≤ E_cell`, the electrolyzer energy
efficiency `ε = e n_tot J E_thermo / (e n_tot J E_cell + C_dl (ΔE)^2 f)` lies in
`(0, 1)`. -/
theorem electrolyzerEfficiency_mem_Ioo {eCharge nTot J E_thermo E_cell Cdl ΔE f : ℝ}
    (he : 0 < eCharge) (hn : 0 < nTot) (hJ : 0 < J) (hEth : 0 < E_thermo)
    (hEcell : 0 < E_cell) (hC : 0 < Cdl) (hdE : 0 < ΔE) (hf : 0 < f)
    (hle : E_thermo ≤ E_cell) :
    electrolyzerEfficiency eCharge nTot J E_thermo E_cell Cdl ΔE f ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold electrolyzerEfficiency
  have hnum : 0 < eCharge * nTot * J * E_thermo := by positivity
  have hden : 0 < eCharge * nTot * J * E_cell + Cdl * ΔE ^ 2 * f := by positivity
  constructor
  · exact div_pos hnum hden
  · rw [div_lt_one hden]
    have h1 : eCharge * nTot * J * E_thermo ≤ eCharge * nTot * J * E_cell :=
      mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ eCharge * nTot * J)
    have h2 : 0 < Cdl * ΔE ^ 2 * f := by positivity
    linarith

/-- **Theorem D2 (electrolyzer efficiency frequency cutoff).** With explicit
positive-parameter hypotheses (`J > 0`, `n_tot > 0`, `C_dl > 0`, `ΔE > 0`,
`E_thermo > 0`, `E_cell > 0`, `ε_t > 0`, and positive margin
`E_thermo / ε_t - E_cell > 0`), if the pulsed electrolyzer achieves energy
efficiency `ε ≥ ε_t`, then the square-wave frequency satisfies
`f ≤ n_tot e J_max (E_thermo / ε_t - E_cell) / (C_dl (ΔE)^2)`. -/
theorem electrolyzer_efficiency_freq_cutoff
    {eCharge nTot J Jmax E_thermo E_cell Cdl ΔE f eps_t : ℝ}
    (he : 0 < eCharge) (hn : 0 < nTot) (hJ0 : 0 < J) (hJ : J ≤ Jmax)
    (hC : 0 < Cdl) (hdE : 0 < ΔE) (hEth : 0 < E_thermo) (hEcell : 0 < E_cell)
    (hEps : 0 < eps_t) (hMargin : 0 < E_thermo / eps_t - E_cell)
    (hε : eps_t ≤ electrolyzerEfficiency eCharge nTot J E_thermo E_cell Cdl ΔE f) :
    f ≤ nTot * eCharge * Jmax * (E_thermo / eps_t - E_cell) / (Cdl * ΔE ^ 2) := by
  unfold electrolyzerEfficiency at hε
  have hnumpos : 0 < eCharge * nTot * J * E_thermo := by positivity
  have hdenpos : 0 < eCharge * nTot * J * E_cell + Cdl * ΔE ^ 2 * f := by
    by_contra h
    push_neg at h
    have hle0 : eCharge * nTot * J * E_thermo /
        (eCharge * nTot * J * E_cell + Cdl * ΔE ^ 2 * f) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnumpos.le h
    linarith
  rw [le_div_iff₀ hdenpos] at hε
  rw [mul_add] at hε
  have hstep1 : eps_t * (Cdl * ΔE ^ 2 * f) ≤
      eCharge * nTot * J * (E_thermo - eps_t * E_cell) := by
    have hsplit : eCharge * nTot * J * (E_thermo - eps_t * E_cell) =
        eCharge * nTot * J * E_thermo - eps_t * (eCharge * nTot * J * E_cell) := by ring
    rw [hsplit]
    linarith
  have hcancel : Cdl * ΔE ^ 2 * f ≤
      eCharge * nTot * J * (E_thermo / eps_t - E_cell) := by
    have hE : E_thermo - eps_t * E_cell = eps_t * (E_thermo / eps_t - E_cell) := by
      field_simp [hEps.ne']
    rw [hE] at hstep1
    have hmul : eps_t * (Cdl * ΔE ^ 2 * f) ≤
        eps_t * (eCharge * nTot * J * (E_thermo / eps_t - E_cell)) := by
      calc eps_t * (Cdl * ΔE ^ 2 * f)
          ≤ eCharge * nTot * J * (eps_t * (E_thermo / eps_t - E_cell)) := hstep1
        _ = eps_t * (eCharge * nTot * J * (E_thermo / eps_t - E_cell)) := by ring
    exact (mul_le_mul_iff_of_pos_left hEps).mp hmul
  have hJle : eCharge * nTot * J * (E_thermo / eps_t - E_cell) ≤
      eCharge * nTot * Jmax * (E_thermo / eps_t - E_cell) := by
    have hbase : eCharge * nTot * J ≤ eCharge * nTot * Jmax :=
      mul_le_mul_of_nonneg_left hJ (mul_nonneg he.le hn.le)
    exact mul_le_mul_of_nonneg_right hbase hMargin.le
  have hfinal : Cdl * ΔE ^ 2 * f ≤
      eCharge * nTot * Jmax * (E_thermo / eps_t - E_cell) := hcancel.trans hJle
  rw [le_div_iff₀ (by positivity : 0 < Cdl * ΔE ^ 2)]
  calc f * (Cdl * ΔE ^ 2) = Cdl * ΔE ^ 2 * f := by ring
    _ ≤ eCharge * nTot * Jmax * (E_thermo / eps_t - E_cell) := hfinal
    _ = nTot * eCharge * Jmax * (E_thermo / eps_t - E_cell) := by ring

/-- **Theorem D2b (galvanic / fuel-cell net-power frequency cutoff).** If the
galvanic-mode net output power
`P_out = e n_tot J (E_thermo - η̄) - C_dl (ΔE)^2 f` is nonnegative and
`E_thermo > η̄`, then `f ≤ n_tot e J_max (E_thermo - η̄) / (C_dl (ΔE)^2)`. -/
theorem galvanic_net_power_freq_cutoff
    {eCharge nTot J Jmax E_thermo eta_bar Cdl ΔE f : ℝ}
    (he : 0 < eCharge) (hn : 0 < nTot) (hJ0 : 0 < J) (hJ : J ≤ Jmax)
    (hC : 0 < Cdl) (hdE : 0 < ΔE) (hMargin : 0 < E_thermo - eta_bar)
    (hP : 0 ≤ galvanicNetPower eCharge nTot J E_thermo eta_bar Cdl ΔE f) :
    f ≤ nTot * eCharge * Jmax * (E_thermo - eta_bar) / (Cdl * ΔE ^ 2) := by
  unfold galvanicNetPower at hP
  have h1 : Cdl * ΔE ^ 2 * f ≤ eCharge * nTot * J * (E_thermo - eta_bar) := by
    linarith
  have hbase : eCharge * nTot * J ≤ eCharge * nTot * Jmax :=
    mul_le_mul_of_nonneg_left hJ (mul_nonneg he.le hn.le)
  have h2 : eCharge * nTot * J * (E_thermo - eta_bar) ≤
      eCharge * nTot * Jmax * (E_thermo - eta_bar) :=
    mul_le_mul_of_nonneg_right hbase hMargin.le
  have hfinal := h1.trans h2
  rw [le_div_iff₀ (by positivity : 0 < Cdl * ΔE ^ 2)]
  calc f * (Cdl * ΔE ^ 2) = Cdl * ΔE ^ 2 * f := by ring
    _ ≤ eCharge * nTot * Jmax * (E_thermo - eta_bar) := hfinal
    _ = nTot * eCharge * Jmax * (E_thermo - eta_bar) := by ring

end

end Conjectures.DynamicElectrocatalysis
