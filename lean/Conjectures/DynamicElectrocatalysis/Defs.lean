/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Dynamic / pulsed electrocatalysis: definitions shared by the envelope no-go
theorems, averaging limits, selectivity and capacitive-efficiency modules.

All structures mirror the frozen static microkinetic interface
`Conjectures.ElectrocatalysisGlobalLimits.UnicyclicECatParams`; nothing here
redefines a static object.
-/
import Conjectures.ElectrocatalysisGlobalLimits.Core
import Conjectures.ElectrocatalysisGlobalLimits.SabatierLSR
import Conjectures.ElectrocatalysisGlobalLimits.NonlinearCO2RR
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Conjectures.DynamicElectrocatalysis

open scoped BigOperators
open Conjectures.ElectrocatalysisGlobalLimits

noncomputable section

/-! ## §1. Periodic occupation measure and flux envelope -/

/-- A periodic average occupation measure `μ` on the `m`-site cycle together with a
cycle-averaged edge flux `J` dominated pointwise by the rate envelope `(Kp, Km)`.

This is the exact hypothesis package of the Universal Dynamic Envelope Bound
(Theorem U): `μ i ≥ 0`, `∑ i, μ i = 1`, and for every edge `i`,
`J ≤ Kp i * μ i - Km i * μ (i + 1)`. -/
structure PeriodicOccupation {m : ℕ} [NeZero m] (Kp Km : Fin m → ℝ) (μ : Fin m → ℝ)
    (J : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ μ i
  sum_eq_one : ∑ i, μ i = 1
  flux_le : ∀ i, J ≤ Kp i * μ i - Km i * μ (i + 1)

/-! ## §2. Two-level square wave and finite-phase periodic orbits -/

/-- Two-level square-wave average of a rate: duty `δ` on level `k₁`, `1 - δ` on `k₂`. -/
def squareWaveAverage (δ k₁ k₂ : ℝ) : ℝ := δ * k₁ + (1 - δ) * k₂

/-- An explicit finite-phase periodic orbit on the `m`-site cycle.

The index type `ι` is the finite set of phases (e.g. `Bool` for a two-level square
wave, or `Fin r` for an `r`-phase waveform). Each phase `r` carries a duty weight
`weight r`, a normalized nonnegative occupation vector `occ r`, and instantaneous
rates `kp r`, `km r` bounded pointwise by the envelope `(Kp, Km)`. `flux` is the
common cycle-averaged edge flux, equal at every edge. -/
structure FinitePeriodOrbit {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (Kp Km : Fin m → ℝ) where
  weight : ι → ℝ
  weight_nonneg : ∀ r, 0 ≤ weight r
  weight_sum : ∑ r, weight r = 1
  occ : ι → Fin m → ℝ
  occ_nonneg : ∀ r i, 0 ≤ occ r i
  occ_sum : ∀ r, ∑ i, occ r i = 1
  kp : ι → Fin m → ℝ
  km : ι → Fin m → ℝ
  kp_le : ∀ r i, kp r i ≤ Kp i
  km_ge : ∀ r i, Km i ≤ km r i
  flux : ℝ
  flux_eq : ∀ i, flux =
    ∑ r, weight r * (kp r i * occ r i - km r i * occ r (i + 1))

/-- Cycle-averaged occupation measure of a finite-phase periodic orbit. -/
def FinitePeriodOrbit.meanOcc {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    {Kp Km : Fin m → ℝ} (O : FinitePeriodOrbit (ι := ι) Kp Km) : Fin m → ℝ :=
  fun i => ∑ r, O.weight r * O.occ r i

/-- A finite-phase periodic orbit induces a periodic occupation measure. -/
theorem FinitePeriodOrbit.toPeriodicOccupation {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    {Kp Km : Fin m → ℝ} (O : FinitePeriodOrbit (ι := ι) Kp Km) :
    PeriodicOccupation Kp Km O.meanOcc O.flux where
  nonneg i := Finset.sum_nonneg fun r _ =>
    mul_nonneg (O.weight_nonneg r) (O.occ_nonneg r i)
  sum_eq_one := by
    simp only [FinitePeriodOrbit.meanOcc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, O.occ_sum, mul_one]
    exact O.weight_sum
  flux_le i := by
    rw [O.flux_eq i]
    simp only [FinitePeriodOrbit.meanOcc]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 : O.kp r i * O.occ r i ≤ Kp i * O.occ r i :=
      mul_le_mul_of_nonneg_right (O.kp_le r i) (O.occ_nonneg r i)
    have h2 : Km i * O.occ r (i + 1) ≤ O.km r i * O.occ r (i + 1) :=
      mul_le_mul_of_nonneg_right (O.km_ge r i) (O.occ_nonneg r (i + 1))
    have hw := O.weight_nonneg r
    nlinarith [mul_le_mul_of_nonneg_left h1 hw,
      mul_le_mul_of_nonneg_left h2 hw]

/-! ## §2b. Continuous-time C¹ periodic orbits -/

/-- Instantaneous edge flux `J_i = kp i * θ i - km i * θ (i + 1)` on the `m`-site cycle. -/
def edgeFlux {m : ℕ} [NeZero m] (kp km θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  kp i * θ i - km i * θ (i + 1)

/-- A continuous-time `C¹` periodic solution of the chemical master equation on the
`m`-site cycle, driven by time-dependent rates `(kp t, km t)` pointwise dominated by
the rate envelope `(Kp, Km)`.

The occupation curve `θ` closes up after one period `T > 0` (`θ T = θ 0`), stays on the probability
simplex at every `t ∈ [0, T]`, and satisfies the one-dimensional circulation
conservation law `θ̇_i = J_{i-1} - J_i` on `[0, T]`. Integrability of `θ` and of the
edge fluxes is assumed explicitly so that all cycle averages are well defined. -/
structure ContinuousPeriodicOrbit {m : ℕ} [NeZero m] (Kp Km : Fin m → ℝ) where
  T : ℝ
  T_pos : 0 < T
  θ : ℝ → Fin m → ℝ
  kp : ℝ → Fin m → ℝ
  km : ℝ → Fin m → ℝ
  periodic : ∀ i, θ T i = θ 0 i
  nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, 0 ≤ θ t i
  sum_eq_one : ∀ t ∈ Set.Icc (0 : ℝ) T, ∑ i, θ t i = 1
  kp_le : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, kp t i ≤ Kp i
  km_ge : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, Km i ≤ km t i
  deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i,
    HasDerivAt (fun s => θ s i)
      (edgeFlux (kp t) (km t) (θ t) (i - 1) - edgeFlux (kp t) (km t) (θ t) i) t
  θ_integrable : ∀ i, IntervalIntegrable (fun t => θ t i) MeasureTheory.volume 0 T
  flux_integrable : ∀ i, IntervalIntegrable
    (fun t => edgeFlux (kp t) (km t) (θ t) i) MeasureTheory.volume 0 T

namespace ContinuousPeriodicOrbit

variable {m : ℕ} [NeZero m] {Kp Km : Fin m → ℝ} (O : ContinuousPeriodicOrbit Kp Km)

/-- Cycle-averaged edge flux `T⁻¹ ∫₀ᵀ J_i(t) dt` at edge `i`. -/
def avgFlux (i : Fin m) : ℝ :=
  O.T⁻¹ * ∫ t in (0 : ℝ)..O.T, edgeFlux (O.kp t) (O.km t) (O.θ t) i

/-- Cycle-averaged occupation measure `μ i = T⁻¹ ∫₀ᵀ θ_i(t) dt`. -/
def meanOcc (i : Fin m) : ℝ :=
  O.T⁻¹ * ∫ t in (0 : ℝ)..O.T, O.θ t i

end ContinuousPeriodicOrbit

/-! ## §3. Linear free-energy (BEP/LSR) binding-energy-modulated rates -/

/-- Forward rate under binding-energy modulation `ΔG`, dimensionless potential `u = f η`
and electron count `n`: `ν exp(-β (E_a + α ΔG)) exp(α n u)`. -/
def bepFwd (ν Ea α β dG u n : ℝ) : ℝ :=
  ν * Real.exp (-β * (Ea + α * dG)) * Real.exp (α * n * u)

/-- Reverse rate under binding-energy modulation `ΔG`: `ν exp(-β (E_a - (1 - α) ΔG))
exp(-(1 - α) n u)`. -/
def bepRev (ν Ea α β dG u n : ℝ) : ℝ :=
  ν * Real.exp (-β * (Ea - (1 - α) * dG)) * Real.exp (-(1 - α) * n * u)

/-- A finite-phase periodic binding-energy-modulated orbit: at phase `r` the edge
binding energies are `dG r i ∈ [dGmin i, dGmax i]`. -/
structure BindingEnergyPulse {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
    (α ν Ea n : Fin m → ℝ) (β u : ℝ) (dGmin dGmax : Fin m → ℝ) where
  weight : ι → ℝ
  weight_nonneg : ∀ r, 0 ≤ weight r
  weight_sum : ∑ r, weight r = 1
  occ : ι → Fin m → ℝ
  occ_nonneg : ∀ r i, 0 ≤ occ r i
  occ_sum : ∀ r, ∑ i, occ r i = 1
  dG : ι → Fin m → ℝ
  dG_low : ∀ r i, dGmin i ≤ dG r i
  dG_high : ∀ r i, dG r i ≤ dGmax i
  flux : ℝ
  flux_eq : ∀ i, flux = ∑ r, weight r *
    (bepFwd (ν i) (Ea i) (α i) β (dG r i) u (n i) * occ r i -
     bepRev (ν i) (Ea i) (α i) β (dG r i) u (n i) * occ r (i + 1))

/-! ## §4. Sabatier profile and prefactor -/

/-- The equal-α Sabatier response profile `g(u) = exp(α u) - exp(-(1 - α) u)`. -/
def sabatierG (α u : ℝ) : ℝ := Real.exp (α * u) - Real.exp (-(1 - α) * u)

/-- The `G⁰`-independent prefactor `(∏ ν_i)^{1/m} / m · exp(-β (1/m) ∑ E_{a,i})`
appearing in `UnicyclicECatParams.sabatierCeiling`. -/
def sabatierPrefactor {m : ℕ} [NeZero m] (p : UnicyclicECatParams m) : ℝ :=
  p.geomMeanNu / (m : ℝ) * Real.exp (-p.β * p.meanEa)

theorem sabatierCeiling_eq_prefactor_mul {m : ℕ} [NeZero m] (p : UnicyclicECatParams m)
    (α η : ℝ) :
    p.sabatierCeiling α η =
      sabatierPrefactor p * Real.exp (α * p.f * η) * (1 - Real.exp (-p.f * η)) := by
  rfl

/-! ## §5. Electrolyzer efficiency and galvanic net power -/

/-- Energy efficiency of a pulsed electrolyzer:
`ε = e n_tot J E_thermo / (e n_tot J E_cell + C_dl (ΔE)^2 f)`. -/
def electrolyzerEfficiency (eCharge nTot J E_thermo E_cell Cdl ΔE f : ℝ) : ℝ :=
  (eCharge * nTot * J * E_thermo) /
    (eCharge * nTot * J * E_cell + Cdl * ΔE ^ 2 * f)

/-- Net output power in galvanic / fuel-cell mode:
`P_out = e n_tot J (E_thermo - η̄) - C_dl (ΔE)^2 f`. -/
def galvanicNetPower (eCharge nTot J E_thermo eta_bar Cdl ΔE f : ℝ) : ℝ :=
  eCharge * nTot * J * (E_thermo - eta_bar) - Cdl * ΔE ^ 2 * f

end

end Conjectures.DynamicElectrocatalysis
