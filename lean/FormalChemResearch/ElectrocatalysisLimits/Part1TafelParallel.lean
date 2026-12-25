/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: parallel two-pathway curvature identity and the explicit two-cycle
positive-curvature witness.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part1TafelCore

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry
open scoped BigOperators Fin.NatCast

noncomputable section

variable {m : ℕ} [NeZero m]

/-- The cyclic shift `j ↦ i - j` as a self-bijection of `Fin m`. -/
def cycEquiv {m : ℕ} [NeZero m] (i : Fin m) : Fin m ≃ Fin m where
  toFun j := i - j
  invFun d := i - d
  left_inv j := sub_sub_cancel i j
  right_inv d := sub_sub_cancel i d

/-- Summing a function of the cyclic distance over `j` is independent of `i`. -/
theorem sum_cyclicDist_exp {m : ℕ} [NeZero m] (η : ℝ) (i : Fin m) :
    ∑ j, Real.exp (-((cyclicDist j i : ℝ) * η)) = ∑ d : Fin m, Real.exp (-((d : ℝ) * η)) := by
  rw [← Equiv.sum_comp (cycEquiv i) (fun d : Fin m => Real.exp (-((d : ℝ) * η)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [cycEquiv, cyclicDist]

namespace UnicyclicECatParams

/-! ### Theorem 2C: parallel two-pathway identity and analytic witness -/

/-- Theorem 2C.1: second log-derivative of a sum of two strictly positive currents. -/
theorem parallel_log_sum_second_deriv_identity
    (J1 J2 : ℝ → ℝ) (f a1 a2 c1 c2 η : ℝ)
    (hdiff1 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J1 t)
    (hdiff2 : ∀ᶠ t in nhds η, DifferentiableAt ℝ J2 t)
    (hJ1 : HasDerivAt J1 (J1 η * (f * a1)) η)
    (hJ2 : HasDerivAt J2 (J2 η * (f * a2)) η)
    (hlog1 : HasDerivAt (fun t => Real.log (J1 t)) (f * a1) η)
    (hlog2 : HasDerivAt (fun t => Real.log (J2 t)) (f * a2) η)
    (hu1 : HasDerivAt (fun t => deriv (fun s => Real.log (J1 s)) t) (f ^ 2 * c1) η)
    (hu2 : HasDerivAt (fun t => deriv (fun s => Real.log (J2 s)) t) (f ^ 2 * c2) η)
    (hp1 : 0 < J1 η) (hp2 : 0 < J2 η) :
    HasDerivAt (fun t => deriv (fun s => Real.log (J1 s + J2 s)) t)
      (f ^ 2 * (J1 η / (J1 η + J2 η) * c1 + J2 η / (J1 η + J2 η) * c2 +
        (J1 η / (J1 η + J2 η)) * (J2 η / (J1 η + J2 η)) * (a1 - a2) ^ 2)) η := by
  have hIpos : 0 < J1 η + J2 η := by linarith
  have hpos1 : ∀ᶠ t in nhds η, 0 < J1 t :=
    hJ1.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp1)
  have hpos2 : ∀ᶠ t in nhds η, 0 < J2 t :=
    hJ2.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp2)
  have hkey : (fun t => deriv (fun s => Real.log (J1 s + J2 s)) t) =ᶠ[nhds η]
      (fun t => (J1 t * deriv (fun s => Real.log (J1 s)) t +
        J2 t * deriv (fun s => Real.log (J2 s)) t) / (J1 t + J2 t)) := by
    filter_upwards [hpos1, hpos2, hdiff1, hdiff2] with t ht1 ht2 hd1 hd2
    have hsum : J1 t + J2 t ≠ 0 := by positivity
    have hdJ1 : deriv J1 t = J1 t * deriv (fun s => Real.log (J1 s)) t := by
      have h := deriv.log hd1 ht1.ne'
      rw [h]
      field_simp
    have hdJ2 : deriv J2 t = J2 t * deriv (fun s => Real.log (J2 s)) t := by
      have h := deriv.log hd2 ht2.ne'
      rw [h]
      field_simp
    have hlogI : deriv (fun s => Real.log (J1 s + J2 s)) t
        = deriv (fun s => J1 s + J2 s) t / (J1 t + J2 t) := by
      simpa using deriv.log (f := fun s => J1 s + J2 s) (hd1.add hd2) hsum
    have hdadd : deriv (fun s => J1 s + J2 s) t = deriv J1 t + deriv J2 t := by
      have h : (fun s => J1 s + J2 s) = J1 + J2 := rfl
      rw [h]
      exact deriv_add hd1 hd2
    rw [hlogI, hdadd, hdJ1, hdJ2]
  have hu1v : deriv (fun s => Real.log (J1 s)) η = f * a1 := hlog1.deriv
  have hu2v : deriv (fun s => Real.log (J2 s)) η = f * a2 := hlog2.deriv
  have hN : HasDerivAt (fun t => J1 t * deriv (fun s => Real.log (J1 s)) t +
      J2 t * deriv (fun s => Real.log (J2 s)) t)
      ((J1 η * (f * a1)) * (f * a1) + J1 η * (f ^ 2 * c1) +
        ((J2 η * (f * a2)) * (f * a2) + J2 η * (f ^ 2 * c2))) η := by
    have h1 := hJ1.mul hu1
    have h2 := hJ2.mul hu2
    rw [hu1v] at h1
    rw [hu2v] at h2
    exact h1.add h2
  have hD : HasDerivAt (fun t => J1 t + J2 t) (J1 η * (f * a1) + J2 η * (f * a2)) η :=
    hJ1.add hJ2
  have hquot := hN.div hD hIpos.ne'
  have hfinal := hquot.congr_of_eventuallyEq hkey
  convert hfinal using 1
  rw [hu1v, hu2v]
  have hS : J1 η + J2 η ≠ 0 := hIpos.ne'
  field_simp
  ring

/-- For `m = 4` and uniform thermoneutral parameters the Christiansen denominator
collapses to a truncated geometric series. -/
theorem denom_eq_geom (p : UnicyclicECatParams 4) {ν₀ α₀ : ℝ}
    (hG : ∀ i, p.G0 i = 0) (hE : ∀ i, p.Ea i = 0) (hn : ∀ i, p.n i = 1)
    (hβ : p.β = 1) (hf : p.f = 1) (hα : ∀ i, p.α i = α₀) (hν : ∀ i, p.ν i = ν₀) (η : ℝ) :
    p.denom η = 4 * ν₀⁻¹ * Real.exp (-(α₀ * η)) *
      (1 + Real.exp (-η) + Real.exp (-(2 * η)) + Real.exp (-(3 * η))) := by
  have hνpos : 0 < ν₀ := by
    have := p.ν_pos 0
    rwa [hν 0] at this
  have hlog0 : ∀ i j, p.logTerm0 i j = -Real.log ν₀ := by
    intro i j
    simp [logTerm0, hG, hE, hβ, hα, hν]
  have hslope : ∀ i j, p.slopeX i j = (cyclicDist j i : ℝ) + α₀ := by
    intro i j
    simp [slopeX, cyclicDist, p.cumElec_eq_val_of_unit hn j i, hα i, hn i]
  have hterm : ∀ i j : Fin 4, Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η)
      = ν₀⁻¹ * Real.exp (-(α₀ * η)) * Real.exp (-((cyclicDist j i : ℝ) * η)) := by
    intro i j
    rw [hlog0 i j, hslope i j, hf]
    have hsplit : Real.exp (-Real.log ν₀ - ((cyclicDist j i : ℝ) + α₀) * 1 * η)
        = Real.exp (-Real.log ν₀) * Real.exp (-((cyclicDist j i : ℝ) * η)) *
          Real.exp (-(α₀ * η)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit, Real.exp_neg, Real.exp_log hνpos]
    ring
  rw [p.denom_eq_sum_exp]
  have hstep1 : ∑ i : Fin 4, ∑ j : Fin 4, Real.exp (p.logTerm0 i j - p.slopeX i j * p.f * η)
      = ∑ i : Fin 4, ∑ j : Fin 4,
          ν₀⁻¹ * Real.exp (-(α₀ * η)) * Real.exp (-((cyclicDist j i : ℝ) * η)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
  rw [hstep1]
  have hstep2 : ∀ i : Fin 4, ∑ j : Fin 4,
        ν₀⁻¹ * Real.exp (-(α₀ * η)) * Real.exp (-((cyclicDist j i : ℝ) * η))
      = ν₀⁻¹ * Real.exp (-(α₀ * η)) * ∑ j : Fin 4,
          Real.exp (-((cyclicDist j i : ℝ) * η)) := by
    intro i
    rw [Finset.mul_sum]
  simp only [hstep2]
  have hstep3 : ∀ i : Fin 4, ν₀⁻¹ * Real.exp (-(α₀ * η)) * ∑ j : Fin 4,
        Real.exp (-((cyclicDist j i : ℝ) * η))
      = ν₀⁻¹ * Real.exp (-(α₀ * η)) * ∑ d : Fin 4, Real.exp (-((d : ℝ) * η)) := by
    intro i
    rw [sum_cyclicDist_exp η i]
  simp only [hstep3]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_four]
  norm_num
  ring

/-- For `m = 4` and uniform thermoneutral parameters the flux is an explicit
product of an Arrhenius factor and a Nernst factor. -/
theorem flux_eq_geom (p : UnicyclicECatParams 4) {ν₀ α₀ : ℝ}
    (hG : ∀ i, p.G0 i = 0) (hE : ∀ i, p.Ea i = 0) (hn : ∀ i, p.n i = 1)
    (hβ : p.β = 1) (hf : p.f = 1) (hα : ∀ i, p.α i = α₀) (hν : ∀ i, p.ν i = ν₀) (η : ℝ) :
    p.flux η = ν₀ * Real.exp (α₀ * η) * (1 - Real.exp (-η)) / 4 := by
  have hνpos : 0 < ν₀ := by
    have := p.ν_pos 0
    rwa [hν 0] at this
  have hnTotal : p.nTotal = 4 := by
    simp [nTotal, hn]
  rw [p.flux_eq_exp_ratio, p.denom_eq_geom hG hE hn hβ hf hα hν η, hnTotal, hf]
  have h4 : Real.exp (-4 * 1 * η) = Real.exp (-η) ^ 4 := by
    rw [show (-4 * 1 * η : ℝ) = (4 : ℕ) * (-η) by ring]
    exact Real.exp_nat_mul (-η) 4
  have h2 : Real.exp (-(2 * η)) = Real.exp (-η) ^ 2 := by
    rw [show (-(2 * η) : ℝ) = (2 : ℕ) * (-η) by ring]
    exact Real.exp_nat_mul (-η) 2
  have h3 : Real.exp (-(3 * η)) = Real.exp (-η) ^ 3 := by
    rw [show (-(3 * η) : ℝ) = (3 : ℕ) * (-η) by ring]
    exact Real.exp_nat_mul (-η) 3
  rw [h4, h2, h3]
  have hfac : (1 : ℝ) - Real.exp (-η) ^ 4
      = (1 - Real.exp (-η)) * (1 + Real.exp (-η) + Real.exp (-η) ^ 2 + Real.exp (-η) ^ 3) := by
    ring
  rw [hfac]
  have hEne : Real.exp (-(α₀ * η)) = (Real.exp (α₀ * η))⁻¹ := by
    rw [← Real.exp_neg]
  rw [hEne]
  have hS : (1 + Real.exp (-η) + Real.exp (-η) ^ 2 + Real.exp (-η) ^ 3) ≠ 0 := by positivity
  have hEpos : Real.exp (α₀ * η) ≠ 0 := (Real.exp_pos _).ne'
  have hνne : ν₀ ≠ 0 := hνpos.ne'
  field_simp

end UnicyclicECatParams

/-! ### Theorem 2C.2: the explicit two-cycle positive-curvature witness -/

/-- First thermoneutral 4-step cycle of the parallel witness (`α = 1/4`, `ν = 1`). -/
def parallelCycleA : UnicyclicECatParams 4 where
  G0 := fun _ => 0
  Ea := fun _ => 0
  α := fun _ => 1 / 4
  ν := fun _ => 1
  n := fun _ => 1
  β := 1
  f := 1
  ν_pos := fun _ => by norm_num
  β_pos := by norm_num
  f_pos := by norm_num
  n_total_pos := by norm_num

/-- Second thermoneutral 4-step cycle of the parallel witness (`α = 3/4`, `ν = 1/8`). -/
def parallelCycleB : UnicyclicECatParams 4 where
  G0 := fun _ => 0
  Ea := fun _ => 0
  α := fun _ => 3 / 4
  ν := fun _ => 1 / 8
  n := fun _ => 1
  β := 1
  f := 1
  ν_pos := fun _ => by norm_num
  β_pos := by norm_num
  f_pos := by norm_num
  n_total_pos := by norm_num

/-- The witness overpotential `η₀ = ln 64`. -/
def parallelWitnessEta : ℝ := Real.log 64

/-- Parallel total current of the two witness cycles. -/
def parallelTotalFlux (t : ℝ) : ℝ := parallelCycleA.flux t + parallelCycleB.flux t

theorem parallelCycleA_flux (t : ℝ) :
    parallelCycleA.flux t = (1 / 4) * Real.exp (t / 4) * (1 - Real.exp (-t)) := by
  rw [UnicyclicECatParams.flux_eq_geom parallelCycleA (ν₀ := 1) (α₀ := 1 / 4)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl) t]
  ring_nf

theorem parallelCycleB_flux (t : ℝ) :
    parallelCycleB.flux t = (1 / 32) * Real.exp (3 * t / 4) * (1 - Real.exp (-t)) := by
  rw [UnicyclicECatParams.flux_eq_geom parallelCycleB (ν₀ := 1 / 8) (α₀ := 3 / 4)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ => rfl) t]
  ring_nf

theorem parallelTotalFlux_eq (t : ℝ) :
    parallelTotalFlux t = (1 / 4) * (1 - Real.exp (-t)) * Real.exp (t / 4) *
      (1 + Real.exp (t / 2) / 8) := by
  unfold parallelTotalFlux
  rw [parallelCycleA_flux, parallelCycleB_flux]
  have hsplit : Real.exp (3 * t / 4) = Real.exp (t / 4) * Real.exp (t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  ring

/-- Explicit branch of the log-current used in the witness computation. -/
def parallelLogFun (t : ℝ) : ℝ :=
  Real.log (1 / 4) + Real.log (1 - Real.exp (-t)) + t / 4 + Real.log (1 + Real.exp (t / 2) / 8)

theorem log_parallelTotalFlux {t : ℝ} (ht : 0 < t) :
    Real.log (parallelTotalFlux t) = parallelLogFun t := by
  have hE1 : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have hE2 : 0 < 1 + Real.exp (t / 2) / 8 := by positivity
  have hE3 : 0 < Real.exp (t / 4) := Real.exp_pos _
  rw [parallelTotalFlux_eq, parallelLogFun,
    Real.log_mul (by positivity) hE2.ne',
    Real.log_mul (mul_ne_zero (by norm_num : (1 / 4 : ℝ) ≠ 0) hE1.ne') hE3.ne',
    Real.log_mul (by norm_num) hE1.ne', Real.log_exp]

theorem hasDerivAt_log_one_sub_exp {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (1 - Real.exp (-s)))
      (Real.exp (-t) / (1 - Real.exp (-t))) t := by
  have hpos : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    linarith
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := by
    simpa using (hasDerivAt_id t).const_mul (-1)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := h1.exp
  have h3 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    simpa using h2.const_sub 1
  exact h3.log hpos.ne'

theorem hasDerivAt_log_one_add {t : ℝ} (_ht : 0 < t) :
    HasDerivAt (fun s => Real.log (1 + Real.exp (s / 2) / 8))
      (Real.exp (t / 2) / 16 / (1 + Real.exp (t / 2) / 8)) t := by
  have hpos : 0 < 1 + Real.exp (t / 2) / 8 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := h1.exp
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (s / 2) / 8) (Real.exp (t / 2) * (1 / 2) / 8) t :=
    h2.div_const 8
  have h4 : HasDerivAt (fun s : ℝ => 1 + Real.exp (s / 2) / 8)
      (Real.exp (t / 2) * (1 / 2) / 8) t := h3.const_add 1
  have h5 := h4.log hpos.ne'
  convert h5 using 1
  ring

/-- Derivative of the explicit log-current branch. -/
def parallelLogFunDeriv (t : ℝ) : ℝ :=
  (Real.exp t - 1)⁻¹ + 1 / 4 + (Real.exp (t / 2) / 16) / (1 + Real.exp (t / 2) / 8)

theorem hasDerivAt_parallelLogFun {t : ℝ} (ht : 0 < t) :
    HasDerivAt parallelLogFun (parallelLogFunDeriv t) t := by
  have h1 := hasDerivAt_log_one_sub_exp ht
  have h2 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by
    simpa using (hasDerivAt_id t).div_const 4
  have h3 := hasDerivAt_log_one_add ht
  have hc : HasDerivAt (fun _ : ℝ => Real.log (1 / 4)) 0 t := hasDerivAt_const t _
  have hsum := ((hc.add h1).add h2).add h3
  have hA : Real.exp (-t) / (1 - Real.exp (-t)) = (Real.exp t - 1)⁻¹ := by
    have hE : Real.exp (-t) = (Real.exp t)⁻¹ := by
      rw [← Real.exp_neg]
    have h1 : 1 - (Real.exp t)⁻¹ ≠ 0 := by
      have hpos : 0 < 1 - Real.exp (-t) := by
        have : Real.exp (-t) < 1 := by
          rw [Real.exp_lt_one_iff]
          linarith
        linarith
      rw [hE] at hpos
      exact hpos.ne'
    have h2 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    rw [hE]
    field_simp
  convert hsum using 1
  · funext s
    simp [parallelLogFun]
  · rw [hA, parallelLogFunDeriv]
    ring

theorem exp_witnessEta : Real.exp parallelWitnessEta = 64 := by
  unfold parallelWitnessEta
  exact Real.exp_log (by norm_num)

theorem exp_half_witnessEta : Real.exp (parallelWitnessEta / 2) = 8 := by
  unfold parallelWitnessEta
  have h64 : Real.log 64 = 2 * Real.log 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h64, show 2 * Real.log 8 / 2 = Real.log 8 by ring]
  exact Real.exp_log (by norm_num)

theorem hasDerivAt_inv_exp_sub :
    HasDerivAt (fun t : ℝ => (Real.exp t - 1)⁻¹) (-(64 / 63 ^ 2)) parallelWitnessEta := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp parallelWitnessEta)
      parallelWitnessEta := by
    have := (hasDerivAt_id (x := parallelWitnessEta)).exp
    simpa using this.sub_const 1
  have hne : Real.exp parallelWitnessEta - 1 ≠ 0 := by
    rw [exp_witnessEta]
    norm_num
  have hinv := h1.inv hne
  rw [exp_witnessEta] at hinv
  convert hinv using 1
  norm_num

theorem hasDerivAt_ratio :
    HasDerivAt (fun t : ℝ => (Real.exp (t / 2) / 16) / (1 + Real.exp (t / 2) / 8))
      (1 / 16) parallelWitnessEta := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) parallelWitnessEta := by
    simpa using (hasDerivAt_id (x := parallelWitnessEta)).div_const 2
  have hnum : HasDerivAt (fun t : ℝ => Real.exp (t / 2) / 16)
      (Real.exp (parallelWitnessEta / 2) * (1 / 2) / 16) parallelWitnessEta :=
    h1.exp.div_const 16
  have hden : HasDerivAt (fun t : ℝ => 1 + Real.exp (t / 2) / 8)
      (Real.exp (parallelWitnessEta / 2) * (1 / 2) / 8) parallelWitnessEta :=
    (h1.exp.div_const 8).const_add 1
  have hden_ne : 1 + Real.exp (parallelWitnessEta / 2) / 8 ≠ 0 := by
    rw [exp_half_witnessEta]
    norm_num
  have hquot := hnum.div hden hden_ne
  rw [exp_half_witnessEta] at hquot
  convert hquot using 1
  norm_num

theorem hasDerivAt_parallelLogFunDeriv :
    HasDerivAt parallelLogFunDeriv (1 / 16 - 64 / 63 ^ 2) parallelWitnessEta := by
  have hA := hasDerivAt_inv_exp_sub
  have hC := hasDerivAt_ratio
  have hc : HasDerivAt (fun _ : ℝ => (1 / 4 : ℝ)) 0 parallelWitnessEta :=
    hasDerivAt_const _ _
  have hsum := (hA.add hc).add hC
  convert hsum using 1
  · funext s
    simp [parallelLogFunDeriv]
  · ring

/-- The exact second log-derivative of the parallel current at `η₀ = ln 64`. -/
theorem parallelTotalFlux_second_log_deriv :
    deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta
      = 1 / 16 - 64 / 63 ^ 2 := by
  have hη : 0 < parallelWitnessEta := by
    unfold parallelWitnessEta
    exact Real.log_pos (by norm_num)
  have h1 : (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) =ᶠ[nhds parallelWitnessEta]
      (fun t => deriv parallelLogFun t) := by
    filter_upwards [Ioi_mem_nhds hη] with t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp ht)] with s hs
    exact log_parallelTotalFlux hs
  rw [Filter.EventuallyEq.deriv_eq h1]
  have h2 : (fun t => deriv parallelLogFun t) =ᶠ[nhds parallelWitnessEta] parallelLogFunDeriv := by
    filter_upwards [Ioi_mem_nhds hη] with t ht
    exact (hasDerivAt_parallelLogFun ht).deriv
  rw [Filter.EventuallyEq.deriv_eq h2]
  exact hasDerivAt_parallelLogFunDeriv.deriv

/-- Theorem 2C.2: each cycle is strictly log-concave at `η₀`, yet their parallel sum has
strictly positive log-curvature exactly equal to `1/16 - 64/63²`. -/
theorem parallel_two_cycle_positive_curvature_witness :
    deriv (fun t => deriv (fun s => Real.log (parallelCycleA.flux s)) t) parallelWitnessEta < 0 ∧
    deriv (fun t => deriv (fun s => Real.log (parallelCycleB.flux s)) t) parallelWitnessEta < 0 ∧
    deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta
      = 1 / 16 - 64 / 63 ^ 2 ∧
    0 < deriv (fun t => deriv (fun s => Real.log (parallelTotalFlux s)) t) parallelWitnessEta := by
  have hη : 0 < parallelWitnessEta := by
    unfold parallelWitnessEta
    exact Real.log_pos (by norm_num)
  refine ⟨parallelCycleA.log_flux_second_deriv_neg hη,
    parallelCycleB.log_flux_second_deriv_neg hη, parallelTotalFlux_second_log_deriv, ?_⟩
  rw [parallelTotalFlux_second_log_deriv]
  norm_num

end

end FormalChemResearch.ElectrocatalysisLimits
