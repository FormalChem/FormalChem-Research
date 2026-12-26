module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: Butler-Volmer parameterization of the CO2RR/HER network and its
potential-derivative bookkeeping.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part1CO2RRCore

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry

/-! ## §3. Theorem 3C: nonlinear dimerization elasticity and potential sensitivity -/

noncomputable section

/-- Butler–Volmer parameter structure of the 5-species CO2RR/HER network, built exactly on
`Chemlib.Electrochemistry.bvForward` and `bvReverse`. The two-electron CO2 activation step
uses effective forward exponent `αA ∈ [0,1]` (`= 2 · (αA/2)`), i.e. single-step symmetry factor
`αA/2` with total charge `2f`. -/
structure CO2RRBVParams where
  kV0p : ℝ
  kV0m : ℝ
  kH0p : ℝ
  kH0m : ℝ
  kA0p : ℝ
  kA0m : ℝ
  k10 : ℝ
  k1d0 : ℝ
  k20 : ℝ
  k2d0 : ℝ
  kV0p_pos : 0 < kV0p
  kV0m_pos : 0 < kV0m
  kH0p_pos : 0 < kH0p
  kH0m_pos : 0 < kH0m
  kA0p_pos : 0 < kA0p
  kA0m_pos : 0 < kA0m
  k10_pos : 0 < k10
  k1d0_pos : 0 < k1d0
  k20_pos : 0 < k20
  k2d0_pos : 0 < k2d0
  /-- Volmer transfer coefficient. -/
  αV : ℝ
  /-- Heyrovsky transfer coefficient. -/
  αH : ℝ
  /-- Effective two-electron CO2 activation forward exponent. -/
  αA : ℝ
  /-- C1 hydrogenation transfer coefficient. -/
  α1 : ℝ
  /-- C1 desorption transfer coefficient. -/
  α1d : ℝ
  /-- C2 dimerization transfer coefficient. -/
  α2 : ℝ
  /-- C2 desorption transfer coefficient. -/
  α2d : ℝ
  αV_mem : αV ∈ Set.Icc (0 : ℝ) 1
  αH_mem : αH ∈ Set.Icc (0 : ℝ) 1
  αA_mem : αA ∈ Set.Icc (0 : ℝ) 1
  α1_mem : α1 ∈ Set.Icc (0 : ℝ) 1
  α1d_mem : α1d ∈ Set.Icc (0 : ℝ) 1
  α2_mem : α2 ∈ Set.Icc (0 : ℝ) 1
  α2d_mem : α2d ∈ Set.Icc (0 : ℝ) 1
  /-- Positive potential scale `F/(RT) > 0`. -/
  f : ℝ
  f_pos : 0 < f

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

/-- Volmer forward rate at overpotential `η`. -/
def kVp (η : ℝ) : ℝ := bvForward p.kV0p p.αV p.f η
/-- Volmer reverse rate at overpotential `η`. -/
def kVm (η : ℝ) : ℝ := bvReverse p.kV0m p.αV p.f η
/-- Heyrovsky forward rate at overpotential `η`. -/
def kHp (η : ℝ) : ℝ := bvForward p.kH0p p.αH p.f η
/-- Heyrovsky reverse rate at overpotential `η`. -/
def kHm (η : ℝ) : ℝ := bvReverse p.kH0m p.αH p.f η
/-- Two-electron CO2 activation forward rate at overpotential `η`. -/
def kAp (η : ℝ) : ℝ := bvForward p.kA0p (p.αA / 2) (2 * p.f) η
/-- Two-electron CO2 activation reverse rate at overpotential `η`. -/
def kAm (η : ℝ) : ℝ := bvReverse p.kA0m (p.αA / 2) (2 * p.f) η
/-- C1 hydrogenation rate at overpotential `η`. -/
def k1 (η : ℝ) : ℝ := bvForward p.k10 p.α1 p.f η
/-- C1 desorption rate at overpotential `η`. -/
def k1d (η : ℝ) : ℝ := bvForward p.k1d0 p.α1d p.f η
/-- C2 dimerization rate at overpotential `η`. -/
def k2 (η : ℝ) : ℝ := bvForward p.k20 p.α2 p.f η
/-- C2 desorption rate at overpotential `η`. -/
def k2d (η : ℝ) : ℝ := bvForward p.k2d0 p.α2d p.f η

/-- The mass-action rate structure at overpotential `η`. -/
def ratesAt (η : ℝ) : CO2RRHERRates where
  kVp := p.kVp η
  kVm := p.kVm η
  kHp := p.kHp η
  kHm := p.kHm η
  kAp := p.kAp η
  kAm := p.kAm η
  k1 := p.k1 η
  k1d := p.k1d η
  k2 := p.k2 η
  k2d := p.k2d η
  kVp_pos := bvForward_pos p.kV0p_pos p.αV p.f η
  kVm_pos := bvReverse_pos p.kV0m_pos p.αV p.f η
  kHp_pos := bvForward_pos p.kH0p_pos p.αH p.f η
  kHm_pos := bvReverse_pos p.kH0m_pos p.αH p.f η
  kAp_pos := bvForward_pos p.kA0p_pos (p.αA / 2) (2 * p.f) η
  kAm_pos := bvReverse_pos p.kA0m_pos (p.αA / 2) (2 * p.f) η
  k1_pos := bvForward_pos p.k10_pos p.α1 p.f η
  k1d_pos := bvForward_pos p.k1d0_pos p.α1d p.f η
  k2_pos := bvForward_pos p.k20_pos p.α2 p.f η
  k2d_pos := bvForward_pos p.k2d0_pos p.α2d p.f η

/-- The nonlinear dimerization elasticity weight `γ_nl = Q2 θ_CO^2`. -/
def gammaNL (η : ℝ) : ℝ := (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO ^ 2

/-- `γ_nl` lies strictly between zero and one. -/
theorem gammaNL_mem (η : ℝ) : p.gammaNL η ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq := (p.ratesAt η).steadyCO_quadratic
  have hQ1 := (p.ratesAt η).Q1_pos
  have hQ2 := (p.ratesAt η).Q2_pos
  have hc := (p.ratesAt η).steadyCO_pos
  have hA : 0 < (p.ratesAt η).Q1 * (p.ratesAt η).steadyCO := mul_pos hQ1 hc
  have hB : 0 < (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO ^ 2 :=
    mul_pos hQ2 (pow_pos hc 2)
  constructor
  · simpa only [CO2RRBVParams.gammaNL] using hB
  · simpa only [CO2RRBVParams.gammaNL] using (by linarith : (p.ratesAt η).Q2 *
      (p.ratesAt η).steadyCO ^ 2 < 1)

end CO2RRBVParams

/-! ### Derivatives of the individual rate constants -/

/-- `d/dη bvForward k0 α f η = bvForward k0 α f η · (α f)`. -/
theorem hasDerivAt_bvForward_gen (k0 a f : ℝ) (η : ℝ) :
    HasDerivAt (fun t : ℝ => bvForward k0 a f t) (bvForward k0 a f η * (a * f)) η := by
  have hlin : HasDerivAt (fun t : ℝ => a * f * t) (a * f) η := by
    simpa only [mul_assoc, mul_one] using (hasDerivAt_id' (𝕜 := ℝ) η).const_mul (a * f)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (a * f * t))
      (Real.exp (a * f * η) * (a * f)) η := hlin.exp
  have h := hexp.const_mul k0
  simpa only [bvForward, mul_assoc] using h

/-- `d/dη bvReverse k0 α f η = bvReverse k0 α f η · (-(1 - α) f)`. -/
theorem hasDerivAt_bvReverse_gen (k0 a f : ℝ) (η : ℝ) :
    HasDerivAt (fun t : ℝ => bvReverse k0 a f t) (bvReverse k0 a f η * (-(1 - a) * f)) η := by
  have hlin : HasDerivAt (fun t : ℝ => (-(1 - a) * f) * t) (-(1 - a) * f) η := by
    simpa only [mul_assoc, mul_one] using (hasDerivAt_id' (𝕜 := ℝ) η).const_mul (-(1 - a) * f)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp ((-(1 - a) * f) * t))
      (Real.exp ((-(1 - a) * f) * η) * (-(1 - a) * f)) η := hlin.exp
  have h := hexp.const_mul k0
  simpa only [bvReverse, mul_assoc] using h

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

theorem hasDerivAt_kVp (η : ℝ) :
    HasDerivAt (fun t => p.kVp t) (p.kVp η * (p.αV * p.f)) η :=
  hasDerivAt_bvForward_gen p.kV0p p.αV p.f η

theorem hasDerivAt_kVm (η : ℝ) :
    HasDerivAt (fun t => p.kVm t) (p.kVm η * ((p.αV - 1) * p.f)) η := by
  have h := hasDerivAt_bvReverse_gen p.kV0m p.αV p.f η
  rw [show -(1 - p.αV) * p.f = (p.αV - 1) * p.f by ring] at h
  simpa only [CO2RRBVParams.kVm] using h

theorem hasDerivAt_kHp (η : ℝ) :
    HasDerivAt (fun t => p.kHp t) (p.kHp η * (p.αH * p.f)) η :=
  hasDerivAt_bvForward_gen p.kH0p p.αH p.f η

theorem hasDerivAt_kHm (η : ℝ) :
    HasDerivAt (fun t => p.kHm t) (p.kHm η * ((p.αH - 1) * p.f)) η := by
  have h := hasDerivAt_bvReverse_gen p.kH0m p.αH p.f η
  rw [show -(1 - p.αH) * p.f = (p.αH - 1) * p.f by ring] at h
  simpa only [CO2RRBVParams.kHm] using h

theorem hasDerivAt_kAp (η : ℝ) :
    HasDerivAt (fun t => p.kAp t) (p.kAp η * (p.αA * p.f)) η := by
  have h := hasDerivAt_bvForward_gen p.kA0p (p.αA / 2) (2 * p.f) η
  rw [show p.αA / 2 * (2 * p.f) = p.αA * p.f by ring] at h
  simpa only [CO2RRBVParams.kAp] using h

theorem hasDerivAt_kAm (η : ℝ) :
    HasDerivAt (fun t => p.kAm t) (p.kAm η * ((p.αA - 2) * p.f)) η := by
  have h := hasDerivAt_bvReverse_gen p.kA0m (p.αA / 2) (2 * p.f) η
  rw [show -(1 - p.αA / 2) * (2 * p.f) = (p.αA - 2) * p.f by ring] at h
  simpa only [CO2RRBVParams.kAm] using h

theorem hasDerivAt_k1 (η : ℝ) :
    HasDerivAt (fun t => p.k1 t) (p.k1 η * (p.α1 * p.f)) η :=
  hasDerivAt_bvForward_gen p.k10 p.α1 p.f η

theorem hasDerivAt_k1d (η : ℝ) :
    HasDerivAt (fun t => p.k1d t) (p.k1d η * (p.α1d * p.f)) η :=
  hasDerivAt_bvForward_gen p.k1d0 p.α1d p.f η

theorem hasDerivAt_k2 (η : ℝ) :
    HasDerivAt (fun t => p.k2 t) (p.k2 η * (p.α2 * p.f)) η :=
  hasDerivAt_bvForward_gen p.k20 p.α2 p.f η

theorem hasDerivAt_k2d (η : ℝ) :
    HasDerivAt (fun t => p.k2d t) (p.k2d η * (p.α2d * p.f)) η :=
  hasDerivAt_bvForward_gen p.k2d0 p.α2d p.f η

/-! ### The HER coverage ratio and its sensitivity -/

variable (p : CO2RRBVParams)

/-- Numerator `k_V^+ + k_H^-` of the effective HER coverage ratio. -/
def Nn (η : ℝ) : ℝ := p.kVp η + p.kHm η

/-- Denominator `k_V^- + k_H^+` of the effective HER coverage ratio. -/
def Dd (η : ℝ) : ℝ := p.kVm η + p.kHp η

/-- Sum `Nn + Dd`. -/
def Ss (η : ℝ) : ℝ := p.Nn η + p.Dd η

theorem Nn_pos (η : ℝ) : 0 < p.Nn η := by
  have h1 := bvForward_pos p.kV0p_pos p.αV p.f η
  have h2 := bvReverse_pos p.kH0m_pos p.αH p.f η
  simp only [CO2RRBVParams.Nn, CO2RRBVParams.kVp, CO2RRBVParams.kHm]
  linarith

theorem Dd_pos (η : ℝ) : 0 < p.Dd η := by
  have h1 := bvReverse_pos p.kV0m_pos p.αV p.f η
  have h2 := bvForward_pos p.kH0p_pos p.αH p.f η
  simp only [CO2RRBVParams.Dd, CO2RRBVParams.kVm, CO2RRBVParams.kHp]
  linarith

theorem Ss_pos (η : ℝ) : 0 < p.Ss η := by
  have h1 := p.Nn_pos η
  have h2 := p.Dd_pos η
  simp only [CO2RRBVParams.Ss]
  linarith

/-- Dimensionless log-derivative `(1/f) d ln(Nn)/dη`. -/
def slopeN (η : ℝ) : ℝ := (p.kVp η * p.αV + p.kHm η * (p.αH - 1)) / p.Nn η

/-- Dimensionless log-derivative `(1/f) d ln(Dd)/dη`. -/
def slopeD (η : ℝ) : ℝ := (p.kVm η * (p.αV - 1) + p.kHp η * p.αH) / p.Dd η

/-- Dimensionless log-derivative `(1/f) d ln(Ss)/dη`. -/
def slopeS (η : ℝ) : ℝ := (p.slopeN η * p.Nn η + p.slopeD η * p.Dd η) / p.Ss η

theorem slopeN_mem (η : ℝ) : p.slopeN η ∈ Set.Icc (p.αH - 1) p.αV := by
  have h1 := bvForward_pos p.kV0p_pos p.αV p.f η
  have h2 := bvReverse_pos p.kH0m_pos p.αH p.f η
  have hV := p.αV_mem
  have hH := p.αH_mem
  have hN : 0 < p.kVp η + p.kHm η := by
    simp only [CO2RRBVParams.kVp, CO2RRBVParams.kHm]
    linarith
  constructor
  · have key : 0 ≤ p.kVp η * (p.αV - (p.αH - 1)) :=
      mul_nonneg h1.le (by linarith [hV.1, hH.2])
    simp only [CO2RRBVParams.slopeN, CO2RRBVParams.Nn]
    rw [le_div_iff₀ hN]
    nlinarith
  · have key : 0 ≤ p.kHm η * (p.αV - (p.αH - 1)) :=
      mul_nonneg h2.le (by linarith [hV.1, hH.2])
    simp only [CO2RRBVParams.slopeN, CO2RRBVParams.Nn]
    rw [div_le_iff₀ hN]
    nlinarith

theorem slopeD_mem (η : ℝ) : p.slopeD η ∈ Set.Icc (p.αV - 1) p.αH := by
  have h1 := bvReverse_pos p.kV0m_pos p.αV p.f η
  have h2 := bvForward_pos p.kH0p_pos p.αH p.f η
  have hV := p.αV_mem
  have hH := p.αH_mem
  have hD : 0 < p.kVm η + p.kHp η := by
    simp only [CO2RRBVParams.kVm, CO2RRBVParams.kHp]
    linarith
  constructor
  · have key : 0 ≤ p.kHp η * (p.αH - (p.αV - 1)) :=
      mul_nonneg h2.le (by linarith [hH.1, hV.2])
    simp only [CO2RRBVParams.slopeD, CO2RRBVParams.Dd]
    rw [le_div_iff₀ hD]
    nlinarith
  · have key : 0 ≤ p.kVm η * (p.αH - (p.αV - 1)) :=
      mul_nonneg h1.le (by linarith [hH.1, hV.2])
    simp only [CO2RRBVParams.slopeD, CO2RRBVParams.Dd]
    rw [div_le_iff₀ hD]
    nlinarith

theorem hasDerivAt_Nn (η : ℝ) :
    HasDerivAt (fun t => p.Nn t) (p.f * (p.slopeN η * p.Nn η)) η := by
  have hv := p.hasDerivAt_kVp η
  have hh := p.hasDerivAt_kHm η
  have hsum : HasDerivAt (fun t => p.kVp t + p.kHm t)
      (p.kVp η * (p.αV * p.f) + p.kHm η * ((p.αH - 1) * p.f)) η := hv.add hh
  have hl : HasDerivAt (fun t => p.Nn t)
      (p.kVp η * (p.αV * p.f) + p.kHm η * ((p.αH - 1) * p.f)) η := by
    simpa only [CO2RRBVParams.Nn] using hsum
  have hN0 : p.kVp η + p.kHm η ≠ 0 := by
    have hh' := p.Nn_pos η
    simp only [CO2RRBVParams.Nn] at hh'
    exact ne_of_gt hh'
  have hval : p.kVp η * (p.αV * p.f) + p.kHm η * ((p.αH - 1) * p.f)
      = p.f * (p.slopeN η * p.Nn η) := by
    simp only [CO2RRBVParams.slopeN, CO2RRBVParams.Nn]
    field_simp
  rw [hval] at hl
  exact hl

theorem hasDerivAt_Dd (η : ℝ) :
    HasDerivAt (fun t => p.Dd t) (p.f * (p.slopeD η * p.Dd η)) η := by
  have hv := p.hasDerivAt_kVm η
  have hh := p.hasDerivAt_kHp η
  have hsum : HasDerivAt (fun t => p.kVm t + p.kHp t)
      (p.kVm η * ((p.αV - 1) * p.f) + p.kHp η * (p.αH * p.f)) η := hv.add hh
  have hl : HasDerivAt (fun t => p.Dd t)
      (p.kVm η * ((p.αV - 1) * p.f) + p.kHp η * (p.αH * p.f)) η := by
    simpa only [CO2RRBVParams.Dd] using hsum
  have hD0 : p.kVm η + p.kHp η ≠ 0 := by
    have hh' := p.Dd_pos η
    simp only [CO2RRBVParams.Dd] at hh'
    exact ne_of_gt hh'
  have hval : p.kVm η * ((p.αV - 1) * p.f) + p.kHp η * (p.αH * p.f)
      = p.f * (p.slopeD η * p.Dd η) := by
    simp only [CO2RRBVParams.slopeD, CO2RRBVParams.Dd]
    field_simp
  rw [hval] at hl
  exact hl

theorem hasDerivAt_log_Nn (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Nn t)) (p.f * p.slopeN η) η := by
  have hN := p.hasDerivAt_Nn η
  have hpos : p.Nn η ≠ 0 := ne_of_gt (p.Nn_pos η)
  have hlog := hN.log hpos
  have hval : p.f * (p.slopeN η * p.Nn η) / p.Nn η = p.f * p.slopeN η := by
    field_simp
  rw [hval] at hlog
  exact hlog

theorem hasDerivAt_log_Dd (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Dd t)) (p.f * p.slopeD η) η := by
  have hD := p.hasDerivAt_Dd η
  have hpos : p.Dd η ≠ 0 := ne_of_gt (p.Dd_pos η)
  have hlog := hD.log hpos
  have hval : p.f * (p.slopeD η * p.Dd η) / p.Dd η = p.f * p.slopeD η := by
    field_simp
  rw [hval] at hlog
  exact hlog

theorem hasDerivAt_log_Ss (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Ss t)) (p.f * p.slopeS η) η := by
  have hN := p.hasDerivAt_Nn η
  have hD := p.hasDerivAt_Dd η
  have hsum := hN.add hD
  have hpos : p.Ss η ≠ 0 := ne_of_gt (p.Ss_pos η)
  have hlog : HasDerivAt (fun t => Real.log (p.Ss t))
      ((p.f * (p.slopeN η * p.Nn η) + p.f * (p.slopeD η * p.Dd η)) / p.Ss η) η := by
    simpa only [CO2RRBVParams.Ss, Pi.add_apply] using hsum.log hpos
  have hval : (p.f * (p.slopeN η * p.Nn η) + p.f * (p.slopeD η * p.Dd η)) / p.Ss η
      = p.f * p.slopeS η := by
    simp only [CO2RRBVParams.slopeS]
    field_simp
  rw [hval] at hlog
  exact hlog

theorem hasDerivAt_log_rH (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).rH))
      (p.f * (p.slopeN η - p.slopeD η)) η := by
  have key : (fun t => Real.log ((p.ratesAt t).rH))
      = fun t => Real.log (p.Nn t) - Real.log (p.Dd t) := by
    funext t
    simp only [CO2RRBVParams.ratesAt, CO2RRHERRates.rH, CO2RRBVParams.Nn, CO2RRBVParams.Dd]
    exact Real.log_div (ne_of_gt (p.Nn_pos t)) (ne_of_gt (p.Dd_pos t))
  rw [key]
  have h := (p.hasDerivAt_log_Nn η).sub (p.hasDerivAt_log_Dd η)
  have hval : p.f * p.slopeN η - p.f * p.slopeD η = p.f * (p.slopeN η - p.slopeD η) := by
    ring
  rw [hval] at h
  exact h

theorem hasDerivAt_log_onePlusRH (η : ℝ) :
    HasDerivAt (fun t => Real.log (1 + (p.ratesAt t).rH))
      (p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η)) η := by
  have key : (fun t => Real.log (1 + (p.ratesAt t).rH))
      = fun t => Real.log (p.Ss t) - Real.log (p.Dd t) := by
    funext t
    have h1 : 1 + (p.ratesAt t).rH = p.Ss t / p.Dd t := by
      have hD0 : p.kVm t + p.kHp t ≠ 0 := by
        have hh := p.Dd_pos t
        simp only [CO2RRBVParams.Dd] at hh
        exact ne_of_gt hh
      simp only [CO2RRBVParams.ratesAt, CO2RRHERRates.rH, CO2RRBVParams.Ss, CO2RRBVParams.Nn,
        CO2RRBVParams.Dd]
      field_simp
      ring
    rw [h1, Real.log_div (ne_of_gt (p.Ss_pos t)) (ne_of_gt (p.Dd_pos t))]
  rw [key]
  have h := (p.hasDerivAt_log_Ss η).sub (p.hasDerivAt_log_Dd η)
  have hS0 : p.Ss η ≠ 0 := ne_of_gt (p.Ss_pos η)
  have hval : p.f * p.slopeS η - p.f * p.slopeD η
      = p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) := by
    simp only [CO2RRBVParams.slopeS]
    field_simp
    simp only [CO2RRBVParams.Ss]
    ring
  rw [hval] at h
  exact h

end CO2RRBVParams

/-- **Theorem 3C (auxiliary HER sensitivity bounds).** The potential log-derivatives of the
effective HER coverage ratio and of `1 + r_H` are bounded by `±1` per unit `f η`, reflecting the
shared Volmer/Heyrovsky transfer coefficients. -/
theorem co2rr_her_log_deriv_bounds (p : CO2RRBVParams) (η : ℝ) :
    -1 ≤ (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).rH)) η ∧
      (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).rH)) η ≤ 1 ∧
      -1 ≤ (1 / p.f) * deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η ∧
      (1 / p.f) * deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η ≤ 1 := by
  have h1 := p.hasDerivAt_log_rH η
  have h2 := p.hasDerivAt_log_onePlusRH η
  have d1 : deriv (fun t => Real.log ((p.ratesAt t).rH)) η
      = p.f * (p.slopeN η - p.slopeD η) := h1.deriv
  have d2 : deriv (fun t => Real.log (1 + (p.ratesAt t).rH)) η
      = p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) := h2.deriv
  have hN := p.slopeN_mem η
  have hD := p.slopeD_mem η
  have hSpos : 0 < p.Ss η := p.Ss_pos η
  have hNpos : 0 ≤ p.Nn η := (p.Nn_pos η).le
  have hratio0 : 0 ≤ p.Nn η / p.Ss η := div_nonneg hNpos hSpos.le
  have hratio1 : p.Nn η / p.Ss η ≤ 1 := by
    rw [div_le_one hSpos]
    simp only [CO2RRBVParams.Ss]
    linarith [(p.Dd_pos η)]
  rw [d1, d2]
  have e1 : (1 / p.f) * (p.f * (p.slopeN η - p.slopeD η)) = p.slopeN η - p.slopeD η := by
    have hf : p.f ≠ 0 := ne_of_gt p.f_pos
    field_simp
  have e2 : (1 / p.f) * (p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η))
      = (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) := by
    have hf : p.f ≠ 0 := ne_of_gt p.f_pos
    field_simp
  rw [e1, e2]
  have hd : -1 ≤ p.slopeN η - p.slopeD η ∧ p.slopeN η - p.slopeD η ≤ 1 := by
    constructor <;> linarith [hN.1, hN.2, hD.1, hD.2]
  have hq : (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) ≤ 1 := by
    nlinarith [hd.2, hd.1, hratio0, hratio1]
  have hq2 : -1 ≤ (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) := by
    nlinarith [hd.1, hratio0, hratio1]
  exact ⟨hd.1, hd.2, hq2, hq⟩

/-! ### Rate-constant positivity at the parameter level -/

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

theorem kVp_pos (η : ℝ) : 0 < p.kVp η := bvForward_pos p.kV0p_pos p.αV p.f η
theorem kVm_pos (η : ℝ) : 0 < p.kVm η := bvReverse_pos p.kV0m_pos p.αV p.f η
theorem kHp_pos (η : ℝ) : 0 < p.kHp η := bvForward_pos p.kH0p_pos p.αH p.f η
theorem kHm_pos (η : ℝ) : 0 < p.kHm η := bvReverse_pos p.kH0m_pos p.αH p.f η
theorem kAp_pos (η : ℝ) : 0 < p.kAp η := bvForward_pos p.kA0p_pos (p.αA / 2) (2 * p.f) η
theorem kAm_pos (η : ℝ) : 0 < p.kAm η := bvReverse_pos p.kA0m_pos (p.αA / 2) (2 * p.f) η
theorem k1_pos (η : ℝ) : 0 < p.k1 η := bvForward_pos p.k10_pos p.α1 p.f η
theorem k1d_pos (η : ℝ) : 0 < p.k1d η := bvForward_pos p.k1d0_pos p.α1d p.f η
theorem k2_pos (η : ℝ) : 0 < p.k2 η := bvForward_pos p.k20_pos p.α2 p.f η
theorem k2d_pos (η : ℝ) : 0 < p.k2d η := bvForward_pos p.k2d0_pos p.α2d p.f η

/-- `(1/f) d ln(1 + r_H)/dη`. -/
def slope1r (η : ℝ) : ℝ := (p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η

/-- `k_Am + k_1`. -/
def Am1 (η : ℝ) : ℝ := p.kAm η + p.k1 η

/-- `(1/f) d ln(k_Am + k_1)/dη`. -/
def slopeAm1 (η : ℝ) : ℝ := (p.kAm η * (p.αA - 2) + p.k1 η * p.α1) / p.Am1 η

theorem slope1r_mem (η : ℝ) : p.slope1r η ∈ Set.Icc (-1) 1 := by
  have hN := p.slopeN_mem η
  have hD := p.slopeD_mem η
  have hSpos : 0 < p.Ss η := p.Ss_pos η
  have hNpos : 0 ≤ p.Nn η := (p.Nn_pos η).le
  have hr0 : 0 ≤ p.Nn η / p.Ss η := div_nonneg hNpos hSpos.le
  have hr1 : p.Nn η / p.Ss η ≤ 1 := by
    rw [div_le_one hSpos]
    simp only [CO2RRBVParams.Ss]
    linarith [(p.Dd_pos η)]
  have hd : -1 ≤ p.slopeN η - p.slopeD η ∧ p.slopeN η - p.slopeD η ≤ 1 := by
    constructor <;> linarith [hN.1, hN.2, hD.1, hD.2]
  simp only [CO2RRBVParams.slope1r]
  constructor
  · rw [mul_div_assoc]
    have hlow : (-1) * (p.Nn η / p.Ss η) ≤ (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) :=
      mul_le_mul_of_nonneg_right hd.1 hr0
    have hone : -1 ≤ (-1) * (p.Nn η / p.Ss η) := by nlinarith [hr1]
    linarith
  · rw [mul_div_assoc]
    have hup : (p.slopeN η - p.slopeD η) * (p.Nn η / p.Ss η) ≤ 1 * (p.Nn η / p.Ss η) :=
      mul_le_mul_of_nonneg_right hd.2 hr0
    linarith [hr1]

theorem Am1_pos (η : ℝ) : 0 < p.Am1 η := by
  have h1 := p.kAm_pos η
  have h2 := p.k1_pos η
  simp only [CO2RRBVParams.Am1]
  linarith

theorem slopeAm1_mem (η : ℝ) : p.slopeAm1 η ∈ Set.Icc (p.αA - 2) p.α1 := by
  have h1 := p.kAm_pos η
  have h2 := p.k1_pos η
  have hA := p.αA_mem
  have h1m := p.α1_mem
  have hApos : 0 < p.kAm η + p.k1 η := by linarith
  constructor
  · have key : 0 ≤ p.kAm η * (p.α1 - (p.αA - 2)) :=
      mul_nonneg h1.le (by linarith [h1m.1, hA.2])
    simp only [CO2RRBVParams.slopeAm1, CO2RRBVParams.Am1]
    rw [le_div_iff₀ hApos]
    nlinarith
  · have key : 0 ≤ p.k1 η * (p.α1 - (p.αA - 2)) :=
      mul_nonneg h2.le (by linarith [h1m.1, hA.2])
    simp only [CO2RRBVParams.slopeAm1, CO2RRBVParams.Am1]
    rw [div_le_iff₀ hApos]
    nlinarith

theorem hasDerivAt_Am1 (η : ℝ) :
    HasDerivAt (fun t => p.Am1 t) (p.f * (p.slopeAm1 η * p.Am1 η)) η := by
  have hv := p.hasDerivAt_kAm η
  have hh := p.hasDerivAt_k1 η
  have hsum : HasDerivAt (fun t => p.kAm t + p.k1 t)
      (p.kAm η * ((p.αA - 2) * p.f) + p.k1 η * (p.α1 * p.f)) η := hv.add hh
  have hl : HasDerivAt (fun t => p.Am1 t)
      (p.kAm η * ((p.αA - 2) * p.f) + p.k1 η * (p.α1 * p.f)) η := by
    simpa only [CO2RRBVParams.Am1] using hsum
  have hA0 : p.kAm η + p.k1 η ≠ 0 := by
    have hh' := p.Am1_pos η
    simp only [CO2RRBVParams.Am1] at hh'
    exact ne_of_gt hh'
  have hval : p.kAm η * ((p.αA - 2) * p.f) + p.k1 η * (p.α1 * p.f)
      = p.f * (p.slopeAm1 η * p.Am1 η) := by
    simp only [CO2RRBVParams.slopeAm1, CO2RRBVParams.Am1]
    field_simp
  rw [hval] at hl
  exact hl

theorem hasDerivAt_rH (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).rH)
      ((p.ratesAt η).rH * (p.f * (p.slopeN η - p.slopeD η))) η := by
  have hN := p.hasDerivAt_Nn η
  have hD := p.hasDerivAt_Dd η
  have hDne : p.Dd η ≠ 0 := ne_of_gt (p.Dd_pos η)
  have hq := hN.div hD hDne
  have hfun : (fun t => (p.ratesAt t).rH) = fun t => p.Nn t / p.Dd t := by
    funext t
    simp only [CO2RRBVParams.ratesAt, CO2RRHERRates.rH, CO2RRBVParams.Nn, CO2RRBVParams.Dd]
  rw [hfun]
  convert hq using 1
  have hN0 : p.kVp η + p.kHm η ≠ 0 := by
    have h := p.Nn_pos η
    simp only [CO2RRBVParams.Nn] at h
    exact ne_of_gt h
  have hD0 : p.kVm η + p.kHp η ≠ 0 := by
    have h := p.Dd_pos η
    simp only [CO2RRBVParams.Dd] at h
    exact ne_of_gt h
  simp only [CO2RRBVParams.slopeN, CO2RRBVParams.slopeD, CO2RRBVParams.Nn, CO2RRBVParams.Dd,
    CO2RRBVParams.ratesAt, CO2RRHERRates.rH]
  field_simp

end CO2RRBVParams

end
end FormalChemResearch.ElectrocatalysisLimits
