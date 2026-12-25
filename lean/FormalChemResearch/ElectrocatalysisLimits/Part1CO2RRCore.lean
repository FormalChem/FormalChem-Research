/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: five-species CO2RR(C1/C2)/HER mass-action network, unique positive
steady state, and tight chi-controlled C2/C1 selectivity bounds.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Common
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry

noncomputable section

/-! ## §1. The 5-species mass-action network and its 5-dimensional vector field -/

/-- Positive rate structure of the shared-site CO2RR(C1/C2)/HER network.

Species: vacancy `*`, `*H`, `*CO`, `*CHO`, monodentate `*OCCOH`.
Steps: Volmer, Heyrovsky (both reversible), two-electron CO2 activation
(reversible), C1 hydrogenation, C1 desorption, proton-coupled bimolecular
C-C dimerization, C2 desorption (the last four irreversible). -/
structure CO2RRHERRates where
  /-- Volmer forward rate constant. -/
  kVp : ℝ
  /-- Volmer reverse rate constant. -/
  kVm : ℝ
  /-- Heyrovsky forward rate constant. -/
  kHp : ℝ
  /-- Heyrovsky reverse rate constant. -/
  kHm : ℝ
  /-- CO2 activation forward rate constant (absorbs bulk CO2 activity). -/
  kAp : ℝ
  /-- CO2 activation reverse rate constant. -/
  kAm : ℝ
  /-- C1 hydrogenation `*CO -> *CHO`. -/
  k1 : ℝ
  /-- C1 desorption. -/
  k1d : ℝ
  /-- Bimolecular C-C dimerization `2 *CO -> *OCCOH + *`. -/
  k2 : ℝ
  /-- C2 desorption. -/
  k2d : ℝ
  kVp_pos : 0 < kVp
  kVm_pos : 0 < kVm
  kHp_pos : 0 < kHp
  kHm_pos : 0 < kHm
  kAp_pos : 0 < kAp
  kAm_pos : 0 < kAm
  k1_pos : 0 < k1
  k1d_pos : 0 < k1d
  k2_pos : 0 < k2
  k2d_pos : 0 < k2d

/-- The explicitly frozen 5-dimensional mass-action vector field.
Order of components: vacancy, `*H`, `*CO`, `*CHO`, `*OCCOH`. -/
def co2rrVF (r : CO2RRHERRates) (s h c y z : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (-(r.kVp + r.kHm + r.kAp) * s + (r.kVm + r.kHp) * h + r.kAm * c + r.k1d * y
      + r.k2 * c ^ 2 + r.k2d * z,
    (r.kVp + r.kHm) * s - (r.kVm + r.kHp) * h,
    r.kAp * s - (r.kAm + r.k1) * c - 2 * r.k2 * c ^ 2,
    r.k1 * c - r.k1d * y,
    r.k2 * c ^ 2 - r.k2d * z)

/-- Site conservation: the five components of the vector field sum to zero identically. -/
theorem co2rrVF_sum_eq_zero (r : CO2RRHERRates) (s h c y z : ℝ) :
    (co2rrVF r s h c y z).1 + (co2rrVF r s h c y z).2.1
        + (co2rrVF r s h c y z).2.2.1 + (co2rrVF r s h c y z).2.2.2.1
        + (co2rrVF r s h c y z).2.2.2.2 = 0 := by
  simp only [co2rrVF]
  ring

namespace CO2RRHERRates

variable (r : CO2RRHERRates)

/-- Effective HER coverage ratio `(kVp + kHm)/(kVm + kHp)`. -/
def rH : ℝ := (r.kVp + r.kHm) / (r.kVm + r.kHp)

/-- The HER coverage enhancement factor `1 + r_H`. -/
def onePlusRH : ℝ := 1 + r.rH

/-- Linear coefficient of the reduced quadratic for `θ_CO`. -/
def Q1 : ℝ := (1 + r.rH) * ((r.kAm + r.k1) / r.kAp) + 1 + r.k1 / r.k1d

/-- Quadratic coefficient of the reduced quadratic for `θ_CO`. -/
def Q2 : ℝ := (1 + r.rH) * ((2 * r.k2) / r.kAp) + r.k2 / r.k2d

/-- Closed-form positive `*CO` coverage. -/
def steadyCO : ℝ := 2 / (r.Q1 + Real.sqrt (r.Q1 ^ 2 + 4 * r.Q2))

/-- Closed-form positive vacancy coverage. -/
def steadyVac : ℝ := ((r.kAm + r.k1) * r.steadyCO + 2 * r.k2 * r.steadyCO ^ 2) / r.kAp

/-- Closed-form positive `*H` coverage. -/
def steadyH : ℝ := r.rH * r.steadyVac

/-- Closed-form positive `*CHO` coverage. -/
def steadyCHO : ℝ := (r.k1 / r.k1d) * r.steadyCO

/-- Closed-form positive monodentate `*OCCOH` coverage. -/
def steadyOCCOH : ℝ := (r.k2 / r.k2d) * r.steadyCO ^ 2

/-- C1 carbon flux `k1 * θ_CO`. -/
def fluxC1 : ℝ := r.k1 * r.steadyCO

/-- C2 carbon flux `k2 * θ_CO^2`. -/
def fluxC2 : ℝ := r.k2 * r.steadyCO ^ 2

/-- Branching ratio `J_C2 / J_C1`. -/
def branchRatio : ℝ := r.fluxC2 / r.fluxC1

/-- Carbon selectivity fraction entering the C2 channel. -/
def carbonSelectivityC2 : ℝ := (2 * r.fluxC2) / (r.fluxC1 + 2 * r.fluxC2)

/-- Dimensionless bimolecular dimerization competition number `chi`. -/
def chi : ℝ := (r.k2 / r.k1 ^ 2) * (r.kAp / (1 + r.rH))

end CO2RRHERRates

namespace CO2RRHERRates

variable (r : CO2RRHERRates)

theorem rH_pos : 0 < r.rH := by
  simp only [CO2RRHERRates.rH]
  exact div_pos (by linarith [r.kVp_pos, r.kHm_pos]) (by linarith [r.kVm_pos, r.kHp_pos])

theorem onePlusRH_pos : 0 < r.onePlusRH := by
  simp only [CO2RRHERRates.onePlusRH]
  linarith [r.rH_pos]

theorem Q1_gt_one : 1 < r.Q1 := by
  have hA : 0 < r.kAm + r.k1 := by linarith [r.kAm_pos, r.k1_pos]
  have h1 : 0 < (1 + r.rH) * ((r.kAm + r.k1) / r.kAp) :=
    mul_pos r.onePlusRH_pos (div_pos hA r.kAp_pos)
  have h2 : 0 < r.k1 / r.k1d := div_pos r.k1_pos r.k1d_pos
  simp only [CO2RRHERRates.Q1]
  linarith

theorem Q1_pos : 0 < r.Q1 := by linarith [r.Q1_gt_one]

theorem Q2_pos : 0 < r.Q2 := by
  have h1 : 0 < (1 + r.rH) * ((2 * r.k2) / r.kAp) :=
    mul_pos r.onePlusRH_pos (div_pos (by linarith [r.k2_pos]) r.kAp_pos)
  have h2 : 0 < r.k2 / r.k2d := div_pos r.k2_pos r.k2d_pos
  simp only [CO2RRHERRates.Q2]
  linarith

theorem sqrt_arg_nonneg : 0 ≤ r.Q1 ^ 2 + 4 * r.Q2 := by
  have := r.Q2_pos
  nlinarith [sq_nonneg r.Q1]

theorem steadyCO_denom_pos : 0 < r.Q1 + Real.sqrt (r.Q1 ^ 2 + 4 * r.Q2) := by
  have h1 := r.Q1_pos
  have h2 := Real.sqrt_nonneg (r.Q1 ^ 2 + 4 * r.Q2)
  linarith

theorem steadyCO_pos : 0 < r.steadyCO := by
  simp only [CO2RRHERRates.steadyCO]
  exact div_pos two_pos r.steadyCO_denom_pos

/-- The reduced quadratic `Q2 θ_CO^2 + Q1 θ_CO = 1` holds exactly at `steadyCO`. -/
theorem steadyCO_quadratic : r.Q2 * r.steadyCO ^ 2 + r.Q1 * r.steadyCO = 1 := by
  set d := Real.sqrt (r.Q1 ^ 2 + 4 * r.Q2) with hdd
  have hd : d ^ 2 = r.Q1 ^ 2 + 4 * r.Q2 := Real.sq_sqrt r.sqrt_arg_nonneg
  have hden : 0 < r.Q1 + d := r.steadyCO_denom_pos
  have hne : r.Q1 + d ≠ 0 := ne_of_gt hden
  have hne2 : (r.Q1 + d) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hkey : (r.Q1 + d) ^ 2 = 4 * r.Q2 + 2 * r.Q1 ^ 2 + 2 * r.Q1 * d := by
    rw [add_sq, hd]; ring
  have hsc : r.steadyCO = 2 / (r.Q1 + d) := by
    simp only [CO2RRHERRates.steadyCO, hdd]
  rw [hsc, div_pow]
  field_simp
  linarith [hkey]

theorem steadyVac_pos : 0 < r.steadyVac := by
  have hA : 0 < r.kAm + r.k1 := by linarith [r.kAm_pos, r.k1_pos]
  have h1 : 0 < (r.kAm + r.k1) * r.steadyCO := mul_pos hA r.steadyCO_pos
  have hcs : 0 < r.steadyCO ^ 2 := pow_pos r.steadyCO_pos 2
  have h2 : 0 < 2 * r.k2 * r.steadyCO ^ 2 := by nlinarith [r.k2_pos]
  simp only [CO2RRHERRates.steadyVac]
  exact div_pos (by linarith) r.kAp_pos

theorem steadyH_pos : 0 < r.steadyH := by
  simp only [CO2RRHERRates.steadyH]
  exact mul_pos r.rH_pos r.steadyVac_pos

theorem steadyCHO_pos : 0 < r.steadyCHO := by
  simp only [CO2RRHERRates.steadyCHO]
  exact mul_pos (div_pos r.k1_pos r.k1d_pos) r.steadyCO_pos

theorem steadyOCCOH_pos : 0 < r.steadyOCCOH := by
  have h : 0 < r.steadyCO ^ 2 := pow_pos r.steadyCO_pos 2
  simp only [CO2RRHERRates.steadyOCCOH]
  exact mul_pos (div_pos r.k2_pos r.k2d_pos) h

/-! ### Componentwise steady-state equations -/

theorem steady_Fh :
    (r.kVp + r.kHm) * r.steadyVac - (r.kVm + r.kHp) * r.steadyH = 0 := by
  have hne : r.kVm + r.kHp ≠ 0 := by linarith [r.kVm_pos, r.kHp_pos]
  simp only [CO2RRHERRates.steadyH, CO2RRHERRates.rH]
  field_simp
  ring

theorem steady_Fy : r.k1 * r.steadyCO - r.k1d * r.steadyCHO = 0 := by
  have hne : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  simp only [CO2RRHERRates.steadyCHO]
  field_simp
  ring

theorem steady_Fz : r.k2 * r.steadyCO ^ 2 - r.k2d * r.steadyOCCOH = 0 := by
  have hne : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  simp only [CO2RRHERRates.steadyOCCOH]
  field_simp
  ring

theorem steady_Fc :
    r.kAp * r.steadyVac - (r.kAm + r.k1) * r.steadyCO - 2 * r.k2 * r.steadyCO ^ 2 = 0 := by
  have hne : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  simp only [CO2RRHERRates.steadyVac]
  field_simp
  ring

theorem steady_Fs :
    -(r.kVp + r.kHm + r.kAp) * r.steadyVac + (r.kVm + r.kHp) * r.steadyH
        + r.kAm * r.steadyCO + r.k1d * r.steadyCHO + r.k2 * r.steadyCO ^ 2
        + r.k2d * r.steadyOCCOH = 0 := by
  have hFh := r.steady_Fh
  have hFc := r.steady_Fc
  have hFy := r.steady_Fy
  have hFz := r.steady_Fz
  linarith

/-- The closed-form steady state is a genuine steady state of the 5-dimensional field. -/
theorem steady_state_eq :
    co2rrVF r r.steadyVac r.steadyH r.steadyCO r.steadyCHO r.steadyOCCOH = (0, 0, 0, 0, 0) := by
  have hFs := r.steady_Fs
  have hFh := r.steady_Fh
  have hFc := r.steady_Fc
  have hFy := r.steady_Fy
  have hFz := r.steady_Fz
  simp only [co2rrVF]
  exact Prod.ext hFs (Prod.ext hFh (Prod.ext hFc (Prod.ext hFy hFz)))

/-- The closed-form steady state lies in the interior `Δ_+^4` (all components positive). -/
theorem steady_state_pos :
    0 < r.steadyVac ∧ 0 < r.steadyH ∧ 0 < r.steadyCO ∧ 0 < r.steadyCHO
      ∧ 0 < r.steadyOCCOH :=
  ⟨r.steadyVac_pos, r.steadyH_pos, r.steadyCO_pos, r.steadyCHO_pos, r.steadyOCCOH_pos⟩

/-- The closed-form steady state has unit total coverage. -/
theorem steady_sum_one :
    r.steadyVac + r.steadyH + r.steadyCO + r.steadyCHO + r.steadyOCCOH = 1 := by
  have hq := r.steadyCO_quadratic
  have hne : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have hne1 : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  have hne2 : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  have hne3 : r.kVm + r.kHp ≠ 0 := by linarith [r.kVm_pos, r.kHp_pos]
  simp only [CO2RRHERRates.steadyVac, CO2RRHERRates.steadyH, CO2RRHERRates.rH,
    CO2RRHERRates.steadyCHO, CO2RRHERRates.steadyOCCOH, CO2RRHERRates.Q1,
    CO2RRHERRates.Q2] at hq ⊢
  field_simp at hq ⊢
  nlinarith [hq]

/-! ### Uniqueness of the nonnegative steady state -/

/-- A strictly positive-coefficient quadratic has at most one nonnegative root. -/
theorem eq_of_quadratic_eq_one {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h1 : a * c ^ 2 + b * c = 1) (h2 : a * d ^ 2 + b * d = 1) : c = d := by
  have hprod : (c - d) * (a * (c + d) + b) = 0 := by nlinarith [h1, h2]
  have hpos : 0 < a * (c + d) + b := by nlinarith [ha, hb, hc, hd]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith

/-- Any nonnegative steady state with unit total coverage equals the closed-form one. -/
theorem eq_steady_of_steady {s h c y z : ℝ} (_hs : 0 ≤ s) (_hh : 0 ≤ h) (hc : 0 ≤ c)
    (_hy : 0 ≤ y) (_hz : 0 ≤ z) (hsum : s + h + c + y + z = 1)
    (hVF : co2rrVF r s h c y z = (0, 0, 0, 0, 0)) :
    (s, h, c, y, z) = (r.steadyVac, r.steadyH, r.steadyCO, r.steadyCHO, r.steadyOCCOH) := by
  simp only [co2rrVF, Prod.mk.injEq] at hVF
  obtain ⟨hFs, hFh, hFc, hFy, hFz⟩ := hVF
  have hD : r.kVm + r.kHp ≠ 0 := by linarith [r.kVm_pos, r.kHp_pos]
  have hA : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have h1d : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  have h2d : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  -- `*H` in terms of the vacancy coverage
  have hh' : h = r.rH * s := by
    have hEq : (r.kVm + r.kHp) * h = (r.kVp + r.kHm) * s := by linarith
    simp only [CO2RRHERRates.rH]
    rw [div_mul_eq_mul_div, eq_div_iff hD]
    linarith
  -- `*CHO` in terms of the `*CO` coverage
  have hy' : y = (r.k1 / r.k1d) * c := by
    have hEq : r.k1d * y = r.k1 * c := by linarith
    rw [div_mul_eq_mul_div, eq_div_iff h1d]
    linarith
  -- `*OCCOH` in terms of the `*CO` coverage
  have hz' : z = (r.k2 / r.k2d) * c ^ 2 := by
    have hEq : r.k2d * z = r.k2 * c ^ 2 := by linarith
    rw [div_mul_eq_mul_div, eq_div_iff h2d]
    linarith
  -- vacancy coverage in terms of the `*CO` coverage
  have hs' : s = ((r.kAm + r.k1) * c + 2 * r.k2 * c ^ 2) / r.kAp := by
    have hEq : r.kAp * s = (r.kAm + r.k1) * c + 2 * r.k2 * c ^ 2 := by linarith
    rw [eq_div_iff hA]
    linarith
  -- the `*CO` coverage satisfies the reduced quadratic
  have hquad : r.Q2 * c ^ 2 + r.Q1 * c = 1 := by
    rw [hh', hy', hz', hs'] at hsum
    simp only [CO2RRHERRates.Q1, CO2RRHERRates.Q2, CO2RRHERRates.rH] at hsum ⊢
    field_simp at hsum ⊢
    nlinarith [hsum]
  have hcstar : c = r.steadyCO :=
    eq_of_quadratic_eq_one r.Q2_pos r.Q1_pos hc (le_of_lt r.steadyCO_pos) hquad
      r.steadyCO_quadratic
  subst hcstar
  have hsval : s = r.steadyVac := by
    rw [hs']
    simp only [CO2RRHERRates.steadyVac]
  have hhval : h = r.steadyH := by
    rw [hh', hsval]
    simp only [CO2RRHERRates.steadyH]
  have hyval : y = r.steadyCHO := by
    rw [hy']
    simp only [CO2RRHERRates.steadyCHO]
  have hzval : z = r.steadyOCCOH := by
    rw [hz']
    simp only [CO2RRHERRates.steadyOCCOH]
  rw [hsval, hhval, hyval, hzval]

end CO2RRHERRates

/-- **Theorem 3A.** The 5-species mass-action system has a unique positive steady state
in the interior of the simplex `Δ^4`; the closed form is strictly positive, sums to one,
satisfies the exact reduced quadratic `Q2 θ_CO^2 + Q1 θ_CO = 1`, satisfies all five
steady-state equations, and is the unique nonnegative steady state with unit coverage. -/
theorem co2rr_unique_positive_steady_state (r : CO2RRHERRates) :
    (0 < r.steadyVac ∧ 0 < r.steadyH ∧ 0 < r.steadyCO ∧ 0 < r.steadyCHO
        ∧ 0 < r.steadyOCCOH) ∧
      (r.steadyVac + r.steadyH + r.steadyCO + r.steadyCHO + r.steadyOCCOH = 1) ∧
      (r.Q2 * r.steadyCO ^ 2 + r.Q1 * r.steadyCO = 1) ∧
      co2rrVF r r.steadyVac r.steadyH r.steadyCO r.steadyCHO r.steadyOCCOH = (0, 0, 0, 0, 0) ∧
      (∀ s h c y z : ℝ, 0 ≤ s → 0 ≤ h → 0 ≤ c → 0 ≤ y → 0 ≤ z →
        s + h + c + y + z = 1 → co2rrVF r s h c y z = (0, 0, 0, 0, 0) →
        (s, h, c, y, z) =
          (r.steadyVac, r.steadyH, r.steadyCO, r.steadyCHO, r.steadyOCCOH)) :=
  ⟨r.steady_state_pos, r.steady_sum_one, r.steadyCO_quadratic, r.steady_state_eq,
    fun _ _ _ _ _ hs hh hc hy hz hsum hVF =>
      r.eq_steady_of_steady hs hh hc hy hz hsum hVF⟩

end

end FormalChemResearch.ElectrocatalysisLimits

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry

noncomputable section

/-! ## §2. Theorem 3B: chi-controlled tight C2/C1 selectivity bounds -/

namespace CO2RRHERRates

variable (r : CO2RRHERRates)

/-- The `*CO` coverage is strictly below one. -/
theorem steadyCO_lt_one : r.steadyCO < 1 := by
  have hsum := r.steady_sum_one
  have h1 := r.steadyVac_pos
  have h2 := r.steadyH_pos
  have h3 := r.steadyCHO_pos
  have h4 := r.steadyOCCOH_pos
  linarith

/-- The branching ratio in reduced form `k2 θ_CO / k1`. -/
theorem branchRatio_eq : r.branchRatio = r.k2 * r.steadyCO / r.k1 := by
  have hc : r.steadyCO ≠ 0 := ne_of_gt r.steadyCO_pos
  have hk : r.k1 ≠ 0 := ne_of_gt r.k1_pos
  simp only [CO2RRHERRates.branchRatio, CO2RRHERRates.fluxC1, CO2RRHERRates.fluxC2]
  field_simp

theorem branchRatio_pos : 0 < r.branchRatio := by
  rw [r.branchRatio_eq]
  exact div_pos (mul_pos r.k2_pos r.steadyCO_pos) r.k1_pos

theorem chi_pos : 0 < r.chi := by
  have h1 : 0 < r.k2 / r.k1 ^ 2 := div_pos r.k2_pos (pow_pos r.k1_pos 2)
  have h2 : 0 < r.kAp / (1 + r.rH) := div_pos r.kAp_pos r.onePlusRH_pos
  simp only [CO2RRHERRates.chi]
  exact mul_pos h1 h2

/-- The strictly positive slack left over by the reduced quadratic. -/
def slack : ℝ :=
  (1 + r.rH) * r.kAm * r.steadyCO / r.kAp + r.steadyCO + (r.k1 / r.k1d) * r.steadyCO
    + (r.k2 / r.k2d) * r.steadyCO ^ 2

theorem slack_pos : 0 < r.slack := by
  have h1 : 0 < (1 + r.rH) * r.kAm * r.steadyCO / r.kAp :=
    div_pos (mul_pos (mul_pos r.onePlusRH_pos r.kAm_pos) r.steadyCO_pos) r.kAp_pos
  have h2 : 0 < (r.k1 / r.k1d) * r.steadyCO :=
    mul_pos (div_pos r.k1_pos r.k1d_pos) r.steadyCO_pos
  have h3 : 0 < (r.k2 / r.k2d) * r.steadyCO ^ 2 :=
    mul_pos (div_pos r.k2_pos r.k2d_pos) (pow_pos r.steadyCO_pos 2)
  have h0 := r.steadyCO_pos
  simp only [CO2RRHERRates.slack]
  linarith

/-- Carbon flux captured by the C1/C2 channels, normalised by `chi`. -/
def Ccap : ℝ := (1 + r.rH) * r.steadyCO * (r.k1 + 2 * r.k2 * r.steadyCO) / r.kAp

/-- The branching ratio equals `chi` times the captured carbon fraction. -/
theorem chi_mul_Ccap : r.chi * r.Ccap = r.branchRatio + 2 * r.branchRatio ^ 2 := by
  have hc : r.steadyCO ≠ 0 := ne_of_gt r.steadyCO_pos
  have hk1 : r.k1 ≠ 0 := ne_of_gt r.k1_pos
  have hkA : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have h1r : 1 + r.rH ≠ 0 := ne_of_gt r.onePlusRH_pos
  rw [r.branchRatio_eq]
  simp only [CO2RRHERRates.chi, CO2RRHERRates.Ccap]
  field_simp

/-- The reduced quadratic rewritten with the captured carbon fraction. -/
theorem Ccap_add_slack : r.Ccap + r.slack = 1 := by
  have hq := r.steadyCO_quadratic
  have hA : r.kAp ≠ 0 := ne_of_gt r.kAp_pos
  have h1d : r.k1d ≠ 0 := ne_of_gt r.k1d_pos
  have h2d : r.k2d ≠ 0 := ne_of_gt r.k2d_pos
  simp only [CO2RRHERRates.Ccap, CO2RRHERRates.slack, CO2RRHERRates.Q1,
    CO2RRHERRates.Q2] at hq ⊢
  field_simp at hq ⊢
  nlinarith [hq]

/-- The competition-number deficit is exactly `chi` times the positive quadratic slack. -/
theorem chi_sub_branchRatio :
    r.chi - r.branchRatio - 2 * r.branchRatio ^ 2 = r.chi * r.slack := by
  have hU := r.Ccap_add_slack
  have ha := r.chi_mul_Ccap
  have hC : r.Ccap = 1 - r.slack := by linarith
  calc r.chi - r.branchRatio - 2 * r.branchRatio ^ 2
      = r.chi - (r.branchRatio + 2 * r.branchRatio ^ 2) := by ring
    _ = r.chi - r.chi * r.Ccap := by rw [ha]
    _ = r.chi * (1 - r.Ccap) := by ring
    _ = r.chi * r.slack := by rw [hC]; ring

/-- `R + 2 R^2 < chi` is equivalent to the positive-root bound `R < (sqrt(1+8 chi) - 1)/4`. -/
theorem branchRatio_lt_sqrt_root :
    r.branchRatio < (Real.sqrt (1 + 8 * r.chi) - 1) / 4 := by
  set d := Real.sqrt (1 + 8 * r.chi) with hdd
  have hd2 : d ^ 2 = 1 + 8 * r.chi := Real.sq_sqrt (by linarith [r.chi_pos])
  have hdnn : 0 ≤ d := Real.sqrt_nonneg _
  have ha : 2 * ((d - 1) / 4) ^ 2 + (d - 1) / 4 = r.chi := by
    rw [show (2 * ((d - 1) / 4) ^ 2 + (d - 1) / 4) = (d - 1) * (d + 1) / 8 by ring]
    rw [show (d - 1) * (d + 1) = d ^ 2 - 1 by ring, hd2]
    ring
  have hd1 : 1 ≤ d := by nlinarith [hd2, hdnn, r.chi_pos]
  have hann : 0 ≤ (d - 1) / 4 := by linarith
  have hkey : r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi := by
    have hsub := r.chi_sub_branchRatio
    have hsp := r.slack_pos
    have hcp := r.chi_pos
    have hprod : 0 < r.chi * r.slack := mul_pos hcp hsp
    linarith
  have hfac :
      2 * r.branchRatio ^ 2 + r.branchRatio - (2 * ((d - 1) / 4) ^ 2 + (d - 1) / 4) =
        (r.branchRatio - (d - 1) / 4) * (2 * (r.branchRatio + (d - 1) / 4) + 1) := by
    ring
  have hpos : 0 < 2 * (r.branchRatio + (d - 1) / 4) + 1 := by
    have := le_of_lt r.branchRatio_pos
    linarith
  have hneg : (r.branchRatio - (d - 1) / 4) * (2 * (r.branchRatio + (d - 1) / 4) + 1) < 0 := by
    rw [← hfac]
    linarith [hkey, ha]
  rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · linarith
  · linarith

/-- The two closed forms of the tight selectivity bound coincide. -/
theorem chi_bound_eq :
    (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) =
      (Real.sqrt (1 + 8 * r.chi) - 1) / 4 := by
  set d := Real.sqrt (1 + 8 * r.chi) with hdd
  have hd2 : d ^ 2 = 1 + 8 * r.chi := Real.sq_sqrt (by linarith [r.chi_pos])
  have hdne : 1 + d ≠ 0 := by
    have := Real.sqrt_nonneg (1 + 8 * r.chi)
    linarith
  field_simp
  nlinarith [hd2]

theorem branchRatio_lt_k2_div_k1 : r.branchRatio < r.k2 / r.k1 := by
  rw [r.branchRatio_eq, div_lt_div_iff_of_pos_right r.k1_pos]
  simpa using mul_lt_mul_of_pos_left r.steadyCO_lt_one r.k2_pos

/-- Carbon selectivity as a function of the branching ratio. -/
theorem carbonSelectivityC2_eq :
    r.carbonSelectivityC2 = 2 * r.branchRatio / (1 + 2 * r.branchRatio) := by
  have hc : r.steadyCO ≠ 0 := ne_of_gt r.steadyCO_pos
  have hk1 : r.k1 ≠ 0 := ne_of_gt r.k1_pos
  have hk2 : r.k2 ≠ 0 := ne_of_gt r.k2_pos
  simp only [CO2RRHERRates.carbonSelectivityC2, CO2RRHERRates.branchRatio,
    CO2RRHERRates.fluxC1, CO2RRHERRates.fluxC2]
  field_simp

theorem carbonSelectivityC2_pos : 0 < r.carbonSelectivityC2 := by
  rw [r.carbonSelectivityC2_eq]
  have hR := r.branchRatio_pos
  exact div_pos (by linarith) (by linarith)

theorem carbonSelectivityC2_lt_one : r.carbonSelectivityC2 < 1 := by
  rw [r.carbonSelectivityC2_eq, div_lt_one (by linarith [r.branchRatio_pos])]
  linarith [r.branchRatio_pos]

end CO2RRHERRates

/-- The elementary square-root bound `sqrt (1 + x) ≤ 1 + x / 2` for `x ≥ 0`. -/
theorem sqrt_one_add_le (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

/-- The strictly positive-rate parameter family used to prove `epsilon`-tightness:
`kVp = kHp = 2`, `kVm = kHm = 1` (so `r_H = 1`), `kAp = 2`, `kAm = 1`,
`k1 = k1d = M`, `k2 = k2d = χ₀ M^2`. -/
def co2rrEpsRates (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) : CO2RRHERRates where
  kVp := 2
  kVm := 1
  kHp := 2
  kHm := 1
  kAp := 2
  kAm := 1
  k1 := M
  k1d := M
  k2 := χ₀ * M ^ 2
  k2d := χ₀ * M ^ 2
  kVp_pos := two_pos
  kVm_pos := one_pos
  kHp_pos := two_pos
  kHm_pos := one_pos
  kAp_pos := two_pos
  kAm_pos := one_pos
  k1_pos := hM
  k1d_pos := hM
  k2_pos := mul_pos hχ₀ (pow_pos hM 2)
  k2d_pos := mul_pos hχ₀ (pow_pos hM 2)

theorem co2rrEpsRates_chi (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).chi = χ₀ := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  simp only [co2rrEpsRates, CO2RRHERRates.chi, CO2RRHERRates.rH]
  field_simp
  ring

theorem co2rrEpsRates_Q1 (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).Q1 = M + 3 := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  simp only [co2rrEpsRates, CO2RRHERRates.Q1, CO2RRHERRates.rH]
  field_simp
  ring

theorem co2rrEpsRates_Q2 (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).Q2 = 2 * χ₀ * M ^ 2 + 1 := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hχ0 : χ₀ ≠ 0 := ne_of_gt hχ₀
  simp only [co2rrEpsRates, CO2RRHERRates.Q2, CO2RRHERRates.rH]
  field_simp
  ring

theorem co2rrEpsRates_branchRatio (χ₀ M : ℝ) (hχ₀ : 0 < χ₀) (hM : 0 < M) :
    (co2rrEpsRates χ₀ M hχ₀ hM).branchRatio =
      2 * χ₀ * M / (M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)) := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  have hc : (co2rrEpsRates χ₀ M hχ₀ hM).steadyCO ≠ 0 :=
    ne_of_gt (co2rrEpsRates χ₀ M hχ₀ hM).steadyCO_pos
  have h1 := co2rrEpsRates_Q1 χ₀ M hχ₀ hM
  have h2 := co2rrEpsRates_Q2 χ₀ M hχ₀ hM
  have hsc : (co2rrEpsRates χ₀ M hχ₀ hM).steadyCO
      = 2 / (M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)) := by
    simp only [CO2RRHERRates.steadyCO]
    rw [h1, h2]
    rw [show (M + 3) ^ 2 + 4 * (2 * χ₀ * M ^ 2 + 1)
        = (M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4 by ring]
  rw [(co2rrEpsRates χ₀ M hχ₀ hM).branchRatio_eq, hsc]
  simp only [co2rrEpsRates]
  field_simp

/-- **Theorem 3B (bounds).** The branching ratio `R = J_C2/J_C1` obeys the tight
`chi`-controlled bounds `R + 2 R^2 < chi`, `R < 2 chi/(1 + sqrt(1 + 8 chi))`,
`R < (sqrt(1+8 chi) - 1)/4` and `R < k2/k1`. -/
theorem co2rr_selectivity_upper_bound (r : CO2RRHERRates) :
    r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi ∧
      r.branchRatio < (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) ∧
      r.branchRatio < (Real.sqrt (1 + 8 * r.chi) - 1) / 4 ∧
      r.branchRatio < r.k2 / r.k1 := by
  have hsub := r.chi_sub_branchRatio
  have hsp := r.slack_pos
  have hcp := r.chi_pos
  have hprod : 0 < r.chi * r.slack := mul_pos hcp hsp
  have h1 : r.branchRatio + 2 * r.branchRatio ^ 2 < r.chi := by linarith
  have h3 := r.branchRatio_lt_sqrt_root
  have h2 : r.branchRatio < (2 * r.chi) / (1 + Real.sqrt (1 + 8 * r.chi)) := by
    rw [r.chi_bound_eq]
    exact h3
  exact ⟨h1, h2, h3, r.branchRatio_lt_k2_div_k1⟩

/-- **Theorem 3B (carbon selectivity).** The C2 carbon fraction is bounded by
`1 - 2/(1 + sqrt(1 + 8 chi))`. -/
theorem co2rr_carbon_selectivity_bound (r : CO2RRHERRates) :
    r.carbonSelectivityC2 < 1 - 2 / (1 + Real.sqrt (1 + 8 * r.chi)) := by
  set d := Real.sqrt (1 + 8 * r.chi) with hdd
  have hd2 : d ^ 2 = 1 + 8 * r.chi := Real.sq_sqrt (by linarith [r.chi_pos])
  have hdnn : 0 ≤ d := Real.sqrt_nonneg _
  have hR := r.branchRatio_lt_sqrt_root
  have hRnn : 0 ≤ r.branchRatio := le_of_lt r.branchRatio_pos
  have hR4 : 4 * r.branchRatio < d - 1 := by linarith
  have hdpos : 0 < 1 + d := by linarith
  rw [r.carbonSelectivityC2_eq]
  rw [show 1 - 2 / (1 + d) = (d - 1) / (1 + d) by
    field_simp
    ring]
  rw [div_lt_div_iff₀ (by linarith) hdpos]
  linarith

/-- **Theorem 3B (strictly positive-rate epsilon tightness).** For every `χ₀ > 0` and
`ε ∈ (0,1)` there are strictly positive rates with `chi = χ₀` whose branching ratio
exceeds `(1 - ε)` times the tight bound `2 χ₀/(1 + sqrt(1 + 8 χ₀))`. -/
theorem co2rr_selectivity_eps_tight (χ₀ : ℝ) (hχ₀ : 0 < χ₀) (ε : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : CO2RRHERRates, r.chi = χ₀ ∧
      r.branchRatio > (1 - ε) * ((2 * χ₀) / (1 + Real.sqrt (1 + 8 * χ₀))) := by
  set d := Real.sqrt (1 + 8 * χ₀) with hdd
  have hd2 : d ^ 2 = 1 + 8 * χ₀ := Real.sq_sqrt (by linarith)
  have hdnn : 0 ≤ d := Real.sqrt_nonneg _
  have hdpos : 0 < d := by nlinarith [hd2]
  set K := 3 + 19 / (2 * d) with hKK
  have hKpos : 0 < K := by rw [hKK]; positivity
  have hdenpos : 0 < ε * (1 + d) := by nlinarith [hε.1, hdpos]
  set M := max 1 ((1 - ε) * K / (ε * (1 + d)) + 1) with hMM
  have hM1 : 1 ≤ M := le_max_left (1 : ℝ) _
  have hMpos : 0 < M := by linarith
  have hMbig : (1 - ε) * K / (ε * (1 + d)) < M := by
    have hle : (1 - ε) * K / (ε * (1 + d)) + 1 ≤ M := le_max_right (1 : ℝ) _
    linarith
  have hprod : (1 - ε) * K < M * (ε * (1 + d)) := by
    rw [div_lt_iff₀ hdenpos] at hMbig
    linarith
  refine ⟨co2rrEpsRates χ₀ M hχ₀ hMpos, co2rrEpsRates_chi χ₀ M hχ₀ hMpos, ?_⟩
  rw [co2rrEpsRates_branchRatio χ₀ M hχ₀ hMpos]
  have hB : (M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4 = d ^ 2 * M ^ 2 + (6 * M + 13) := by
    rw [hd2]; ring
  have hC : 6 * M + 13 ≤ 19 * M := by nlinarith [hM1]
  have hdM : 0 < d * M := mul_pos hdpos hMpos
  have hsq : Real.sqrt (d ^ 2 * M ^ 2 + (6 * M + 13)) ≤ d * M + 19 / (2 * d) := by
    have hx : 0 ≤ (6 * M + 13) / (d ^ 2 * M ^ 2) := by positivity
    have hfac : d ^ 2 * M ^ 2 + (6 * M + 13)
        = d ^ 2 * M ^ 2 * (1 + (6 * M + 13) / (d ^ 2 * M ^ 2)) := by
      have hdM2 : d ^ 2 * M ^ 2 ≠ 0 := by positivity
      field_simp
    have hsq_dM : Real.sqrt (d ^ 2 * M ^ 2) = d * M := by
      rw [show d ^ 2 * M ^ 2 = (d * M) ^ 2 by ring]
      exact Real.sqrt_sq (le_of_lt hdM)
    have hstep :
        Real.sqrt (d ^ 2 * M ^ 2 + (6 * M + 13)) ≤ d * M + (6 * M + 13) / (2 * (d * M)) := by
      rw [hfac, Real.sqrt_mul (by positivity), hsq_dM]
      calc d * M * Real.sqrt (1 + (6 * M + 13) / (d ^ 2 * M ^ 2))
          ≤ d * M * (1 + (6 * M + 13) / (d ^ 2 * M ^ 2) / 2) := by
            have hle := sqrt_one_add_le ((6 * M + 13) / (d ^ 2 * M ^ 2)) hx
            nlinarith [hdM]
        _ = d * M + (6 * M + 13) / (2 * (d * M)) := by
            have hdM2 : d * M ≠ 0 := ne_of_gt hdM
            field_simp
    refine le_trans hstep ?_
    have hpos : 0 < 2 * (d * M) := by positivity
    have hdiv : (6 * M + 13) / (2 * (d * M)) ≤ 19 * M / (2 * (d * M)) := by
      rw [div_le_div_iff_of_pos_right hpos]
      exact hC
    calc d * M + (6 * M + 13) / (2 * (d * M)) ≤ d * M + 19 * M / (2 * (d * M)) := by
          linarith
      _ = d * M + 19 / (2 * d) := by
          have hdM2 : d * M ≠ 0 := ne_of_gt hdM
          field_simp
  have hsqrt_bound : Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4) ≤ d * M + 19 / (2 * d) := by
    rw [hB]
    exact hsq
  have hden_le : M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4) ≤ (1 + d) * M + K := by
    rw [hKK]
    linarith [hsqrt_bound]
  have hden1 : 0 < M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4) := by
    have hnn := Real.sqrt_nonneg ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)
    linarith
  have hden2 : 0 < (1 + d) * M + K := by
    rw [hKK]
    have : 0 < (1 + d) * M := by nlinarith [hdpos, hMpos]
    have h2 : 0 < 19 / (2 * d) := by positivity
    linarith
  have hmono : 2 * χ₀ * M / ((1 + d) * M + K)
      ≤ 2 * χ₀ * M / (M + 3 + Real.sqrt ((M + 3) ^ 2 + 8 * χ₀ * M ^ 2 + 4)) :=
    div_le_div_of_nonneg_left (by positivity) hden1 hden_le
  have hstrict : (1 - ε) * ((2 * χ₀) / (1 + d)) < 2 * χ₀ * M / ((1 + d) * M + K) := by
    have hlin : 0 < 1 + d := by linarith
    rw [show (1 - ε) * ((2 * χ₀) / (1 + d)) = 2 * χ₀ * (1 - ε) / (1 + d) by
      field_simp]
    rw [div_lt_div_iff₀ hlin hden2]
    nlinarith [hprod, hχ₀, hdpos, hε.1, hε.2]
  linarith

end
end FormalChemResearch.ElectrocatalysisLimits
