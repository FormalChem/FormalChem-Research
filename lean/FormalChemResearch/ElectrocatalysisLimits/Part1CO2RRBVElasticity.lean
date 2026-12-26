module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part I: nonlinear dimerization elasticity identity and convex-hull potential
sensitivity envelope for the CO2RR/HER network.
-/

public import FormalChemResearch.ElectrocatalysisLimits.Part1CO2RRBV

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry

noncomputable section

/-! ### Reduction-coefficient slopes -/

/-- If `g` is positive everywhere and `log g` has derivative `g'`, then `g` has derivative
`g η * g'` (chain rule for `exp ∘ log = id`). -/
theorem hasDerivAt_of_forall_pos_log {g : ℝ → ℝ} {g' η : ℝ} (hpos : ∀ t, 0 < g t)
    (h : HasDerivAt (fun t => Real.log (g t)) g' η) : HasDerivAt g (g η * g') η := by
  have h2 : HasDerivAt (fun t => Real.exp (Real.log (g t))) (Real.exp (Real.log (g η)) * g') η :=
    h.exp
  have hfun : (fun t => Real.exp (Real.log (g t))) = g := by
    funext t
    exact Real.exp_log (hpos t)
  rw [hfun, Real.exp_log (hpos η)] at h2
  exact h2

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

/-- The first (HER-coupled) summand of `Q1`: `(1 + r_H)(k_Am + k_1)/k_A^+`. -/
def T1 (η : ℝ) : ℝ := (1 + (p.ratesAt η).rH) * p.Am1 η / p.kAp η

/-- `(1/f) d ln T1/dη`. -/
def slopeT1 (η : ℝ) : ℝ := p.slope1r η + p.slopeAm1 η - p.αA

/-- The third (desorption) summand of `Q1`: `k_1/k_1d`. -/
def T3 (η : ℝ) : ℝ := p.k1 η / p.k1d η

/-- `(1/f) d ln T3/dη`. -/
def slopeT3 (_η : ℝ) : ℝ := p.α1 - p.α1d

/-- The first (HER-coupled) summand of `Q2`: `(1 + r_H)(2 k_2)/k_A^+`. -/
def U1 (η : ℝ) : ℝ := (1 + (p.ratesAt η).rH) * (2 * p.k2 η) / p.kAp η

/-- `(1/f) d ln U1/dη`. -/
def slopeU1 (η : ℝ) : ℝ := p.slope1r η + p.α2 - p.αA

/-- The second (desorption) summand of `Q2`: `k_2/k_2d`. -/
def U2 (η : ℝ) : ℝ := p.k2 η / p.k2d η

/-- `(1/f) d ln U2/dη`. -/
def slopeU2 (_η : ℝ) : ℝ := p.α2 - p.α2d

/-- `(1/f) d ln Q1/dη`. -/
def slopeQ1 (η : ℝ) : ℝ := (p.T1 η * p.slopeT1 η + p.T3 η * p.slopeT3 η) / (p.ratesAt η).Q1

/-- `(1/f) d ln Q2/dη`. -/
def slopeQ2 (η : ℝ) : ℝ := (p.U1 η * p.slopeU1 η + p.U2 η * p.slopeU2 η) / (p.ratesAt η).Q2

theorem T1_pos (η : ℝ) : 0 < p.T1 η := by
  have hA := p.Am1_pos η
  have hu : 0 < 1 + (p.ratesAt η).rH := by
    have := (p.ratesAt η).rH_pos
    linarith
  have hk := p.kAp_pos η
  simp only [CO2RRBVParams.T1]
  positivity

theorem T3_pos (η : ℝ) : 0 < p.T3 η := by
  have h1 := p.k1_pos η
  have h2 := p.k1d_pos η
  simp only [CO2RRBVParams.T3]
  positivity

theorem U1_pos (η : ℝ) : 0 < p.U1 η := by
  have hk := p.k2_pos η
  have hu : 0 < 1 + (p.ratesAt η).rH := by
    have := (p.ratesAt η).rH_pos
    linarith
  have hkA := p.kAp_pos η
  simp only [CO2RRBVParams.U1]
  positivity

theorem U2_pos (η : ℝ) : 0 < p.U2 η := by
  have h1 := p.k2_pos η
  have h2 := p.k2d_pos η
  simp only [CO2RRBVParams.U2]
  positivity

theorem Q1_eq (η : ℝ) : (p.ratesAt η).Q1 = p.T1 η + 1 + p.T3 η := by
  have hkAp0 : p.kAp η ≠ 0 := ne_of_gt (p.kAp_pos η)
  have hk1d0 : p.k1d η ≠ 0 := ne_of_gt (p.k1d_pos η)
  simp only [CO2RRHERRates.Q1, CO2RRBVParams.T1, CO2RRBVParams.Am1, CO2RRBVParams.T3,
    CO2RRBVParams.ratesAt]
  field_simp

theorem Q2_eq (η : ℝ) : (p.ratesAt η).Q2 = p.U1 η + p.U2 η := by
  have hkAp0 : p.kAp η ≠ 0 := ne_of_gt (p.kAp_pos η)
  have hk2d0 : p.k2d η ≠ 0 := ne_of_gt (p.k2d_pos η)
  simp only [CO2RRHERRates.Q2, CO2RRBVParams.U1, CO2RRBVParams.U2, CO2RRBVParams.ratesAt]
  field_simp

/-! #### Log-derivatives of the individual rate constants -/

theorem hasDerivAt_log_kAp (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.kAp t)) (p.αA * p.f) η := by
  have h := (p.hasDerivAt_kAp η).log (ne_of_gt (p.kAp_pos η))
  have hkApne : p.kAp η ≠ 0 := ne_of_gt (p.kAp_pos η)
  have hval : p.kAp η * (p.αA * p.f) / p.kAp η = p.αA * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k1 t)) (p.α1 * p.f) η := by
  have h := (p.hasDerivAt_k1 η).log (ne_of_gt (p.k1_pos η))
  have hk1ne : p.k1 η ≠ 0 := ne_of_gt (p.k1_pos η)
  have hval : p.k1 η * (p.α1 * p.f) / p.k1 η = p.α1 * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k1d (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k1d t)) (p.α1d * p.f) η := by
  have h := (p.hasDerivAt_k1d η).log (ne_of_gt (p.k1d_pos η))
  have hk1dne : p.k1d η ≠ 0 := ne_of_gt (p.k1d_pos η)
  have hval : p.k1d η * (p.α1d * p.f) / p.k1d η = p.α1d * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k2 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k2 t)) (p.α2 * p.f) η := by
  have h := (p.hasDerivAt_k2 η).log (ne_of_gt (p.k2_pos η))
  have hk2ne : p.k2 η ≠ 0 := ne_of_gt (p.k2_pos η)
  have hval : p.k2 η * (p.α2 * p.f) / p.k2 η = p.α2 * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_k2d (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.k2d t)) (p.α2d * p.f) η := by
  have h := (p.hasDerivAt_k2d η).log (ne_of_gt (p.k2d_pos η))
  have hk2dne : p.k2d η ≠ 0 := ne_of_gt (p.k2d_pos η)
  have hval : p.k2d η * (p.α2d * p.f) / p.k2d η = p.α2d * p.f := by field_simp
  rwa [hval] at h

theorem hasDerivAt_log_Am1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.Am1 t)) (p.f * p.slopeAm1 η) η := by
  have h := (p.hasDerivAt_Am1 η).log (ne_of_gt (p.Am1_pos η))
  have hAmne : p.Am1 η ≠ 0 := ne_of_gt (p.Am1_pos η)
  have hval : p.f * (p.slopeAm1 η * p.Am1 η) / p.Am1 η = p.f * p.slopeAm1 η := by field_simp
  rwa [hval] at h

/-! #### Log-derivatives of the reduction summands -/

theorem hasDerivAt_log_T1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.T1 t)) (p.f * p.slopeT1 η) η := by
  have key : (fun t => Real.log (p.T1 t))
      = fun t => Real.log (1 + (p.ratesAt t).rH) + Real.log (p.Am1 t) - Real.log (p.kAp t) := by
    funext t
    have hu : 0 < 1 + (p.ratesAt t).rH := by
      have := (p.ratesAt t).rH_pos
      linarith
    have hv : 0 < p.Am1 t := p.Am1_pos t
    have hw : 0 < p.kAp t := p.kAp_pos t
    simp only [CO2RRBVParams.T1]
    rw [Real.log_div (mul_ne_zero hu.ne' hv.ne') hw.ne', Real.log_mul hu.ne' hv.ne']
  rw [key]
  have h := ((p.hasDerivAt_log_onePlusRH η).add (p.hasDerivAt_log_Am1 η)).sub
    (p.hasDerivAt_log_kAp η)
  have hval : p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) + p.f * p.slopeAm1 η
        - p.αA * p.f = p.f * p.slopeT1 η := by
    simp only [CO2RRBVParams.slopeT1, CO2RRBVParams.slope1r]
    ring
  rwa [hval] at h

theorem hasDerivAt_log_T3 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.T3 t)) (p.f * p.slopeT3 η) η := by
  have key : (fun t => Real.log (p.T3 t)) = fun t => Real.log (p.k1 t) - Real.log (p.k1d t) := by
    funext t
    have h1 : 0 < p.k1 t := p.k1_pos t
    have h2 : 0 < p.k1d t := p.k1d_pos t
    simp only [CO2RRBVParams.T3]
    rw [Real.log_div h1.ne' h2.ne']
  rw [key]
  have h := (p.hasDerivAt_log_k1 η).sub (p.hasDerivAt_log_k1d η)
  have hval : p.α1 * p.f - p.α1d * p.f = p.f * p.slopeT3 η := by
    simp only [CO2RRBVParams.slopeT3]
    ring
  rwa [hval] at h

theorem hasDerivAt_log_U1 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.U1 t)) (p.f * p.slopeU1 η) η := by
  have key : (fun t => Real.log (p.U1 t))
      = fun t => Real.log (1 + (p.ratesAt t).rH) + Real.log 2 + Real.log (p.k2 t)
          - Real.log (p.kAp t) := by
    funext t
    have hu : 0 < 1 + (p.ratesAt t).rH := by
      have := (p.ratesAt t).rH_pos
      linarith
    have hk : 0 < p.k2 t := p.k2_pos t
    have hw : 0 < p.kAp t := p.kAp_pos t
    simp only [CO2RRBVParams.U1]
    rw [Real.log_div (mul_ne_zero hu.ne' (mul_ne_zero two_ne_zero hk.ne')) hw.ne',
      Real.log_mul hu.ne' (mul_ne_zero two_ne_zero hk.ne'), Real.log_mul two_ne_zero hk.ne']
    ring
  rw [key]
  have h := (((p.hasDerivAt_log_onePlusRH η).add
    (hasDerivAt_const η (Real.log 2))).add (p.hasDerivAt_log_k2 η)).sub
      (p.hasDerivAt_log_kAp η)
  have hval : p.f * ((p.slopeN η - p.slopeD η) * p.Nn η / p.Ss η) + 0 + p.α2 * p.f - p.αA * p.f
      = p.f * p.slopeU1 η := by
    simp only [CO2RRBVParams.slopeU1, CO2RRBVParams.slope1r]
    ring
  rwa [hval] at h

theorem hasDerivAt_log_U2 (η : ℝ) :
    HasDerivAt (fun t => Real.log (p.U2 t)) (p.f * p.slopeU2 η) η := by
  have key : (fun t => Real.log (p.U2 t)) = fun t => Real.log (p.k2 t) - Real.log (p.k2d t) := by
    funext t
    have h1 : 0 < p.k2 t := p.k2_pos t
    have h2 : 0 < p.k2d t := p.k2d_pos t
    simp only [CO2RRBVParams.U2]
    rw [Real.log_div h1.ne' h2.ne']
  rw [key]
  have h := (p.hasDerivAt_log_k2 η).sub (p.hasDerivAt_log_k2d η)
  have hval : p.α2 * p.f - p.α2d * p.f = p.f * p.slopeU2 η := by
    simp only [CO2RRBVParams.slopeU2]
    ring
  rwa [hval] at h

/-! #### Derivatives of the reduction summands -/

theorem hasDerivAt_T1 (η : ℝ) :
    HasDerivAt (fun t => p.T1 t) (p.f * (p.slopeT1 η * p.T1 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.T1_pos t) (p.hasDerivAt_log_T1 η)
  have hv : p.T1 η * (p.f * p.slopeT1 η) = p.f * (p.slopeT1 η * p.T1 η) := by ring
  rwa [hv] at h

theorem hasDerivAt_T3 (η : ℝ) :
    HasDerivAt (fun t => p.T3 t) (p.f * (p.slopeT3 η * p.T3 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.T3_pos t) (p.hasDerivAt_log_T3 η)
  have hv : p.T3 η * (p.f * p.slopeT3 η) = p.f * (p.slopeT3 η * p.T3 η) := by ring
  rwa [hv] at h

theorem hasDerivAt_U1 (η : ℝ) :
    HasDerivAt (fun t => p.U1 t) (p.f * (p.slopeU1 η * p.U1 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.U1_pos t) (p.hasDerivAt_log_U1 η)
  have hv : p.U1 η * (p.f * p.slopeU1 η) = p.f * (p.slopeU1 η * p.U1 η) := by ring
  rwa [hv] at h

theorem hasDerivAt_U2 (η : ℝ) :
    HasDerivAt (fun t => p.U2 t) (p.f * (p.slopeU2 η * p.U2 η)) η := by
  have h := hasDerivAt_of_forall_pos_log (fun t => p.U2_pos t) (p.hasDerivAt_log_U2 η)
  have hv : p.U2 η * (p.f * p.slopeU2 η) = p.f * (p.slopeU2 η * p.U2 η) := by ring
  rwa [hv] at h

/-! #### Derivatives of `Q1`, `Q2` and of their logarithms -/

theorem hasDerivAt_Q1 (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).Q1) (p.f * (p.slopeQ1 η * (p.ratesAt η).Q1)) η := by
  have h1 := p.hasDerivAt_T1 η
  have h3 := p.hasDerivAt_T3 η
  have hsum := (h1.add (hasDerivAt_const η (1 : ℝ))).add h3
  have hfun : (fun t => (p.ratesAt t).Q1) = fun t => p.T1 t + 1 + p.T3 t := by
    funext t
    exact p.Q1_eq t
  rw [hfun]
  convert hsum using 1
  have hT1 := p.T1_pos η
  have hT3 := p.T3_pos η
  have hQ1 : p.T1 η + 1 + p.T3 η ≠ 0 := by linarith
  simp only [CO2RRBVParams.slopeQ1]
  rw [p.Q1_eq η]
  field_simp
  ring

theorem hasDerivAt_Q2 (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).Q2) (p.f * (p.slopeQ2 η * (p.ratesAt η).Q2)) η := by
  have h1 := p.hasDerivAt_U1 η
  have h2 := p.hasDerivAt_U2 η
  have hsum := h1.add h2
  have hfun : (fun t => (p.ratesAt t).Q2) = fun t => p.U1 t + p.U2 t := by
    funext t
    exact p.Q2_eq t
  rw [hfun]
  convert hsum using 1
  have hU1 := p.U1_pos η
  have hU2 := p.U2_pos η
  have hQ2 : p.U1 η + p.U2 η ≠ 0 := by linarith
  simp only [CO2RRBVParams.slopeQ2]
  rw [p.Q2_eq η]
  field_simp

theorem hasDerivAt_log_Q1 (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).Q1)) (p.f * p.slopeQ1 η) η := by
  have hQ1ne : (p.ratesAt η).Q1 ≠ 0 := ne_of_gt (p.ratesAt η).Q1_pos
  have h := (p.hasDerivAt_Q1 η).log hQ1ne
  have hval : p.f * (p.slopeQ1 η * (p.ratesAt η).Q1) / (p.ratesAt η).Q1 = p.f * p.slopeQ1 η := by
    field_simp
  rwa [hval] at h

theorem hasDerivAt_log_Q2 (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).Q2)) (p.f * p.slopeQ2 η) η := by
  have hQ2ne : (p.ratesAt η).Q2 ≠ 0 := ne_of_gt (p.ratesAt η).Q2_pos
  have h := (p.hasDerivAt_Q2 η).log hQ2ne
  have hval : p.f * (p.slopeQ2 η * (p.ratesAt η).Q2) / (p.ratesAt η).Q2 = p.f * p.slopeQ2 η := by
    field_simp
  rwa [hval] at h
end CO2RRBVParams

/-- A two-weight convex combination is at most the larger of the two values. -/
theorem weighted2_le_max {w1 w2 a b : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w1 + w2 = 1) :
    w1 * a + w2 * b ≤ max a b := by
  have e1 : w1 * a ≤ w1 * max a b := mul_le_mul_of_nonneg_left (le_max_left a b) h1
  have e2 : w2 * b ≤ w2 * max a b := mul_le_mul_of_nonneg_left (le_max_right a b) h2
  have hs2 : w1 * max a b + w2 * max a b = max a b := by rw [← add_mul, hs, one_mul]
  linarith

/-- A two-weight convex combination is at least the smaller of the two values. -/
theorem weighted2_ge_min {w1 w2 a b : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hs : w1 + w2 = 1) :
    min a b ≤ w1 * a + w2 * b := by
  have e1 : w1 * min a b ≤ w1 * a := mul_le_mul_of_nonneg_left (min_le_left a b) h1
  have e2 : w2 * min a b ≤ w2 * b := mul_le_mul_of_nonneg_left (min_le_right a b) h2
  have hs2 : w1 * min a b + w2 * min a b = min a b := by rw [← add_mul, hs, one_mul]
  linarith

/-- A three-weight convex combination is at most the largest of the three values. -/
theorem weighted3_le_max {w1 w2 w3 a b c : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hs : w1 + w2 + w3 = 1) : w1 * a + w2 * b + w3 * c ≤ max (max a b) c := by
  have ha : a ≤ max (max a b) c := (le_max_left a b).trans (le_max_left _ _)
  have hb : b ≤ max (max a b) c := (le_max_right a b).trans (le_max_left _ _)
  have hc : c ≤ max (max a b) c := le_max_right _ _
  have e1 : w1 * a ≤ w1 * max (max a b) c := mul_le_mul_of_nonneg_left ha h1
  have e2 : w2 * b ≤ w2 * max (max a b) c := mul_le_mul_of_nonneg_left hb h2
  have e3 : w3 * c ≤ w3 * max (max a b) c := mul_le_mul_of_nonneg_left hc h3
  have hs2 : w1 * max (max a b) c + w2 * max (max a b) c + w3 * max (max a b) c
      = max (max a b) c := by rw [← add_mul, ← add_mul, hs, one_mul]
  linarith

/-- A three-weight convex combination is at least the smallest of the three values. -/
theorem weighted3_ge_min {w1 w2 w3 a b c : ℝ} (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hs : w1 + w2 + w3 = 1) : min (min a b) c ≤ w1 * a + w2 * b + w3 * c := by
  have ha : min (min a b) c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hb : min (min a b) c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hc : min (min a b) c ≤ c := min_le_right _ _
  have e1 : w1 * min (min a b) c ≤ w1 * a := mul_le_mul_of_nonneg_left ha h1
  have e2 : w2 * min (min a b) c ≤ w2 * b := mul_le_mul_of_nonneg_left hb h2
  have e3 : w3 * min (min a b) c ≤ w3 * c := mul_le_mul_of_nonneg_left hc h3
  have hs2 : w1 * min (min a b) c + w2 * min (min a b) c + w3 * min (min a b) c
      = min (min a b) c := by rw [← add_mul, ← add_mul, hs, one_mul]
  linarith

namespace CO2RRBVParams

variable (p : CO2RRBVParams)

/-- Lower envelope value for `q_1'`: `min(-3, alpha_1 - alpha_1d, 0)`. -/
def q1Min : ℝ := min (min (-3) 0) (p.α1 - p.α1d)

/-- Upper envelope value for `q_1'`: `max(1 + alpha_1 - alpha_A, alpha_1 - alpha_1d, 0)`. -/
def q1Max : ℝ := max (max (1 + p.α1 - p.αA) 0) (p.α1 - p.α1d)

/-- Lower envelope value for `q_2'`: `min(-1 + alpha_2 - alpha_A, alpha_2 - alpha_2d)`. -/
def q2Min : ℝ := min (-1 + p.α2 - p.αA) (p.α2 - p.α2d)

/-- Upper envelope value for `q_2'`: `max(1 + alpha_2 - alpha_A, alpha_2 - alpha_2d)`. -/
def q2Max : ℝ := max (1 + p.α2 - p.αA) (p.α2 - p.α2d)

theorem slopeT1_mem (η : ℝ) : p.slopeT1 η ∈ Set.Icc (-3) (1 + p.α1 - p.αA) := by
  have h1 := p.slope1r_mem η
  have h2 := p.slopeAm1_mem η
  simp only [CO2RRBVParams.slopeT1]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem slopeT3_mem (η : ℝ) : p.slopeT3 η ∈ Set.Icc (p.α1 - p.α1d) (p.α1 - p.α1d) :=
  ⟨le_rfl, le_rfl⟩

theorem slopeU1_mem (η : ℝ) : p.slopeU1 η ∈ Set.Icc (-1 + p.α2 - p.αA) (1 + p.α2 - p.αA) := by
  have h1 := p.slope1r_mem η
  simp only [CO2RRBVParams.slopeU1]
  constructor <;> linarith [h1.1, h1.2]

theorem slopeU2_mem (η : ℝ) : p.slopeU2 η ∈ Set.Icc (p.α2 - p.α2d) (p.α2 - p.α2d) :=
  ⟨le_rfl, le_rfl⟩

theorem slopeQ1_mem (η : ℝ) : p.slopeQ1 η ∈ Set.Icc p.q1Min p.q1Max := by
  have hQ1 := (p.ratesAt η).Q1_pos
  have hT1 := p.T1_pos η
  have hT3 := p.T3_pos η
  have hsum : p.T1 η + 1 + p.T3 η = (p.ratesAt η).Q1 := (p.Q1_eq η).symm
  have h1 : 0 ≤ p.T1 η / (p.ratesAt η).Q1 := div_nonneg hT1.le hQ1.le
  have h2 : 0 ≤ 1 / (p.ratesAt η).Q1 := by positivity
  have h3 : 0 ≤ p.T3 η / (p.ratesAt η).Q1 := div_nonneg hT3.le hQ1.le
  have hs : p.T1 η / (p.ratesAt η).Q1 + 1 / (p.ratesAt η).Q1 + p.T3 η / (p.ratesAt η).Q1 = 1 := by
    rw [← add_div, ← add_div, hsum]
    field_simp
  have hT1m := p.slopeT1_mem η
  have hT3m := p.slopeT3_mem η
  have hval : p.slopeQ1 η = p.T1 η / (p.ratesAt η).Q1 * p.slopeT1 η
      + 1 / (p.ratesAt η).Q1 * 0 + p.T3 η / (p.ratesAt η).Q1 * p.slopeT3 η := by
    simp only [CO2RRBVParams.slopeQ1]
    field_simp
    ring
  have hlo : p.q1Min ≤ min (min (p.slopeT1 η) 0) (p.slopeT3 η) := by
    refine le_min (le_min ?_ ?_) ?_
    · exact ((min_le_left _ _ : p.q1Min ≤ min (-3) 0).trans (min_le_left _ _)).trans hT1m.1
    · exact (min_le_left _ _ : p.q1Min ≤ min (-3) 0).trans (min_le_right _ _)
    · exact (min_le_right _ _ : p.q1Min ≤ p.α1 - p.α1d)
  have hhi : max (max (p.slopeT1 η) 0) (p.slopeT3 η) ≤ p.q1Max := by
    refine max_le (max_le ?_ ?_) ?_
    · exact hT1m.2.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _ : p.slopeT3 η ≤ p.q1Max)
  rw [hval]
  exact ⟨hlo.trans (weighted3_ge_min h1 h2 h3 hs), (weighted3_le_max h1 h2 h3 hs).trans hhi⟩

theorem slopeQ2_mem (η : ℝ) : p.slopeQ2 η ∈ Set.Icc p.q2Min p.q2Max := by
  have hQ2 := (p.ratesAt η).Q2_pos
  have hU1 := p.U1_pos η
  have hU2 := p.U2_pos η
  have hsum : p.U1 η + p.U2 η = (p.ratesAt η).Q2 := (p.Q2_eq η).symm
  have h1 : 0 ≤ p.U1 η / (p.ratesAt η).Q2 := div_nonneg hU1.le hQ2.le
  have h2 : 0 ≤ p.U2 η / (p.ratesAt η).Q2 := div_nonneg hU2.le hQ2.le
  have hs : p.U1 η / (p.ratesAt η).Q2 + p.U2 η / (p.ratesAt η).Q2 = 1 := by
    rw [← add_div, hsum]
    field_simp
  have hU1m := p.slopeU1_mem η
  have hU2m := p.slopeU2_mem η
  have hval : p.slopeQ2 η = p.U1 η / (p.ratesAt η).Q2 * p.slopeU1 η
      + p.U2 η / (p.ratesAt η).Q2 * p.slopeU2 η := by
    simp only [CO2RRBVParams.slopeQ2]
    field_simp
  have hlo : p.q2Min ≤ min (p.slopeU1 η) (p.slopeU2 η) :=
    le_min ((min_le_left _ _ : p.q2Min ≤ -1 + p.α2 - p.αA).trans hU1m.1)
      ((min_le_right _ _ : p.q2Min ≤ p.α2 - p.α2d).trans hU2m.1)
  have hhi : max (p.slopeU1 η) (p.slopeU2 η) ≤ p.q2Max :=
    max_le (hU1m.2.trans (le_max_left _ _)) (hU2m.2.trans (le_max_right _ _))
  rw [hval]
  exact ⟨hlo.trans (weighted2_ge_min h1 h2 hs), (weighted2_le_max h1 h2 hs).trans hhi⟩
/-- `Q1^2 + 4 Q2`, the discriminant inside the closed-form `θ_CO`. -/
def sqrtArg (η : ℝ) : ℝ := (p.ratesAt η).Q1 ^ 2 + 4 * (p.ratesAt η).Q2

/-- The denominator `Q1 + sqrt (Q1^2 + 4 Q2)` of the closed-form `θ_CO`. -/
def steadyCOden (η : ℝ) : ℝ := (p.ratesAt η).Q1 + Real.sqrt (p.sqrtArg η)

/-- Exact derivative of `Q1` at `η`. -/
def dQ1 (η : ℝ) : ℝ := p.f * (p.slopeQ1 η * (p.ratesAt η).Q1)

/-- Exact derivative of `Q2` at `η`. -/
def dQ2 (η : ℝ) : ℝ := p.f * (p.slopeQ2 η * (p.ratesAt η).Q2)

/-- Exact derivative of the closed-form `θ_CO` at `η`. -/
def dCO (η : ℝ) : ℝ :=
  -(2 * (p.dQ1 η + (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η)
      / (2 * Real.sqrt (p.sqrtArg η)))) / (p.steadyCOden η) ^ 2

theorem sqrtArg_pos (η : ℝ) : 0 < p.sqrtArg η := by
  have h := (p.ratesAt η).Q2_pos
  simp only [CO2RRBVParams.sqrtArg]
  nlinarith [sq_nonneg (p.ratesAt η).Q1]

theorem steadyCOden_pos (η : ℝ) : 0 < p.steadyCOden η := by
  have h1 := (p.ratesAt η).Q1_pos
  have h2 := Real.sqrt_nonneg (p.sqrtArg η)
  simp only [CO2RRBVParams.steadyCOden]
  linarith

/-- Exact derivative of the closed-form `θ_CO` (chain rule through the square root). -/
theorem hasDerivAt_steadyCO (η : ℝ) :
    HasDerivAt (fun t => (p.ratesAt t).steadyCO) (p.dCO η) η := by
  have hQ1 := p.hasDerivAt_Q1 η
  have hQ2 := p.hasDerivAt_Q2 η
  have hB : HasDerivAt (fun t => p.sqrtArg t) (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η) η := by
    have h := (hQ1.pow 2).add (hQ2.const_mul 4)
    have hfun : (fun t => p.sqrtArg t)
        = fun t => (p.ratesAt t).Q1 ^ 2 + 4 * (p.ratesAt t).Q2 := rfl
    rw [hfun]
    convert h using 1
    simp only [CO2RRBVParams.dQ1, CO2RRBVParams.dQ2]
    ring
  have hBpos : p.sqrtArg η ≠ 0 := ne_of_gt (p.sqrtArg_pos η)
  have hsqrt := hB.sqrt hBpos
  have hden : HasDerivAt (fun t => p.steadyCOden t)
      (p.dQ1 η + (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η)
        / (2 * Real.sqrt (p.sqrtArg η))) η := by
    have h := hQ1.add hsqrt
    have hfun : (fun t => p.steadyCOden t)
        = fun t => (p.ratesAt t).Q1 + Real.sqrt (p.sqrtArg t) := rfl
    rw [hfun]
    exact h
  have hdene : p.steadyCOden η ≠ 0 := ne_of_gt (p.steadyCOden_pos η)
  have hfin := (hden.inv hdene).const_mul 2
  have hfun : (fun t => (p.ratesAt t).steadyCO) = fun t => 2 * (p.steadyCOden t)⁻¹ := by
    funext t
    simp only [CO2RRHERRates.steadyCO, CO2RRBVParams.steadyCOden, CO2RRBVParams.sqrtArg,
      CO2RRBVParams.ratesAt, div_eq_mul_inv]
  rw [hfun]
  have hval : 2 * (-(p.dQ1 η + (2 * (p.ratesAt η).Q1 * p.dQ1 η + 4 * p.dQ2 η)
        / (2 * Real.sqrt (p.sqrtArg η))) / (p.steadyCOden η) ^ 2) = p.dCO η := by
    simp only [CO2RRBVParams.dCO]
    ring
  rwa [hval] at hfin

/-- `(1/f) · d ln Q1/dη`, in derivative form. -/
def q1' (η : ℝ) : ℝ := (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).Q1)) η

/-- `(1/f) · d ln Q2/dη`, in derivative form. -/
def q2' (η : ℝ) : ℝ := (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).Q2)) η

theorem q1'_eq (η : ℝ) : p.q1' η = p.slopeQ1 η := by
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  rw [CO2RRBVParams.q1', (p.hasDerivAt_log_Q1 η).deriv]
  field_simp

theorem q2'_eq (η : ℝ) : p.q2' η = p.slopeQ2 η := by
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  rw [CO2RRBVParams.q2', (p.hasDerivAt_log_Q2 η).deriv]
  field_simp

/-- Differentiating the exact reduced quadratic along the steady branch gives the linear
relation `(Q1 + 2 Q2 θ_CO) θ_CO' = -(Q1' θ_CO + Q2' θ_CO^2)`. -/
theorem steadyCO_quadratic_deriv (η : ℝ) :
    (p.ratesAt η).Q1 * p.dCO η + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO * p.dCO η
      = -(p.dQ1 η * (p.ratesAt η).steadyCO + p.dQ2 η * (p.ratesAt η).steadyCO ^ 2) := by
  have hQ1 := p.hasDerivAt_Q1 η
  have hQ2 := p.hasDerivAt_Q2 η
  have hc := p.hasDerivAt_steadyCO η
  have hcomp : HasDerivAt (fun t => (p.ratesAt t).Q2 * (p.ratesAt t).steadyCO ^ 2
      + (p.ratesAt t).Q1 * (p.ratesAt t).steadyCO)
      (p.dQ2 η * (p.ratesAt η).steadyCO ^ 2
        + (p.ratesAt η).Q2 * (2 * (p.ratesAt η).steadyCO ^ (2 - 1) * p.dCO η)
        + (p.dQ1 η * (p.ratesAt η).steadyCO + (p.ratesAt η).Q1 * p.dCO η)) η :=
    (hQ2.mul (hc.pow 2)).add (hQ1.mul hc)
  have hzero : HasDerivAt (fun t => (p.ratesAt t).Q2 * (p.ratesAt t).steadyCO ^ 2
      + (p.ratesAt t).Q1 * (p.ratesAt t).steadyCO) 0 η := by
    have hconst : (fun t => (p.ratesAt t).Q2 * (p.ratesAt t).steadyCO ^ 2
        + (p.ratesAt t).Q1 * (p.ratesAt t).steadyCO) = fun _ => (1 : ℝ) := by
      funext t
      exact (p.ratesAt t).steadyCO_quadratic
    rw [hconst]
    exact hasDerivAt_const η 1
  have hrel := hcomp.unique hzero
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hrel
  linarith [hrel]

theorem dCO_eq (η : ℝ) :
    p.dCO η = -(p.dQ1 η * (p.ratesAt η).steadyCO + p.dQ2 η * (p.ratesAt η).steadyCO ^ 2)
      / ((p.ratesAt η).Q1 + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO) := by
  have hrel := p.steadyCO_quadratic_deriv η
  have hQ1 := (p.ratesAt η).Q1_pos
  have hQ2 := (p.ratesAt η).Q2_pos
  have hc := (p.ratesAt η).steadyCO_pos
  have hcoef : (p.ratesAt η).Q1 + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO ≠ 0 := by
    have : 0 < (p.ratesAt η).Q1 + 2 * (p.ratesAt η).Q2 * (p.ratesAt η).steadyCO := by
      nlinarith
    exact ne_of_gt this
  rw [eq_div_iff hcoef]
  linarith [hrel]

/-- The logarithmic sensitivity of `θ_CO` in elasticity form. -/
theorem dCO_div_eq (η : ℝ) :
    p.dCO η / (p.ratesAt η).steadyCO
      = p.f * (-(((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
        / (1 + p.gammaNL η))) := by
  have hq := (p.ratesAt η).steadyCO_quadratic
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  have hQ2 := (p.ratesAt η).Q2_pos
  have hc := (p.ratesAt η).steadyCO_pos
  have hcne : (p.ratesAt η).steadyCO ≠ 0 := ne_of_gt hc
  have hγ : 1 + p.gammaNL η ≠ 0 := by
    have h := (p.gammaNL_mem η).1
    linarith
  have hcoef : (p.ratesAt η).Q1 + (p.ratesAt η).steadyCO * (p.ratesAt η).Q2 * 2 ≠ 0 := by
    have hpos : 0 < (p.ratesAt η).Q1 + (p.ratesAt η).steadyCO * (p.ratesAt η).Q2 * 2 := by
      have h1 := (p.ratesAt η).Q1_pos
      nlinarith [hQ2, hc]
    exact ne_of_gt hpos
  have hA : 1 - p.gammaNL η = (p.ratesAt η).Q1 * (p.ratesAt η).steadyCO := by
    simp only [CO2RRBVParams.gammaNL]
    linarith [hq]
  have hB : 1 + p.gammaNL η
      = (p.ratesAt η).steadyCO * ((p.ratesAt η).Q1 + (p.ratesAt η).steadyCO * (p.ratesAt η).Q2 * 2) := by
    simp only [CO2RRBVParams.gammaNL]
    nlinarith [hq]
  have hq1 := p.q1'_eq η
  have hq2 := p.q2'_eq η
  rw [p.dCO_eq η, hq1, hq2, hA, hB]
  simp only [CO2RRBVParams.dQ1, CO2RRBVParams.dQ2]
  field_simp
  simp only [CO2RRBVParams.gammaNL]
  ring

end CO2RRBVParams

/-- **Theorem 3C (elasticity identity).** Exact `HasDerivAt` formulas for `ln θ_CO` and
`ln R` along the steady branch, with the nonlinear dimerization weight
`γ_nl = Q2 θ_CO^2`. -/
theorem co2rr_elasticity_identity (p : CO2RRBVParams) (η : ℝ) :
    HasDerivAt (fun t => Real.log ((p.ratesAt t).steadyCO))
        (p.f * (-(((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η)))) η ∧
      HasDerivAt (fun t => Real.log ((p.ratesAt t).branchRatio))
        (p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η)))) η := by
  have hcne : (p.ratesAt η).steadyCO ≠ 0 := ne_of_gt (p.ratesAt η).steadyCO_pos
  have hk1 : p.k1 η ≠ 0 := ne_of_gt (p.k1_pos η)
  have hk2 : p.k2 η ≠ 0 := ne_of_gt (p.k2_pos η)
  constructor
  · have h := (p.hasDerivAt_steadyCO η).log hcne
    rwa [p.dCO_div_eq η] at h
  · have hlog : HasDerivAt (fun t => Real.log ((p.ratesAt t).branchRatio))
        (p.α2 * p.f + p.dCO η / (p.ratesAt η).steadyCO - p.α1 * p.f) η := by
      have key : (fun t => Real.log ((p.ratesAt t).branchRatio))
          = fun t => Real.log (p.k2 t) + Real.log ((p.ratesAt t).steadyCO)
              - Real.log (p.k1 t) := by
        funext t
        have h2 : 0 < p.k2 t := p.k2_pos t
        have h3 : 0 < (p.ratesAt t).steadyCO := (p.ratesAt t).steadyCO_pos
        have h4 : 0 < p.k1 t := p.k1_pos t
        have hb : (p.ratesAt t).branchRatio = p.k2 t * (p.ratesAt t).steadyCO / p.k1 t :=
          (p.ratesAt t).branchRatio_eq
        rw [hb, Real.log_div (mul_ne_zero h2.ne' h3.ne') h4.ne', Real.log_mul h2.ne' h3.ne']
      rw [key]
      have h := ((p.hasDerivAt_log_k2 η).add
        ((p.hasDerivAt_steadyCO η).log hcne)).sub (p.hasDerivAt_log_k1 η)
      exact h
    have hval : p.α2 * p.f + p.dCO η / (p.ratesAt η).steadyCO - p.α1 * p.f
        = p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
          / (1 + p.gammaNL η))) := by
      rw [p.dCO_div_eq η]
      ring
    rwa [hval] at hlog

/-- **Theorem 3C (global potential sensitivity envelope).** The C2/C1 branching ratio's
logarithmic potential sensitivity is confined to the exact convex-hull envelope, with the
elasticity weights satisfying `w1 + 2 w2 = 1`. -/
theorem co2rr_selectivity_sensitivity_envelope (p : CO2RRBVParams) (η : ℝ) :
    (p.α2 - p.α1) - max p.q1Max (p.q2Max / 2)
        ≤ (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η ∧
      (1 / p.f) * deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η
        ≤ (p.α2 - p.α1) - min p.q1Min (p.q2Min / 2) := by
  have hid := (co2rr_elasticity_identity p η).2
  have hd : deriv (fun t => Real.log ((p.ratesAt t).branchRatio)) η
      = p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η)
        / (1 + p.gammaNL η))) := hid.deriv
  have hf : p.f ≠ 0 := ne_of_gt p.f_pos
  rw [hd]
  have hkey : (1 / p.f) * (p.f * ((p.α2 - p.α1) - (((1 - p.gammaNL η) * p.q1' η
      + p.gammaNL η * p.q2' η) / (1 + p.gammaNL η))))
      = (p.α2 - p.α1) - ((1 - p.gammaNL η) * p.q1' η + p.gammaNL η * p.q2' η) / (1 + p.gammaNL η) := by
    field_simp
  rw [hkey]
  have hγ := p.gammaNL_mem η
  have hγpos : 0 < 1 + p.gammaNL η := by linarith [hγ.1]
  have hw1 : 0 ≤ (1 - p.gammaNL η) / (1 + p.gammaNL η) :=
    div_nonneg (by linarith [hγ.2]) hγpos.le
  have hw2 : 0 ≤ 2 * (p.gammaNL η / (1 + p.gammaNL η)) :=
    mul_nonneg two_pos.le (div_nonneg hγ.1.le hγpos.le)
  have hs : (1 - p.gammaNL η) / (1 + p.gammaNL η) + 2 * (p.gammaNL η / (1 + p.gammaNL η)) = 1 := by
    field_simp
    ring
  have hq1 := p.slopeQ1_mem η
  have hq2 := p.slopeQ2_mem η
  rw [p.q1'_eq η, p.q2'_eq η]
  have hrepr : p.α2 - p.α1 - ((1 - p.gammaNL η) * p.slopeQ1 η + p.gammaNL η * p.slopeQ2 η)
        / (1 + p.gammaNL η)
      = (p.α2 - p.α1) - ((1 - p.gammaNL η) / (1 + p.gammaNL η) * p.slopeQ1 η
        + 2 * (p.gammaNL η / (1 + p.gammaNL η)) * (p.slopeQ2 η / 2)) := by
    field_simp
  rw [hrepr]
  have hq1hi : p.slopeQ1 η ≤ p.q1Max := hq1.2
  have hq1lo : p.q1Min ≤ p.slopeQ1 η := hq1.1
  have hq2hi : p.slopeQ2 η / 2 ≤ p.q2Max / 2 := by linarith [hq2.2]
  have hq2lo : p.q2Min / 2 ≤ p.slopeQ2 η / 2 := by linarith [hq2.1]
  constructor
  · have hmax : (max (p.slopeQ1 η) (p.slopeQ2 η / 2)) ≤ max p.q1Max (p.q2Max / 2) :=
      max_le (le_trans hq1hi (le_max_left _ _)) (le_trans hq2hi (le_max_right _ _))
    have hcomb := weighted2_le_max hw1 hw2 hs (a := p.slopeQ1 η) (b := p.slopeQ2 η / 2)
    linarith
  · have hmin : min p.q1Min (p.q2Min / 2) ≤ min (p.slopeQ1 η) (p.slopeQ2 η / 2) :=
      le_min ((min_le_left _ _).trans hq1lo) ((min_le_right _ _).trans hq2lo)
    have hcomb := weighted2_ge_min hw1 hw2 hs (a := p.slopeQ1 η) (b := p.slopeQ2 η / 2)
    linarith

end

end FormalChemResearch.ElectrocatalysisLimits
