module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Real
noncomputable section
namespace AtomicIonization.Unconditional.Screening.Coherent

def tfDensity : ℝ := 2 * √2 / (3 * π ^ 2)
def critical : ℝ := 4 * √2 / (15 * π ^ 2)

theorem phase_space :
    2 / (2 * π) ^ 3 * (4 * π) * ((√2) ^ 3 / 3 - (√2) ^ 5 / 10) = critical ∧
      critical = 2 * tfDensity / 5 := by
  unfold critical tfDensity
  rw [show (√2) ^ 3 = 2 * √2 by rw [pow_succ, sq_sqrt (by norm_num)],
      show (√2) ^ 5 = 2 ^ 2 * √2 by
        rw [pow_succ, show 4 = 2 * (2 : ℕ) by decide, pow_mul, sq_sqrt (by norm_num)]]
  constructor <;> field_simp <;> ring

-- After angular integration, V=2r² Φ and m_l=2l+1.
-- Compare the coefficients multiplying r² Φ^(5/2) and r² Φ^(3/2).
theorem radial_phase_space :
    2/(3*π) * (2/5) * (4*√2) = 4*π*critical ∧
    2/π * (2/3) * (2*√2) = 4*π*tfDensity := by
  unfold critical tfDensity
  constructor <;> field_simp <;> ring

structure Virial (T A D P E J : ℝ) : Prop where
  virial : 2 * T = A - D
  euler : 5 / 3 * T = P
  potential : P = A - 2 * D
  energy : E = T - A + D
  density : P = tfDensity * J

theorem virial_cancellation {T A D P E J : ℝ} (v : Virial T A D P E J) :
    D = T / 3 ∧ A = 7 * T / 3 ∧ E = -T ∧ -E - D = (2 / 3) * T ∧
    (2 / 3) * T = critical * J := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := v
  rw [phase_space.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

-- Integrate the radial monomial on each geometric shell, then sum.
theorem shell_series {B q p : ℝ} (hB : 0 < B) (hq : 0 < q) (hp : p ≠ 0)
    (hr : q ^ p < 1) :
    HasSum (fun j : ℕ => ∫ r in B * q ^ j..B * q ^ (j+1), r ^ (p - 1)) (-(B ^ p) / p) := by
  have h := (hasSum_geometric_of_lt_one (Real.rpow_nonneg hq.le p) hr).mul_left
    (B ^ p * (q ^ p - 1) / p)
  rw [show B ^ p * (q ^ p - 1) / p * (1 - q ^ p)⁻¹ = -(B ^ p) / p by
        have hn := sub_pos.mpr hr
        field_simp
        ring] at h
  have he (n : ℕ) : (B * q ^ n) ^ p = B ^ p * (q ^ p) ^ n := by
    rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_natCast_mul hq.le,
      mul_comm (n : ℝ), Real.rpow_mul_natCast hq.le]
  apply h.congr_fun
  intro j
  have h0 : 0 ∉ Set.uIcc (B * q ^ j) (B * q ^ (j + 1)) := by
    rw [Set.mem_uIcc]
    have h₁ : 0 < B * q ^ j := by positivity
    have h₂ : 0 < B * q ^ (j + 1) := by positivity
    exact fun h' => h'.elim (fun l => h₁.not_ge l.1) (fun l => h₂.not_ge l.1)
  rw [integral_rpow (Or.inr ⟨by intro heq; apply hp; linarith, h0⟩),
    sub_add_cancel, he, he, pow_succ]
  ring

-- r is physical radius. These are the integrals after multiplication by 4πr².
theorem exterior_integrals {Z b q : ℝ} (hz : 0 < Z) (hb : 0 < b) (hq : 1 < q) :
    HasSum (fun j : ℕ => ∫ r in b/Z * q^j..b/Z * q^(j+1),
      4 * π * (Z * √Z) * r ^ ((-1:ℝ)/2 - 1)) (8 * π / √b * Z^2) := by
  have h := (shell_series (div_pos hb hz) (by linarith : 0 < q)
    (by norm_num : (-1:ℝ)/2 ≠ 0) (rpow_lt_one_of_one_lt_of_neg hq (by norm_num))).mul_left
    (4 * π * (Z * √Z))
  simp_rw [intervalIntegral.integral_const_mul]
  convert h using 1
  rw [show (-1:ℝ)/2 = -(1/2) by ring, rpow_neg (by positivity),
    ← sqrt_eq_rpow, sqrt_div hb.le]
  field_simp
  rw [sq_sqrt hz.le]
  ring

theorem inner_integrals {Z b q : ℝ} (hz : 0 < Z) (hb : 0 < b) (hq : 1 < q) :
    HasSum (fun j : ℕ => ∫ r in b/Z * q⁻¹^(j+1)..b/Z * q⁻¹^j,
      4 * π * (Z^2 * √Z) * r ^ ((1:ℝ)/2 - 1)) (8 * π * √b * Z^2) := by
  have hq' : 0 < q⁻¹ := by have : 0 < q := by linarith
                           positivity
  have h := (shell_series (div_pos hb hz) hq' (by norm_num : (1:ℝ)/2 ≠ 0)
    (rpow_lt_one hq'.le (inv_lt_one_of_one_lt₀ hq) (by norm_num))).neg.mul_left
      (4 * π * (Z^2 * √Z))
  convert h using 1
  · funext j
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_symm]
  rw [← sqrt_eq_rpow, sqrt_div hb.le]
  field_simp
  ring

-- V = 2r² Φ, Q = 2r times enclosed net charge, derivatives in log r.
theorem subharmonic_derivatives {L V Q V₁ V₂ lap : ℝ} (hv : 0 ≤ V)
    (hq : V ≤ Q) (hl : Q ≤ L) (h₁ : V₁ = 2 * V - Q)
    (h₂ : V₂ = 3 * V₁ - 2 * V + lap) (hsub : 0 ≤ lap) :
    |V₁| ≤ L ∧ 2 * V₁ - V₂ ≤ L ∧ 5 * V₁ / 12 - V₂ / 4 ≤ L / 3 := by
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

-- D = sqrt(s²+τ²). The curvature in the transformed kinetic form
-- is a²/4+a/2-a'/2 with a = d log k / d log r = -2/3+u/2.
theorem curvature_majorant {s D L V₁ V₂ : ℝ} (hd : 0 < D)
    (hs : |s| ≤ D) (hv : |V₁| ≤ L) (hv₂ : 5 * V₁ / 12 - V₂ / 4 ≤ L / 3) :
    -2/9 + (5*V₁/12 - V₂/4 - s/6)/D +
      (1/16 + s/(4*D))*((V₁-2*s/3)/D)^2 ≤
      1/12 + 3*L/(4*D) + 5*L^2/(16*D^2) := by
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  obtain ⟨hv₁,hv₃⟩ := abs_le.mp hv
  have hlin : (5*V₁/12 - V₂/4 - s/6)/D ≤ (L/3+D/6)/D :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hcoef : 1/16 + s/(4*D) ≤ 5/16 := by field_simp; linarith
  have hsq : ((V₁-2*s/3)/D)^2 ≤ ((L+2*D/3)/D)^2 := by
    rw [sq_le_sq, abs_div, abs_div]
    exact div_le_div_of_nonneg_right
      ((abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)) (abs_nonneg _)
  calc
    _ ≤ -2/9 + (L/3+D/6)/D + 5/16*((L+2*D/3)/D)^2 :=
      add_le_add (by gcongr) ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num)))
    _ = _ := by field_simp; ring

theorem turning_correction {L τ D G s : ℝ} (ht : 0 < τ) (hd : τ ≤ D)
    (hg : 0 < G) (hg' : G ≤ D) (hi : 4*G*(G-s) = τ^2)
    (h : 3*L*τ + 5/4*L^2 ≤ τ^3) :
    3*L/(4*D) + 5*L^2/(16*D^2) ≤ G-s := by
  have hD := ht.trans_le hd
  calc
    _ ≤ τ^2/(4*D) := by
      field_simp
      have hm : 0 ≤ τ^2-3*L := by
        apply nonneg_of_mul_nonneg_left _ ht
        nlinarith [sq_nonneg L]
      nlinarith only [h, mul_le_mul_of_nonneg_right hd hm]
    _ ≤ τ^2/(4*G) := by gcongr
    _ = G-s := by field_simp; linarith

theorem window_shift {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 1) :
    (1+e)*√(1+e) ≤ 1+2*e := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg e)]

theorem angular_primitive (l z : ℝ) :
    -l^2/2 + (z-l^2)*(l*(l+1)-(z+l^2)/2) = -(z-l*(l+1))^2/2 := by ring

-- Off the origin F(t) = t Φ(t) has F''(t) = t ΔΦ(t) ≥ 0.
-- The spherical mean of Φ about a point at radius r is the RHS.
theorem radial_mean {r s : ℝ} (hs : 0 < s) (hr : s < r) {F : ℝ → ℝ}
    (hc : ConvexOn ℝ (Set.Ioi 0) F)
    (hi : IntervalIntegrable F MeasureTheory.volume (r-s) (r+s)) :
    F r / r ≤ (∫ t in r-s..r+s, F t) / (2*r*s) := by
  have hr₀ := hs.trans hr
  have he : 2*r-(r+s) = r-s := by ring
  have he' : 2*r-(r-s) = r+s := by ring
  have hj := (hi.comp_sub_left (2*r)).symm
  rw [he,he'] at hj
  have hm := intervalIntegral.integral_mono_on (by linarith : r-s ≤ r+s)
    (intervalIntegrable_const (c := 2*F r)) (hi.add hj) (by
      intro t ht
      obtain ⟨hl,hu⟩ := ht
      have hm := hc.2 (show t ∈ Set.Ioi (0:ℝ) from by
          change 0 < t; linarith)
        (show 2*r-t ∈ Set.Ioi (0:ℝ) from by change 0 < 2*r-t; linarith)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simp only [smul_eq_mul, show (1:ℝ)/2*t + 1/2*(2*r-t) = r by ring] at hm
      linarith only [hm])
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left, he, he'] at hm
  field_simp
  linarith only [hm]

-- On [-1,1], the zero extension of cos(π y/2) is the unit window.
theorem window_moments :
    (∫ y in (-1:ℝ)..1, cos (π/2*y)^2) = 1 ∧
    (∫ y in (-1:ℝ)..1, (-(π/2)*sin (π/2*y))^2) = (π/2)^2 := by
  have hp : π/2 ≠ 0 := by positivity
  constructor
  · rw [intervalIntegral.integral_comp_mul_left (fun y => cos y ^ 2) hp, integral_cos_sq]
    simp only [mul_neg_one, mul_one, cos_neg, cos_pi_div_two, smul_eq_mul]
    field_simp
    ring
  · simp_rw [mul_pow, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun y => sin y ^ 2) hp, integral_sin_sq]
    simp only [mul_neg_one, mul_one, cos_neg, cos_pi_div_two, smul_eq_mul]
    field_simp
    ring

theorem ims_rotation (θ h : ℝ) :
    cos θ ^ 2 + sin θ ^ 2 = 1 ∧
    (-h * sin θ)^2 + (h * cos θ)^2 = h^2 ∧
    cos θ * (-h * sin θ) + sin θ * (h * cos θ) = 0 := by
  refine ⟨cos_sq_add_sin_sq θ, ?_, by ring⟩
  rw [mul_pow, mul_pow, neg_sq, ← mul_add, sin_sq_add_cos_sq, mul_one]

-- Weyl primitive after the substitution s=G-τ²/(4G).
theorem angular_remainder {G V d τ : ℝ} (h₀ : 0 ≤ V) (hg : V ≤ G)
    (h : 4*G*(G-(V+d)) = τ^2) :
    2/5*G^2*√G + τ^2/2*√G - 2/5*V^2*√V ≤ d*G*√G + 3/4*τ^2*√G := by
  have hg₀ := h₀.trans hg
  have hsq := sq_sqrt hg₀
  have hsq' := sq_sqrt h₀
  have hpoly : 2/5*G^2*√G - 2/5*V^2*√V ≤ (G-V)*G*√G := by
    have aux : 0 ≤ (√G-√V)^2 * (3*√G^3 + 6*√G^2*√V + 4*√G*√V^2 + 2*√V^3) :=
      by positivity
    linear_combination aux/5 -
      ((-3*√G^3 - 3*G*√G + 5*√G*V)/5) * hsq -
      ((-2*√V^3 - 2*V*√V + 5*√G^3)/5) * hsq'
  linarith only [hpoly, congrArg (fun z => z * √G) h]

end AtomicIonization.Unconditional.Screening.Coherent
