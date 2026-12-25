module

public import FormalChemResearch.MoharMedians.General.Integrality
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators
open Polynomial
open Classical

namespace FormalChemResearch.MoharMedians
namespace LargeD

noncomputable section

def r : ℝ := 11 / 10
def k : ℝ := 50 / 121
def ρ : ℝ := 18 / 5
def δ : ℝ := 1 / 2000

def D (s : ℝ) : ℝ := s ^ 2 - s + 1
def Y (s : ℝ) : ℝ := s ^ 2 + 3 * s + 1
def V (s : ℝ) : ℝ := D s * Y s
def K (s : ℝ) : ℝ := k * s
def T (s : ℝ) : ℝ := ρ / D s ^ 2
def e (s : ℝ) : ℝ := (K s - T s) / V s
def w (s : ℝ) : ℝ := r / Real.sqrt s
def B (s : ℝ) : ℝ := 1 / (2 * s) + 4 * e s * r ^ 2
def S (s : ℝ) : ℝ := 4 * K s * s + 16 * e s * s ^ 3 - B s
def g (s : ℝ) : ℝ := S s - 1 / (2 * s)
def A (s : ℝ) : ℝ := Real.log (2 * r * Real.sqrt s) - 1 / 2 + δ
def U (s : ℝ) : ℝ := Real.log (2 * s / g s) - 1

-- The argument of q is the translated variable x - s.
def q (s z : ℝ) : ℝ := A s + B s * z + K s * z ^ 2 - e s * z ^ 3 * (4 * s + z)
def jump (s : ℝ) : ℝ := q s (-2 * s) - U s
def φ (s x : ℝ) : ℝ := q s (x - s) - (if x < -s then jump s else 0)

theorem r_pos : 0 < r := by norm_num [r]
theorem k_pos : 0 < k := by norm_num [k]
theorem ρ_pos : 0 < ρ := by norm_num [ρ]
theorem δ_pos : 0 < δ := by norm_num [δ]

structure Bounds (s : ℝ) : Prop where
  s_pos : 0 < s
  D_min : 30 ≤ D s
  D_scale : 12 * s ≤ 5 * D s
  Y_pos : 0 < Y s
  V_min : s ^ 4 ≤ V s
  K_min : 2 ≤ K s
  T_pos : 0 < T s
  T_max : T s ≤ 1 / 250
  e_pos : 0 < e s
  e_scale : e s * s ^ 3 ≤ k
  e_max : e s ≤ 1 / 500
  w_pos : 0 < w s
  w_max : w s ≤ 11 / 24
  B_pos : 0 < B s
  B_max : B s ≤ 1 / 10
  g_min : 2 * s < g s
  A_min : δ ≤ A s
  eV : e s * V s = K s - T s
  w_sq : s * w s ^ 2 = r ^ 2

theorem bounds {s : ℝ} (hs : 6 ≤ s) : Bounds s := by
  have hs₀ : 0 < s := by linarith
  have hs₂ : 36 ≤ s ^ 2 := by nlinarith only [sq_nonneg (s - 6), hs]
  have hs₃ : 216 ≤ s ^ 3 := by
    nlinarith only [mul_le_mul hs₂ hs (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg s)]
  have hD : 30 ≤ D s := by unfold D; nlinarith only [hs, sq_nonneg (s - 6)]
  have hD₀ : 0 < D s := by linarith
  have hDY : 12 * s ≤ 5 * D s := by unfold D; nlinarith only [hs, sq_nonneg (s - 6)]
  have hY : 0 < Y s := by unfold Y; positivity
  have hV₀ : 0 < V s := mul_pos hD₀ hY
  have hV : s ^ 4 ≤ V s := by
    unfold V D Y
    have heq : (s ^ 2 - s + 1) * (s ^ 2 + 3 * s + 1) - s ^ 4 =
        2 * s ^ 2 * (s - 1) + s ^ 2 + 2 * s + 1 := by ring
    have hsub : 0 ≤ s - 1 := by linarith
    have := mul_nonneg (show 0 ≤ 2 * s ^ 2 by positivity) hsub
    linarith only [heq, this, sq_nonneg s, hs₀]
  have hK : 2 ≤ K s := by unfold K k; linarith
  have hT₀ : 0 < T s := div_pos ρ_pos (pow_pos hD₀ _)
  have hT : T s ≤ 1 / 250 := by
    unfold T
    apply (div_le_iff₀ (pow_pos hD₀ _)).mpr
    unfold ρ
    nlinarith only [hD, sq_nonneg (D s - 30)]
  have he₀ : 0 < e s := div_pos (by linarith) hV₀
  have heV : e s * V s = K s - T s := div_mul_cancel₀ _ hV₀.ne'
  have heprod := mul_le_mul_of_nonneg_left hV he₀.le
  have heks : e s * s ^ 4 ≤ k * s := by
    rw [heV] at heprod
    exact heprod.trans (sub_le_self _ hT₀.le)
  have hek : e s * s ^ 3 ≤ k := by
    apply le_of_mul_le_mul_right _ hs₀
    calc
      e s * s ^ 3 * s = e s * s ^ 4 := by ring
      _ ≤ _ := heks
  have he : e s ≤ 1 / 500 := by
    have hm := mul_le_mul_of_nonneg_left hs₃ he₀.le
    unfold k at hek
    linarith
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.2 hs₀
  have hroot₂ := Real.sq_sqrt hs₀.le
  have hroot_lb : 12 / 5 ≤ Real.sqrt s := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ Real.sqrt s + 12 / 5 by positivity)
    nlinarith only [this, hs, hroot₂]
  have hw₀ : 0 < w s := div_pos r_pos hroot
  have hw : w s ≤ 11 / 24 := by
    unfold w r
    apply (div_le_iff₀ hroot).mpr
    linarith
  have hws : s * w s ^ 2 = r ^ 2 := by
    rw [w, div_pow, hroot₂, mul_div_cancel₀ _ hs₀.ne']
  have hinv : 1 / (2 * s) ≤ 1 / 12 := by
    apply (div_le_iff₀ (show 0 < 2 * s by positivity)).mpr
    linarith
  have hB₀ : 0 < B s := by unfold B; positivity
  have hB : B s ≤ 1 / 10 := by unfold B r; linarith only [hinv, he]
  have hg : 2 * s < g s := by
    unfold g S
    have h1 := mul_le_mul_of_nonneg_right hK hs₀.le
    have h2 : 0 ≤ 16 * e s * s ^ 3 := by positivity
    linarith only [hs, h1, h2, hB, hinv]
  have hA : δ ≤ A s := by
    have hl : Real.log 2 ≤ Real.log (2 * r * Real.sqrt s) := by
      apply Real.log_le_log (by norm_num)
      unfold r
      linarith
    have hlog := Real.log_two_gt_d9
    unfold A
    linarith only [hl, hlog]
  exact ⟨hs₀, hD, hDY, hY, hV, hK, hT₀, hT, he₀, hek, he, hw₀, hw,
    hB₀, hB, hg, hA, heV, hws⟩

theorem q_factor {s : ℝ} (b : Bounds s) (z : ℝ) :
    q s z = A s + B s * z + T s * z ^ 2 + e s * z ^ 2 * (D s - z) * (Y s + z) := by
  have hY : Y s = D s + 4 * s := by unfold Y D; ring
  have hK : K s = T s + e s * (D s * Y s) := by
    have := b.eV
    unfold V at this
    linarith
  unfold q
  rw [hK]
  conv_rhs => rw [hY]
  conv_lhs => rw [hY]
  ring

theorem q_neg_root {s : ℝ} (hs : 6 ≤ s) : A s ≤ q s (-2 * s) := by
  have b := bounds hs
  have h₁ : 0 ≤ 2 * K s * s - B s := by
    have := mul_le_mul_of_nonneg_right b.K_min b.s_pos.le
    linarith only [this, hs, b.B_max]
  unfold q
  have := mul_nonneg (show 0 ≤ 2 * s by positivity) h₁
  have : 0 ≤ 16 * e s * s ^ 4 := by have := b.e_pos; positivity
  linarith

theorem jump_pos {s : ℝ} (hs : 6 ≤ s) : 0 < jump s := by
  have b := bounds hs
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hu : U s < 0 := by
    unfold U
    have h := Real.log_nonpos (div_nonneg (by positivity) hg.le)
      ((div_le_one hg).mpr b.g_min.le)
    linarith
  unfold jump
  linarith only [hu, q_neg_root hs, b.A_min, δ_pos]

-- The two logarithmic tangents used above the negative threshold.
theorem log_central {s z y : ℝ} (b : Bounds s) (hz : -2 * s < z)
    (hy : 0 < y) (hab : |z| = w s * y) :
    Real.log ((s + z) ^ 2 - s ^ 2) ≤
      Real.log (2 * r * Real.sqrt s) + y - 1 + z / (2 * s) := by
  have hs := b.s_pos
  have hroot := Real.sqrt_pos.2 hs
  have hf : 0 < 1 + z / (2 * s) := by
    have h := (lt_div_iff₀ (show 0 < 2 * s by positivity)).2
      (show -1 * (2 * s) < z by linarith)
    linarith
  have hsw : 2 * s * w s = 2 * r * Real.sqrt s := by
    unfold w
    field_simp
    rw [Real.sq_sqrt hs.le, mul_comm]
  have hfac : |(s + z) ^ 2 - s ^ 2| = (2 * r * Real.sqrt s) * y * (1 + z / (2 * s)) := by
    rw [show (s + z) ^ 2 - s ^ 2 = z * (2 * s + z) by ring,
      abs_mul, abs_of_pos (by linarith : 0 < 2 * s + z), hab, ← hsw]
    field_simp
  rw [← Real.log_abs, hfac, Real.log_mul (by have := r_pos; positivity) hf.ne',
    Real.log_mul (by have := r_pos; positivity) hy.ne']
  linarith only [Real.log_le_sub_one_of_pos hy, Real.log_le_sub_one_of_pos hf]

theorem quadratic_eq {s z y : ℝ} (b : Bounds s) (hab : |z| = w s * y) :
    K s * z ^ 2 = y ^ 2 / 2 := by
  calc
    K s * z ^ 2 = k * s * |z| ^ 2 := by rw [sq_abs, K]
    _ = (k * (s * w s ^ 2)) * y ^ 2 := by rw [hab]; ring
    _ = _ := by rw [b.w_sq]; norm_num [k, r]; ring

theorem central_difference {s z y : ℝ} (b : Bounds s) (hab : |z| = w s * y) :
    q s z - (Real.log (2 * r * Real.sqrt s) + y - 1 + z / (2 * s)) =
      δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  unfold q A B
  rw [quadratic_eq b hab]
  have hs := b.s_pos
  field_simp
  ring

theorem near_root {s z y : ℝ} (b : Bounds s) (hy : 0 ≤ y) (hy₂ : y ≤ 2)
    (hab : |z| = w s * y) :
    0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  have he := b.e_pos
  have hw := b.w_pos
  have hz₂ : z ^ 2 = w s ^ 2 * y ^ 2 := by
    rw [← sq_abs, hab, mul_pow]
  have hz₄ : z ^ 4 = w s ^ 4 * y ^ 4 := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = _ := by rw [hz₂]; ring
  have hfactor : z ^ 2 - w s ^ 2 = w s ^ 2 * (y + 1) * (y - 1) := by rw [hz₂]; ring
  have hcross :
      |4 * e s * s * z * (z ^ 2 - w s ^ 2)| =
        4 * e s * r ^ 2 * w s * (y * (y + 1)) * |y - 1| := by
    have hs := b.s_pos
    rw [hfactor]
    simp only [abs_mul, abs_of_pos he, abs_of_pos hs, abs_of_nonneg (sq_nonneg (w s)),
      abs_of_nonneg (show 0 ≤ y + 1 by positivity), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hab]
    calc
      _ = 4 * e s * (s * w s ^ 2) * w s * (y * (y + 1)) * |y - 1| := by ring
      _ = _ := by rw [b.w_sq]
  have hy6 : y * (y + 1) ≤ 6 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) (show 0 ≤ y + 3 by positivity)]
  have hcross_le : 4 * e s * s * z * (z ^ 2 - w s ^ 2) ≤
      24 * e s * r ^ 2 * w s * |y - 1| := by
    refine (le_abs_self _).trans (hcross ▸ ?_)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy6 (show 0 ≤ 4 * e s * r ^ 2 * w s by positivity))
      (abs_nonneg (y - 1))
    linarith only [hh]
  have hy4 : y ^ 4 ≤ 1 + 15 * |y - 1| := by
    by_cases hy₁ : y ≤ 1
    · have hh : y ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hy hy₁ 4
      linarith only [hh, abs_nonneg (y - 1)]
    · have hy1 : 0 ≤ y - 1 := by linarith
      have hy_sq : y ^ 2 ≤ 4 := by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hy hy₂ 2
      have hh := mul_le_mul (show y + 1 ≤ 3 by linarith) (show y ^ 2 + 1 ≤ 5 by linarith)
        (show 0 ≤ y ^ 2 + 1 by positivity) (by norm_num : (0 : ℝ) ≤ 3)
      rw [abs_of_nonneg hy1]
      nlinarith only [mul_le_mul_of_nonneg_right hh hy1]
  have hf := mul_le_mul_of_nonneg_left hy4 (show 0 ≤ e s * w s ^ 4 by positivity)
  have hw4 := pow_le_pow_left₀ hw.le b.w_max 4
  have hew4 := mul_le_mul b.e_max hw4 (by positivity : 0 ≤ w s ^ 4) (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hew := mul_le_mul b.e_max b.w_max hw.le (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hconstant : e s * w s ^ 4 ≤ 1 / 10000 := by
    linarith only [hew4]
  have hlinear : 24 * e s * r ^ 2 * w s + 15 * e s * w s ^ 4 ≤ 7 / 250 := by
    unfold r
    linarith only [hew, hew4]
  have hlin := mul_le_mul_of_nonneg_right hlinear (abs_nonneg (y - 1))
  have hsq := sq_nonneg (|y - 1| - 7 / 250)
  have hsq_eq := sq_abs (y - 1)
  have hrew :
      4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) =
        -(4 * e s * s * z * (z ^ 2 - w s ^ 2)) - e s * z ^ 4 := by
    rw [← b.w_sq]
    ring
  unfold δ at *
  nlinarith only [hrew, hz₄, congrArg (e s * ·) hz₄, hcross_le, hf, hconstant, hlin, hsq, hsq_eq]

theorem central_left {s z y : ℝ} (b : Bounds s) (hz : -2 * s < z)
    (hz₀ : z < 0) (hy : 2 ≤ y) (hab : |z| = w s * y) :
    0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  have he := b.e_pos
  have hw := b.w_pos
  have hsz := b.s_pos
  have hew := mul_le_mul b.e_max b.w_max hw.le (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hsmall : 4 * e s * r ^ 2 * w s ≤ 1 / 4 := by unfold r; linarith only [hew]
  have hlin := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ y by linarith)
  have hneg : -z = w s * y := by rwa [abs_of_neg hz₀] at hab
  have hz3 : z ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz₀.le
  have hquart : e s * z ^ 3 * (4 * s + z) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he.le hz3) (by linarith)
  have hh := mul_nonneg (show 0 ≤ y - 2 by linarith) (show 0 ≤ 2 * y - 1 by linarith)
  have hl : 4 * e s * r ^ 2 * z = -(4 * e s * r ^ 2 * w s * y) := by
    calc
      _ = -(4 * e s * r ^ 2 * (-z)) := by ring
      _ = _ := by rw [hneg]; ring
  rw [hl]
  nlinarith only [hlin, hquart, hh, δ_pos]

theorem central_right {s z y : ℝ} (b : Bounds s) (hz : 0 ≤ z)
    (hzD : z ≤ D s / 3) (hy : 2 ≤ y) (hab : |z| = w s * y) :
    0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
  have hs := b.s_pos
  have he := b.e_pos
  have hD : 0 < D s := by linarith only [b.D_min]
  have hY : Y s = D s + 4 * s := by unfold Y D; ring
  have hz_mul := mul_le_mul hzD (show 4 * s + z ≤ 4 * s + D s / 3 by linarith)
    (show 0 ≤ 4 * s + z by positivity) (by positivity : 0 ≤ D s / 3)
  have hD_mul := mul_nonneg hD.le (show 0 ≤ 5 * D s - 12 * s by linarith only [b.D_scale])
  have hcomp : z * (4 * s + z) ≤ V s / 4 := by
    unfold V
    rw [hY]
    nlinarith only [hz_mul, hD_mul]
  have hbnd := mul_le_mul_of_nonneg_left hcomp he.le
  have heK : e s * z * (4 * s + z) ≤ K s / 4 := by
    nlinarith only [hbnd, b.eV, b.T_pos]
  have hquart := mul_le_mul_of_nonneg_right heK (sq_nonneg z)
  have hlin : 0 ≤ 4 * e s * r ^ 2 * z := by positivity
  have hh := mul_nonneg (show 0 ≤ y - 2 by linarith) (show 0 ≤ 3 * y - 2 by linarith)
  nlinarith only [hquart, quadratic_eq b hab, hlin, hh, δ_pos]

theorem log_endpoint {s : ℝ} (hs : 6 ≤ s) :
    Real.log ((s ^ 2 + 1) ^ 2 - s ^ 2) < A s + D s / (2 * s) + ρ := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hs₂ : 36 ≤ s ^ 2 := by nlinarith only [hs, sq_nonneg (s - 6)]
  have hs₄ : 1296 ≤ s ^ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₂) (show 0 ≤ s ^ 2 + 36 by positivity)]
  have h1 : (s ^ 2 + 1) ^ 2 - s ^ 2 ≤ s ^ 4 * (1 + 1 / 36 + 1 / 1296) := by
    nlinarith only [hs₄, mul_le_mul_of_nonneg_right hs₂ (sq_nonneg s)]
  have h2 : Real.log ((s ^ 2 + 1) ^ 2 - s ^ 2) ≤ 4 * Real.log s + (1 / 36 + 1 / 1296) := by
    have h := Real.log_le_log (by nlinarith only [hs₂, hs₄] :
      0 < (s ^ 2 + 1) ^ 2 - s ^ 2) h1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 36 + 1 / 1296)
    linarith only [h, hh]
  have h3 : (7 / 2 : ℝ) * Real.log s - s / 2 ≤ 7 / 2 * Real.log 7 - 7 / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 7 by positivity)
    rw [Real.log_div hs₀.ne' (by norm_num)] at h
    linarith only [h]
  have h7 : Real.log 7 ≤ 3 * Real.log 2 - 1 / 8 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
    rw [show (7 : ℝ) = 2 ^ 3 * (7 / 8) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]
    linarith only [h]
  have hr : Real.log 2 + 1 / 11 ≤ Real.log (2 * r) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 11)
    have heq : Real.log 2 = Real.log (2 * r) + Real.log (10 / 11) := by
      rw [← Real.log_mul (by have := r_pos; positivity) (by norm_num)]
      congr 1
      norm_num [r]
    linarith only [h, heq]
  have hA : A s = Real.log (2 * r) + Real.log s / 2 - 1 / 2 + δ := by
    rw [A, Real.log_mul (by have := r_pos; positivity) (Real.sqrt_ne_zero'.2 hs₀),
      Real.log_sqrt hs₀.le]
  have hD : s / 2 - 1 / 2 ≤ D s / (2 * s) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * s)).mpr
    unfold D
    nlinarith only []
  rw [hA]
  unfold δ ρ
  linarith only [h2, h3, h7, hr, hD, Real.log_two_lt_d9]

theorem far_right {s z : ℝ} (hs : 6 ≤ s) (hz : D s / 3 ≤ z)
    (hzD : z ≤ D s) : Real.log ((s + z) ^ 2 - s ^ 2) < q s z := by
  have b := bounds hs
  have hs₀ := b.s_pos
  have hD : 0 < D s := by linarith only [b.D_min]
  have hz₀ : 0 < z := by linarith
  have he := b.e_pos
  have hY := b.Y_pos
  have hT := b.T_pos
  have hprod : e s * V s = K s - T s := b.eV
  unfold V at hprod
  have hz_sq := pow_le_pow_left₀ (by positivity : 0 ≤ D s / 3) hz 2
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul hz_sq (show Y s ≤ Y s + z by linarith) hY.le (sq_nonneg z)) he.le
  have hr := mul_le_mul_of_nonneg_left (show D s + z ≤ 2 * D s by linarith) hT.le
  have hKD := mul_le_mul (show 1 ≤ K s - 19 * T s by linarith only [b.K_min, b.T_max])
    b.D_min (by norm_num : (0 : ℝ) ≤ 30) (by linarith only [b.K_min, b.T_max])
  have hbracket : 0 ≤ e s * z ^ 2 * (Y s + z) - B s - T s * (D s + z) := by
    nlinarith only [hl, hr, hKD, b.B_max, congrArg (· * D s) hprod]
  have hq : q s (D s) ≤ q s z := by
    rw [q_factor b, q_factor b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzD) hbracket]
  have hTD : T s * D s ^ 2 = ρ := div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')
  have hqD : A s + D s / (2 * s) + ρ ≤ q s (D s) := by
    rw [q_factor b, hTD, sub_self, mul_zero, zero_mul, add_zero]
    have hh : 1 / (2 * s) ≤ B s := by
      unfold B
      have : 0 ≤ 4 * e s * r ^ 2 := by positivity
      linarith
    have hh' := mul_le_mul_of_nonneg_right hh hD.le
    simp only [div_eq_mul_inv, one_mul] at hh' ⊢
    linarith only [hh']
  have hlog : Real.log ((s + z) ^ 2 - s ^ 2) ≤ Real.log ((s ^ 2 + 1) ^ 2 - s ^ 2) := by
    apply Real.log_le_log
    · nlinarith only [mul_pos hz₀ (show 0 < 2 * s + z by positivity)]
    · have hb' : s + z ≤ s ^ 2 + 1 := by unfold D at hzD; linarith
      exact sub_le_sub_right (pow_le_pow_left₀ (by positivity) hb' 2) _
  exact hlog.trans_lt ((log_endpoint hs).trans_le (hqD.trans hq))

theorem left_tail {s v : ℝ} (b : Bounds s) (hv : 0 < v) (hvD : v ≤ D s) :
    Real.log ((-s - v) ^ 2 - s ^ 2) < q s (-2 * s - v) - jump s := by
  have hs := b.s_pos
  have hg : 0 < g s := (by positivity : 0 < 2 * s).trans b.g_min
  have hy := b.Y_pos
  have ht := b.T_pos
  have he := b.e_pos
  have hY : Y s = D s + 4 * s := by unfold Y D; ring
  have hK : K s = T s + e s * (D s * Y s) := by
    have := b.eV
    unfold V at this
    linarith
  have hq : q s (-2 * s - v) - jump s =
      U s + S s * v + v ^ 2 * (T s + e s * (D s - v) * (Y s + v)) := by
    unfold jump q S
    rw [hK, hY]
    ring
  have hpart : 0 < T s + e s * (D s - v) * (Y s + v) := by
    have := sub_nonneg.mpr hvD
    positivity
  have hlog_arg : (-s - v) ^ 2 - s ^ 2 = (2 * s / g s) * (g s * v) * (1 + v / (2 * s)) := by
    field_simp
    ring
  rw [hq, hlog_arg, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have h₁ := Real.log_le_sub_one_of_pos (mul_pos hg hv)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1 + v / (2 * s) by positivity)
  have heq : g s * v + v / (2 * s) = S s * v := by unfold g; ring
  unfold U
  linarith only [h₁, h₂, heq, mul_pos (pow_pos hv 2) hpart]

theorem φ_pos_root {s : ℝ} (hs : 6 ≤ s) : 0 < φ s s := by
  have b := bounds hs
  have h : ¬ s < -s := by linarith only [b.s_pos]
  simpa [φ, q, h] using δ_pos.trans_le b.A_min

theorem φ_neg_root {s : ℝ} (hs : 6 ≤ s) : 0 < φ s (-s) := by
  rw [φ, ite_eq_right (lt_irrefl _), sub_zero, show -s - s = -2 * s by ring]
  exact δ_pos.trans_le ((bounds hs).A_min.trans (q_neg_root hs))

theorem pointwise {s x : ℝ} (hs : 6 ≤ s) (hx : |x| ≤ s ^ 2 + 1) :
    Real.log (x ^ 2 - s ^ 2) ≤ φ s x := by
  have b := bounds hs
  have hs₀ := b.s_pos
  rcases lt_trichotomy x (-s) with ht | rfl | ht
  · let v := -s - x
    have hv : 0 < v := by dsimp [v]; linarith
    have hvD : v ≤ D s := by dsimp [v, D]; linarith [(abs_le.mp hx).1]
    have hxv : -s - v = x := by dsimp [v]; ring
    have hzv : -2 * s - v = x - s := by dsimp [v]; ring
    have h := left_tail b hv hvD
    rw [hxv, hzv] at h
    simpa only [φ, ite_eq_left ht] using h.le
  · simpa only [neg_sq, sub_self, Real.log_zero] using (φ_neg_root hs).le
  · by_cases heq : x = s
    · subst x
      simpa only [sub_self, Real.log_zero] using (φ_pos_root hs).le
    rw [φ, ite_eq_right ht.not_gt, sub_zero]
    let z := x - s
    let y := |z| / w s
    have hxz : x = s + z := by dsimp [z]; ring
    have hz : -2 * s < z := by dsimp [z]; linarith
    have hz₀ : z ≠ 0 := sub_ne_zero.mpr heq
    have hy : 0 < y := div_pos (abs_pos.mpr hz₀) b.w_pos
    have hab : |z| = w s * y := (mul_div_cancel₀ _ b.w_pos.ne').symm
    have hzD : z ≤ D s := by dsimp [z, D]; linarith [(abs_le.mp hx).2]
    change Real.log (x ^ 2 - s ^ 2) ≤ q s z
    rw [hxz]
    by_cases hf : D s / 3 ≤ z
    · exact (far_right hs hf hzD).le
    have hc := log_central b hz hy hab
    have hd := central_difference b hab
    have hp : 0 < δ + (y - 1) ^ 2 / 2 + 4 * e s * r ^ 2 * z - e s * z ^ 3 * (4 * s + z) := by
      by_cases hy₂ : y ≤ 2
      · exact near_root b hy.le hy₂ hab
      by_cases hn : z < 0
      · exact central_left b hz hn (le_of_not_ge hy₂) hab
      · exact central_right b (le_of_not_gt hn) (le_of_not_ge hf) (le_of_not_ge hy₂) hab
    linarith only [hc, hd, hp]

end
end LargeD

end FormalChemResearch.MoharMedians
