import Conjectures.EnzymeCRNT.VassenaBoundary15D

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaGPlus16D

/-!
# Hurwitz stability of Vassena's positive part

For all sixteen independent positive parameters, with no mass-action constraints,
`gPlusComplex` is the polynomial `det(s I₆ - G_red) + N₅ s + N₆` and has no zero
in the closed right half-plane. Conjecture 3.1 for the full characteristic
polynomial, which subtracts `N₅ s + N₆` from this positive part under
the condition `𝔠₆ > 0`, remains open here.
-/

open VassenaBoundary15D

/-- Strict positivity of the sixteen independent parameters. -/
structure AllPositive (p : VassenaParams) : Prop where
  a : 0 < p.a
  b4 : 0 < p.b4
  b10 : 0 < p.b10
  c : 0 < p.c
  e1 : 0 < p.e1
  e4 : 0 < p.e4
  f7 : 0 < p.f7
  f10 : 0 < p.f10
  u2 : 0 < p.u2
  u3 : 0 < p.u3
  v5 : 0 < p.v5
  v6 : 0 < p.v6
  x8 : 0 < p.x8
  x9 : 0 < p.x9
  y11 : 0 < p.y11
  y12 : 0 < p.y12

/-- The negative part of the linear coefficient in arXiv:2608.27081v2, Eq. (4.3). -/
def N5 (p : VassenaParams) : ℝ :=
  p.v6 * p.y12 * (p.b4 * p.c * p.f10 + p.a * p.b10 * p.e4)

/-- The negative part of the constant coefficient in arXiv:2608.27081v2, Eq. (4.3). -/
def N6 (p : VassenaParams) : ℝ :=
  p.v6 * p.y12 * ((p.a + p.e1 + p.u2 + p.u3) * p.b4 * p.c * p.f10 +
    (p.c + p.f7 + p.x8 + p.x9) * p.a * p.b10 * p.e4 + p.a * p.c * p.e4 * p.f10)

/-- The positive part of the reduced characteristic polynomial. -/
def gPlusComplex (p : VassenaParams) (s : ℂ) : ℂ :=
  charPolyComplex p s + (N5 p : ℂ) * s + (N6 p : ℂ)

-- The boundary module uses legacy imports and keeps these branch declarations private.
-- Give their kernel names local access through a dedicated namespace.
namespace BoundaryCalculations

open Lean in
run_cmd
  let boundary := `Conjectures.EnzymeCRNT.VassenaBoundary15D
  let here ← getCurrNamespace
  for name in [`Branch, `Branch.mk, `Branch.Positive, `Branch.Positive.mk, `Branch.l,
      `Branch.p, `Branch.k, `Branch.h, `Branch.t, `dot, `cross, `div_re_pos_of_dot,
      `div_im_neg_of_cross, `dot_pos_of_div_re_pos, `Branch.dot_p_h_pos,
      `Branch.dot_h_t_pos, `Branch.dot_p_k_pos, `Branch.dot_k_t_pos,
      `Branch.cross_k_h_pos, `Branch.real_axis_pos] do
    let original := mkPrivateNameCore boundary (boundary ++ name)
    modifyEnv fun env => addAlias env (here ++ name) original

end BoundaryCalculations

open BoundaryCalculations

private def firstBranch (p : VassenaParams) : Branch :=
  Branch.mk p.a p.e1 p.u2 p.u3 p.e4 (p.v5 + p.v6)

private def secondBranch (p : VassenaParams) : Branch :=
  Branch.mk p.c p.f7 p.x8 p.x9 p.f10 (p.y11 + p.y12)

private theorem firstBranch_pos {p : VassenaParams} (hp : AllPositive p) :
    Branch.Positive (firstBranch p) :=
  Branch.Positive.mk hp.a hp.e1 hp.u2 hp.u3 hp.e4 (add_pos hp.v5 hp.v6)

private theorem secondBranch_pos {p : VassenaParams} (hp : AllPositive p) :
    Branch.Positive (secondBranch p) :=
  Branch.Positive.mk hp.c hp.f7 hp.x8 hp.x9 hp.f10 (add_pos hp.y11 hp.y12)

private theorem charMatrix (p : VassenaParams) (s : ℂ) :
    s • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (G_red p).map Complex.ofReal =
      !![s, 0, p.u3, 0, -↑p.y12, 0;
         0, s, 0, -↑p.v6, 0, p.x9;
         -↑p.a, 0, s + p.a + p.e1 + p.u2 + p.u3, p.e1, 0, 0;
         p.b4, p.b4, p.e4, s + p.b4 + p.e4 + p.v5 + p.v6, p.b4, 0;
         p.b10, p.b10, 0, p.b10, s + p.b10 + p.f10 + p.y11 + p.y12, p.f10;
         0, -↑p.c, 0, 0, p.f7, s + p.c + p.f7 + p.x8 + p.x9] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G_red, Matrix.map_apply, Matrix.one_apply] <;> ring

set_option maxHeartbeats 3000000 in
/-- Exact two-branch decomposition of the positive part for arbitrary parameters and `s`. -/
theorem gPlusComplex_eq_branch (p : VassenaParams) (s : ℂ) :
    gPlusComplex p s =
      Branch.h (firstBranch p) s * Branch.h (secondBranch p) s +
      p.b4 * Branch.k (firstBranch p) s * Branch.h (secondBranch p) s +
      p.b10 * Branch.h (firstBranch p) s * Branch.k (secondBranch p) s +
      p.b4 * p.v6 * Branch.p (firstBranch p) s * Branch.t (secondBranch p) s +
      p.b10 * p.y12 * Branch.t (firstBranch p) s * Branch.p (secondBranch p) s := by
  rw [gPlusComplex, charPolyComplex, charMatrix]
  repeat
    first
    | rw [Matrix.det_fin_two]
      norm_num [Matrix.submatrix_apply, Fin.succAbove]
    | rw [Matrix.det_succ_row_zero]
      norm_num [Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  simp only [N5, N6, firstBranch, secondBranch, Branch.h, Branch.k, Branch.p, Branch.t,
    Branch.l]
  push_cast
  ring

private theorem gPlusComplex_star (p : VassenaParams) (s : ℂ) :
    gPlusComplex p (star s) = star (gPlusComplex p s) := by
  rw [gPlusComplex, gPlusComplex, charPolyComplex_star]
  simp

private theorem branch_dot_p_t_pos {b : Branch} (hb : Branch.Positive b)
    (s : ℂ) (hs : 0 ≤ s.re) : 0 < dot (Branch.p b s) (Branch.t b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.t, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem branch_ratios {b : Branch} (hb : Branch.Positive b)
    (s : ℂ) (hs : 0 ≤ s.re) (hi : 0 < s.im) :
    0 < (Branch.h b s / Branch.p b s).re ∧
    0 < (Branch.t b s / Branch.h b s).re ∧
    0 < (Branch.k b s / Branch.p b s).re ∧
    0 < (Branch.t b s / Branch.k b s).re ∧
    0 < (Branch.t b s / Branch.p b s).re ∧
    (Branch.k b s / Branch.h b s).im < 0 := by
  exact ⟨div_re_pos_of_dot (Branch.dot_p_h_pos hb s hs),
    div_re_pos_of_dot (Branch.dot_h_t_pos hb s hs),
    div_re_pos_of_dot (Branch.dot_p_k_pos hb s hs),
    div_re_pos_of_dot (Branch.dot_k_t_pos hb s hs),
    div_re_pos_of_dot (branch_dot_p_t_pos hb s hs),
    div_im_neg_of_cross (Branch.cross_k_h_pos hb s hs hi)⟩

private theorem denominator_ne_zero {z w : ℂ} (h : 0 < (z / w).re) : w ≠ 0 := by
  rintro rfl
  simp at h

-- The two ratios k/h are strictly separated from q whenever Im q is positive.
private theorem cross_branch_ratios {r₁ r₂ q t d : ℂ} (hqd : q * d = t)
    (hr₁ : r₁.im < 0) (hr₂ : r₂.im < 0) (hd : 0 < d.re)
    (ht : 0 < t.re) (htr₁ : 0 < (t / r₁).re) (hr₂d : 0 < (r₂ * d).re)
    (hqi : 0 < q.im) : 0 < cross r₁ q ∧ 0 < cross r₂ q := by
  have hdot : 0 < dot r₁ t := dot_pos_of_div_re_pos htr₁
  have hqdot : 0 < dot q t := by
    rw [← hqd]
    have hidentity : dot q (q * d) = Complex.normSq q * d.re := by
      simp only [dot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring
    rw [hidentity]
    refine mul_pos (Complex.normSq_pos.mpr ?_) hd
    intro hq
    simp [hq] at hqi
  constructor
  · have hidentity : t.re * cross r₁ q = dot r₁ t * q.im - r₁.im * dot q t := by
      simp only [cross, dot]
      ring
    refine pos_of_mul_pos_right ?_ ht.le
    rw [hidentity]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hr₁ hqdot).trans (mul_pos hdot hqi))
  · have hidentity : d.re * cross r₂ q = (r₂ * d).re * q.im - r₂.im * t.re := by
      rw [← hqd]
      simp only [cross, Complex.mul_re]
      ring
    refine pos_of_mul_pos_right ?_ hd.le
    rw [hidentity]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hr₂ ht).trans (mul_pos hr₂d hqi))

-- If the q terms lie on opposite sides of the real axis, the shared product
-- d₁ * d₂ orients their cross product using the positive real parts of tⱼ/pⱼ.
private theorem cross_of_opposite_im {q₁ q₂ d₁ d₂ : ℂ}
    (hd₁ : 0 < d₁.re) (hd₂ : 0 < d₂.re)
    (ht₁ : 0 < (q₁ * d₂).re) (ht₂ : 0 < (q₂ * d₁).re)
    (hp₁ : 0 < (q₁ * (d₁ * d₂)).re) (hp₂ : 0 < (q₂ * (d₁ * d₂)).re)
    (hi₁ : 0 < q₁.im) (hi₂ : q₂.im ≤ 0) : 0 < cross q₂ q₁ := by
  let d := d₁ * d₂
  have hd : 0 ≤ d.re := by
    by_contra! hneg
    change (d₁ * d₂).re < 0 at hneg
    rw [Complex.mul_re] at hneg
    have hprod : 0 < d₁.im * d₂.im := by
      linarith only [hneg, mul_pos hd₁ hd₂]
    rcases mul_pos_iff.mp hprod with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hq₁ : 0 < q₁.re := by
        rw [Complex.mul_re] at ht₁
        exact pos_of_mul_pos_right (by linarith only [ht₁, mul_pos hi₁ h₂]) hd₂.le
      have hdi : 0 < d.im := by
        exact add_pos (mul_pos hd₁ h₂) (mul_pos h₁ hd₂)
      change 0 < (q₁ * d).re at hp₁
      rw [Complex.mul_re] at hp₁
      exact (not_lt_of_ge (sub_nonpos.mpr
        ((mul_neg_of_pos_of_neg hq₁ hneg).le.trans (mul_pos hi₁ hdi).le))) hp₁
    · have hq₂ : 0 < q₂.re := by
        rw [Complex.mul_re] at ht₂
        exact pos_of_mul_pos_right
          (by linarith only [ht₂, mul_nonneg_of_nonpos_of_nonpos hi₂ h₁.le]) hd₁.le
      have hdi : d.im < 0 := by
        exact add_neg (mul_neg_of_pos_of_neg hd₁ h₂) (mul_neg_of_neg_of_pos h₁ hd₂)
      change 0 < (q₂ * d).re at hp₂
      rw [Complex.mul_re] at hp₂
      exact (not_lt_of_ge (sub_nonpos.mpr ((mul_neg_of_pos_of_neg hq₂ hneg).le.trans
        (mul_nonneg_of_nonpos_of_nonpos hi₂ hdi.le)))) hp₂
  have hidentity : d.re * cross q₂ q₁ =
      q₁.im * (q₂ * d).re - q₂.im * (q₁ * d).re := by
    simp only [cross, Complex.mul_re]
    ring
  refine pos_of_mul_pos_right ?_ hd
  rw [hidentity]
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hi₂ hp₁.le).trans_lt (mul_pos hi₁ hp₂))

-- cross w q is Re ((I * star q) * w). The selected q contributes zero.
private theorem separated_nonzero {r₁ r₂ q other : ℂ} {b g y v : ℝ}
    (hb : 0 < b) (hg : 0 < g) (hv : 0 ≤ v) (hi : 0 < q.im)
    (h₁ : 0 < cross r₁ q) (h₂ : 0 < cross r₂ q) (hother : 0 ≤ cross other q) :
    1 + (b : ℂ) * r₁ + (g : ℂ) * r₂ + (y : ℂ) * q + (v : ℂ) * other ≠ 0 := by
  intro hz
  have hcross : q.im + b * cross r₁ q + g * cross r₂ q + v * cross other q = 0 := by
    calc
      _ = cross (1 + (b : ℂ) * r₁ + (g : ℂ) * r₂ + (y : ℂ) * q + (v : ℂ) * other) q := by
        simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
        ring
      _ = 0 := by simp [hz, cross]
  linarith only [hcross, hi, mul_pos hb h₁, mul_pos hg h₂, mul_nonneg hv hother]

attribute [local irreducible] gPlusComplex Branch.h Branch.p Branch.k Branch.t

set_option maxHeartbeats 600000 in
private theorem upperHalfPlane_nonzero (p : VassenaParams) (hp : AllPositive p)
    (s : ℂ) (hs : 0 ≤ s.re) (hi : 0 < s.im) : gPlusComplex p s ≠ 0 := by
  let h₁ := Branch.h (firstBranch p) s
  let h₂ := Branch.h (secondBranch p) s
  let k₁ := Branch.k (firstBranch p) s
  let k₂ := Branch.k (secondBranch p) s
  let p₁ := Branch.p (firstBranch p) s
  let p₂ := Branch.p (secondBranch p) s
  let t₁ := Branch.t (firstBranch p) s
  let t₂ := Branch.t (secondBranch p) s
  let r₁ := k₁ / h₁
  let r₂ := k₂ / h₂
  let d₁ := h₁ / p₁
  let d₂ := h₂ / p₂
  let q₁ := (t₁ / h₁) / d₂
  let q₂ := (t₂ / h₂) / d₁
  obtain ⟨hd₁, ht₁, hkp₁, htk₁, htp₁, hr₁⟩ := branch_ratios (firstBranch_pos hp) s hs hi
  obtain ⟨hd₂, ht₂, hkp₂, htk₂, htp₂, hr₂⟩ := branch_ratios (secondBranch_pos hp) s hs hi
  change 0 < d₁.re at hd₁
  change 0 < d₂.re at hd₂
  change 0 < (t₁ / h₁).re at ht₁
  change 0 < (t₂ / h₂).re at ht₂
  change r₁.im < 0 at hr₁
  change r₂.im < 0 at hr₂
  have hh₁ := denominator_ne_zero ht₁
  have hh₂ := denominator_ne_zero ht₂
  have hp₁ : p₁ ≠ 0 := denominator_ne_zero hd₁
  have hp₂ : p₂ ≠ 0 := denominator_ne_zero hd₂
  have hq₁ : q₁ * d₂ = t₁ / h₁ := div_mul_cancel₀ _ (div_ne_zero hh₂ hp₂)
  have hq₂ : q₂ * d₁ = t₂ / h₂ := div_mul_cancel₀ _ (div_ne_zero hh₁ hp₁)
  have htr₁ : 0 < (t₁ / h₁ / r₁).re := by
    change 0 < (t₁ / h₁ / (k₁ / h₁)).re
    simpa only [div_div_div_cancel_right₀ hh₁] using htk₁
  have htr₂ : 0 < (t₂ / h₂ / r₂).re := by
    change 0 < (t₂ / h₂ / (k₂ / h₂)).re
    simpa only [div_div_div_cancel_right₀ hh₂] using htk₂
  have hrd₁ : 0 < (r₁ * d₁).re := by
    change 0 < (k₁ / h₁ * (h₁ / p₁)).re
    simpa only [div_mul_div_cancel₀ hh₁] using hkp₁
  have hrd₂ : 0 < (r₂ * d₂).re := by
    change 0 < (k₂ / h₂ * (h₂ / p₂)).re
    simpa only [div_mul_div_cancel₀ hh₂] using hkp₂
  have hq₁d : 0 < (q₁ * (d₁ * d₂)).re := by
    rw [mul_comm d₁ d₂, ← mul_assoc, hq₁]
    change 0 < (t₁ / h₁ * (h₁ / p₁)).re
    simpa only [div_mul_div_cancel₀ hh₁] using htp₁
  have hq₂d : 0 < (q₂ * (d₁ * d₂)).re := by
    rw [← mul_assoc, hq₂]
    change 0 < (t₂ / h₂ * (h₂ / p₂)).re
    simpa only [div_mul_div_cancel₀ hh₂] using htp₂
  let y := p.b10 * p.y12
  let v := p.b4 * p.v6
  have hy : 0 < y := mul_pos hp.b10 hp.y12
  have hv : 0 < v := mul_pos hp.b4 hp.v6
  let normalized := 1 + (p.b4 : ℂ) * r₁ + (p.b10 : ℂ) * r₂ + (y : ℂ) * q₁ + (v : ℂ) * q₂
  have hsep₁ (hq₁i : 0 < q₁.im) (hc : 0 ≤ cross q₂ q₁) : normalized ≠ 0 := by
    obtain ⟨hc₁, hc₂⟩ := cross_branch_ratios hq₁ hr₁ hr₂ hd₂ ht₁ htr₁ hrd₂ hq₁i
    exact separated_nonzero hp.b4 hp.b10 hv.le hq₁i hc₁ hc₂ hc
  have hsep₂ (hq₂i : 0 < q₂.im) (hc : 0 ≤ cross q₁ q₂) : normalized ≠ 0 := by
    obtain ⟨hc₂, hc₁⟩ := cross_branch_ratios hq₂ hr₂ hr₁ hd₁ ht₂ htr₂ hrd₁ hq₂i
    change 1 + (p.b4 : ℂ) * r₁ + (p.b10 : ℂ) * r₂ + (y : ℂ) * q₁ + (v : ℂ) * q₂ ≠ 0
    rw [add_right_comm _ ((y : ℂ) * q₁) ((v : ℂ) * q₂)]
    exact separated_nonzero hp.b4 hp.b10 hy.le hq₂i hc₁ hc₂ hc
  have hn : normalized ≠ 0 := by
    by_cases hq₁i : 0 < q₁.im
    · by_cases hc : 0 ≤ cross q₂ q₁
      · exact hsep₁ hq₁i hc
      · have hq₂i : 0 < q₂.im := by
          by_contra! hq₂i
          rw [← hq₁] at ht₁
          rw [← hq₂] at ht₂
          exact hc (cross_of_opposite_im hd₁ hd₂ ht₁ ht₂ hq₁d hq₂d hq₁i hq₂i).le
        apply hsep₂ hq₂i
        simp only [cross] at hc ⊢
        linarith only [hc]
    · have hq₁i := le_of_not_gt hq₁i
      by_cases hq₂i : 0 < q₂.im
      · rw [← hq₁] at ht₁
        rw [← hq₂] at ht₂
        exact hsep₂ hq₂i
          (cross_of_opposite_im hd₂ hd₁ ht₂ ht₁
            (by simpa only [mul_comm d₂ d₁] using hq₂d)
            (by simpa only [mul_comm d₂ d₁] using hq₁d) hq₂i hq₁i).le
      · intro hz
        have hsum : p.b4 * r₁.im + p.b10 * r₂.im + y * q₁.im + v * q₂.im = 0 := by
          simpa [normalized, Complex.add_im, Complex.mul_im] using congrArg Complex.im hz
        linarith only [hsum, mul_neg_of_pos_of_neg hp.b4 hr₁, mul_neg_of_pos_of_neg hp.b10 hr₂,
          mul_nonpos_of_nonneg_of_nonpos hy.le hq₁i,
          mul_nonpos_of_nonneg_of_nonpos hv.le (le_of_not_gt hq₂i)]
  have hexpand : gPlusComplex p s = (h₁ * h₂) * normalized := by
    rw [gPlusComplex_eq_branch]
    change h₁ * h₂ + (p.b4 : ℂ) * k₁ * h₂ + (p.b10 : ℂ) * h₁ * k₂ +
      (p.b4 : ℂ) * p.v6 * p₁ * t₂ + (p.b10 : ℂ) * p.y12 * t₁ * p₂ =
      (h₁ * h₂) * (1 + (p.b4 : ℂ) * (k₁ / h₁) + (p.b10 : ℂ) * (k₂ / h₂) +
        ((p.b10 * p.y12 : ℝ) : ℂ) * (t₁ / h₁ / (h₂ / p₂)) +
        ((p.b4 * p.v6 : ℝ) : ℂ) * (t₂ / h₂ / (h₁ / p₁)))
    push_cast
    field_simp [hh₁, hh₂, hp₁, hp₂]
    ring
  rw [hexpand]
  exact mul_ne_zero (mul_ne_zero hh₁ hh₂) hn

private theorem real_axis_re_pos (p : VassenaParams) (hp : AllPositive p)
    (s : ℝ) (hs : 0 ≤ s) : 0 < (gPlusComplex p s).re := by
  obtain ⟨hp₁, hk₁, hh₁, ht₁⟩ := Branch.real_axis_pos (firstBranch_pos hp) s hs
  obtain ⟨hp₂, hk₂, hh₂, ht₂⟩ := Branch.real_axis_pos (secondBranch_pos hp) s hs
  have him (b : Branch) : (Branch.p b s).im = 0 ∧ (Branch.k b s).im = 0 ∧
      (Branch.h b s).im = 0 ∧ (Branch.t b s).im = 0 := by
    simp [Branch.p, Branch.k, Branch.h, Branch.t, pow_two, Complex.mul_im]
  obtain ⟨ip₁, ik₁, ih₁, it₁⟩ := him (firstBranch p)
  obtain ⟨ip₂, ik₂, ih₂, it₂⟩ := him (secondBranch p)
  have hb := hp.b4
  have hg := hp.b10
  have hv := hp.v6
  have hy := hp.y12
  simp [gPlusComplex_eq_branch, Complex.add_re, Complex.mul_re, Complex.mul_im,
    ip₁, ik₁, ih₁, it₁, ip₂, ik₂, ih₂, it₂]
  positivity

/-- The positive part has no zero anywhere in the closed right half-plane. -/
theorem vassena_gPlus_nonzero_closedRHP (p : VassenaParams) (hp : AllPositive p)
    (s : ℂ) (hre : 0 ≤ s.re) : gPlusComplex p s ≠ 0 := by
  rcases lt_trichotomy s.im 0 with hneg | hzero | hpos
  · intro hroot
    have hstar : gPlusComplex p (star s) = 0 := by rw [gPlusComplex_star, hroot, star_zero]
    have hr : 0 ≤ (star s).re := by simpa [Complex.star_def] using hre
    have hi : 0 < (star s).im := by simpa [Complex.star_def] using neg_pos.mpr hneg
    exact upperHalfPlane_nonzero p hp (star s) hr hi hstar
  · have hreal : (s.re : ℂ) = s := by
      apply Complex.ext <;> simp [hzero]
    have h := real_axis_re_pos p hp s.re hre
    intro hroot
    rw [hreal, hroot] at h
    exact (lt_irrefl 0) h
  · exact upperHalfPlane_nonzero p hp s hre hpos

/-- Every root of the positive part lies in the open left half-plane. -/
theorem vassena_gPlus_hurwitz_stable (p : VassenaParams) (hp : AllPositive p)
    (s : ℂ) (hroot : gPlusComplex p s = 0) : s.re < 0 :=
  lt_of_not_ge fun hre => vassena_gPlus_nonzero_closedRHP p hp s hre hroot

end Conjectures.EnzymeCRNT.VassenaGPlus16D
