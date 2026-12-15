import Conjectures.EnzymeCRNT.VassenaBoundary15D
import Conjectures.EnzymeCRNT.VassenaGPlus16D
import Conjectures.EnzymeCRNT.VassenaReduction16D

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaFaceCore16D

open VassenaBoundary15D VassenaGPlus16D VassenaReduction16D
open VassenaGPlus16D.BoundaryCalculations VassenaReduction16D.BranchCoefficients
open Polynomial Filter Set
open scoped BigOperators Polynomial Topology

-- Reuse the imported modules' branch calculations and homotopy argument.
namespace Imported

open Lean in
run_cmd
  let base := `Conjectures.EnzymeCRNT
  let here ← getCurrNamespace
  for (suffix, names) in [
    (`VassenaGPlus16D, [`firstBranch, `secondBranch, `gPlusComplex_star,
      `denominator_ne_zero, `cross_branch_ratios, `cross_of_opposite_im]),
    (`VassenaReduction16D, [`leftBranch, `rightBranch, `H₂, `H₁, `H₀, `K₀, `T₀,
      `gPlusPoly, `eval_gPlusPoly, `sextic_monic, `sextic_degree, `sextic_map_star,
      `root_enumeration, `rootAngle, `continuous_rootAngle, `rootAngle_atTop,
      `arg_eq_arctan_of_re_pos, `rootAngle_zero_sum, `phase_crossing, `gPlus_parts,
      `Q_sum, `Q_product, `branch_h, `homotopy_preserves_hurwitz,
      `scaleV6_allPositive, `scaleV6_boundary_positive, `c6_scaleV6_pos,
      `no_imag_root_of_R_uPlus_ge_N6_aux])] do
    let origin := base ++ suffix
    for name in names do
      modifyEnv fun env => addAlias env (here ++ name) (mkPrivateNameCore origin (origin ++ name))

end Imported

open Imported

/-- Positivity on a face retaining the six core rates. -/
structure CorePositive (p : Params) : Prop where
  a : 0 < p.a
  c : 0 < p.c
  u3 : 0 < p.u3
  v6 : 0 < p.v6
  x9 : 0 < p.x9
  y12 : 0 < p.y12
  b4 : 0 ≤ p.b4
  b10 : 0 ≤ p.b10
  e1 : 0 ≤ p.e1
  e4 : 0 ≤ p.e4
  f7 : 0 ≤ p.f7
  f10 : 0 ≤ p.f10
  u2 : 0 ≤ p.u2
  v5 : 0 ≤ p.v5
  x8 : 0 ≤ p.x8
  y11 : 0 ≤ p.y11

theorem AllPositive.corePositive {p : Params} (hp : AllPositive p) : CorePositive p :=
  ⟨hp.a, hp.c, hp.u3, hp.v6, hp.x9, hp.y12, hp.b4.le, hp.b10.le, hp.e1.le,
    hp.e4.le, hp.f7.le, hp.f10.le, hp.u2.le, hp.v5.le, hp.x8.le, hp.y11.le⟩

theorem CorePositive.swap {p : Params} (hp : CorePositive p) : CorePositive (swapParams p) :=
  ⟨hp.c, hp.a, hp.x9, hp.y12, hp.u3, hp.v6, hp.b10, hp.b4, hp.f7, hp.f10, hp.e1, hp.e4,
    hp.x8, hp.y11, hp.u2, hp.v5⟩

/-- The fifth Hurwitz determinant of the positive part with constant term shifted by `N6`. -/
def H (p : Params) : ℝ :=
  P5 p * (D0Plus p + c1 p * c6 p * Δ2 p) -
    c6 p * (c3 p * (c3 p * Δ2 p - c1 p ^ 2 * c4 p + c1 p * P5 p) -
      c1 p * P5 p * Δ2 p + c1 p ^ 3 * c6 p)

def conditionalH (p : Params) : ℝ := H p - c1 p ^ 3 * N6 p * (P6 p - 6 * N6 p)

theorem swapParams_coefficients (p : Params) :
    c1 (swapParams p) = c1 p ∧ c2 (swapParams p) = c2 p ∧
    c3 (swapParams p) = c3 p ∧ c4 (swapParams p) = c4 p ∧
    P5 (swapParams p) = P5 p ∧ P6 (swapParams p) = P6 p ∧
    N5 (swapParams p) = N5 p ∧ N6 (swapParams p) = N6 p := by
  have hl : leftBranch (swapParams p) = rightBranch p := rfl
  have hr : rightBranch (swapParams p) = leftBranch p := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [c1, c2, c3, c4, P5, P6, N5, N6, hl, hr] <;>
    dsimp only [swapParams] <;> ring

theorem swapParams_faceQuantities (p : Params) (u : ℝ) :
    R (swapParams p) u = R p u ∧ Q (swapParams p) u = Q p u ∧
    uMinus (swapParams p) = uMinus p ∧ uPlus (swapParams p) = uPlus p ∧
    D0Plus (swapParams p) = D0Plus p ∧ H (swapParams p) = H p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, hn⟩ := swapParams_coefficients p
  simp [R, Q, uMinus, uPlus, discriminant, D0Plus, H, Δ2, c6, h1, h2, h3, h4, h5, h6, hn]

private structure Branch.CorePositive (b : Branch) : Prop where
  a : 0 < Branch.a b
  e : 0 ≤ Branch.e b
  u₂ : 0 ≤ Branch.u₂ b
  u : 0 < Branch.u b
  coupling : 0 ≤ Branch.coupling b
  flow : 0 < Branch.flow b

private theorem firstBranch_pos {p : Params} (hp : CorePositive p) :
    Branch.CorePositive (firstBranch p) :=
  ⟨hp.a, hp.e1, hp.u2, hp.u3, hp.e4, add_pos_of_nonneg_of_pos hp.v5 hp.v6⟩

private theorem secondBranch_pos {p : Params} (hp : CorePositive p) :
    Branch.CorePositive (secondBranch p) :=
  ⟨hp.c, hp.f7, hp.x8, hp.x9, hp.f10, add_pos_of_nonneg_of_pos hp.y11 hp.y12⟩

private theorem Branch.dot_p_k_pos {b : Branch} (hb : Branch.CorePositive b) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (Branch.p b s) (Branch.k b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.k, Branch.l, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.dot_p_h_pos {b : Branch} (hb : Branch.CorePositive b) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (Branch.p b s) (Branch.h b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.h, Branch.l, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.cross_k_h_pos {b : Branch} (hb : Branch.CorePositive b) (s : ℂ)
    (hs : 0 ≤ s.re) (hi : 0 < s.im) : 0 < cross (Branch.k b s) (Branch.h b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [cross, Branch.p, Branch.k, Branch.h, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.dot_h_t_pos {b : Branch} (hb : Branch.CorePositive b) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (Branch.h b s) (Branch.t b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.h, Branch.t, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.dot_k_t_pos {b : Branch} (hb : Branch.CorePositive b) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (Branch.k b s) (Branch.t b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.k, Branch.t, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem branch_dot_p_t_pos {b : Branch} (hb : Branch.CorePositive b)
    (s : ℂ) (hs : 0 ≤ s.re) : 0 < dot (Branch.p b s) (Branch.t b s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.t, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem branch_ratios {b : Branch} (hb : Branch.CorePositive b)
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

private theorem Branch.real_axis_pos {b : Branch} (hb : Branch.CorePositive b) (s : ℝ) (hs : 0 ≤ s) :
    0 < (Branch.p b s).re ∧ 0 < (Branch.k b s).re ∧ 0 < (Branch.h b s).re ∧ 0 < (Branch.t b s).re := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [Branch.p, Branch.k, Branch.h, Branch.t, Branch.l, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> positivity

-- cross w q is Re ((I * star q) * w). The selected q contributes zero.
private theorem separated_nonzero {r₁ r₂ q other : ℂ} {b g y v : ℝ}
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hv : 0 ≤ v) (hi : 0 < q.im)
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
  linarith only [hcross, hi, mul_nonneg hb h₁.le, mul_nonneg hg h₂.le, mul_nonneg hv hother]

attribute [local irreducible] gPlusComplex Branch.h Branch.p Branch.k Branch.t

set_option maxHeartbeats 600000 in
private theorem upperHalfPlane_nonzero (p : VassenaParams) (hp : CorePositive p)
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
  have hy : 0 ≤ y := mul_nonneg hp.b10 hp.y12.le
  have hv : 0 ≤ v := mul_nonneg hp.b4 hp.v6.le
  let normalized := 1 + (p.b4 : ℂ) * r₁ + (p.b10 : ℂ) * r₂ + (y : ℂ) * q₁ + (v : ℂ) * q₂
  have hsep₁ (hq₁i : 0 < q₁.im) (hc : 0 ≤ cross q₂ q₁) : normalized ≠ 0 := by
    obtain ⟨hc₁, hc₂⟩ := cross_branch_ratios hq₁ hr₁ hr₂ hd₂ ht₁ htr₁ hrd₂ hq₁i
    exact separated_nonzero hp.b4 hp.b10 hv hq₁i hc₁ hc₂ hc
  have hsep₂ (hq₂i : 0 < q₂.im) (hc : 0 ≤ cross q₁ q₂) : normalized ≠ 0 := by
    obtain ⟨hc₂, hc₁⟩ := cross_branch_ratios hq₂ hr₂ hr₁ hd₁ ht₂ htr₂ hrd₁ hq₂i
    change 1 + (p.b4 : ℂ) * r₁ + (p.b10 : ℂ) * r₂ + (y : ℂ) * q₁ + (v : ℂ) * q₂ ≠ 0
    rw [add_right_comm _ ((y : ℂ) * q₁) ((v : ℂ) * q₂)]
    exact separated_nonzero hp.b4 hp.b10 hy hq₂i hc₁ hc₂ hc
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
      · by_cases hb : p.b4 = 0
        · by_cases hg : p.b10 = 0
          · simp [normalized, y, v, hb, hg]
          · intro hz
            have hsum : p.b10 * r₂.im + y * q₁.im = 0 := by
              simpa [normalized, Complex.add_im, Complex.mul_im, v, hb] using congrArg Complex.im hz
            linarith only [hsum, mul_neg_of_pos_of_neg (lt_of_le_of_ne hp.b10 (Ne.symm hg)) hr₂,
              mul_nonpos_of_nonneg_of_nonpos hy hq₁i]
        intro hz
        have hsum : p.b4 * r₁.im + p.b10 * r₂.im + y * q₁.im + v * q₂.im = 0 := by
          simpa [normalized, Complex.add_im, Complex.mul_im] using congrArg Complex.im hz
        linarith only [hsum, mul_neg_of_pos_of_neg (lt_of_le_of_ne hp.b4 (Ne.symm hb)) hr₁,
          mul_nonpos_of_nonneg_of_nonpos hp.b10 hr₂.le,
          mul_nonpos_of_nonneg_of_nonpos hy hq₁i,
          mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_gt hq₂i)]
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

private theorem real_axis_re_pos (p : VassenaParams) (hp : CorePositive p)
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
private theorem gPlus_nonzero_closedRHP (p : VassenaParams) (hp : CorePositive p)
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
theorem vassena_gPlus_hurwitz_corePositive (p : VassenaParams) (hp : CorePositive p)
    (s : ℂ) (hroot : gPlusComplex p s = 0) : s.re < 0 :=
  lt_of_not_ge fun hre => gPlus_nonzero_closedRHP p hp s hre hroot

private theorem c1_pos {p : Params} (hp : CorePositive p) : 0 < c1 p := by
  rcases hp with ⟨ha, hc, hU, hV, hX, hY, hb, hg, he, hE, hf, hF, hu, hv, hx, hy⟩
  unfold c1 H₂ Branch.l leftBranch rightBranch
  positivity

private theorem c3_pos {p : Params} (hp : CorePositive p) : 0 < c3 p := by
  rcases hp with ⟨ha, hc, hU, hV, hX, hY, hb, hg, he, hE, hf, hF, hu, hv, hx, hy⟩
  unfold c3 H₂ H₁ H₀ K₀ Branch.l leftBranch rightBranch
  positivity

private theorem P5_pos {p : Params} (hp : CorePositive p) : 0 < P5 p := by
  rcases hp with ⟨ha, hc, hU, hV, hX, hY, hb, hg, he, hE, hf, hF, hu, hv, hx, hy⟩
  unfold P5 H₂ H₁ H₀ K₀ T₀ Branch.l leftBranch rightBranch
  positivity

private theorem P6_pos {p : Params} (hp : CorePositive p) : 0 < P6 p := by
  rcases hp with ⟨ha, hc, hU, hV, hX, hY, hb, hg, he, hE, hf, hF, hu, hv, hx, hy⟩
  unfold P6 H₀ K₀ T₀ Branch.l leftBranch rightBranch
  positivity

private theorem N6_nonneg {p : Params} (hp : CorePositive p) : 0 ≤ N6 p := by
  rcases hp with ⟨ha, hc, hU, hV, hX, hY, hb, hg, he, hE, hf, hF, hu, hv, hx, hy⟩
  unfold N6
  positivity

theorem corePositive_coefficients (p : Params) (hp : CorePositive p) :
    0 < c1 p ∧ 0 < c2 p ∧ 0 < c3 p ∧ 0 < c4 p ∧ 0 < P5 p ∧
    0 < p.a * p.c * p.u3 * p.v6 * p.x9 * p.y12 ∧
    p.a * p.c * p.u3 * p.v6 * p.x9 * p.y12 ≤ P6 p := by
  have h1 := c1_pos hp
  have h3 := c3_pos hp
  have h5 := P5_pos hp
  obtain ⟨ha, hc, hU, hV, hX, hY, hb, hg, he, hE, hf, hF, hu, hv, hx, hy⟩ := hp
  refine ⟨h1, ?_, h3, ?_, h5, by positivity, ?_⟩
  · unfold c2 H₂ H₁ Branch.l leftBranch rightBranch
    positivity
  · unfold c4 H₂ H₁ H₀ K₀ T₀ Branch.l leftBranch rightBranch
    positivity
  · rw [← sub_nonneg]
    simp only [P6, H₀, K₀, T₀, Branch.l, leftBranch, rightBranch]
    ring_nf
    positivity

private theorem gPlus_phase (p : Params) (hp : CorePositive p) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ θ 0 = 0 ∧
      Tendsto θ atTop (𝓝 (3 * Real.pi)) ∧
      ∀ ω : ℝ, ∃ ρ : ℝ, 0 < ρ ∧
        gPlusComplex p (Complex.I * ω) = ρ * Complex.exp (↑(θ ω) * Complex.I) := by
  obtain ⟨r, hr, heval⟩ := root_enumeration (f := gPlusPoly p)
    (sextic_monic ..) (sextic_degree ..)
  have hstable (i : Fin 6) : (r i).re < 0 := by
    apply vassena_gPlus_hurwitz_corePositive p hp
    rw [← eval_gPlusPoly, heval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  let θ (ω : ℝ) := ∑ i, rootAngle (r i) ω
  refine ⟨θ, continuous_finsetSum _ (fun i _ => continuous_rootAngle (r i)), ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact Real.arctan_strictMono ((div_lt_div_iff_of_pos_right (neg_pos.mpr (hstable i))).mpr
      (sub_lt_sub_right hxy _))
  · exact rootAngle_zero_sum (gPlusPoly p) (sextic_map_star ..) r hr
  · have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 6))
      (fun i _ => rootAngle_atTop (hstable i))
    convert ht using 2
    simp
    ring
  · intro ω
    let z (i : Fin 6) : ℂ := Complex.I * ω - r i
    have hzr (i : Fin 6) : 0 < (z i).re := by
      simpa [z, Complex.sub_re, Complex.mul_re] using neg_pos.mpr (hstable i)
    have ha (i : Fin 6) : (z i).arg = rootAngle (r i) ω := by
      rw [arg_eq_arctan_of_re_pos (hzr i)]
      simp [rootAngle, z, Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.mul_im]
    refine ⟨∏ i, ‖z i‖, Finset.prod_pos (fun i _ => norm_pos_iff.mpr ?_), ?_⟩
    · intro hz
      exact (hzr i).ne' (by simp [hz])
    · rw [← eval_gPlusPoly, heval, Complex.ofReal_prod]
      change ∏ i, z i = _
      simp only [θ, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← ha, Complex.norm_mul_exp_arg_mul_I]

private theorem interlacing_crossings (p : Params) (hp : CorePositive p) :
    ∃ r₁ a r₂ b r₃ : ℝ,
      0 < r₁ ∧ r₁ < a ∧ a < r₂ ∧ r₂ < b ∧ b < r₃ ∧
      Q p a = 0 ∧ Q p b = 0 ∧ R p a < 0 ∧ 0 < R p b ∧
      R p r₁ = 0 ∧ R p r₂ = 0 ∧ R p r₃ = 0 := by
  obtain ⟨θ, hc, hm, h₀, ht, hpolar⟩ := gPlus_phase p hp
  have hπ := Real.pi_pos
  obtain ⟨w₁, hp₁, h₁⟩ := phase_crossing hc hm h₀ ht (y := Real.pi / 2) (by linarith) (by linarith)
  obtain ⟨w₂, hp₂, h₂⟩ := phase_crossing hc hm h₀ ht (y := Real.pi) (by linarith) (by linarith)
  obtain ⟨w₃, hp₃, h₃⟩ := phase_crossing hc hm h₀ ht (y := Real.pi + Real.pi / 2)
    (by linarith) (by linarith)
  obtain ⟨w₄, hp₄, h₄⟩ := phase_crossing hc hm h₀ ht (y := 2 * Real.pi) (by linarith) (by linarith)
  obtain ⟨w₅, hp₅, h₅⟩ := phase_crossing hc hm h₀ ht (y := 2 * Real.pi + Real.pi / 2)
    (by linarith) (by linarith)
  have expHalf : Complex.exp (↑(Real.pi / 2) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have expTwice : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  obtain ⟨ρ₁, _, hρ₁⟩ := hpolar w₁
  obtain ⟨ρ₂, hρ₂pos, hρ₂⟩ := hpolar w₂
  obtain ⟨ρ₃, _, hρ₃⟩ := hpolar w₃
  obtain ⟨ρ₄, hρ₄pos, hρ₄⟩ := hpolar w₄
  obtain ⟨ρ₅, _, hρ₅⟩ := hpolar w₅
  rw [h₁, expHalf] at hρ₁
  rw [h₂, Complex.exp_pi_mul_I] at hρ₂
  rw [h₃, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, expHalf] at hρ₃
  rw [h₄, expTwice] at hρ₄
  rw [h₅, Complex.ofReal_add, add_mul, Complex.exp_add, expTwice, expHalf] at hρ₅
  have hR₁ := (gPlus_parts p w₁).1
  have hR₂ := (gPlus_parts p w₂).1
  have hR₃ := (gPlus_parts p w₃).1
  have hR₄ := (gPlus_parts p w₄).1
  have hR₅ := (gPlus_parts p w₅).1
  have hQ₂ := (gPlus_parts p w₂).2
  have hQ₄ := (gPlus_parts p w₄).2
  rw [hρ₁] at hR₁
  rw [hρ₂] at hR₂ hQ₂
  rw [hρ₃] at hR₃
  rw [hρ₄] at hR₄ hQ₄
  rw [hρ₅] at hR₅
  simp [Complex.mul_re] at hR₁ hR₂ hR₃ hR₄ hR₅ hQ₂ hQ₄
  have sq_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : θ x < θ y) : x ^ 2 < y ^ 2 := by
    have hh := hm.lt_iff_lt.mp hxy
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < y + x by linarith)]
  refine ⟨w₁ ^ 2, w₂ ^ 2, w₃ ^ 2, w₄ ^ 2, w₅ ^ 2, by positivity,
    sq_lt hp₁.le (by rw [h₁, h₂]; linarith), sq_lt hp₂.le (by rw [h₂, h₃]; linarith),
    sq_lt hp₃.le (by rw [h₃, h₄]; linarith), sq_lt hp₄.le (by rw [h₄, h₅]; linarith), ?_, ?_,
    by linarith, by linarith, hR₁.symm, hR₃.symm, hR₅.symm⟩
  · exact hQ₂.resolve_left hp₂.ne'
  · exact hQ₄.resolve_left hp₄.ne'

private theorem quadratic_root_pair (p : Params) (hp : CorePositive p)
    {a b : ℝ} (hlt : a < b) (ha : Q p a = 0) (hb : Q p b = 0) :
    0 < discriminant p ∧ uMinus p = a ∧ uPlus p = b ∧
      ∀ u : ℝ, Q p u = c1 p * (u - a) * (u - b) := by
  have hc := c1_pos hp
  have hsum : c1 p * (a + b) = c3 p := by
    have he : (b - a) * (c1 p * (a + b) - c3 p) = 0 := by
      unfold Q at ha hb
      linear_combination hb - ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hlt.ne'))
  have hprod : P5 p = c1 p * a * b := by
    unfold Q at ha
    linear_combination ha - a * hsum
  have hdisc : discriminant p = (c1 p * (b - a)) ^ 2 := by
    unfold discriminant
    rw [← hsum, hprod]
    ring
  have hwidth : 0 < c1 p * (b - a) := mul_pos hc (sub_pos.mpr hlt)
  have hsqrt : Real.sqrt (discriminant p) = c1 p * (b - a) := by rw [hdisc, Real.sqrt_sq hwidth.le]
  refine ⟨hdisc ▸ sq_pos_of_pos hwidth, ?_, ?_, ?_⟩
  · unfold uMinus
    rw [hsqrt, div_eq_iff (by positivity : 2 * c1 p ≠ 0), ← hsum]
    ring
  · unfold uPlus
    rw [hsqrt, div_eq_iff (by positivity : 2 * c1 p ≠ 0), ← hsum]
    ring
  · intro u
    unfold Q
    rw [← hsum, hprod]
    ring

theorem gPlus_interlacing_corePositive (p : Params) (hp : CorePositive p) :
    0 < c3 p ^ 2 - 4 * c1 p * P5 p ∧ 0 < uMinus p ∧ uMinus p < uPlus p ∧
      Q p (uMinus p) = 0 ∧ Q p (uPlus p) = 0 ∧
      R p (uMinus p) < 0 ∧ 0 < R p (uPlus p) := by
  obtain ⟨r₁, a, r₂, b, _, hr₁, h₁a, ha₂, h₂b, _, ha, hb, hra, hrb, _⟩ :=
    interlacing_crossings p hp
  obtain ⟨hd, hua, hub, _⟩ := quadratic_root_pair p hp (ha₂.trans h₂b) ha hb
  rw [hua, hub]
  exact ⟨hd, hr₁.trans h₁a, ha₂.trans h₂b, ha, hb, hra, hrb⟩

-- The leading terms on an affine ray are obtained by setting the cubic
-- coefficient of the even part to zero in these homogeneous expressions.
private def resultantD (m a b c d e : ℝ) : ℝ :=
  let δ := a * b - m * c
  d * (c * δ - a ^ 2 * d) - e * (b * δ - 2 * m * a * d) - m ^ 2 * e ^ 2

private def resultantH (m a b c d e f n : ℝ) : ℝ :=
  let δ := a * b - m * c
  let A := c * δ - a ^ 2 * d + m * a * e
  e * resultantD m a b c d e - (f - n) * (c * A - 2 * a * (e * δ) + a ^ 3 * (f - n))

private theorem resultants (m a b c d e f n l u : ℝ) (ha : a ≠ 0)
    (hs : a * (l + u) = c) (hp : e = a * l * u) :
    let even := fun z => f - d * z + b * z ^ 2 - m * z ^ 3
    e * resultantD m a b c d e = -a ^ 3 * (even l - f) * (even u - f) ∧
      resultantH m a b c d e f n = -a ^ 3 * (even l - n) * (even u - n) := by
  let even := fun z => f - d * z + b * z ^ 2 - m * z ^ 3
  let δ := a * b - m * c
  let A := c * δ - a ^ 2 * d + m * a * e
  let B := e * δ
  have rem (z : ℝ) (hq : a * z ^ 2 - c * z + e = 0) :
      a ^ 2 * (even z - f) = A * z - B := by
    dsimp [even, A, B, δ]
    linear_combination (a * b - m * c - m * a * z) * hq
  have hl := rem l (by linear_combination l * hs + hp)
  have hu := rem u (by linear_combination u * hs + hp)
  have hd : e * resultantD m a b c d e = -a ^ 3 * (even l - f) * (even u - f) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    calc
      a ^ 2 * (e * resultantD m a b c d e) =
          -(A ^ 2 * e - A * B * c + a * B ^ 2) := by
        simp only [resultantD, A, B, δ]
        ring
      _ = -(a * ((A * l - B) * (A * u - B))) := by
        linear_combination -A ^ 2 * hp - A * B * hs
      _ = a ^ 2 * (-a ^ 3 * (even l - f) * (even u - f)) := by
        rw [← hl, ← hu]
        ring
  have hsum : a ^ 3 * ((even l - f) + (even u - f)) = c * A - 2 * a * B := by
    linear_combination a * hl + a * hu + A * hs
  refine ⟨hd, ?_⟩
  change e * resultantD m a b c d e - (f - n) * (c * A - 2 * a * B + a ^ 3 * (f - n)) = _
  rw [hd, ← hsum]
  ring

private theorem face_resultants (p : Params) (hp : CorePositive p) :
    P5 p * D0Plus p = -c1 p ^ 3 * (R p (uMinus p) - P6 p) * (R p (uPlus p) - P6 p) ∧
    H p = -c1 p ^ 3 * (R p (uMinus p) - N6 p) * (R p (uPlus p) - N6 p) := by
  obtain ⟨_, _, hab, ha, hb, _, _⟩ := gPlus_interlacing_corePositive p hp
  obtain ⟨hd, hh⟩ := resultants 1 (c1 p) (c2 p) (c3 p) (c4 p) (P5 p) (P6 p)
    (N6 p) (uMinus p) (uPlus p) (c1_pos hp).ne' (Q_sum p hab ha hb) (Q_product p hab ha hb)
  have hd0 : resultantD 1 (c1 p) (c2 p) (c3 p) (c4 p) (P5 p) = D0Plus p := by
    simp [resultantD, D0Plus, Δ2]
  simp only [hd0, one_mul] at hd hh
  refine ⟨by simpa only [R] using hd, ?_⟩
  unfold resultantH at hh
  simp only [hd0, one_mul] at hh
  unfold H Δ2 c6 R
  linear_combination hh

theorem R_uPlus_ge_of_D0Plus_nonneg_corePositive (p : Params) (hp : CorePositive p)
    (hD : 0 ≤ D0Plus p) : P6 p ≤ R p (uPlus p) := by
  have hn := (gPlus_interlacing_corePositive p hp).2.2.2.2.2.1
  have hc' : 0 < -c1 p ^ 3 * (R p (uMinus p) - P6 p) :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos (c1_pos hp) 3)) (sub_neg.mpr (hn.trans (P6_pos hp)))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((face_resultants p hp).1 ▸ mul_nonneg (P5_pos hp).le hD) hc')

theorem R_uPlus_ge_N6_of_H_nonneg_corePositive (p : Params) (hp : CorePositive p)
    (_h6 : 0 ≤ c6 p) (hH : 0 ≤ H p) : N6 p ≤ R p (uPlus p) := by
  have hn := (gPlus_interlacing_corePositive p hp).2.2.2.2.2.1
  have hc : 0 < -c1 p ^ 3 * (R p (uMinus p) - N6 p) :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos (c1_pos hp) 3))
      (sub_neg.mpr (hn.trans_le (N6_nonneg hp)))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((face_resultants p hp).2 ▸ hH) hc)

theorem R_uPlus_ge_N6_of_conditionalH_nonneg_corePositive (p : Params) (hp : CorePositive p)
    (hband : 6 * N6 p ≤ P6 p) (hH : 0 ≤ conditionalH p) : N6 p ≤ R p (uPlus p) := by
  have hn := N6_nonneg hp
  have hc := c1_pos hp
  apply R_uPlus_ge_N6_of_H_nonneg_corePositive p hp
  · unfold c6
    linarith
  · have hterm : 0 ≤ c1 p ^ 3 * N6 p * (P6 p - 6 * N6 p) := by positivity
    unfold conditionalH at hH
    linarith

theorem hurwitz_of_hybrid_ge_along_v6_homotopy (p : Params) (hp : AllPositive p) (h₆ : 0 < c6 p)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, N6 (scaleV6 p t) ≤ R (scaleV6 p t) (uPlus (scaleV6 p t))) :
    ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0 := by
  apply homotopy_preserves_hurwitz p hp
  intro t ht s hs hroot
  rcases eq_or_lt_of_le ht.1 with hzero | hpos
  · subst t
    exact (vassena_v6_zero_hurwitz_stable (scaleV6 p 0) (zero_mul _)
      (scaleV6_boundary_positive p hp) s hroot).ne hs
  · have hc := c6_scaleV6_pos p hp h₆ ht
    have he : s = Complex.I * (s.im : ℂ) := by
      apply Complex.ext <;> simp [hs, Complex.mul_re]
    by_cases hω : s.im = 0
    · have hz : s = 0 := Complex.ext (by simpa using hs) (by simpa using hω)
      have hconst := charPolyComplex_imaginary (scaleV6 p t) 0
      rw [hz] at hroot
      simp [hroot] at hconst
      exact hc.ne' (by exact_mod_cast hconst.symm)
    · rw [he] at hroot
      exact no_imag_root_of_R_uPlus_ge_N6_aux (scaleV6 p t) (scaleV6_allPositive p hp hpos)
        (c3_mul_delta2_gt_c1_sq_mul_c4 _ (scaleV6_allPositive p hp hpos)) hc.le (hR t ⟨hpos, ht.2⟩) s.im hω hroot

private def branchD (b : Branch) : ℝ := Branch.a b * Branch.coupling b * Branch.flow b

private theorem cubic_inequalities {b : Branch} (hb : Branch.CorePositive b) :
    0 < H₂ b ∧ 0 < H₁ b ∧ 0 < H₀ b ∧ 0 ≤ branchD b ∧
    9 * H₀ b ≤ H₂ b * H₁ b ∧ 4 * branchD b ≤ H₂ b * H₁ b - H₀ b ∧
    2 * H₂ b * min (H₀ b) (branchD b) ^ 2 ≤ H₀ b * H₁ b ^ 2 := by
  obtain ⟨ha, he, hu₂, hu, hc, hv⟩ := hb
  let a := Branch.a b
  let e := Branch.e b
  let u := Branch.u b
  let L := a + Branch.u₂ b + u
  let T := Branch.flow b + Branch.coupling b
  let M := a * u
  let A₀ := L + T
  let B₀ := M + T * L
  let C := M * T
  let D := branchD b
  let A := A₀ + e
  let B := B₀ + Branch.flow b * e
  let m := min C D
  have hA : H₂ b = A := by dsimp [H₂, Branch.l, A, A₀, L, T, e, a, u]; ring
  have hB : H₁ b = B := by dsimp [H₁, Branch.l, B, B₀, L, T, M, e, a, u]; ring
  have hC : H₀ b = C := by dsimp [H₀, C, T, M, a, u]; ring
  have hL : 0 < L := by dsimp [L, a, u]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hM : 0 < M := by dsimp [M, a, u]; positivity
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hCp : 0 < C := by dsimp [C]; positivity
  have hDp : 0 ≤ D := by dsimp [D, branchD]; positivity
  have hAp : 0 < A := add_pos_of_pos_of_nonneg hA₀ he
  have hBp : 0 < B := add_pos_of_pos_of_nonneg hB₀ (mul_nonneg hv.le he)
  have hLm : 0 ≤ L ^ 2 - 4 * M := by
    dsimp [L, M, a, u]
    nlinarith only [sq_nonneg (Branch.a b - Branch.u b), sq_nonneg (Branch.u₂ b),
      mul_nonneg ha.le hu₂, mul_nonneg hu₂ hu.le]
  have hA₀B₀ : 9 * C ≤ A₀ * B₀ := by
    have hsq : 0 ≤ L * (T - 2 * M / L) ^ 2 + M / L * (L ^ 2 - 4 * M) := by positivity
    have hident : L * (T - 2 * M / L) ^ 2 + M / L * (L ^ 2 - 4 * M) =
        L * M + L * T ^ 2 - 4 * M * T := by
      field_simp
      ring
    rw [hident] at hsq
    dsimp [A₀, B₀, C]
    nlinarith only [hsq, mul_nonneg hT.le hLm]
  have hB₀sq : 3 * A₀ * C ≤ B₀ ^ 2 := by
    dsimp [A₀, B₀, C]
    nlinarith only [sq_nonneg (M - T * L / 2), mul_nonneg (sq_nonneg T) hLm]
  have he' : 0 ≤ e := he
  have hAB : 9 * C ≤ A * B :=
    hA₀B₀.trans (mul_le_mul (le_add_of_nonneg_right he')
      (le_add_of_nonneg_right (mul_nonneg hv.le he')) hB₀.le hAp.le)
  have h4D : 4 * D ≤ A * B - C := by
    have hpos : 0 ≤ A * B - C - a * T ^ 2 := by
      dsimp [A, A₀, B, B₀, C, M, L, T, a, e, u]
      ring_nf
      positivity
    have hs : a * T ^ 2 - 4 * D = a * (Branch.coupling b - Branch.flow b) ^ 2 := by
      dsimp [a, D, T, branchD]
      ring
    nlinarith only [hpos, hs, mul_nonneg ha.le (sq_nonneg (Branch.coupling b - Branch.flow b))]
  have hVB : D ≤ Branch.flow b * B₀ := by
    rw [← sub_nonneg]
    dsimp [D, branchD, B₀, M, L, T, a, u]
    ring_nf
    positivity
  have hBs : 2 * A₀ * C + 2 * e * D ≤ B ^ 2 := by
    dsimp [B]
    nlinarith only [hB₀sq, mul_nonneg hA₀.le hCp.le,
      mul_nonneg he' (sub_nonneg.mpr hVB), sq_nonneg (Branch.flow b * e)]
  have hm : 0 ≤ m := le_min hCp.le hDp
  have hmC : m ≤ C := min_le_left _ _
  have hmD : m ≤ D := min_le_right _ _
  have hmsqC : m ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hm hmC _
  have hmsqD : m ^ 2 ≤ C * D := by
    simpa [pow_two] using mul_le_mul hmC hmD hm hCp.le
  have hgain : 2 * A * m ^ 2 ≤ C * B ^ 2 := by
    dsimp only [A]
    nlinarith only [mul_nonneg hA₀.le (sub_nonneg.mpr hmsqC),
      mul_nonneg he' (sub_nonneg.mpr hmsqD), mul_nonneg hCp.le (sub_nonneg.mpr hBs)]
  rw [hA, hB, hC]
  exact ⟨hAp, hBp, hCp, hDp, hAB, h4D, hgain⟩

private theorem cubic_parts (b : Branch) (w : ℝ) :
    (Branch.h b (Complex.I * w)).re = H₀ b - H₂ b * w ^ 2 ∧
    (Branch.h b (Complex.I * w)).im = w * (H₁ b - w ^ 2) := by
  rw [branch_h]
  simp only [mul_pow, Complex.I_sq, Complex.I_pow_three, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

private theorem cubic_low_norm {b : Branch} (hb : Branch.CorePositive b) {w : ℝ}
    (hw : 0 < w) (hz : H₀ b < H₂ b * w ^ 2) :
    min (H₀ b) (branchD b) ≤ ‖Branch.h b (Complex.I * w)‖ := by
  obtain ⟨hA, hB, hC, hD, hAB, _, hgain⟩ := cubic_inequalities hb
  obtain ⟨hr, hi⟩ := cubic_parts b w
  by_cases h : 2 * H₀ b ≤ H₂ b * w ^ 2
  · have hnorm := (le_abs_self (-(Branch.h b (Complex.I * w)).re)).trans
        (by simpa using Complex.abs_re_le_norm (Branch.h b (Complex.I * w)))
    rw [hr] at hnorm
    exact (min_le_left _ _).trans (by linarith only [h, hnorm])
  · have hBw : 7 / 9 * H₁ b ≤ H₁ b - w ^ 2 := by
      apply le_of_mul_le_mul_left _ hA
      nlinarith only [hAB, lt_of_not_ge h]
    have hnorm := (le_abs_self _).trans (Complex.abs_im_le_norm (Branch.h b (Complex.I * w)))
    rw [hi] at hnorm
    have hg : 7 / 9 * H₁ b * w ≤ ‖Branch.h b (Complex.I * w)‖ := by
      nlinarith only [hnorm, mul_nonneg hw.le (sub_nonneg.mpr hBw)]
    have hm : 0 ≤ min (H₀ b) (branchD b) := le_min hC.le hD
    have hsq : min (H₀ b) (branchD b) ^ 2 ≤ (7 / 9 * H₁ b * w) ^ 2 := by
      apply le_of_mul_le_mul_left _ hA
      have hconst : 0 ≤ 2 * (7 / 9 : ℝ) ^ 2 - 1 := by norm_num
      nlinarith only [hgain, mul_nonneg (sq_nonneg (H₁ b)) (sub_nonneg.mpr hz.le),
        mul_nonneg hconst (mul_nonneg hC.le (sq_nonneg (H₁ b)))]
    exact (le_of_pow_le_pow_left₀ two_ne_zero (by positivity : 0 ≤ 7 / 9 * H₁ b * w) hsq).trans hg

private theorem cubic_high_norm {b : Branch} (hb : Branch.CorePositive b) {w : ℝ}
    (hz : H₁ b ≤ w ^ 2) :
    max (8 * H₀ b) (4 * branchD b) ≤ ‖Branch.h b (Complex.I * w)‖ := by
  obtain ⟨hA, _, _, _, hAB, hD, _⟩ := cubic_inequalities hb
  have hnorm := (le_abs_self (-(Branch.h b (Complex.I * w)).re)).trans
      (by simpa using Complex.abs_re_le_norm (Branch.h b (Complex.I * w)))
  rw [(cubic_parts b w).1] at hnorm
  have h := mul_le_mul_of_nonneg_left hz hA.le
  exact max_le (by linarith only [hAB, hnorm, h]) (by linarith only [hD, hnorm, h])

private theorem cubic_gain_product {C₁ C₂ D₁ D₂ n k₁ k₂ : ℝ}
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hd₁ : 0 ≤ D₁) (hd₂ : 0 ≤ D₂) (hn : 0 ≤ n)
    (hc : n ≤ C₁ * C₂) (hd : n ≤ D₁ * D₂)
    (h₁ : min C₁ D₁ ≤ k₁) (h₂ : max (8 * C₂) (4 * D₂) ≤ k₂) :
    4 * n ≤ k₁ * k₂ := by
  by_cases h : C₁ ≤ D₁
  · rw [min_eq_left h] at h₁
    have hh := mul_le_mul h₁ ((le_max_left _ _).trans h₂) (by positivity : 0 ≤ 8 * C₂)
      (hc₁.trans h₁)
    nlinarith only [hh, hc, hn]
  · rw [min_eq_right (le_of_not_ge h)] at h₁
    have hh := mul_le_mul h₁ ((le_max_right _ _).trans h₂) (by positivity : 0 ≤ 4 * D₂)
      (hd₁.trans h₁)
    nlinarith only [hh, hd]

theorem cubic_product_R_uPlus_ge_four_N6 (p : Params) (hp : CorePositive p)
    (hb4 : p.b4 = 0) (hb10 : p.b10 = 0) (hN : N6 p ≤ P6 p) :
    4 * N6 p ≤ R p (uPlus p) := by
  let l := firstBranch p
  let r := secondBranch p
  have hl := firstBranch_pos hp
  have hr := secondBranch_pos hp
  obtain ⟨_, hu, hab, _, hQ, _, hR⟩ := gPlus_interlacing_corePositive p hp
  have hup := hu.trans hab
  let w := Real.sqrt (uPlus p)
  have hw : 0 < w := Real.sqrt_pos.2 hup
  have hw₂ : w ^ 2 = uPlus p := Real.sq_sqrt hup.le
  let z₁ := Branch.h l (Complex.I * w)
  let z₂ := Branch.h r (Complex.I * w)
  have hprod : z₁ * z₂ = (R p (uPlus p) : ℂ) := by
    have h := gPlusComplex_imaginary p w
    rw [hw₂, hQ] at h
    simpa [gPlusComplex_eq_branch, hb4, hb10, z₁, z₂, l, r] using h
  have hnorm : ‖z₁‖ * ‖z₂‖ = R p (uPlus p) := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have h1 : H₀ l < H₂ l * w ^ 2 := by
    by_contra! hle
    have h1re : 0 ≤ z₁.re := by
      change 0 ≤ (Branch.h l (Complex.I * w)).re
      rw [(cubic_parts l w).1]
      linarith only [hle]
    have h2re : 0 ≤ z₂.re := by
      have he : z₂ * (star z₁ * z₁) = (R p (uPlus p) : ℂ) * star z₁ := by
        rw [← hprod]
        ring
      have hf := congrArg Complex.re he
      simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] at hf
      have hpos : 0 < z₁.re ^ 2 + z₁.im ^ 2 := by
        rw [pow_two, pow_two, ← Complex.normSq_apply]
        apply Complex.normSq_pos.mpr
        intro hz
        simp only [hz, zero_mul] at hprod
        exact hR.ne' (by exact_mod_cast hprod.symm)
      apply nonneg_of_mul_nonneg_right _ hpos
      nlinarith only [hf, mul_nonneg hR.le h1re]
    have imag_pos {b : Branch} (hbp : Branch.CorePositive b)
        (hre : 0 ≤ (Branch.h b (Complex.I * w)).re) :
        0 < (Branch.h b (Complex.I * w)).im := by
      obtain ⟨hA, _, hC, _, hAB, _, _⟩ := cubic_inequalities hbp
      obtain ⟨hre', him⟩ := cubic_parts b w
      rw [hre'] at hre
      rw [him]
      refine mul_pos hw (sub_pos.mpr (lt_of_mul_lt_mul_left ?_ hA.le))
      linarith only [hC, hAB, hre]
    have h1im := imag_pos hl h1re
    have h2im := imag_pos hr h2re
    have hreal := congrArg Complex.re hprod
    have himag := congrArg Complex.im hprod
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hreal himag
    have hz₁ : z₁.re = 0 := by
      by_contra! hne
      linarith only [himag, mul_pos (lt_of_le_of_ne h1re hne.symm) h2im,
        mul_nonneg h1im.le h2re]
    rw [hz₁, zero_mul, zero_sub] at hreal
    exact (neg_neg_of_pos (mul_pos h1im h2im)).not_ge (hreal ▸ hR.le)
  have h1re : z₁.re < 0 := by
    change (Branch.h l (Complex.I * w)).re < 0
    rw [(cubic_parts l w).1]
    exact sub_neg.mpr h1
  have h2re : z₂.re < 0 := by
    have he : z₂ * (star z₁ * z₁) = (R p (uPlus p) : ℂ) * star z₁ := by
      rw [← hprod]
      ring
    have hf := congrArg Complex.re he
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im] at hf
    exact neg_of_mul_neg_right (by nlinarith only [hf, mul_neg_of_pos_of_neg hR h1re])
      (by positivity : 0 ≤ z₁.re ^ 2 + z₁.im ^ 2)
  have h2 : H₀ r < H₂ r * w ^ 2 := by
    change (Branch.h r (Complex.I * w)).re < 0 at h2re
    rwa [(cubic_parts r w).1, sub_neg] at h2re
  have hhigh : H₁ l ≤ w ^ 2 ∨ H₁ r ≤ w ^ 2 := by
    by_contra! hh
    have h1im : 0 < z₁.im := by
      change 0 < (Branch.h l (Complex.I * w)).im
      rw [(cubic_parts l w).2]
      exact mul_pos hw (sub_pos.mpr hh.1)
    have h2im : 0 < z₂.im := by
      change 0 < (Branch.h r (Complex.I * w)).im
      rw [(cubic_parts r w).2]
      exact mul_pos hw (sub_pos.mpr hh.2)
    have him := congrArg Complex.im hprod
    rw [Complex.mul_im, Complex.ofReal_im] at him
    linarith only [him, mul_neg_of_neg_of_pos h1re h2im, mul_neg_of_pos_of_neg h1im h2re]
  have hC : H₀ l * H₀ r = P6 p := by
    simp [P6, hb4, hb10, l, r, firstBranch, secondBranch, leftBranch, rightBranch]
  have hD : N6 p ≤ branchD l * branchD r := by
    simp only [N6, hb4, hb10, mul_zero, zero_mul, zero_add, branchD, l, r,
      firstBranch, secondBranch]
    have ha := hp.a.le
    have hc := hp.c.le
    have he := hp.e4
    have hf := hp.f10
    have hv₀ := hp.v5
    have hv := hp.v6.le
    have hy₀ := hp.y11
    have hy := hp.y12.le
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hd₁ := (cubic_inequalities hl).2.2.2.1
  have hd₂ := (cubic_inequalities hr).2.2.2.1
  have hc₁ := (cubic_inequalities hl).2.2.1.le
  have hc₂ := (cubic_inequalities hr).2.2.1.le
  rw [← hnorm]
  rcases hhigh with hh | hh
  · rw [mul_comm ‖z₁‖ ‖z₂‖]
    exact cubic_gain_product hc₂ hc₁ hd₂ hd₁ (N6_nonneg hp) (by rwa [mul_comm, hC])
      (by rwa [mul_comm]) (cubic_low_norm hr hw h2) (cubic_high_norm hl hh)
  · exact cubic_gain_product hc₁ hc₂ hd₁ hd₂ (N6_nonneg hp) (hC.symm ▸ hN)
      hD (cubic_low_norm hl hw h1) (cubic_high_norm hr hh)

/-- The slopes of one coefficient on a parametrized nonnegative quadrant. -/
structure AffineCoefficient (φ : ℝ → ℝ → Params) (f : Params → ℝ) where
  xSlope : ℝ
  ySlope : ℝ
  eq_affine : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    f (φ x y) = f (φ 0 0) + x * xSlope + y * ySlope

def AffineCoefficient.slope {φ : ℝ → ℝ → Params} {f : Params → ℝ}
    (h : AffineCoefficient φ f) (dx dy : ℝ) : ℝ := dx * h.xSlope + dy * h.ySlope

/-- Affine dependence of the seven coefficients used by the slice argument. -/
structure AffinePairCoefficients (φ : ℝ → ℝ → Params) where
  c1 : AffineCoefficient φ c1
  c2 : AffineCoefficient φ c2
  c3 : AffineCoefficient φ c3
  c4 : AffineCoefficient φ c4
  P5 : AffineCoefficient φ P5
  P6 : AffineCoefficient φ P6
  N6 : AffineCoefficient φ N6
  c1_x_pos : 0 < c1.xSlope
  c1_y_pos : 0 < c1.ySlope

/-- The coefficient of degree four of `D0Plus` on an affine ray. -/
def d0Leading {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (dx dy : ℝ) : ℝ :=
  resultantD 0 (a.c1.slope dx dy) (a.c2.slope dx dy) (a.c3.slope dx dy)
    (a.c4.slope dx dy) (a.P5.slope dx dy)

/-- The coefficient of degree five of `H` on an affine ray. -/
def hLeading {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (dx dy : ℝ) : ℝ :=
  resultantH 0 (a.c1.slope dx dy) (a.c2.slope dx dy) (a.c3.slope dx dy)
    (a.c4.slope dx dy) (a.P5.slope dx dy) (a.P6.slope dx dy) (a.N6.slope dx dy)

private theorem AffineCoefficient.along {φ : ℝ → ℝ → Params} {f : Params → ℝ}
    (h : AffineCoefficient φ f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {t dx dy : ℝ} (hxt : 0 ≤ x + t * dx) (hyt : 0 ≤ y + t * dy) :
    f (φ (x + t * dx) (y + t * dy)) = f (φ x y) + t * h.slope dx dy := by
  rw [h.eq_affine _ _ hxt hyt, h.eq_affine _ _ hx hy]
  unfold slope
  ring

private theorem AffineCoefficient.tendsto_normalized {φ : ℝ → ℝ → Params} {f : Params → ℝ}
    (h : AffineCoefficient φ f) {x y dx dy : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) :
    Tendsto (fun t : ℝ => f (φ (x + t * dx) (y + t * dy)) / t)
      atTop (𝓝 (h.slope dx dy)) := by
  have hlim := ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul
    (f (φ x y))).add (tendsto_const_nhds (x := h.slope dx dy) (f := atTop))
  rw [mul_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [h.along hx hy (by positivity) (by positivity)]
  field_simp

theorem affine_pair_leading_limits {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    {x y dx dy : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) :
    Tendsto (fun t : ℝ => D0Plus (φ (x + t * dx) (y + t * dy)) / t ^ 4)
      atTop (𝓝 (d0Leading a dx dy)) ∧
    Tendsto (fun t : ℝ => H (φ (x + t * dx) (y + t * dy)) / t ^ 5)
      atTop (𝓝 (hLeading a dx dy)) := by
  let p (t : ℝ) := φ (x + t * dx) (y + t * dy)
  let k (f : Params → ℝ) (t : ℝ) := f (p t) / t
  have hlim (f : Params → ℝ) (af : AffineCoefficient φ f) :
      Tendsto (k f) atTop (𝓝 (af.slope dx dy)) :=
    af.tendsto_normalized hx hy hdx hdy
  have hm : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hA := hlim c1 a.c1
  have hB := hlim c2 a.c2
  have hC := hlim c3 a.c3
  have hD := hlim c4 a.c4
  have hE := hlim P5 a.P5
  have hF := hlim P6 a.P6
  have hN := hlim N6 a.N6
  have hδ := (hA.mul hB).sub (hm.mul hC)
  have hV := (hC.mul hδ).sub ((hA.pow 2).mul hD)
  have hDlim :
      Tendsto (fun t => resultantD t⁻¹ (k c1 t) (k c2 t) (k c3 t) (k c4 t) (k P5 t))
        atTop (𝓝 (d0Leading a dx dy)) := by
    have h := ((hD.mul hV).sub (hE.mul ((hB.mul hδ).sub
      (((hm.const_mul 2).mul hA).mul hD)))).sub ((hm.pow 2).mul (hE.pow 2))
    exact h
  constructor
  · apply hDlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change resultantD t⁻¹ (k c1 t) (k c2 t) (k c3 t) (k c4 t) (k P5 t) = D0Plus (p t) / t ^ 4
    dsimp only [resultantD, k, D0Plus, Δ2]
    field_simp
  · have hA' := hV.add ((hm.mul hA).mul hE)
    have h6 := hF.sub hN
    have h := (hE.mul hDlim).sub (h6.mul (((hC.mul hA').sub
      ((hA.const_mul 2).mul (hE.mul hδ))).add ((hA.pow 3).mul h6)))
    have hHlim :
        Tendsto (fun t => resultantH t⁻¹ (k c1 t) (k c2 t) (k c3 t) (k c4 t) (k P5 t)
          (k P6 t) (k N6 t)) atTop (𝓝 (hLeading a dx dy)) := h
    apply hHlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change resultantH t⁻¹ (k c1 t) (k c2 t) (k c3 t) (k c4 t) (k P5 t)
      (k P6 t) (k N6 t) = H (p t) / t ^ 5
    dsimp only [resultantH, resultantD, k, H, D0Plus, c6, Δ2]
    field_simp
    ring

private def qSlope {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (u dx dy : ℝ) : ℝ :=
  a.c1.slope dx dy * u ^ 2 - a.c3.slope dx dy * u + a.P5.slope dx dy

private def rSlope {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (u dx dy : ℝ) : ℝ :=
  a.P6.slope dx dy - a.c4.slope dx dy * u + a.c2.slope dx dy * u ^ 2

private def bandSlope {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ) (dx dy : ℝ) : ℝ :=
  a.P6.slope dx dy - 6 * a.N6.slope dx dy

private theorem along_QR {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {u t dx dy : ℝ}
    (hxt : 0 ≤ x + t * dx) (hyt : 0 ≤ y + t * dy) :
    Q (φ (x + t * dx) (y + t * dy)) u = Q (φ x y) u + t * qSlope a u dx dy ∧
    R (φ (x + t * dx) (y + t * dy)) u = R (φ x y) u + t * rSlope a u dx dy := by
  refine ⟨?_, ?_⟩
  · unfold Q qSlope
    rw [a.c1.along hx hy hxt hyt, a.c3.along hx hy hxt hyt, a.P5.along hx hy hxt hyt]
    ring
  · unfold R rSlope
    rw [a.P6.along hx hy hxt hyt, a.c4.along hx hy hxt hyt, a.c2.along hx hy hxt hyt]
    ring

private theorem upper_root_on_line {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    (hcore : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → CorePositive (φ x y))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {dx dy t : ℝ}
    (hxt : 0 ≤ x + t * dx) (hyt : 0 ≤ y + t * dy)
    (hq : qSlope a (uPlus (φ x y)) dx dy = 0) :
    uPlus (φ (x + t * dx) (y + t * dy)) = uPlus (φ x y) := by
  let u := uPlus (φ x y)
  let p (s : ℝ) := φ (x + s * dx) (y + s * dy)
  have hbase := gPlus_interlacing_corePositive _ (hcore x y hx hy)
  have hu : 0 < u := hbase.2.1.trans hbase.2.2.1
  have hQ0 : Q (φ x y) u = 0 := hbase.2.2.2.2.1
  have hR0 : 0 < R (φ x y) u := hbase.2.2.2.2.2.2
  have hQ (s : ℝ) (hsx : 0 ≤ x + s * dx) (hsy : 0 ≤ y + s * dy) : Q (p s) u = 0 := by
    rw [(along_QR a hx hy hsx hsy).1, hQ0, hq, mul_zero, add_zero]
  have hR (s : ℝ) (hsx : 0 ≤ x + s * dx) (hsy : 0 ≤ y + s * dy) : R (p s) u ≠ 0 := by
    intro hz
    have hc := hcore _ _ hsx hsy
    apply gPlus_nonzero_closedRHP (p s) hc (Complex.I * (Real.sqrt u : ℂ))
      (by simp [Complex.mul_re])
    rw [gPlusComplex_imaginary, Real.sq_sqrt hu.le, hQ s hsx hsy, hz]
    simp
  have hRt : 0 < R (p t) u := by
    by_contra! hnonpos
    have hneg := lt_of_le_of_ne hnonpos (hR t hxt hyt)
    have hp : 0 < R (φ x y) u - R (p t) u := sub_pos.mpr (hneg.trans hR0)
    let k := R (φ x y) u / (R (φ x y) u - R (p t) u)
    have hk : 0 ≤ k := div_nonneg hR0.le hp.le
    have hk₁ : k ≤ 1 := (div_le_one hp).mpr (by linarith only [hneg])
    have mix (v d : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ v + t * d) :
        0 ≤ v + (k * t) * d := by
      have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hk₁) hv) (mul_nonneg hk ht)
      nlinarith only [h]
    have hsx := mix x dx hx hxt
    have hsy := mix y dy hy hyt
    apply hR (k * t) hsx hsy
    have h₁ := (along_QR a hx hy hxt hyt (u := u)).2
    have h₂ := (along_QR a hx hy hsx hsy (u := u)).2
    change R (p t) u = _ at h₁
    change R (p (k * t)) u = _ at h₂
    rw [h₂]
    have hk_eq : k * (R (φ x y) u - R (p t) u) = R (φ x y) u :=
      div_mul_cancel₀ _ hp.ne'
    linear_combination -k * h₁ - hk_eq
  obtain ⟨_, _, hab, hqa, hqb, hra, _⟩ :=
    gPlus_interlacing_corePositive (p t) (hcore _ _ hxt hyt)
  have hh := (quadratic_root_pair (p t) (hcore _ _ hxt hyt) hab hqa hqb).2.2.2 u
  rw [hQ t hxt hyt] at hh
  rcases mul_eq_zero.mp hh.symm with hm | hp
  · have ha := (mul_eq_zero.mp hm).resolve_left (c1_pos (hcore _ _ hxt hyt)).ne'
    have he := sub_eq_zero.mp ha
    rw [he] at hRt
    exact False.elim (hRt.not_gt hra)
  · exact (sub_eq_zero.mp hp).symm

private theorem ray_gap_slope {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    (hcore : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → CorePositive (φ x y))
    {x y dx dy : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hdir : 0 < dx + dy) (hband : 0 ≤ bandSlope a dx dy)
    (hq : qSlope a (uPlus (φ x y)) dx dy = 0)
    (hcert : 0 ≤ d0Leading a dx dy ∨ 0 ≤ hLeading a dx dy) :
    0 ≤ rSlope a (uPlus (φ x y)) dx dy - a.N6.slope dx dy := by
  let u := uPlus (φ x y)
  let p (t : ℝ) := φ (x + t * dx) (y + t * dy)
  let A := a.c1.slope dx dy
  let B := a.c2.slope dx dy
  let C := a.c3.slope dx dy
  let D := a.c4.slope dx dy
  let E := a.P5.slope dx dy
  let F := a.P6.slope dx dy
  let N := a.N6.slope dx dy
  let l := C / A - u
  let even (z : ℝ) := F - D * z + B * z ^ 2
  have hA : 0 < A := by
    rcases lt_or_eq_of_le hdx with hp | he
    · exact add_pos_of_pos_of_nonneg (mul_pos hp a.c1_x_pos) (mul_nonneg hdy a.c1_y_pos.le)
    · have hdy' : 0 < dy := by linarith only [he, hdir]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hdx a.c1_x_pos.le) (mul_pos hdy' a.c1_y_pos)
  have hsum : A * (l + u) = C := by
    dsimp only [l]
    field_simp
    ring
  have hproduct : E = A * l * u := by
    change A * u ^ 2 - C * u + E = 0 at hq
    linear_combination hq - u * hsum
  have hlim (f : Params → ℝ) (af : AffineCoefficient φ f) :
      Tendsto (fun t : ℝ => f (p t) / t) atTop (𝓝 (af.slope dx dy)) :=
    af.tendsto_normalized hx hy hdx hdy
  have hA' := hlim c1 a.c1
  have hC' := hlim c3 a.c3
  have hE : 0 ≤ E := by
    apply ge_of_tendsto (hlim P5 a.P5)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg (P5_pos (hcore _ _ (by positivity) (by positivity))).le ht.le
  have hfacts : ∀ᶠ t : ℝ in atTop, 0 < t ∧ CorePositive (p t) ∧ uPlus (p t) = u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hxt : 0 ≤ x + t * dx := by positivity
    have hyt : 0 ≤ y + t * dy := by positivity
    exact ⟨ht, hcore _ _ hxt hyt, upper_root_on_line a hcore hx hy hxt hyt hq⟩
  have hl : Tendsto (fun t => uMinus (p t)) atTop (𝓝 l) := by
    have hh := (hC'.div hA' hA.ne').sub_const u
    apply hh.congr'
    filter_upwards [hfacts] with t ⟨ht, hc, hu⟩
    obtain ⟨_, _, hab, hqa, hqb, _, _⟩ := gPlus_interlacing_corePositive (p t) hc
    have hs := Q_sum (p t) hab hqa hqb
    rw [hu] at hs
    change c3 (p t) / t / (c1 (p t) / t) - u = uMinus (p t)
    rw [div_div_div_cancel_right₀ ht.ne']
    apply sub_eq_iff_eq_add.mpr
    apply (div_eq_iff (c1_pos hc).ne').mpr
    linear_combination -hs
  have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hRlim {z : ℝ → ℝ} {v : ℝ} (hz : Tendsto z atTop (𝓝 v)) :
      Tendsto (fun t => R (p t) (z t) / t) atTop (𝓝 (even v)) := by
    have hh := (((hlim P6 a.P6).sub ((hlim c4 a.c4).mul hz)).add
      ((hlim c2 a.c2).mul (hz.pow 2))).sub (hi.mul (hz.pow 3))
    rw [zero_mul, sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [R]
    field_simp
  have hRl : even l ≤ 0 := by
    apply le_of_tendsto (hRlim hl)
    filter_upwards [hfacts] with t ⟨ht, hc, _⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (gPlus_interlacing_corePositive (p t) hc).2.2.2.2.2.1.le ht.le
  have hRu : 0 ≤ even u := by
    apply ge_of_tendsto (hRlim tendsto_const_nhds)
    filter_upwards [hfacts] with t ⟨ht, hc, hu⟩
    exact div_nonneg (hu ▸ (gPlus_interlacing_corePositive (p t) hc).2.2.2.2.2.2.le) ht.le
  change 0 ≤ even u - N
  by_contra! hgap
  have hn : 0 < N := lt_of_le_of_lt hRu (sub_neg.mp hgap)
  have hf : 6 * N ≤ F := sub_nonneg.mp hband
  have hfp : 0 < F := by linarith only [hn, hf]
  obtain ⟨hD, hH⟩ := resultants 0 A B C D E F N l u hA.ne' hsum hproduct
  simp only [zero_mul, sub_zero] at hD hH
  change E * d0Leading a dx dy = -A ^ 3 * (even l - F) * (even u - F) at hD
  change hLeading a dx dy = -A ^ 3 * (even l - N) * (even u - N) at hH
  have hsign {k : ℝ} (hkl : even l < k) (hku : even u < k) :
      -A ^ 3 * (even l - k) * (even u - k) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos (pow_pos hA 3))
      (sub_neg.mpr hkl)) (sub_neg.mpr hku)
  rcases hcert with hd | hh
  · exact (hsign (hRl.trans_lt hfp) (by linarith only [hgap, hn, hf])).not_ge
      (hD ▸ mul_nonneg hE hd)
  · exact (hsign (hRl.trans_lt hn) (sub_neg.mp hgap)).not_ge (hH ▸ hh)

private theorem line_first_boundary (v d : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hd : ∃ i, d i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ v i + t * d i) ∧ ∃ i, v i + t * d i = 0 := by
  let falling := Finset.univ.filter fun i => d i < 0
  have hfall : falling.Nonempty := by
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let hit (i : Fin 3) := v i / (-d i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image falling hit hfall
  have hneg : d i < 0 := (Finset.mem_filter.mp hi).2
  have ht : 0 ≤ hit i := div_nonneg (hv i) (neg_pos.mpr hneg).le
  refine ⟨hit i, ht, fun j => ?_, i, ?_⟩
  · by_cases hj : d j < 0
    · have hle : hit i ≤ hit j := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      have hh := (le_div_iff₀ (neg_pos.mpr hj)).mp hle
      linarith only [hh]
    · exact add_nonneg (hv j) (mul_nonneg ht (le_of_not_gt hj))
  · have hh : hit i * (-d i) = v i := div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
    linarith only [hh]

private theorem affine_pair_reduction {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    (hcore : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → CorePositive (φ x y))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hband : 6 * N6 (φ x y) ≤ P6 (φ x y))
    (haxisX : ∀ y : ℝ, 0 ≤ y → 6 * N6 (φ 0 y) ≤ P6 (φ 0 y) →
      N6 (φ 0 y) ≤ R (φ 0 y) (uPlus (φ 0 y)))
    (haxisY : ∀ x : ℝ, 0 ≤ x → 6 * N6 (φ x 0) ≤ P6 (φ x 0) →
      N6 (φ x 0) ≤ R (φ x 0) (uPlus (φ x 0)))
    (hboundary : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → P6 (φ x y) = 6 * N6 (φ x y) →
      0 ≤ D0Plus (φ x y))
    (hray : ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ bandSlope a dx dy →
      0 ≤ d0Leading a dx dy ∨ 0 ≤ hLeading a dx dy) :
    N6 (φ x y) ≤ R (φ x y) (uPlus (φ x y)) := by
  let u := uPlus (φ x y)
  let β (dx dy : ℝ) := rSlope a u dx dy - a.N6.slope dx dy
  have hboundary' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hband : 6 * N6 (φ x y) ≤ P6 (φ x y))
      (h : x = 0 ∨ y = 0 ∨ P6 (φ x y) = 6 * N6 (φ x y)) :
      N6 (φ x y) ≤ R (φ x y) (uPlus (φ x y)) := by
    rcases h with rfl | rfl | hb
    · exact haxisX y hy hband
    · exact haxisY x hx hband
    · have hp := hcore x y hx hy
      have hn := N6_nonneg hp
      exact (by linarith only [hn, hband] : N6 (φ x y) ≤ P6 (φ x y)).trans
        (R_uPlus_ge_of_D0Plus_nonneg_corePositive _ hp (hboundary x y hx hy hb))
  have hnegate (dx dy : ℝ) :
      qSlope a u (-dx) (-dy) = -qSlope a u dx dy ∧ β (-dx) (-dy) = -β dx dy := by
    constructor <;> dsimp [qSlope, β, rSlope, AffineCoefficient.slope] <;> ring
  have hex : ∃ dx dy : ℝ, qSlope a u dx dy = 0 ∧ (dx ≠ 0 ∨ dy ≠ 0) := by
    let qx := qSlope a u 1 0
    let qy := qSlope a u 0 1
    by_cases hq : qx = 0 ∧ qy = 0
    · exact ⟨1, 0, hq.1, Or.inl one_ne_zero⟩
    · refine ⟨-qy, qx, ?_, ?_⟩
      · dsimp [qx, qy, qSlope, AffineCoefficient.slope]
        ring
      · by_contra! hn
        exact hq ⟨hn.2, neg_eq_zero.mp hn.1⟩
  obtain ⟨dx, dy, hq, hne⟩ := hex
  have hdir : ∃ dx dy : ℝ, qSlope a u dx dy = 0 ∧ 0 ≤ -β dx dy ∧
      (β dx dy < 0 ∨ dx < 0 ∨ dy < 0) := by
    have hflip := hnegate dx dy
    rcases lt_trichotomy (β dx dy) 0 with hb | hb | hb
    · exact ⟨dx, dy, hq, neg_nonneg.mpr hb.le, Or.inl hb⟩
    · by_cases h : dx < 0 ∨ dy < 0
      · exact ⟨dx, dy, hq, by rw [hb, neg_zero], Or.inr h⟩
      · have hp : 0 < dx ∨ 0 < dy := by
          push Not at h
          exact hne.imp (fun h' => lt_of_le_of_ne h.1 h'.symm) (fun h' => lt_of_le_of_ne h.2 h'.symm)
        refine ⟨-dx, -dy, by rw [hflip.1, hq, neg_zero], ?_, Or.inr ?_⟩
        · rw [hflip.2, hb, neg_zero, neg_zero]
        · exact hp.imp neg_neg_of_pos neg_neg_of_pos
    · exact ⟨-dx, -dy, by rw [hflip.1, hq, neg_zero],
        by rw [hflip.2, neg_neg]; exact hb.le, Or.inl (by rw [hflip.2]; exact neg_neg_of_pos hb)⟩
  obtain ⟨dx, dy, hq, hb, hdir⟩ := hdir
  let v : Fin 3 → ℝ := ![x, y, P6 (φ x y) - 6 * N6 (φ x y)]
  let d : Fin 3 → ℝ := ![dx, dy, bandSlope a dx dy]
  have hv (i : Fin 3) : 0 ≤ v i := by
    fin_cases i
    · exact hx
    · exact hy
    · exact sub_nonneg.mpr hband
  by_cases hfall : ∃ i, d i < 0
  · obtain ⟨t, ht, hfeas, i, hi⟩ := line_first_boundary v d hv hfall
    have hxt : 0 ≤ x + t * dx := hfeas 0
    have hyt : 0 ≤ y + t * dy := hfeas 1
    let p := φ (x + t * dx) (y + t * dy)
    have hP := a.P6.along hx hy hxt hyt
    have hN := a.N6.along hx hy hxt hyt
    have hZ : P6 p - 6 * N6 p = v 2 + t * d 2 := by
      dsimp [p, v, d, bandSlope]
      rw [hP, hN]
      ring
    have hpband : 6 * N6 p ≤ P6 p := sub_nonneg.mp (hZ.symm ▸ hfeas 2)
    have hedge : x + t * dx = 0 ∨ y + t * dy = 0 ∨ P6 p = 6 * N6 p := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (sub_eq_zero.mp (hZ.trans hi)))
    have hge := hboundary' _ _ hxt hyt hpband hedge
    rw [upper_root_on_line a hcore hx hy hxt hyt hq, hN, (along_QR a hx hy hxt hyt).2] at hge
    change N6 (φ x y) ≤ R (φ x y) u
    have hβ := mul_nonneg ht hb
    change 0 ≤ t * -(rSlope a u dx dy - a.N6.slope dx dy) at hβ
    linarith only [hge, hβ]
  · push Not at hfall
    have hdx : 0 ≤ dx := hfall 0
    have hdy : 0 ≤ dy := hfall 1
    have hds : 0 ≤ bandSlope a dx dy := hfall 2
    have hβ : β dx dy < 0 := hdir.resolve_right (fun h => h.elim hdx.not_gt hdy.not_gt)
    -- The argument can only reach this branch in a nonzero direction.
    have hs : 0 < dx + dy := by
      by_contra! hn
      have hdx' : dx = 0 := by linarith only [hn, hdx, hdy]
      have hdy' : dy = 0 := by linarith only [hn, hdx, hdy]
      simp [β, rSlope, AffineCoefficient.slope, hdx', hdy'] at hβ
    exact False.elim (hβ.not_ge (ray_gap_slope a hcore hx hy hdx hdy hs hds hq
      (hray dx dy hdx hdy hs hds)))

theorem affine_pair_reduction_D0Ray {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    (hcore : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → CorePositive (φ x y))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hband : 6 * N6 (φ x y) ≤ P6 (φ x y))
    (haxisX : ∀ y : ℝ, 0 ≤ y → 6 * N6 (φ 0 y) ≤ P6 (φ 0 y) →
      N6 (φ 0 y) ≤ R (φ 0 y) (uPlus (φ 0 y)))
    (haxisY : ∀ x : ℝ, 0 ≤ x → 6 * N6 (φ x 0) ≤ P6 (φ x 0) →
      N6 (φ x 0) ≤ R (φ x 0) (uPlus (φ x 0)))
    (hboundary : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → P6 (φ x y) = 6 * N6 (φ x y) →
      0 ≤ D0Plus (φ x y))
    (hray : ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy → 0 ≤ d0Leading a dx dy) :
    N6 (φ x y) ≤ R (φ x y) (uPlus (φ x y)) :=
  affine_pair_reduction a hcore hx hy hband haxisX haxisY hboundary
    (fun dx dy hdx hdy hs _ => Or.inl (hray dx dy hdx hdy hs))

theorem affine_pair_reduction_HRay {φ : ℝ → ℝ → Params} (a : AffinePairCoefficients φ)
    (hcore : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → CorePositive (φ x y))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hband : 6 * N6 (φ x y) ≤ P6 (φ x y))
    (haxisX : ∀ y : ℝ, 0 ≤ y → 6 * N6 (φ 0 y) ≤ P6 (φ 0 y) →
      N6 (φ 0 y) ≤ R (φ 0 y) (uPlus (φ 0 y)))
    (haxisY : ∀ x : ℝ, 0 ≤ x → 6 * N6 (φ x 0) ≤ P6 (φ x 0) →
      N6 (φ x 0) ≤ R (φ x 0) (uPlus (φ x 0)))
    (hboundary : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → P6 (φ x y) = 6 * N6 (φ x y) →
      0 ≤ D0Plus (φ x y))
    (hray : ∀ dx dy : ℝ, 0 ≤ dx → 0 ≤ dy → 0 < dx + dy →
      6 * a.N6.slope dx dy ≤ a.P6.slope dx dy → 0 ≤ hLeading a dx dy) :
    N6 (φ x y) ≤ R (φ x y) (uPlus (φ x y)) :=
  affine_pair_reduction a hcore hx hy hband haxisX haxisY hboundary
    (fun dx dy hdx hdy hs hb => Or.inr (hray dx dy hdx hdy hs (sub_nonneg.mp hb)))

end Conjectures.EnzymeCRNT.VassenaFaceCore16D
