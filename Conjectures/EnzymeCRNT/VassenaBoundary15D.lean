import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaBoundary15D

structure VassenaParams where
  a : ℝ
  b4 : ℝ
  b10 : ℝ
  c : ℝ
  e1 : ℝ
  e4 : ℝ
  f7 : ℝ
  f10 : ℝ
  u2 : ℝ
  u3 : ℝ
  v5 : ℝ
  v6 : ℝ
  x8 : ℝ
  x9 : ℝ
  y11 : ℝ
  y12 : ℝ

def G_red (p : VassenaParams) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, -p.u3, 0, p.y12, 0;
     0, 0, 0, p.v6, 0, -p.x9;
     p.a, 0, -p.a - p.e1 - p.u2 - p.u3, -p.e1, 0, 0;
     -p.b4, -p.b4, -p.e4, -p.b4 - p.e4 - p.v5 - p.v6, -p.b4, 0;
     -p.b10, -p.b10, 0, -p.b10, -p.b10 - p.f10 - p.y11 - p.y12, -p.f10;
     0, p.c, 0, 0, -p.f7, -p.c - p.f7 - p.x8 - p.x9]

def charPolyComplex (p : VassenaParams) (s : ℂ) : ℂ :=
  Matrix.det (s • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (G_red p).map Complex.ofReal)

theorem charPolyComplex_eq_eval₂ (p : VassenaParams) (s : ℂ) :
    charPolyComplex p s = (G_red p).charpoly.eval₂ Complex.ofRealHom s := by
  rw [charPolyComplex, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.scalar_apply, hij]

theorem charPolyComplex_star (p : VassenaParams) (s : ℂ) :
    charPolyComplex p (star s) = star (charPolyComplex p s) := by
  simp only [charPolyComplex, Complex.star_def]
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, hij]

def swapParams (p : VassenaParams) : VassenaParams where
  a := p.c
  b4 := p.b10
  b10 := p.b4
  c := p.a
  e1 := p.f7
  e4 := p.f10
  f7 := p.e1
  f10 := p.e4
  u2 := p.x8
  u3 := p.x9
  v5 := p.y11
  v6 := p.y12
  x8 := p.u2
  x9 := p.u3
  y11 := p.v5
  y12 := p.v6

private def swapIndices : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 5, 4, 3, 2]
  invFun := ![1, 0, 5, 4, 3, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem G_red_swap (p : VassenaParams) :
    G_red (swapParams p) = (G_red p).submatrix swapIndices swapIndices := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G_red, swapParams, Matrix.submatrix_apply, swapIndices]

theorem charPolyComplex_swap (p : VassenaParams) (s : ℂ) :
    charPolyComplex (swapParams p) s = charPolyComplex p s := by
  let M := s • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (G_red p).map Complex.ofReal
  calc
    charPolyComplex (swapParams p) s = (M.submatrix swapIndices swapIndices).det := by
      unfold charPolyComplex
      apply congrArg Matrix.det
      rw [G_red_swap]
      apply Matrix.ext
      intro i j
      by_cases hij : i = j <;>
        simp [M, Matrix.submatrix_apply, Matrix.map_apply, hij]
    _ = charPolyComplex p s := Matrix.det_submatrix_equiv_self swapIndices M

/-- Strict positivity of the fifteen parameters other than `v6`. -/
structure PositiveExceptV6 (p : VassenaParams) : Prop where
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
  x8 : 0 < p.x8
  x9 : 0 < p.x9
  y11 : 0 < p.y11
  y12 : 0 < p.y12

/-- Strict positivity of the fifteen parameters other than `y12`. -/
structure PositiveExceptY12 (p : VassenaParams) : Prop where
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

private theorem PositiveExceptY12.swap {p : VassenaParams} (h : PositiveExceptY12 p) :
    PositiveExceptV6 (swapParams p) :=
  ⟨h.c, h.b10, h.b4, h.a, h.f7, h.f10, h.e1, h.e4, h.x8, h.x9, h.y11,
    h.u2, h.u3, h.v5, h.v6⟩

private structure Branch where
  a : ℝ
  e : ℝ
  u₂ : ℝ
  u : ℝ
  coupling : ℝ
  flow : ℝ

private structure Branch.Positive (b : Branch) : Prop where
  a : 0 < b.a
  e : 0 < b.e
  u₂ : 0 < b.u₂
  u : 0 < b.u
  coupling : 0 < b.coupling
  flow : 0 < b.flow

private def Branch.l (b : Branch) : ℝ := b.a + b.e + b.u₂ + b.u
private def Branch.p (b : Branch) (s : ℂ) : ℂ := s ^ 2 + b.l * s + b.a * b.u
private def Branch.k (b : Branch) (s : ℂ) : ℂ := b.p s + b.e * b.u
private def Branch.h (b : Branch) (s : ℂ) : ℂ :=
  (s + b.flow + b.coupling) * b.p s - b.coupling * b.e * s
private def Branch.t (b : Branch) (s : ℂ) : ℂ :=
  (s + b.flow) * (s + b.l) + b.coupling * (s + b.u₂ + b.u)

private def firstBranch (p : VassenaParams) : Branch :=
  ⟨p.a, p.e1, p.u2, p.u3, p.e4, p.v5⟩
private def secondBranch (p : VassenaParams) : Branch :=
  ⟨p.c, p.f7, p.x8, p.x9, p.f10, p.y11 + p.y12⟩

private theorem firstBranch_pos {p : VassenaParams} (hp : PositiveExceptV6 p) :
    (firstBranch p).Positive :=
  ⟨hp.a, hp.e1, hp.u2, hp.u3, hp.e4, hp.v5⟩

private theorem secondBranch_pos {p : VassenaParams} (hp : PositiveExceptV6 p) :
    (secondBranch p).Positive :=
  ⟨hp.c, hp.f7, hp.x8, hp.x9, hp.f10, add_pos hp.y11 hp.y12⟩

private theorem charMatrix_v6_zero (p : VassenaParams) (hz : p.v6 = 0) (s : ℂ) :
    s • (1 : Matrix (Fin 6) (Fin 6) ℂ) - (G_red p).map Complex.ofReal =
      !![s, 0, p.u3, 0, -↑p.y12, 0;
         0, s, 0, 0, 0, p.x9;
         -↑p.a, 0, s + p.a + p.e1 + p.u2 + p.u3, p.e1, 0, 0;
         p.b4, p.b4, p.e4, s + p.b4 + p.e4 + p.v5, p.b4, 0;
         p.b10, p.b10, 0, p.b10, s + p.b10 + p.f10 + p.y11 + p.y12, p.f10;
         0, -↑p.c, 0, 0, p.f7, s + p.c + p.f7 + p.x8 + p.x9] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G_red, Matrix.map_apply, Matrix.one_apply, hz] <;> ring

set_option maxHeartbeats 2000000 in
private theorem charPolyComplex_v6_zero (p : VassenaParams) (hz : p.v6 = 0) (s : ℂ) :
    charPolyComplex p s =
      (firstBranch p).h s * (secondBranch p).h s +
      p.b4 * (firstBranch p).k s * (secondBranch p).h s +
      p.b10 * ((secondBranch p).k s * (firstBranch p).h s +
        p.y12 * (secondBranch p).p s * (firstBranch p).t s) := by
  rw [charPolyComplex, charMatrix_v6_zero p hz]
  repeat
    first
    | rw [Matrix.det_fin_two]
      norm_num [Matrix.submatrix_apply, Fin.succAbove]
    | rw [Matrix.det_succ_row_zero]
      norm_num [Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  simp only [firstBranch, secondBranch, Branch.h, Branch.k, Branch.p, Branch.t, Branch.l]
  push_cast
  ring

private def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im
private def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private theorem dot_pos_of_div_re_pos {z w : ℂ} (h : 0 < (z / w).re) :
    0 < dot w z := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
  rw [Complex.div_re, ← add_div] at h
  exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hw)).mp
    (by simpa [dot, mul_comm] using h)

private theorem div_re_pos_of_dot {z w : ℂ} (h : 0 < dot w z) : 0 < (z / w).re := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp [dot] at h
  rw [Complex.div_re, ← add_div]
  exact div_pos (by simpa [dot, mul_comm] using h) (Complex.normSq_pos.mpr hw)

private theorem div_im_neg_of_cross {z w : ℂ} (h : 0 < cross z w) : (z / w).im < 0 := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp [cross] at h
  rw [Complex.div_im, ← sub_div]
  exact div_neg_of_neg_of_pos (by dsimp [cross] at h; linarith only [h])
    (Complex.normSq_pos.mpr hw)

-- Normalizing the real coefficients gives polynomials with positive coefficients
-- in the branch parameters, the real part of s and the square of its imaginary part.
private theorem Branch.dot_p_k_pos {b : Branch} (hb : b.Positive) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (b.p s) (b.k s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.k, Branch.l, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.dot_p_h_pos {b : Branch} (hb : b.Positive) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (b.p s) (b.h s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.h, Branch.l, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.cross_k_h_pos {b : Branch} (hb : b.Positive) (s : ℂ)
    (hs : 0 ≤ s.re) (hi : 0 < s.im) : 0 < cross (b.k s) (b.h s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [cross, Branch.p, Branch.k, Branch.h, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.dot_h_t_pos {b : Branch} (hb : b.Positive) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (b.h s) (b.t s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.h, Branch.t, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

private theorem Branch.dot_k_t_pos {b : Branch} (hb : b.Positive) (s : ℂ)
    (hs : 0 ≤ s.re) : 0 < dot (b.k s) (b.t s) := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [dot, Branch.p, Branch.k, Branch.t, Branch.l, pow_two, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  positivity

-- If the third ratio lies above the real axis, the cross product with it
-- is strictly positive on 1 and both of the other ratios.
private theorem normalized_nonzero (r₁ r₂ t d : ℂ) (b g y : ℝ)
    (hb : 0 < b) (hg : 0 < g) (hy : 0 < y)
    (hr₁ : r₁.im < 0) (hr₂ : r₂.im < 0) (hd : 0 < d.re)
    (ht : 0 < t.re) (htr₁ : 0 < (t / r₁).re) (hr₂d : 0 < (r₂ * d).re) :
    1 + (b : ℂ) * r₁ + (g : ℂ) * r₂ + (y : ℂ) * (t / d) ≠ 0 := by
  let q := t / d
  have hd₀ : d ≠ 0 := by
    rintro rfl
    simp at hd
  have hqd : q * d = t := div_mul_cancel₀ t hd₀
  change 1 + (b : ℂ) * r₁ + (g : ℂ) * r₂ + (y : ℂ) * q ≠ 0
  intro hzero
  have hi : b * r₁.im + g * r₂.im + y * q.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hzero
  have hqi : 0 < q.im := by
    by_contra! hn
    linarith only [hi, mul_neg_of_pos_of_neg hb hr₁, mul_neg_of_pos_of_neg hg hr₂,
      mul_nonpos_of_nonneg_of_nonpos hy.le hn]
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
  have hc₁ : 0 < cross r₁ q := by
    have hidentity : t.re * cross r₁ q = dot r₁ t * q.im - r₁.im * dot q t := by
      unfold cross dot
      ring
    exact pos_of_mul_pos_right (by
      rw [hidentity]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos hr₁ hqdot).trans (mul_pos hdot hqi))) ht.le
  have hc₂ : 0 < cross r₂ q := by
    have hidentity : d.re * cross r₂ q = (r₂ * d).re * q.im - r₂.im * t.re := by
      rw [← hqd]
      simp only [cross, Complex.mul_re]
      ring
    exact pos_of_mul_pos_right (by
      rw [hidentity]
      exact sub_pos.mpr ((mul_neg_of_neg_of_pos hr₂ ht).trans (mul_pos hr₂d hqi))) hd.le
  have hcross : q.im + b * cross r₁ q + g * cross r₂ q = 0 := by
    calc
      _ = cross (1 + (b : ℂ) * r₁ + (g : ℂ) * r₂ + (y : ℂ) * q) q := by
        simp [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        ring
      _ = 0 := by simp [hzero, cross]
  linarith only [hcross, hqi, mul_pos hb hc₁, mul_pos hg hc₂]

private theorem upperHalfPlane_nonzero (p : VassenaParams) (hz : p.v6 = 0)
    (hp : PositiveExceptV6 p) (s : ℂ) (hs : 0 ≤ s.re) (hi : 0 < s.im) :
    charPolyComplex p s ≠ 0 := by
  let h₁ := (firstBranch p).h s
  let h₂ := (secondBranch p).h s
  let k₁ := (firstBranch p).k s
  let k₂ := (secondBranch p).k s
  let p₂ := (secondBranch p).p s
  let t₁ := (firstBranch p).t s
  have hb₁ := firstBranch_pos hp
  have hb₂ := secondBranch_pos hp
  have him₁ : (k₁ / h₁).im < 0 :=
    div_im_neg_of_cross (Branch.cross_k_h_pos hb₁ s hs hi)
  have him₂ : (k₂ / h₂).im < 0 :=
    div_im_neg_of_cross (Branch.cross_k_h_pos hb₂ s hs hi)
  have h₁₀ : h₁ ≠ 0 := by
    rintro hh
    simp [hh] at him₁
  have h₂₀ : h₂ ≠ 0 := by
    rintro hh
    simp [hh] at him₂
  have hd : 0 < (h₂ / p₂).re := div_re_pos_of_dot (Branch.dot_p_h_pos hb₂ s hs)
  have hp₂ : p₂ ≠ 0 := by
    rintro hh
    simp [hh] at hd
  have ht : 0 < (t₁ / h₁).re := div_re_pos_of_dot (Branch.dot_h_t_pos hb₁ s hs)
  have htk : 0 < (t₁ / h₁ / (k₁ / h₁)).re := by
    rw [div_div_div_cancel_right₀ h₁₀]
    exact div_re_pos_of_dot (Branch.dot_k_t_pos hb₁ s hs)
  have hkd : 0 < (k₂ / h₂ * (h₂ / p₂)).re := by
    rw [div_eq_mul_inv h₂ p₂, ← mul_assoc, div_mul_cancel₀ _ h₂₀, ← div_eq_mul_inv]
    exact div_re_pos_of_dot (Branch.dot_p_k_pos hb₂ s hs)
  have hn := normalized_nonzero (k₁ / h₁) (k₂ / h₂) (t₁ / h₁) (h₂ / p₂)
    p.b4 p.b10 (p.b10 * p.y12) hp.b4 hp.b10 (mul_pos hp.b10 hp.y12)
    him₁ him₂ hd ht htk hkd
  have hexpand : charPolyComplex p s = (h₁ * h₂) *
      (1 + (p.b4 : ℂ) * (k₁ / h₁) + (p.b10 : ℂ) * (k₂ / h₂) +
        ((p.b10 * p.y12 : ℝ) : ℂ) * (t₁ / h₁ / (h₂ / p₂))) := by
    rw [charPolyComplex_v6_zero p hz]
    change h₁ * h₂ + (p.b4 : ℂ) * k₁ * h₂ + (p.b10 : ℂ) *
      (k₂ * h₁ + (p.y12 : ℂ) * p₂ * t₁) = _
    push_cast
    field_simp [h₁₀, h₂₀, hp₂]
    ring
  rw [hexpand]
  exact mul_ne_zero (mul_ne_zero h₁₀ h₂₀) hn

private theorem Branch.real_axis_pos {b : Branch} (hb : b.Positive) (s : ℝ) (hs : 0 ≤ s) :
    0 < (b.p s).re ∧ 0 < (b.k s).re ∧ 0 < (b.h s).re ∧ 0 < (b.t s).re := by
  obtain ⟨ha, he, hu₂, hu, hc, hf⟩ := hb
  simp only [Branch.p, Branch.k, Branch.h, Branch.t, Branch.l, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring_nf <;> positivity

attribute [local irreducible] charPolyComplex

private theorem real_axis_re_pos (p : VassenaParams) (hz : p.v6 = 0) (hp : PositiveExceptV6 p)
    (s : ℝ) (hs : 0 ≤ s) : 0 < (charPolyComplex p s).re := by
  obtain ⟨_, hk₁, hh₁, ht₁⟩ := Branch.real_axis_pos (firstBranch_pos hp) s hs
  obtain ⟨hp₂, hk₂, hh₂, _⟩ := Branch.real_axis_pos (secondBranch_pos hp) s hs
  have him (b : Branch) : (b.p s).im = 0 ∧ (b.k s).im = 0 ∧
      (b.h s).im = 0 ∧ (b.t s).im = 0 := by
    simp [Branch.p, Branch.k, Branch.h, Branch.t, pow_two, Complex.mul_im]
  obtain ⟨_, ik₁, ih₁, it₁⟩ := him (firstBranch p)
  obtain ⟨ip₂, ik₂, ih₂, _⟩ := him (secondBranch p)
  have hb := hp.b4
  have hg := hp.b10
  have hy := hp.y12
  simp [charPolyComplex_v6_zero p hz, Complex.add_re, Complex.mul_re, Complex.mul_im,
    ik₁, ih₁, it₁, ip₂, ik₂, ih₂]
  positivity

theorem vassena_v6_zero_nonzero (p : VassenaParams) (hz : p.v6 = 0)
    (hp : PositiveExceptV6 p) (s : ℂ) (hs : 0 ≤ s.re) :
    charPolyComplex p s ≠ 0 := by
  rcases lt_trichotomy s.im 0 with hneg | hzero | hpos
  · intro h
    have hstar : charPolyComplex p (star s) = 0 := by
      rw [charPolyComplex_star, h, star_zero]
    have hr : 0 ≤ (star s).re := by simpa [Complex.star_def] using hs
    have hi : 0 < (star s).im := by simpa [Complex.star_def] using neg_pos.mpr hneg
    exact upperHalfPlane_nonzero p hz hp (star s) hr hi hstar
  · have hreal : (s.re : ℂ) = s := by
      apply Complex.ext <;> simp [hzero]
    have h := real_axis_re_pos p hz hp s.re hs
    intro hroot
    rw [hreal, hroot] at h
    exact (lt_irrefl 0) h
  · exact upperHalfPlane_nonzero p hz hp s hs hpos

theorem vassena_v6_zero_hurwitz_stable (p : VassenaParams) (hz : p.v6 = 0)
    (hp : PositiveExceptV6 p) (s : ℂ) (hroot : charPolyComplex p s = 0) : s.re < 0 := by
  by_contra! hs
  exact vassena_v6_zero_nonzero p hz hp s hs hroot

theorem vassena_y12_zero_nonzero (p : VassenaParams) (hz : p.y12 = 0)
    (hp : PositiveExceptY12 p) (s : ℂ) (hs : 0 ≤ s.re) :
    charPolyComplex p s ≠ 0 := by
  rw [← charPolyComplex_swap]
  exact vassena_v6_zero_nonzero (swapParams p) hz hp.swap s hs

theorem vassena_y12_zero_hurwitz_stable (p : VassenaParams) (hz : p.y12 = 0)
    (hp : PositiveExceptY12 p) (s : ℂ) (hroot : charPolyComplex p s = 0) : s.re < 0 := by
  rw [← charPolyComplex_swap p s] at hroot
  exact vassena_v6_zero_hurwitz_stable (swapParams p) hz hp.swap s hroot

theorem charPolyComplex_zero (p : VassenaParams) :
    charPolyComplex p 0 = ((G_red p).det : ℂ) := by
  rw [charPolyComplex, zero_smul, zero_sub, Matrix.det_neg]
  change (-1 : ℂ) ^ 6 * ((G_red p).map Complex.ofReal).det =
    Complex.ofRealHom (G_red p).det
  rw [RingHom.map_det]
  norm_num
  rfl

attribute [local irreducible] Matrix.det

theorem vassena_v6_zero_det_pos (p : VassenaParams) (hz : p.v6 = 0)
    (hp : PositiveExceptV6 p) : 0 < (G_red p).det := by
  simpa [charPolyComplex_zero] using real_axis_re_pos p hz hp 0 le_rfl

theorem vassena_y12_zero_det_pos (p : VassenaParams) (hz : p.y12 = 0)
    (hp : PositiveExceptY12 p) : 0 < (G_red p).det := by
  have h := real_axis_re_pos (swapParams p) hz hp.swap 0 le_rfl
  change 0 < (charPolyComplex (swapParams p) 0).re at h
  rw [charPolyComplex_swap, charPolyComplex_zero, Complex.ofReal_re] at h
  exact h

end Conjectures.EnzymeCRNT.VassenaBoundary15D
