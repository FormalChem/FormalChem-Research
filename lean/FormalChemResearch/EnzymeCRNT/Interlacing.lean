module

public import FormalChemResearch.EnzymeCRNT.Determinant

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual

structure Sextic where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  p₅ : ℝ
  p₆ : ℝ

namespace Sextic

variable (s : Sextic)

def Q (u : ℝ) := s.c₁*u^2 - s.c₃*u + s.p₅
def R (u : ℝ) := s.p₆ - s.c₄*u + s.c₂*u^2 - u^3
def Δ := s.c₁*s.c₂ - s.c₃
def gap := s.c₃*s.Δ - s.c₁^2*s.c₄
def D₀ := s.c₄*s.gap - s.p₅*(s.c₂*s.Δ - 2*s.c₁*s.c₄) - s.p₅^2
def H (n : ℝ) :=
  let d := s.p₆ - n
  s.p₅*(s.D₀+s.c₁*d*s.Δ) -
    d*(s.c₃*(s.gap+s.c₁*s.p₅) - s.c₁*s.p₅*s.Δ + s.c₁^3*d)
def conditionalH (n : ℝ) := s.H n - s.c₁^3*n*(s.p₆-6*n)

def upper := (s.c₃ + Real.sqrt (s.c₃^2 - 4*s.c₁*s.p₅))/(2*s.c₁)
def lower := (s.c₃ - Real.sqrt (s.c₃^2 - 4*s.c₁*s.p₅))/(2*s.c₁)

theorem vieta (hc : 0 < s.c₁) (hd : 0 ≤ s.c₃^2 - 4*s.c₁*s.p₅) :
    s.c₃ = s.c₁*(s.lower + s.upper) ∧ s.p₅ = s.c₁*s.lower*s.upper := by
  unfold lower upper
  constructor
  · field_simp
    ring
  · have hs := Real.sq_sqrt hd
    generalize Real.sqrt (s.c₃^2 - 4*s.c₁*s.p₅) = z at hs ⊢
    field_simp
    linear_combination hs

theorem product_identity (n u v : ℝ)
    (ht : s.c₃ = s.c₁*(u+v)) (hp : s.p₅ = s.c₁*u*v) :
    s.H n = -s.c₁^3*(s.R u-n)*(s.R v-n) := by
  unfold H D₀ gap Δ R
  rw [ht,hp]
  ring

theorem upper_bound (n : ℝ) (hc : 0 < s.c₁) (hd : 0 ≤ s.c₃^2 - 4*s.c₁*s.p₅)
    (hl : s.R s.lower < n) (hh : 0 ≤ s.H n) : n ≤ s.R s.upper := by
  obtain ⟨ht,hp⟩ := s.vieta hc hd
  rw [s.product_identity n _ _ ht hp] at hh
  have he : 0 < -s.c₁^3*(s.R s.lower-n) :=
    mul_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity)) (sub_neg.mpr hl)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh he)

theorem upper_bound_conditional {n : ℝ} (hn : 0 ≤ n) (hc : 0 < s.c₁)
    (hd : 0 ≤ s.c₃^2 - 4*s.c₁*s.p₅) (hl : s.R s.lower < n)
    (hb : 6*n ≤ s.p₆) (hh : 0 ≤ s.conditionalH n) : n ≤ s.R s.upper := by
  apply s.upper_bound n hc hd hl
  exact le_trans (mul_nonneg (mul_nonneg (by positivity) hn) (sub_nonneg.mpr hb))
    (sub_nonneg.mp hh)

theorem upper_bound_D₀ {n : ℝ} (hc : 0 < s.c₁) (hd : 0 ≤ s.c₃^2 - 4*s.c₁*s.p₅)
    (hl : s.R s.lower < s.p₆) (hp : 0 ≤ s.p₅) (h : 0 ≤ s.D₀) (hn : n ≤ s.p₆) :
    n ≤ s.R s.upper := by
  apply hn.trans (s.upper_bound s.p₆ hc hd hl _)
  simpa [H] using mul_nonneg hp h

-- For a cubic with negative leading coefficient the two successive divided
-- differences strictly decrease. This avoids differentiating a logarithm at a root.
theorem cubic_sign {a b c d x y z w : ℝ} (h : 0 < a)
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (f : ℝ → ℝ) (hf : ∀ t, f t = -a*t^3 + b*t^2 + c*t + d)
    (hx : f x ≤ 0) (hy : 0 ≤ f y) (hz : f z ≤ 0) (hw : 0 ≤ f w) : False := by
  let slope := fun u v => -a*(u^2+u*v+v^2) + b*(u+v) + c
  have diff (u v) : f v - f u = (v-u)*slope u v := by
    rw [hf,hf]
    unfold slope
    ring
  have h₁ := sub_nonneg.mpr (hx.trans hy)
  have h₂ := sub_nonpos.mpr (hz.trans hy)
  have h₃ := sub_nonneg.mpr (hz.trans hw)
  rw [diff] at h₁ h₂ h₃
  have h₄ := nonneg_of_mul_nonneg_right h₁ (sub_pos.mpr hxy)
  have h₅ := nonpos_of_mul_nonpos_right h₂ (sub_pos.mpr hyz)
  have h₆ := nonneg_of_mul_nonneg_right h₃ (sub_pos.mpr hzw)
  have first : (z-x)*(b-a*(x+y+z)) ≤ 0 := by
    convert sub_nonpos.mpr (h₅.trans h₄) using 1
    unfold slope
    ring
  have last : 0 ≤ (w-y)*(b-a*(y+z+w)) := by
    convert sub_nonneg.mpr (h₅.trans h₆) using 1
    unfold slope
    ring
  have left := nonpos_of_mul_nonpos_right first (sub_pos.mpr (hxy.trans hyz))
  have right := nonneg_of_mul_nonneg_right last (sub_pos.mpr (hyz.trans hzw))
  linarith [mul_lt_mul_of_pos_left (hxy.trans (hyz.trans hzw)) h]

theorem no_imaginary_frequency {n m : ℝ} (hc : 0 < s.c₁)
    (hd : 0 ≤ s.c₃^2 - 4*s.c₁*s.p₅) (hl : 0 < s.lower) (hlu : s.lower < s.upper)
    (hr : s.R s.lower < 0) (hg : 0 < s.gap)
    (hn : 0 < n) (hm : 0 < m) (he : n ≤ s.p₆) (hs : s.p₆*m < s.p₅*n)
    (hu : n ≤ s.R s.upper) {u : ℝ} (hp : 0 < u) (hq : s.Q u = m) (hv : s.R u = n) :
    False := by
  obtain ⟨ht,hp₅⟩ := s.vieta hc hd
  let T := s.lower + s.upper
  have hT : s.upper < T := lt_add_of_pos_left _ hl
  have hqf (t) : s.Q t = s.c₁*(t-s.lower)*(t-s.upper) := by
    unfold Q
    rw [ht,hp₅]
    ring
  have hp₅' : 0 < s.p₅ := hp₅ ▸ mul_pos (mul_pos hc hl) (hl.trans hlu)
  have ht' : s.c₃ = s.c₁*T := ht
  have hg' : s.c₁^2 * (s.R T - s.p₆) = T*s.gap := by
    simp only [R,gap,Δ,ht']
    ring
  have hTp := (hl.trans hlu).trans hT
  have hR : s.p₆ < s.R T :=
    sub_pos.mp (pos_of_mul_pos_right (hg'.symm ▸ mul_pos hTp hg) (sq_nonneg _))
  have hmp : m < s.p₅ := by
    have hh : s.p₅*n ≤ s.p₆*s.p₅ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right he hp₅'.le
    exact lt_of_mul_lt_mul_left (hs.trans_le hh) (hn.le.trans he)
  have hut : u < T := by
    by_contra! hh
    have ho : s.Q u - s.p₅ = s.c₁*u*(u-T) := by unfold Q; rw [ht']; ring
    exact (sub_neg.mpr (hq.trans_lt hmp)).not_ge
      (ho.symm ▸ mul_nonneg (mul_pos hc hp).le (sub_nonneg.mpr hh))
  have hqu : 0 < s.c₁*(u-s.lower)*(u-s.upper) := by rw [← hqf,hq]; exact hm
  rcases lt_or_ge u s.lower with h | h
  · let F := fun t => s.p₅*s.R t - s.p₆*s.Q t
    apply cubic_sign (x := 0) (y := u) (z := s.lower) (w := T)
      (b := s.p₅*s.c₂-s.p₆*s.c₁) (c := s.p₆*s.c₃-s.p₅*s.c₄) (d := 0)
      hp₅' hp h (hlu.trans hT) F
    · intro t
      unfold F R Q
      ring
    · simp [F,R,Q,mul_comm]
    · unfold F
      rw [hq,hv]
      exact sub_nonneg.mpr hs.le
    · unfold F
      rw [hqf]
      simpa using (mul_neg_of_pos_of_neg hp₅' hr).le
    · have hqt : s.Q T = s.p₅ := by unfold Q; rw [ht']; ring
      unfold F
      rw [hqt,mul_comm s.p₆]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hR.le hp₅'.le)
  · have e : s.upper < u := sub_pos.mp (pos_of_mul_pos_right hqu
      (mul_nonneg hc.le (sub_nonneg.mpr h)))
    exact cubic_sign (b := s.c₂) (c := -s.c₄) (d := s.p₆-n) zero_lt_one hlu e hut
      (fun t => s.R t-n) (by intro t; unfold R; ring)
      (sub_nonpos.mpr (hr.trans hn).le) (sub_nonneg.mpr hu)
      (sub_nonpos.mpr hv.le) (sub_nonneg.mpr (he.trans hR.le))
