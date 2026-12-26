module

public import FormalChemResearch.EnzymeCRNT.Companion

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Set

theorem deform_nonzero {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det)
    (hu : Upper p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (s : ℂ) (hz : s.re = 0) : (deform p t).eval s ≠ 0 := by
  obtain ⟨h₁,h₃,h₅,hm,hn⟩ := coeff_pos hp
  have h := stable_coeff hp
  obtain ⟨hl,he,hr,_⟩ := Sextic.interlace h h₁ h₃ h₅
  rcases ht.1.eq_or_lt with e | e
  · rw [← e,deform_eval]
    simpa using h s hz.ge
  have le := mul_le_of_le_one_left hn.le ht.2
  rw [determinant_split,← constant_term] at hd
  have bound := le.trans_lt (sub_pos.mp hd)
  by_cases hs : s = 0
  · subst s
    simpa [Sextic.eval,deform] using Complex.ofReal_ne_zero.mpr (sub_pos.mpr bound).ne'
  have hpos : 0 < s.im^2 := sq_pos_of_ne_zero (by intro he'; exact hs (Complex.ext hz he'))
  have eq : s = s.im * Complex.I := by apply Complex.ext <;> simp [hz]
  intro hzero
  have hi := deform_imaginary p t s.im
  rw [← eq,hzero] at hi
  have hq := congrArg Complex.im hi
  have hv := congrArg Complex.re hi
  simp at hq hv
  have slope := mul_lt_mul_of_pos_left (slope_inequality hp) e
  rw [← constant_term] at slope
  refine (coefficients p).no_imaginary_frequency h₁ (Sextic.discriminant_nonneg h h₁)
    hl he hr (coefficient_gap hp) (mul_pos e hn) (mul_pos e hm) bound.le ?_
    (le.trans hu) hpos ?_ (sub_eq_zero.mp hv.symm)
  · linarith
  · exact sub_eq_zero.mp (hq.resolve_left (by intro e'; simp [e'] at hpos))

-- Only the upper-root bound at this point is needed. Deform both negative
-- coefficients while holding the positive part and its interlacing roots fixed.
theorem hurwitz_of_pointwise_upper {p : Params} (hp : p.Positive)
    (hd : 0 < (G_red p).det) (hu : Upper p) : Hurwitz (G_red p) := by
  let A := fun t : Icc (0 : ℝ) 1 => companion (deform p t.val)
  have ca : Continuous A := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A,companion,deform] <;> fun_prop
  have h₀ : Hurwitz (A ⟨0,left_mem_Icc.mpr zero_le_one⟩) := by
    intro s hs
    by_contra! he
    apply stable_coeff hp s he
    simpa [A,companion_eval,deform_eval] using hs
  have hpath (t : Icc (0 : ℝ) 1) (s : ℂ) (hs : s.re = 0) :
      characteristic (A t) s ≠ 0 := by
    rw [show A t = companion (deform p t) from rfl,companion_eval]
    exact deform_nonzero hp hd hu t.2 s hs
  intro s hs
  apply hurwitz_path ca ⟨_,h₀⟩ hpath ⟨1,right_mem_Icc.mpr zero_le_one⟩ s
  simpa [A,companion_eval,deform_eval,characteristic_split,gPlus_eval] using hs

theorem hurwitz_of_nonnegative_D₀ {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det)
    (hD : 0 ≤ (coefficients p).D₀) : Hurwitz (G_red p) := by
  apply hurwitz_of_pointwise_upper hp hd
  obtain ⟨h₁,h₃,h₅,_,hn⟩ := coeff_pos hp
  have h := stable_coeff hp
  have hl := (Sextic.interlace h h₁ h₃ h₅).2.2.1
  rw [determinant_split,← constant_term] at hd
  have he := (sub_pos.mp hd).le
  exact (coefficients p).upper_bound_D₀ h₁ (Sextic.discriminant_nonneg h h₁)
    (hl.trans_le (hn.le.trans he)) h₅.le hD he

theorem hurwitz_of_nonnegative_H {p : Params} (hp : p.Positive) (hd : 0 < (G_red p).det)
    (hH : 0 ≤ (coefficients p).H (N₆ p)) : Hurwitz (G_red p) :=
  hurwitz_of_pointwise_upper hp hd (upper_of_ray_certificate hp (.inl hH))
