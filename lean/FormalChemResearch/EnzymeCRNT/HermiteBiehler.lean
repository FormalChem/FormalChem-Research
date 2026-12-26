module

public import FormalChemResearch.EnzymeCRNT.Reflection

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual.Sextic
open Complex

variable {c : Sextic}

theorem derivative_eval (c : Sextic) (z : ℂ) : HasDerivAt c.eval
    (6*z^5 + c.c₁*(5*z^4) + c.c₂*(4*z^3) + c.c₃*(3*z^2) + c.c₄*(2*z) + c.p₅) z := by
  have h := hasDerivAt_id' z
  unfold eval
  simpa using ((((((h.pow 6).fun_add ((h.pow 5).const_mul (c.c₁ : ℂ))).fun_add
    ((h.pow 4).const_mul (c.c₂ : ℂ))).fun_add ((h.pow 3).const_mul (c.c₃ : ℂ))).fun_add
    ((h.pow 2).const_mul (c.c₄ : ℂ))).fun_add (h.const_mul (c.p₅ : ℂ))).add_const (c.p₆ : ℂ)

theorem crossing (h : c.Stable) {u : ℝ} (hu : 0 < u) (hq : c.Q u = 0) :
    0 < (2*c.c₁*u-c.c₃)*c.R u := by
  obtain ⟨l,he,hn,hl⟩ := factorization h
  let w := Real.sqrt u
  let z : ℂ := w*I
  obtain ⟨a,hd,_,_,hp⟩ := factors_deriv (s := z) (by simp [z]) hl
  specialize hp hn
  rw [← he] at hd hp
  have hz : z^2 = -(u : ℂ) := by
    rw [show z = (w : ℂ)*I from rfl,mul_pow,I_sq,← Complex.ofReal_pow,Real.sq_sqrt hu.le,mul_neg_one]
  have heval : c.eval z = (c.R u : ℂ) + (c.Q u : ℂ)*z := by
    simp only [eval,R,Q,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_mul]
    linear_combination (z^4-u*z^2+(u:ℂ)^2+c.c₁*z*(z^2-u)+c.c₂*(z^2-u)+c.c₃*z+c.c₄)*hz
  have hre : a.re = 2*u*(2*c.c₁*u-c.c₃) := by
    rw [hd.unique (derivative_eval c z)]
    have h₄ : z^4 = (u : ℂ)^2 := by rw [show z^4 = (z^2)^2 by ring,hz,neg_sq]
    rw [show z^5 = z^4*z by ring,show z^3 = z^2*z by ring,h₄,hz]
    simp [z,pow_two]
    unfold Q at hq
    linarith
  rw [heval,hq] at hp
  simp [dot,hre] at hp
  rw [mul_assoc] at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem interlace (h : c.Stable) (hc : 0 < c.c₁) (h₃ : 0 < c.c₃) (h₅ : 0 < c.p₅) :
    0 < c.lower ∧ c.lower < c.upper ∧ c.R c.lower < 0 ∧ 0 < c.R c.upper := by
  obtain ⟨ht,hp⟩ := c.vieta hc (discriminant_nonneg h hc)
  have h₁ : c.lower ≤ c.upper := by
    unfold lower upper
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (c.c₃^2-4*c.c₁*c.p₅)])
      (by positivity)
  have hu : 0 < c.upper := by unfold upper; positivity
  have hl : 0 < c.lower := by
    rw [hp] at h₅
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h₅ hu.le) hc.le
  have hq (u) : c.Q u = c.c₁*(u-c.lower)*(u-c.upper) := by
    unfold Q
    rw [ht,hp]
    ring
  have l := crossing h hl (by simp [hq])
  have r := crossing h hu (by simp [hq])
  have hlt : c.lower < c.upper := by
    apply lt_of_le_of_ne h₁
    intro e
    rw [ht,e] at r
    ring_nf at r
    exact lt_irrefl _ r
  have cmp := mul_lt_mul_of_pos_left hlt hc
  exact ⟨hl,hlt,neg_of_mul_pos_right l (by linarith),pos_of_mul_pos_right r (by linarith)⟩
