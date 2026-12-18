import FirstExit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


variable {s e : ℝ} {F B X Y Z C D P : Mat d}

theorem Arc.head_left (h : Arc s e F B X) (A : Mat d)
    {a t : ℝ} (ha : hs (F*A) ≤ a*t*e) (hn : ‖A‖ ≤ 2*s*t) :
    hs (F * (X*A)) ≤ (a+8)*t*e := by
  have hs' := h.pos
  have he := h.reserve
  have eq : F*(X*A) = X*(F*A) + (F*X-X*F)*A := by
    simp only [sub_mul, mul_assoc, add_sub_cancel]
  rw [eq]
  refine (hs_add _ _).trans ?_
  have h₁ := (hs_mul_left X (F*A)).trans (mul_le_mul h.boundX ha (hs_nonneg _) zero_le_one)
  have h₂ := (hs_mul_right (F*X-X*F) A).trans
    (mul_le_mul h.crossing hn (norm_nonneg _) (by positivity))
  refine (add_le_add h₁ h₂).trans_eq ?_
  field_simp
  ring

theorem Arc.head_right (h : Arc s e F B X) (A : Mat d)
    {a t : ℝ} (ha : hs (A*F) ≤ a*t*e) (hn : ‖A‖ ≤ 2*s*t) :
    hs (A * X * F) ≤ (a+8)*t*e := by
  rw [← hs_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h.selfF.eq, h.selfX.eq]
  apply h.head_left
  · rwa [← hs_star, Matrix.conjTranspose_mul, h.selfF.eq] at ha
  · rwa [Matrix.l2_opNorm_conjTranspose]

theorem compress_hs (hP : ‖P‖ ≤ 1) (hF : F*P = P*F) (A : Mat d) :
    hs (A*P*F) ≤ hs (A*F) := by
  rw [mul_assoc, ← hF, ← mul_assoc]
  exact (hs_mul_right _ _).trans (mul_le_of_le_one_right (hs_nonneg _) hP)

theorem compress_arc (h : Arc s e F B X) (hP : ‖P‖ ≤ 1) (hp' : P.IsHermitian) (hF : F*P = P*F) :
    Arc s e F B (P*X*P) := by
  have he : (P*X*P)ᴴ = P*X*P := by
    simp only [Matrix.conjTranspose_mul, hp'.eq, h.selfX.eq, mul_assoc]
  refine ⟨h.pos, h.reserve, h.selfF, h.selfB, he, h.boundB, ?_, h.diag, ?_⟩
  · have h₁ : ‖P * X‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hP).trans h.boundX)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans hP)
  · have eq : F*(P*X*P)-(P*X*P)*F = P*(F*X-X*F)*P := by
      rw [mul_sub, sub_mul]
      simp only [mul_assoc]
      rw [← mul_assoc F P, hF, mul_assoc, ← hF]
    rw [eq]
    exact (hs_mul_right _ _).trans ((mul_le_of_le_one_right (hs_nonneg _) hP).trans
      ((hs_mul_left _ _).trans ((mul_le_of_le_one_left (hs_nonneg _) hP).trans h.crossing)))

theorem compress_mark (hc : EndMark s e F C) (hP : ‖P‖ ≤ 1)
    (hp' : P.IsHermitian) (hF : F*P = P*F) : EndMark s e F (P*C*P) := by
  constructor
  · simp [Matrix.conjTranspose_mul, hp'.eq, hc.skew, mul_assoc]
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP).trans
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hc.bound)))
  · rw [← mul_assoc, ← mul_assoc, hF, mul_assoc P F C]
    exact (hs_mul_right _ _).trans ((mul_le_of_le_one_right (hs_nonneg _) hP).trans
      ((hs_mul_left _ _).trans ((mul_le_of_le_one_left (hs_nonneg _) hP).trans hc.charge)))

def marked (C X D Y B : Mat d) (u v : List Bool) :=
  (C * letters X B u * D * letters Y B v).trace

theorem marked_rotate (C X D Y B : Mat d) (u v : List Bool) :
    marked C X D Y B u v = marked D Y C X B v u := by
  unfold marked
  rw [mul_assoc (C * _), mul_assoc (D * _), Matrix.trace_mul_comm]

theorem cost_product {a b : ℝ} (hs' : 0 < s) (he : 0 ≤ e)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hak : a ≤ 8*k) (hbk : b ≤ 8*k)
    (i j l : ℕ) (hn : i+j+l = n) :
    a * s^i * e * (b * s^j * e) * s^l ≤ 64*(k : ℝ)^2 * s^n * e^2 := by
  subst n
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hak
      (pow_nonneg hs'.le i)) he)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbk (pow_nonneg hs'.le j)) he)
      (by positivity) (by positivity)) (pow_nonneg hs'.le l)).trans_eq ?_
  rw [pow_add, pow_add]
  ring

theorem one_swap_shell (hx : Arc s e F B X) (hy : Arc s e F B Y) (hz : Arc s e F B Z)
    (hc : EndMark s e F C) (hd : EndMark s e F D) (hp : ‖P‖ ≤ 1)
    (hq : ‖1 - P‖ ≤ 1) (hf : F*P = P*F) (hQ : F * (1-P) * F = 1-P)
    (a b v : List Bool)
    (hk : a.count false + 1 + b.count false + v.count false + 2 = k)
    (hn : a.count true + b.count true + v.count true = n) :
    let A := C * letters X B a
    let T := letters Y B b * D
    let V := letters Z B v
    ‖(A*X*T*V).trace - (A*(P*X*P)*T*V).trace‖ ≤
       2 * (64*(k : ℝ)^2*s^n*e^2) := by
  intro A T V
  have hs' := hx.pos
  have he := hx.reserve
  have ha : (1 + 8*(a.count false : ℝ)) + 8 ≤ 8*k := by
    have hh : (a.count false : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : a.count false + 2 ≤ k)
    linarith
  have hb : (1 + 8*(b.count false : ℝ)) + 8 ≤ 8*k := by
    have hh : (b.count false : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : b.count false + 2 ≤ k)
    linarith
  have h₁ := hx.right hc a
  have h₂ := hy.left hd b
  have h₃ := hz.norm_letters v
  have h₄ := hx.head_left T h₂ (by
    exact (norm_mul_le _ _).trans ((mul_le_mul (hy.norm_letters b) hd.bound
      (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)))
  have h₅ := hx.head_right (A * P) ((compress_hs hp hf A).trans h₁) (by
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
      ((norm_mul_le _ _).trans (mul_le_mul hc.bound (hx.norm_letters a)
        (norm_nonneg _) (by positivity)))))
  have h₆ := (charged_trace hQ hq h₁ h₄ h₃).trans
    (cost_product hs' he (by positivity) (by positivity) (by linarith : 1+8*(a.count false : ℝ) ≤ 8*k)
      hb _ _ _ hn)
  have h₇ := (charged_trace hQ hq h₅ h₂ h₃).trans
    (cost_product hs' he (by positivity) (by positivity) ha (by linarith : 1+8*(b.count false : ℝ) ≤ 8*k)
      _ _ _ hn)
  have eq : A*X*T*V - A*(P*X*P)*T*V =
      A*(1-P)*(X*T)*V + A*P*X*(1-P)*T*V := by
    simp only [mul_sub, mul_one, sub_mul, mul_assoc]
    abel
  rw [← Matrix.trace_sub, eq, Matrix.trace_add, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₆ h₇)

theorem one_mark_shell (hy : Arc s e F B Y) (hz : Arc s e F B Z)
    (hc : EndMark s e F C) (hd : EndMark s e F D) (hp : ‖P‖ ≤ 1)
    (hq : ‖1 - P‖ ≤ 1) (hQ : F * (1-P) * F = 1-P)
    (u v : List Bool)
    (hk : u.count false + v.count false + 2 = k)
    (hn : u.count true + v.count true = n) :
    ‖marked C Y D Z B u v - marked (P*C*P) Y D Z B u v‖ ≤
       2 * (64*(k : ℝ)^2*s^n*e^2) := by
  have hs' := hy.pos
  have he := hy.reserve
  have hu : 1 + 8*(u.count false : ℝ) ≤ 8*k := by
    have hh : (u.count false : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : u.count false + 2 ≤ k)
    linarith
  have hv : 1 + 8*(v.count false : ℝ) ≤ 8*k := by
    have hh : (v.count false : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : v.count false + 2 ≤ k)
    linarith
  have hk' : (1 : ℝ) ≤ 8*k := by linarith [Nat.cast_nonneg (α := ℝ) (u.count false)]
  have hc₁ : hs (F*C) ≤ 1*s^0*e := by simpa using hc.charge
  have hc₂ : hs (P*C*F) ≤ 1*s^0*e := by
    have hh : hs (C*F) ≤ e := by
      rw [← hs_star, Matrix.conjTranspose_mul, hy.selfF.eq, hc.skew, mul_neg, hs_neg]
      exact hc.charge
    rw [mul_assoc, pow_zero, one_mul, one_mul]
    exact (hs_mul_left _ _).trans ((mul_le_of_le_one_left (hs_nonneg _) hp).trans hh)
  have hl := (charged_trace hQ hq (hz.right hd v) hc₁ (hy.norm_letters u)).trans
    (cost_product hs' he (by positivity) zero_le_one hv hk' _ _ _ (by omega : v.count true+0+u.count true=n))
  have hr := (charged_trace hQ hq hc₂ (hy.left hd u) (hz.norm_letters v)).trans
    (cost_product hs' he zero_le_one (by positivity) hk' hu _ _ _ (by omega : 0+u.count true+v.count true=n))
  let U := letters Y B u
  let V := letters Z B v
  have heq : C*U*D*V - P*C*P*U*D*V =
      ((1-P)*C*U)*(D*V) + P*C*(1-P)*(U*D)*V := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  unfold marked
  rw [← Matrix.trace_sub, heq, Matrix.trace_add, Matrix.trace_mul_comm ((1-P)*C*U), two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hr)
  simpa only [U, V, mul_assoc] using hl

theorem compress_first (hx : Arc s e F B X) (hz : Arc s e F B Z)
    (hc : EndMark s e F C) (hd : EndMark s e F D)
    (hp : ‖P‖ ≤ 1) (hp' : P.IsHermitian) (hf : F*P = P*F)
    (hq : ‖1 - P‖ ≤ 1) (hQ : F * (1-P) * F = 1-P)
    (u v : List Bool)
    (hk : u.count false + v.count false + 2 = k)
    (hn : u.count true + v.count true = n) :
    ‖marked C X D Z B u v - marked (P*C*P) (P*X*P) D Z B u v‖ ≤
      ((u.count false : ℝ)+1) * (2 * (64*(k : ℝ)^2*s^n*e^2)) := by
  let Y := P*X*P
  have hy := compress_arc hx hp hp' hf
  let f := fun T => (C*T*D*letters Z B v).trace
  have h : ‖marked C X D Z B u v - marked C Y D Z B u v‖ ≤
      (u.count false : ℝ) * (2 * (64*(k : ℝ)^2*s^n*e^2)) := by
    refine replace_letters X Y B f u _ ?_
    intro a b hab
    subst u
    simp at hk hn
    simpa only [f, Y, mul_assoc] using one_swap_shell hx hy hz hc hd hp hq hf hQ a b v
      (show a.count false + 1 + b.count false + v.count false + 2 = k by omega)
      (show a.count true + b.count true + v.count true = n by omega)
  rw [add_mul, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h
    (one_mark_shell hy hz hc hd hp hq hQ u v hk hn))

theorem compress_both (hx : Arc s e F B X) (hc : EndMark s e F C)
    (hp : ‖P‖ ≤ 1) (hp' : P.IsHermitian) (hf : F*P = P*F)
    (hq : ‖1 - P‖ ≤ 1) (hQ : F * (1-P) * F = 1-P)
    (u v : List Bool)
    (hk : u.count false + v.count false + 2 = k)
    (hn : u.count true + v.count true = n) :
    ‖marked C X C X B u v - marked (P*C*P) (P*X*P) (P*C*P) (P*X*P) B u v‖ ≤
      128 * (k : ℝ)^3 * s^n * e^2 := by
  have h₁ := compress_first hx hx hc hc hp hp' hf hq hQ u v hk hn
  have h₂ := compress_first hx (compress_arc hx hp hp' hf) hc (compress_mark hc hp hp' hf)
    hp hp' hf hq hQ v u (show v.count false + u.count false + 2 = k by omega)
    (show v.count true + u.count true = n by omega)
  rw [marked_rotate _ _ _ _ _ v u, marked_rotate _ _ _ _ _ v u] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  subst k
  push_cast
  ring

end
end RefinedBMV.Phase5R3
