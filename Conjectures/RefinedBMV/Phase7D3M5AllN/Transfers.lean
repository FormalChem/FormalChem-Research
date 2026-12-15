import Records
import EqualSpacing
import Mathlib.Tactic.LinearCombination

namespace RefinedBMV.Phase7H.Newton
open Real MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

private theorem j_three (r t a b c : ℝ) (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    J r (fun u => a*f u + b*g u + c*h u) t =
    a*J r f t + b*J r g t + c*J r h t := by
  have eq (u : ℝ) :
      exp (-r*u)*(a*f u + b*g u + c*h u) =
      a*(exp (-r*u)*f u) + b*(exp (-r*u)*g u) + c*(exp (-r*u)*h u) := by ring
  have hc (q : ℝ) (F : ℝ → ℝ) (hq : Continuous F) :
      IntervalIntegrable (fun u => q*(exp (-r*u)*F u)) volume 0 t :=
    (by fun_prop : Continuous (fun u => q*(exp (-r*u)*F u))).intervalIntegrable _ _
  unfold J
  simp_rw [eq]
  rw [intervalIntegral.integral_add ((hc a f hf).add (hc b g hg)) (hc c h hh),
      intervalIntegral.integral_add (hc a f hf) (hc b g hg)]
  simp only [intervalIntegral.integral_const_mul]
  ring

private theorem quad_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (h : y^2 ≤ 2*x*z)
    (a b : ℝ) : 0 ≤ a^2*x + (2*a*b)*y + (2*b^2)*z := by
  have h1 : 0 ≤ a^2*x + 2*b^2*z := by positivity
  have he : (2*a*b*y)^2 ≤ (a^2*x+2*b^2*z)^2 := by
    nlinarith only [sq_nonneg (a^2*x-2*b^2*z), mul_le_mul_of_nonneg_left h (sq_nonneg (2*a*b))]
  have h2 := le_of_sq_le_sq (show (-(2*a*b*y))^2 ≤ _ by rw [neg_sq]; exact he) h1
  linarith

private theorem quad_bound {x y z : ℝ} (hx : 0 ≤ x)
    (h : ∀ a b : ℝ, 0 ≤ a^2*x + (2*a*b)*y + (2*b^2)*z) : y^2 ≤ 2*x*z := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    have h1 := h (-(z+1)) y
    nlinarith only [h1, sq_nonneg y]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h (-y) x]

theorem J_bound (r : ℝ) (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (h0 : ∀ u, 0 ≤ u → 0 ≤ f u) (h1 : ∀ u, 0 ≤ u → 0 ≤ h u)
    (hb : ∀ u, 0 ≤ u → g u^2 ≤ 2*f u*h u) {t : ℝ} (ht : 0 ≤ t) :
    J r g t ^ 2 ≤ 2 * J r f t * J r h t := by
  apply quad_bound (J_nonneg r h0 ht)
  intro a b
  rw [← j_three _ _ _ _ _ _ _ _ hf hg hh]
  exact J_nonneg r (fun u hu => quad_nonneg (h0 u hu) (h1 u hu) (hb u hu) a b) ht

theorem suffix_bound (pre xs : List ℝ) {a d : ℝ} {k : ℕ}
    (h : Regular xs a d (k+2)) (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    basis (pre ++ xs) (pre.length + (k+1)) t ^ 2 ≤
      2 * basis (pre ++ xs) (pre.length + k) t * basis (pre ++ xs) (pre.length + (k+2)) t := by
  induction pre generalizing t with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add]
    have h0 := adjacent h hd t
    have h1 := basis_nonneg xs k ht
    have h2 := basis_nonneg xs (k+2) ht
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
    rw [h0]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg h1 h2)]
  | cons r pre ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, basis]
    exact J_bound _ _ _ _ (basis_continuous _ _) (basis_continuous _ _)
      (basis_continuous _ _) (fun _ hu => basis_nonneg _ _ hu)
      (fun _ hu => basis_nonneg _ _ hu) (fun _ hu => ih hu) ht

theorem fixed_y_bound {xs : List ℝ} {a d : ℝ} (hx : Regular xs a d 6)
    (hd : 0 < d) (t z : ℝ) :
    (basis xs 5 t*z)^2 ≤ 2*(basis xs 4 t*z)*(basis xs 6 t*z) := by
  have h := adjacent (k:=4) hx hd t
  norm_num at h
  have h1 : 0 ≤ basis xs 4 t * basis xs 6 t := by nlinarith [sq_nonneg (basis xs 5 t)]
  nlinarith only [mul_nonneg h1 (sq_nonneg z), congrArg (· * z^2) h]

theorem exponent_bound {L Z R M : ℝ} (h : Z^2 ≤ 2*L*R) (l k r : ℕ)
    (hk : l+r = 2*k) :
    (Z*M^k)^2 ≤ 2*(L*M^l)*(R*M^r) := by
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_right h (sq_nonneg (M^k)) using 1
  rw [← pow_mul, mul_comm k 2, ← hk, pow_add]
  ring

def Powers.eval (a : Powers) (s v w : ℝ) := s^a.s*v^a.v*w^a.w

theorem donor_sound (q : Donor) (h : donor q = true)
    (L R Z s v w : ℝ) (hl : 0 ≤ L) (hr : 0 ≤ R) (hz : Z^2 ≤ 2*L*R)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ q.a*L*q.left.eval s v w + q.b*R*q.right.eval s v w -
      q.c*Z*q.center.eval s v w := by
  simp only [donor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,es⟩,ev⟩,ew⟩,_⟩,_⟩,_⟩,hc⟩ := h
  have hc' : (q.c:ℝ)*q.c ≤ 2*q.a*q.b := by exact_mod_cast hc
  have e : q.left.eval s v w * q.right.eval s v w = (q.center.eval s v w)^2 := by
    unfold Powers.eval
    rw [show s^q.left.s*v^q.left.v*w^q.left.w*(s^q.right.s*v^q.right.v*w^q.right.w) =
        s^(q.left.s+q.right.s)*v^(q.left.v+q.right.v)*w^(q.left.w+q.right.w) by
          simp only [pow_add]; ring, es, ev, ew]
    simp only [mul_comm 2 q.center.s, mul_comm 2 q.center.v, mul_comm 2 q.center.w, pow_mul]
    ring
  let x := q.a*L*q.left.eval s v w
  let y := q.b*R*q.right.eval s v w
  let z := q.c*Z*q.center.eval s v w
  have he : z^2 ≤ 4*x*y := by
    calc
      z^2 = (q.c:ℝ)*q.c * Z^2 * (q.center.eval s v w)^2 := by unfold z; ring
      _ ≤ (2*q.a*q.b)*(2*L*R)*(q.center.eval s v w)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc' hz (sq_nonneg _) (by positivity)) (sq_nonneg _)
      _ = 4*x*y := by rw [← e]; unfold x y; ring
  have hx : 0 ≤ x := by unfold x Powers.eval; positivity
  have hy : 0 ≤ y := by unfold y Powers.eval; positivity
  change 0 ≤ x+y-z
  nlinarith [sq_nonneg (x-y)]

end
end RefinedBMV.Phase7H.Newton
