import WordSwaps
import HilbertSchmidt
import WordSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}


structure Arc (s e : ℝ) (F B X : Mat d) : Prop where
  pos : 0 < s
  reserve : 0 ≤ e
  selfF : F.IsHermitian
  selfB : B.IsHermitian
  selfX : X.IsHermitian
  boundB : ‖B‖ ≤ s
  boundX : ‖X‖ ≤ 1
  diag : F * B = B * F
  crossing : hs (F * X - X * F) ≤ 4 / s * e

structure EndMark (s e : ℝ) (F C : Mat d) : Prop where
  skew : Cᴴ = -C
  bound : ‖C‖ ≤ 2 * s
  charge : hs (F * C) ≤ e

variable {s e : ℝ} {F B X C : Mat d}

theorem Arc.norm_letters (h : Arc s e F B X) (l : List Bool) :
    ‖letters X B l‖ ≤ s ^ l.count true := by
  have hs := h.pos
  induction l with
  | nil => simpa [letters] using norm_one_matrix_le d
  | cons b l ih =>
    rw [letters_cons]
    refine (norm_mul_le _ _).trans ?_
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      simpa [List.count_cons] using mul_le_mul h.boundX ih (norm_nonneg _) zero_le_one
    · simpa [pow_succ', List.count_cons] using mul_le_mul h.boundB ih (norm_nonneg _) hs.le

/-- Moving the spectral cutoff along the word charges the first crossing via
the commutator with the cutoff. The terminal case charges the marked factor. -/
theorem Arc.left (h : Arc s e F B X) (hc : EndMark s e F C) (l : List Bool) :
    hs (F * (letters X B l * C)) ≤
      (1 + 8 * (l.count false : ℝ)) * s ^ (l.count true) * e := by
  have hs' := h.pos
  have he := h.reserve
  induction l with
  | nil => simpa [letters] using hc.charge
  | cons b l ih =>
    cases b
    · let T := letters X B l * C
      have hT : ‖T‖ ≤ s ^ l.count true * (2*s) :=
        (norm_mul_le _ _).trans (mul_le_mul (h.norm_letters l) hc.bound (norm_nonneg _)
          (by positivity))
      have hd : F * (X * T) = X * (F * T) + (F*X - X*F) * T := by
        rw [sub_mul, mul_assoc, mul_assoc, add_sub_cancel]
      simp only [letters_cons, Bool.false_eq_true, ite_false, List.count_cons_self]
      rw [mul_assoc, hd]
      refine (hs_add _ _).trans ?_
      have ha := (hs_mul_left X (F*T)).trans
        (mul_le_mul h.boundX ih (hs_nonneg _) zero_le_one)
      have hb := (hs_mul_right (F*X-X*F) T).trans
        (mul_le_mul h.crossing hT (norm_nonneg _) (by positivity))
      refine (add_le_add ha hb).trans_eq ?_
      simp
      field_simp
      ring
    · simp only [letters_cons, ite_true]
      rw [mul_assoc, ← mul_assoc F, h.diag, mul_assoc]
      refine (hs_mul_left _ _).trans ((mul_le_mul h.boundB ih (hs_nonneg _) hs'.le).trans_eq ?_)
      simp [pow_succ]
      ring

theorem Arc.right (h : Arc s e F B X) (hc : EndMark s e F C) (l : List Bool) :
    hs (C * letters X B l * F) ≤
      (1 + 8 * (l.count false : ℝ)) * s ^ (l.count true) * e := by
  rw [← hs_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h.selfF.eq, hc.skew,
    mul_neg, mul_neg, hs_neg, ← letters_reverse X B h.selfX h.selfB]
  simpa using h.left hc l.reverse

theorem charged_trace {A D V Q : Mat d} (hQ : F * Q * F = Q) (hn : ‖Q‖ ≤ 1)
    {a b c : ℝ} (ha : hs (A * F) ≤ a) (hb : hs (F * D) ≤ b) (hv : ‖V‖ ≤ c) :
    ‖(A * Q * D * V).trace‖ ≤ a * b * c := by
  have ha' := (hs_nonneg _).trans ha
  have hb' := (hs_nonneg _).trans hb
  have eq : A * Q * D * V = (A * F * Q) * (F * D * V) := by
    calc
      _ = A * (F * Q * F) * D * V := by rw [hQ]
      _ = _ := by simp only [mul_assoc]
  rw [eq]
  refine (trace_hs _ _).trans ?_
  have h₁ := (hs_mul_right (A*F) Q).trans (mul_le_mul ha hn (norm_nonneg _) ha')
  have h₂ := (hs_mul_right (F*D) V).trans (mul_le_mul hb hv (norm_nonneg _) hb')
  simpa only [mul_one, mul_assoc] using
    mul_le_mul h₁ h₂ (hs_nonneg _) (mul_nonneg ha' zero_le_one)

theorem replace_letters (X Y B : Mat d) (f : Mat d → ℂ) (u : List Bool) (D : ℝ)
    (h : ∀ a b : List Bool, u = a ++ false::b →
      ‖f (letters X B a * X * letters Y B b) - f (letters X B a * Y * letters Y B b)‖ ≤ D) :
    ‖f (letters X B u) - f (letters Y B u)‖ ≤ (u.count false : ℝ) * D := by
  induction u generalizing f with
  | nil => simp [letters]
  | cons c u ih =>
    let Z := if c then B else X
    have ht := ih (fun T => f (Z * T)) (by
      intro a b hab
      simpa only [letters_cons, Z, mul_assoc] using h (c::a) b (by simp [hab]))
    dsimp only [Z] at ht
    cases c
    · simp only [Bool.false_eq_true, ite_false] at ht
      have hh := h [] u rfl
      simp only [show letters X B [] = 1 from rfl, one_mul] at hh
      simp only [letters_cons, Bool.false_eq_true, ite_false, List.count_cons_self,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hh)
    · simpa [List.count_cons] using ht

end
end RefinedBMV.Phase5R3
