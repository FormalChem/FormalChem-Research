module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section

namespace FormalChemResearch.PerdewSunFx.Radial

/-- Low-degree coefficient first. -/
@[expose] def add : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: add as bs

@[expose] def product : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, b => add (b.map (a * ·)) (0 :: product as b)

@[expose] def primitiveAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, c :: cs => c / (k + 1 : ℚ) :: primitiveAux (k+1) cs

@[expose] def primitive (p : List ℚ) := 0 :: primitiveAux 0 p

@[expose] noncomputable def eval (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: as => a + x * eval x as

variable (x : ℝ)

theorem eval_add (p q : List ℚ) : eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b bs => simp [add, eval, ih]; ring

theorem eval_scale (p : List ℚ) (a : ℚ) : eval x (p.map (a * ·)) = a * eval x p := by
  induction p with
  | nil => simp [eval]
  | cons _ _ ih => simp [eval, ih]; ring

theorem eval_product (p q : List ℚ) : eval x (product p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [eval, product]
  | cons a as ih => rw [product, eval_add, eval_scale, eval, ih, eval]; simp; ring

theorem eval_continuous (p : List ℚ) : Continuous (fun y => eval y p) := by
  induction p with
  | nil => simp only [eval]; exact continuous_const
  | cons a as ih => simp only [eval]; exact continuous_const.add (continuous_id.mul ih)

private theorem primitive_aux_sound (p : List ℚ) (k : ℕ) :
    (∫ t in (0 : ℝ)..x, t ^ k * eval t p) = x^(k+1) * eval x (primitiveAux k p) := by
  induction p generalizing k with
  | nil => simp [eval, primitiveAux]
  | cons a as ih =>
    have eq (t : ℝ) : t ^ k * eval t (a :: as) =
        t^k * (a : ℝ) + t^(k+1) * eval t as := by rw [eval, pow_succ]; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
      integral_pow, ih, primitiveAux, eval]
    · simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
        zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
      ring
    · exact ((continuous_id.pow k).mul continuous_const).intervalIntegrable _ _
    · exact ((continuous_id.pow (k+1)).mul (eval_continuous as)).intervalIntegrable _ _

theorem primitive_sound (p : List ℚ) :
    eval x (primitive p) = ∫ t in (0 : ℝ)..x, eval t p := by
  simpa [primitive, eval] using (primitive_aux_sound x p 0).symm

theorem eval_one (p : List ℚ) : eval 1 p = p.sum := by
  induction p with
  | nil => simp [eval]
  | cons _ _ ih => simp [eval, ih]

end FormalChemResearch.PerdewSunFx.Radial
