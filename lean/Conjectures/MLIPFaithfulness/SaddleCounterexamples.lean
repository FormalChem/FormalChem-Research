import Mathlib

/-! Analytic one-dimensional examples. An index-one critical point in
one dimension is a nondegenerate local maximum. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace MLIPFaithfulness.Counterexamples

def quadratic (a x : ℝ) : ℝ := a * x ^ 2 / 2

private theorem quadratic_deriv (a x : ℝ) : HasDerivAt (quadratic a) (a * x) x := by
  unfold quadratic
  convert (((hasDerivAt_id' x).pow 2).const_mul a).div_const 2 using 1
  ring

private theorem quadratic_second (a x : ℝ) : deriv (deriv (quadratic a)) x = a := by
  rw [show deriv (quadratic a) = fun z => a * z from funext fun z => (quadratic_deriv a z).deriv]
  simp

/-- A rational perturbation with amplitude at most t² and width t. -/
def flipped (t x : ℝ) : ℝ := quadratic (-1) x + t ^ 2 * x ^ 2 / (t ^ 2 + x ^ 2)

private theorem flipped_deriv {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (flipped t) (-1 * x + 2 * t ^ 4 * x / (t ^ 2 + x ^ 2) ^ 2) x := by
  have hd : t ^ 2 + x ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' x).pow 2
  unfold flipped
  convert (quadratic_deriv (-1) x).fun_add
    ((h.const_mul (t ^ 2)).fun_div (h.const_add (t ^ 2)) hd) using 1
  simp only [Pi.pow_apply]
  ring

private theorem flipped_second {t : ℝ} (ht : 0 < t) :
    deriv (deriv (flipped t)) 0 = 1 := by
  rw [show deriv (flipped t) = fun x => -1 * x + 2 * t ^ 4 * x / (t ^ 2 + x ^ 2) ^ 2
    from funext fun x => (flipped_deriv ht x).deriv]
  have h := hasDerivAt_id' (0 : ℝ)
  have hd : ((t ^ 2 + (0 : ℝ) ^ 2) ^ 2) ≠ 0 := by positivity
  have eq := ((h.const_mul (-1)).fun_add ((h.const_mul (2 * t ^ 4)).fun_div
    (((h.pow 2).const_add (t ^ 2)).pow 2) hd)).deriv
  simp only [Pi.pow_apply] at eq
  rw [eq]
  norm_num
  field_simp
  ring

/-- A4.1. Global uniform error bounds imply the same bounds on every
finite sample. The critical point changes from a strict maximum to a strict
minimum, even for a real analytic potential. -/
theorem arbitrarily_small_index_flip {D F : ℝ} (hD : 0 < D) (hF : 0 < F) :
    ∃ t > 0, (∀ x, AnalyticAt ℝ (flipped t) x) ∧ ContDiff ℝ ∞ (flipped t) ∧
      (∀ x, |flipped t x - quadratic (-1) x| ≤ D ∧
        |deriv (flipped t) x - deriv (quadratic (-1)) x| ≤ F) ∧
      deriv (quadratic (-1)) 0 = 0 ∧ deriv (flipped t) 0 = 0 ∧
      deriv (deriv (quadratic (-1))) 0 = -1 ∧ deriv (deriv (flipped t)) 0 = 1 ∧
      (∀ x ≠ 0, quadratic (-1) x < quadratic (-1) 0) ∧
      (∀ x ≠ 0, |x| < t → flipped t 0 < flipped t x) := by
  let t := min F (Real.sqrt D)
  have ht : 0 < t := by unfold t; positivity
  have hs : t ^ 2 ≤ D := (sq_le_sq₀ ht.le (Real.sqrt_nonneg D)).mpr
    (min_le_right _ _) |>.trans (Real.sq_sqrt hD.le).le
  have analytic (x : ℝ) : AnalyticAt ℝ (flipped t) x := by
    have hd : t ^ 2 + x ^ 2 ≠ 0 := by positivity
    unfold flipped quadratic
    fun_prop (disch := positivity)
  refine ⟨t, ht, analytic, contDiff_iff_contDiffAt.mpr fun x => (analytic x).contDiffAt,
    ?_, ?_, ?_, quadratic_second _ _, flipped_second ht, ?_, ?_⟩
  · intro x
    constructor
    · rw [flipped, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      apply le_trans _ hs
      rw [div_le_iff₀ (by positivity : 0 < t ^ 2 + x ^ 2)]
      nlinarith [show 0 ≤ t ^ 2 * t ^ 2 by positivity]
    · rw [(flipped_deriv ht x).deriv, (quadratic_deriv (-1) x).deriv, add_sub_cancel_left,
        abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * t ^ 4),
        abs_of_pos (by positivity : 0 < (t ^ 2 + x ^ 2) ^ 2)]
      apply le_trans _ (show t ≤ F from min_le_left _ _)
      rw [div_le_iff₀ (by positivity : 0 < (t ^ 2 + x ^ 2) ^ 2)]
      have am : 2 * t * |x| ≤ t ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (t - |x|), sq_abs x]
      calc
        _ = t * (t ^ 2 * (2 * t * |x|)) := by ring
        _ ≤ t * ((t ^ 2 + x ^ 2) * (t ^ 2 + x ^ 2)) := by
          gcongr
          exact le_add_of_nonneg_right (sq_nonneg _)
        _ = _ := by ring
  · simp [(quadratic_deriv _ _).deriv]
  · simp [(flipped_deriv ht _).deriv]
  · intro x hx
    simp only [quadratic]
    nlinarith [sq_pos_of_ne_zero hx]
  · intro x hx hx'
    have hsq : x ^ 2 < t ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    simp only [flipped, quadratic, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero]
    have hd : 0 < t ^ 2 + x ^ 2 := by positivity
    field_simp
    nlinarith [mul_pos (sq_pos_of_ne_zero hx) (sub_pos.mpr hsq)]

/-- A4.2. At exactly the gap, the perturbed quadratic is flat everywhere. -/
theorem hessian_threshold {γ : ℝ} (hg : 0 < γ) :
    deriv (quadratic (-γ)) 0 = 0 ∧ deriv (deriv (quadratic (-γ))) 0 < 0 ∧
    ∀ x, |deriv (deriv (quadratic 0)) x - deriv (deriv (quadratic (-γ))) x| = γ ∧
      deriv (quadratic 0) x = 0 ∧ deriv (deriv (quadratic 0)) x = 0 := by
  simp [quadratic_second, (quadratic_deriv _ _).deriv, abs_of_pos hg, hg]

/-- The last parameter is the slope of the added linear potential.
Its contribution to the physical force is the negative of that slope. -/
def cubic (γ L b x : ℝ) : ℝ := quadratic (-γ) x + L * x ^ 3 / 6 + b * x

private theorem cubic_deriv (γ L b x : ℝ) :
    deriv (cubic γ L b) x = -γ * x + L * x ^ 2 / 2 + b := by
  apply HasDerivAt.deriv
  unfold cubic
  have h := hasDerivAt_id' x
  convert ((quadratic_deriv (-γ) x).fun_add
    (((h.pow 3).const_mul L).div_const 6)).fun_add (h.const_mul b) using 1
  ring

private theorem cubic_second (γ L b x : ℝ) :
    deriv (deriv (cubic γ L b)) x = -γ + L * x := by
  rw [show deriv (cubic γ L b) = _ from funext (cubic_deriv γ L b)]
  apply HasDerivAt.deriv
  have h := hasDerivAt_id' x
  convert ((h.const_mul (-γ)).fun_add
    (((h.pow 2).const_mul L).div_const 2)).add_const b using 1
  ring

private theorem cubic_square (γ L b x : ℝ) :
    2 * L * deriv (cubic γ L b) x = (L * x - γ) ^ 2 - (γ ^ 2 - 2 * L * b) := by
  rw [cubic_deriv]
  ring

/-- A4.3. Exact existence threshold, including the double root at equality.
In particular a *negative* added slope always leaves a critical point. -/
theorem cubic_critical_iff (γ b : ℝ) {L : ℝ} (hL : 0 < L) :
    (∃ x, deriv (cubic γ L b) x = 0) ↔ b ≤ γ ^ 2 / (2 * L) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * L)]
  constructor
  · rintro ⟨x, hx⟩
    have eq := cubic_square γ L b x
    rw [hx] at eq
    nlinarith [sq_nonneg (L * x - γ)]
  · intro hb
    let x := (γ + Real.sqrt (γ ^ 2 - 2 * L * b)) / L
    have eq : L * x - γ = Real.sqrt (γ ^ 2 - 2 * L * b) := by
      unfold x
      field_simp
      ring
    refine ⟨x, (mul_eq_zero.mp ?_).resolve_left (by positivity : 2 * L ≠ 0)⟩
    rw [cubic_square, eq, Real.sq_sqrt (by linarith), sub_self]

theorem cubic_at_threshold (γ : ℝ) {L : ℝ} (hL : 0 < L) :
    (∀ x, deriv (cubic γ L (γ ^ 2 / (2 * L))) x = 0 ↔ x = γ / L) ∧
    deriv (deriv (cubic γ L (γ ^ 2 / (2 * L)))) (γ / L) = 0 := by
  constructor
  · intro x
    have eq := cubic_square γ L (γ ^ 2 / (2 * L)) x
    rw [mul_div_cancel₀ _ (by positivity : 2 * L ≠ 0), sub_self, sub_zero] at eq
    rw [← mul_eq_zero_iff_left (by positivity : 2 * L ≠ 0), eq, sq_eq_zero_iff,
      sub_eq_zero, eq_div_iff hL.ne', mul_comm L]
  · rw [cubic_second, mul_div_cancel₀ _ hL.ne', neg_add_cancel]

theorem force_threshold {γ L F : ℝ} (hg : 0 < γ) (hL : 0 < L)
    (hf : γ ^ 2 / (2 * L) < F) :
    deriv (cubic γ L 0) 0 = 0 ∧ deriv (deriv (cubic γ L 0)) 0 = -γ ∧
    (∀ x y, |deriv (deriv (cubic γ L 0)) x - deriv (deriv (cubic γ L 0)) y| =
      L * |x - y|) ∧
    (∀ x, |deriv (cubic γ L F) x - deriv (cubic γ L 0) x| = F ∧
      deriv (deriv (cubic γ L F)) x = deriv (deriv (cubic γ L 0)) x ∧
      0 < deriv (cubic γ L F) x) ∧
    (∃ x, deriv (cubic γ L (-F)) x = 0) := by
  have hF : 0 < F := lt_trans (by positivity) hf
  refine ⟨by simp [cubic_deriv], by simp [cubic_second], ?_, ?_,
    (cubic_critical_iff _ _ hL).mpr (le_trans (by linarith : -F ≤ 0) (by positivity))⟩
  · intro x y
    rw [cubic_second, cubic_second, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hL]
  · intro x
    refine ⟨by simp [cubic_deriv, abs_of_pos hF], by rw [cubic_second, cubic_second], ?_⟩
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * L)).mp hf
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2 * L)
    rw [cubic_square]
    nlinarith [sq_nonneg (L * x - γ)]

/-- The reference barrier joins the stationary points 1 and 0. -/
def scaled (a : ℝ) := cubic a (2 * a) 0

def barrier (f : ℝ → ℝ) : ℝ := f 0 - f 1

private theorem scaled_data (a : ℝ) :
    deriv (scaled a) 0 = 0 ∧ deriv (scaled a) 1 = 0 ∧
    deriv (deriv (scaled a)) 0 = -a ∧ deriv (deriv (scaled a)) 1 = a ∧
    barrier (scaled a) = a / 6 := by
  simp only [scaled, cubic_deriv, cubic_second, barrier]
  unfold cubic quadratic
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- A4.4. Both endpoints keep their critical type. The absolute errors
converge uniformly to zero, while the relative barrier error stays at one. -/
theorem relative_barrier_error :
    TendstoUniformlyOn (fun a x => scaled (2 * a) x - scaled a x)
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) ∧
    TendstoUniformlyOn (fun a x => deriv (scaled (2 * a)) x - deriv (scaled a) x)
      (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) ∧
    ∀ a : ℝ, 0 < a →
      (∀ x, scaled (2 * a) x = 2 * scaled a x) ∧
      (∀ b ∈ ({a, 2 * a} : Set ℝ), deriv (scaled b) 0 = 0 ∧ deriv (scaled b) 1 = 0 ∧
        deriv (deriv (scaled b)) 0 < 0 ∧ 0 < deriv (deriv (scaled b)) 1) ∧
      barrier (scaled a) = a / 6 ∧
      |barrier (scaled (2 * a)) - barrier (scaled a)| / |barrier (scaled a)| = 1 := by
  have uniform {f : ℝ → ℝ → ℝ} (bound : ∀ a > 0, ∀ x ∈ Icc (0 : ℝ) 1, |f a x| ≤ a) :
      TendstoUniformlyOn f (fun _ => 0) (𝓝[>] (0 : ℝ)) (Icc 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with a ha hae
    intro x hx
    rw [dist_comm, Real.dist_eq, sub_zero]
    exact (bound a ha x hx).trans_lt hae
  refine ⟨uniform ?_, uniform ?_, ?_⟩
  · intro a ha x hx
    have hx0 := hx.1
    have hx1 := hx.2
    rw [show scaled (2 * a) x - scaled a x = -(a * x ^ 2 * (1 / 2 - x / 3)) by
      unfold scaled cubic quadratic; ring, abs_neg, abs_of_nonneg
        (mul_nonneg (by positivity) (by linarith))]
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (mul_le_of_le_one_right ha.le (by nlinarith))
  · intro a ha x hx
    have hx0 := hx.1
    have hx1 := hx.2
    rw [show deriv (scaled (2 * a)) x - deriv (scaled a) x = -(a * x * (1 - x)) by
      simp only [scaled, cubic_deriv]; ring, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (mul_le_of_le_one_right ha.le hx1)
  · intro a ha
    refine ⟨?_, ?_, (scaled_data a).2.2.2.2, ?_⟩
    · intro x
      unfold scaled cubic quadratic
      ring
    · intro b hb
      obtain ⟨h0, h1, h2, h3, _⟩ := scaled_data b
      have hp : 0 < b := by
        simp only [mem_insert_iff, mem_singleton_iff] at hb
        rcases hb with rfl | rfl <;> positivity
      exact ⟨h0, h1, h2.trans_lt (neg_neg_of_pos hp), h3.symm ▸ hp⟩
    · rw [(scaled_data (2 * a)).2.2.2.2, (scaled_data a).2.2.2.2,
        show 2 * a / 6 - a / 6 = a / 6 by ring, div_self (by positivity)]

end MLIPFaithfulness.Counterexamples
