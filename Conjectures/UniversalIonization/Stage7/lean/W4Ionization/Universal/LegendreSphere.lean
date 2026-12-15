import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.SphereProjection
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.AngularMoments
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.ThreeChannelEnergy

namespace W4Ionization.Universal

open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal

/-- Standard Legendre polynomial P_l(t) obtained from Mathlib's shiftedLegendre on [0, 1]. -/
noncomputable def legendrePoly (l : ℕ) : ℝ[X] :=
  ((shiftedLegendre l).map (Int.castRingHom ℝ)).comp ((C (1/2 : ℝ)) * (1 - X))

noncomputable def legendre (l : ℕ) (t : ℝ) : ℝ :=
  (legendrePoly l).eval t

theorem legendre_eq_polar (l : ℕ) (t : ℝ) :
    legendre l t = polarLegendre l ((1 - t) / 2) := by
  unfold legendre legendrePoly polarLegendre
  rw [eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_map, aeval_def]
  congr 1
  ring

theorem legendre_polar (l : ℕ) (x : ℝ) :
    legendre l (1 - 2 * x) = polarLegendre l x := by
  rw [legendre_eq_polar]
  congr 1
  ring

theorem legendre_zero (t : ℝ) : legendre 0 t = 1 := by
  rw [legendre_eq_polar, polarLegendre, shiftedLegendre]
  simp

theorem legendre_one (t : ℝ) : legendre 1 t = t := by
  rw [legendre_eq_polar, polarLegendre, shiftedLegendre]
  simp [Finset.sum_range_succ]
  ring

theorem legendre_two (t : ℝ) : legendre 2 t = (3 * t^2 - 1) / 2 := by
  rw [legendre_eq_polar, polarLegendre, shiftedLegendre]
  simp [Finset.sum_range_succ, Nat.choose, aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
  ring

theorem legendre_eval_one (l : ℕ) : legendre l 1 = 1 := by
  rw [legendre_eq_polar, polarLegendre, sub_self, zero_div, aeval_def, eval₂_at_zero]
  simp [coeff_shiftedLegendre]

private theorem linear_natDegree {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b : ℝ[X]).natDegree = 1 := by
  have h1 : (C a * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X a ha
  have h2 : (C b : ℝ[X]).natDegree < (C a * X : ℝ[X]).natDegree := by simp [h1]
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

private theorem linear_leadingCoeff {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b : ℝ[X]).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, linear_natDegree ha]
  simp

theorem natDegree_legendrePoly (l : ℕ) : (legendrePoly l).natDegree = l := by
  unfold legendrePoly
  have hmap : ((shiftedLegendre l).map (Int.castRingHom ℝ)).natDegree = l := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre]
  have hlin : ((C (1/2 : ℝ)) * (1 - X : ℝ[X])).natDegree = 1 := by
    rw [show (C (1/2 : ℝ)) * (1 - X : ℝ[X]) = C (-1/2 : ℝ) * X + C (1/2 : ℝ) by
      rw [show (-1/2 : ℝ) = -(1/2) by norm_num, map_neg]; ring]
    exact linear_natDegree (by norm_num)
  rw [natDegree_comp, hmap, hlin, mul_one]

theorem leadingCoeff_legendrePoly_ne_zero (l : ℕ) :
    (legendrePoly l).coeff l ≠ 0 := by
  have hlc : (legendrePoly l).leadingCoeff = (legendrePoly l).coeff l := by
    rw [Polynomial.leadingCoeff, natDegree_legendrePoly l]
  intro h0
  rw [← hlc] at h0
  have hp0 : legendrePoly l = 0 := leadingCoeff_eq_zero.mp h0
  have h1 := legendre_eval_one l
  simp [legendre, hp0] at h1

private theorem sphereLaw_coord_mem_Icc : ∀ᵐ x ∂sphereLaw, x 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  filter_upwards [sphereLaw_unit] with x hx
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_three] at h
  have hsq : (x 2)^2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact abs_le.mp (by nlinarith [sq_abs (x 2), abs_nonneg (x 2)])

private theorem sphereLaw_integrable_of_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun x : Position => f (x 2)) sphereLaw := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const (μ := sphereLaw) M).mono' ?_ ?_
  · exact (hf.comp ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _))).aestronglyMeasurable
  · filter_upwards [sphereLaw_coord_mem_Icc] with x hx
    exact hM (x 2) hx

theorem sphereLaw_eval_poly (p : ℝ[X]) :
    ∫ x, p.eval (x 2) ∂sphereLaw = (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]
    rw [integral_add (sphereLaw_integrable_of_continuous _ p.continuous)
        (sphereLaw_integrable_of_continuous _ q.continuous),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _),
      mul_add, hp, hq]
  | monomial n a =>
    simp_rw [eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1/2:ℝ) a,
      mul_assoc]
    congr 1
    rw [integral_pow]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [sphereLaw_even_moment k]
      have hodd : (-1 : ℝ)^(2*k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [one_pow, hodd]
      push_cast
      field_simp
      ring
    · rw [sphereLaw_odd_moment k]
      have heven : (-1 : ℝ)^(2*k + 1 + 1) = 1 := by
        rw [show 2*k + 1 + 1 = 2*(k+1) by omega, pow_mul]; norm_num
      rw [one_pow, heven]
      ring

theorem sphereLaw_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f (x 2) ∂sphereLaw = (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, f t := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn (ε / 2)
    (by linarith)
  have h1 : |∫ x, f (x 2) ∂sphereLaw - ∫ x, p.eval (x 2) ∂sphereLaw| ≤ ε / 2 := by
    rw [← integral_sub (sphereLaw_integrable_of_continuous f hf)
      (sphereLaw_integrable_of_continuous _ p.continuous)]
    have hsub_int : Integrable (fun x : Position => f (x 2) - p.eval (x 2)) sphereLaw :=
      (sphereLaw_integrable_of_continuous f hf).sub (sphereLaw_integrable_of_continuous _ p.continuous)
    calc
      |∫ x, (f (x 2) - p.eval (x 2)) ∂sphereLaw|
        ≤ ∫ x, |f (x 2) - p.eval (x 2)| ∂sphereLaw := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Position, (ε / 2) ∂sphereLaw := by
        apply integral_mono_ae hsub_int.abs (integrable_const _)
        filter_upwards [sphereLaw_coord_mem_Icc] with x hx
        rw [abs_sub_comm]
        exact (hp (x 2) hx).le
      _ = ε / 2 := by simp
  have h2 : |((1/2 : ℝ) * ∫ t in (-1:ℝ)..1, f t) - ((1/2 : ℝ) * ∫ t in (-1:ℝ)..1, p.eval t)| ≤ ε / 2 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (p.continuous.intervalIntegrable _ _),
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have hb : |∫ t in (-1:ℝ)..1, (f t - p.eval t)| ≤ (ε / 2) * |1 - (-1 : ℝ)| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hp t ⟨ht.1.le, ht.2⟩).le
    have : |1 - (-1 : ℝ)| = 2 := by norm_num
    rw [this] at hb
    linarith
  rw [Real.dist_eq]
  have hp_eq := sphereLaw_eval_poly p
  have htri := abs_sub_le (∫ x, f (x 2) ∂sphereLaw) (∫ x, p.eval (x 2) ∂sphereLaw)
    ((1/2 : ℝ) * ∫ t in (-1:ℝ)..1, f t)
  rw [abs_sub_comm (∫ x, p.eval (x 2) ∂sphereLaw) _, hp_eq] at htri
  rw [hp_eq] at h1
  linarith

private theorem interval_to_unit (f : ℝ → ℝ) :
    (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, f t = ∫ x in (0:ℝ)..1, f (1 - 2 * x) := by
  have h := intervalIntegral.integral_comp_sub_mul (a := (0:ℝ)) (b := 1) f (by norm_num : (2:ℝ) ≠ 0) 1
  simp only [mul_zero, sub_zero, mul_one, show (1:ℝ) - 2 = -1 by norm_num, smul_eq_mul] at h
  rw [h]
  ring

theorem legendre_orthog_lt (l : ℕ) (q : ℝ[X]) (hq : q.natDegree < l) :
    ∫ t in (-1:ℝ)..1, q.eval t * legendre l t = 0 := by
  suffices H : ∀ k < l, ∫ x in (0:ℝ)..1, x^k * polarLegendre l x = 0 by
    have hsub : (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, q.eval t * legendre l t =
        ∫ x in (0:ℝ)..1, (q.comp (1 - C 2 * X)).eval x * polarLegendre l x := by
      rw [interval_to_unit]
      apply intervalIntegral.integral_congr
      intro x _
      simp [legendre_polar, eval_comp]
    have hdeg : (q.comp (1 - C 2 * X)).natDegree < l := by
      have h1 : (1 - C (2:ℝ) * X).natDegree = 1 := by
        rw [show (1 - C (2:ℝ) * X : ℝ[X]) = C (-2:ℝ) * X + C 1 by
          rw [map_neg, map_one]; ring]
        exact linear_natDegree (by norm_num)
      calc (q.comp (1 - C 2 * X)).natDegree
          ≤ q.natDegree * (1 - C (2:ℝ) * X).natDegree := natDegree_comp_le
        _ = q.natDegree := by rw [h1, mul_one]
        _ < l := hq
    have hzero : ∫ x in (0:ℝ)..1, (q.comp (1 - C 2 * X)).eval x * polarLegendre l x = 0 := by
      let r := q.comp (1 - C 2 * X)
      change ∫ x in (0:ℝ)..1, r.eval x * polarLegendre l x = 0
      have hexp (x : ℝ) : r.eval x * polarLegendre l x =
          ∑ k ∈ Finset.range l, r.coeff k * (x^k * polarLegendre l x) := by
        rw [eval_eq_sum_range' hdeg, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro k hk
        rw [intervalIntegral.integral_const_mul, H k (Finset.mem_range.mp hk), mul_zero]
      · intro k _
        have hcont : Continuous (fun x : ℝ => r.coeff k * (x^k * polarLegendre l x)) := by
          have hp_eq : ∀ x : ℝ, polarLegendre l x =
              ((shiftedLegendre l).map (Int.castRingHom ℝ)).eval x := by
            intro x; simp [polarLegendre, aeval_def, eval_map]
          simp_rw [hp_eq]
          exact continuous_const.mul ((continuous_pow k).mul
            ((shiftedLegendre l).map (Int.castRingHom ℝ)).continuous)
        exact hcont.intervalIntegrable _ _
    linarith
  intro k hk
  have pm := polar_legendre_moment k l
  rw [ite_eq_right (not_le.mpr hk)] at pm
  have hfac : ∫ x in (0:ℝ)..1, ((k:ℝ) + 1) * x^k * polarLegendre l x =
      ((k:ℝ) + 1) * ∫ x in (0:ℝ)..1, x^k * polarLegendre l x := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hfac] at pm
  exact (mul_eq_zero.mp pm).resolve_left (by positivity)

theorem legendre_sq_integral (l : ℕ) :
    (1/2 : ℝ) * ∫ t in (-1:ℝ)..1, (legendre l t)^2 = 1 / (2 * (l:ℝ) + 1) := by
  rw [interval_to_unit]
  simp_rw [legendre_polar, sq]
  let p : ℝ[X] := (shiftedLegendre l).map (Int.castRingHom ℝ)
  have hp_eval (x : ℝ) : p.eval x = polarLegendre l x := by
    simp [p, polarLegendre, aeval_def, eval_map]
  have hp_deg : p.natDegree = l := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre]
  have hp_coeff : p.coeff l = (-1 : ℝ)^l * ((l + l).choose l : ℝ) := by
    simp [p, coeff_shiftedLegendre]
  have hsplit (x : ℝ) : polarLegendre l x * polarLegendre l x =
      p.coeff l * (x^l * polarLegendre l x) +
        (∑ k ∈ Finset.range l, p.coeff k * (x^k * polarLegendre l x)) := by
    rw [← hp_eval x, eval_eq_sum_range, hp_deg, Finset.sum_range_succ, add_comm, add_mul,
      Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _; ring
  simp_rw [hsplit]
  have hint_k (k : ℕ) : IntervalIntegrable (fun x : ℝ => p.coeff k * (x^k * polarLegendre l x))
      volume 0 1 := by
    have : Continuous (fun x : ℝ => p.coeff k * (x^k * polarLegendre l x)) := by
      simp_rw [← hp_eval]; fun_prop
    exact this.intervalIntegrable _ _
  have hint_sum : IntervalIntegrable
      (fun x : ℝ => ∑ k ∈ Finset.range l, p.coeff k * (x^k * polarLegendre l x)) volume 0 1 := by
    have hfun : (fun x : ℝ => ∑ k ∈ Finset.range l, p.coeff k * (x^k * polarLegendre l x)) =
        ∑ k ∈ Finset.range l, (fun x : ℝ => p.coeff k * (x^k * polarLegendre l x)) := by
      ext x; simp
    rw [hfun]
    exact IntervalIntegrable.sum (Finset.range l) (fun k _ => hint_k k)
  rw [intervalIntegral.integral_add (hint_k l) hint_sum,
    intervalIntegral.integral_finsetSum (fun k _ => hint_k k)]
  have htail : ∑ k ∈ Finset.range l, ∫ x in (0:ℝ)..1, p.coeff k * (x^k * polarLegendre l x) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [intervalIntegral.integral_const_mul]
    have pm := polar_legendre_moment k l
    rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hk))] at pm
    have hfac : ((k:ℝ) + 1) * ∫ x in (0:ℝ)..1, x^k * polarLegendre l x = 0 := by
      simpa only [← intervalIntegral.integral_const_mul, ← mul_assoc] using pm
    rw [(mul_eq_zero.mp hfac).resolve_left (by positivity), mul_zero]
  rw [htail, add_zero, intervalIntegral.integral_const_mul]
  have pm := polar_legendre_moment l l
  rw [ite_eq_left le_rfl] at pm
  have hfac : ((l:ℝ) + 1) * ∫ x in (0:ℝ)..1, x^l * polarLegendre l x =
      (-1:ℝ)^l * (l.factorial:ℝ) * (l+1).factorial / ((l-l).factorial * (l+l+1).factorial) := by
    simpa only [← intervalIntegral.integral_const_mul, ← mul_assoc] using pm
  have hl_int : ∫ x in (0:ℝ)..1, x^l * polarLegendre l x =
      (-1:ℝ)^l * (l.factorial:ℝ)^2 / ((2*l + 1).factorial : ℝ) := by
    apply mul_left_cancel₀ (by positivity : (l:ℝ) + 1 ≠ 0)
    rw [hfac, Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ l, show l + l + 1 = 2*l + 1 by omega]
    push_cast
    ring
  rw [hp_coeff, hl_int]
  have hchoose : ((l + l).choose l : ℝ) * (l.factorial : ℝ)^2 = ((2 * l).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l by omega)
    rw [show 2 * l - l = l by omega] at h
    have h' : ((2 * l).choose l : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) = ((2 * l).factorial : ℝ) := by
      exact_mod_cast h
    rw [show l + l = 2 * l by omega]
    linarith [show ((2 * l).choose l : ℝ) * (l.factorial : ℝ)^2 =
      ((2 * l).choose l : ℝ) * (l.factorial : ℝ) * (l.factorial : ℝ) by ring]
  have hsign : ((-1 : ℝ)^l)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hfact : ((2 * l + 1).factorial : ℝ) = (2 * (l:ℝ) + 1) * ((2 * l).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfact]
  have hpos1 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  have hpos2 : (2 * (l:ℝ) + 1) ≠ 0 := by positivity
  field_simp
  rw [hsign, one_mul]
  exact hchoose

/-- Rotation around the 2-axis in ℝ³. -/
noncomputable def rot2 (θ : ℝ) : Position ≃ₗᵢ[ℝ] Position where
  toFun x := WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  invFun x := WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1,
    -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · change Real.cos θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
        Real.sin θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
      linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
    · change -Real.sin θ * (Real.cos θ * x 0 - Real.sin θ * x 1) +
        Real.cos θ * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
      linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
    · rfl
  right_inv x := by
    ext i
    fin_cases i
    · change Real.cos θ * (Real.cos θ * x 0 + Real.sin θ * x 1) -
        Real.sin θ * (-Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
      linear_combination (x 0) * Real.cos_sq_add_sin_sq θ
    · change Real.sin θ * (Real.cos θ * x 0 + Real.sin θ * x 1) +
        Real.cos θ * (-Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
      linear_combination (x 1) * Real.cos_sq_add_sin_sq θ
    · rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    change (Real.cos θ * x 0 - Real.sin θ * x 1)^2 +
      (Real.sin θ * x 0 + Real.cos θ * x 1)^2 + (x 2)^2 = (x 0)^2 + (x 1)^2 + (x 2)^2
    linear_combination ((x 0)^2 + (x 1)^2) * Real.cos_sq_add_sin_sq θ

private theorem rot2_apply (θ : ℝ) (x : Position) :
    rot2 θ x = WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
      Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := rfl

private theorem rot2_symm_apply (θ : ℝ) (x : Position) :
    (rot2 θ).symm x = WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1,
      -Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := rfl

private theorem azimuthal_monomial_avg (a b : ℕ) (u v : ℝ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0:ℝ)..(2 * Real.pi),
      (u * Real.cos θ - v * Real.sin θ)^a * (u * Real.sin θ + v * Real.cos θ)^b =
    if Even (a + b) then
      ((1 / (2 * Real.pi)) * ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b) *
        (u^2 + v^2)^((a + b) / 2)
    else 0 := by
  by_cases huv : u = 0 ∧ v = 0
  · rcases huv with ⟨rfl, rfl⟩
    by_cases hab : a + b = 0
    · rcases Nat.add_eq_zero_iff.mp hab with ⟨rfl, rfl⟩
      simp
    · have ha_or_b : a ≠ 0 ∨ b ≠ 0 := by omega
      have h0 : ∀ θ : ℝ, (0 * Real.cos θ - 0 * Real.sin θ)^a *
          (0 * Real.sin θ + 0 * Real.cos θ)^b = 0 := by
        intro θ
        rcases ha_or_b with ha | hb
        · simp [zero_pow ha]
        · simp [zero_pow hb]
      simp_rw [h0]
      simp only [intervalIntegral.integral_zero, mul_zero]
      split_ifs with he
      · rcases he with ⟨k, hk⟩
        have hkpos : (a + b) / 2 ≠ 0 := by omega
        simp [zero_pow hkpos]
      · rfl
  · let r := Real.sqrt (u^2 + v^2)
    have hr2 : r^2 = u^2 + v^2 := Real.sq_sqrt (by positivity)
    let z : ℂ := ⟨u, v⟩
    have hznorm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [z, r, sq]
    let α := Complex.arg z
    have hu_eq : u = r * Real.cos α := by
      have := Complex.norm_mul_cos_arg z
      simp only [z, hznorm] at this
      exact this.symm
    have hv_eq : v = r * Real.sin α := by
      have := Complex.norm_mul_sin_arg z
      simp only [z, hznorm] at this
      exact this.symm
    have hrot (θ : ℝ) :
        (u * Real.cos θ - v * Real.sin θ)^a * (u * Real.sin θ + v * Real.cos θ)^b =
        r^(a + b) * ((Real.cos (θ + α))^a * (Real.sin (θ + α))^b) := by
      rw [hu_eq, hv_eq, Real.cos_add, Real.sin_add]
      have h1 : r * Real.cos α * Real.cos θ - r * Real.sin α * Real.sin θ =
          r * (Real.cos θ * Real.cos α - Real.sin θ * Real.sin α) := by ring
      have h2 : r * Real.cos α * Real.sin θ + r * Real.sin α * Real.cos θ =
          r * (Real.sin θ * Real.cos α + Real.cos θ * Real.sin α) := by ring
      rw [h1, h2, mul_pow, mul_pow, pow_add]
      ring
    simp_rw [hrot, intervalIntegral.integral_const_mul]
    have hper : Function.Periodic (fun θ : ℝ => (Real.cos θ)^a * (Real.sin θ)^b) (2 * Real.pi) := by
      intro θ
      simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift : ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos (θ + α))^a * (Real.sin (θ + α))^b =
        ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b := by
      rw [intervalIntegral.integral_comp_add_right (fun θ => (Real.cos θ)^a * (Real.sin θ)^b) α]
      simpa [zero_add, add_comm] using hper.intervalIntegral_add_eq α 0
    rw [hshift]
    split_ifs with he
    · rcases he with ⟨k, hk⟩
      have hpow : r^(a + b) = (u^2 + v^2)^((a + b) / 2) := by
        rw [show a + b = 2 * k by omega, show (2 * k) / 2 = k by omega, pow_mul, hr2]
      rw [hpow]
      ring
    · have hodd : Odd (a + b) := Nat.not_even_iff_odd.mp he
      have hneg : ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b =
          -(∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b) := by
        have h1 : ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b =
            ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos (θ + Real.pi))^a * (Real.sin (θ + Real.pi))^b := by
          rw [intervalIntegral.integral_comp_add_right (fun θ => (Real.cos θ)^a * (Real.sin θ)^b) Real.pi]
          simpa [zero_add, add_comm] using (hper.intervalIntegral_add_eq Real.pi 0).symm
        have hpt (θ : ℝ) : (Real.cos (θ + Real.pi))^a * (Real.sin (θ + Real.pi))^b =
            -((Real.cos θ)^a * (Real.sin θ)^b) := by
          rw [Real.cos_add_pi, Real.sin_add_pi, neg_eq_neg_one_mul (Real.cos θ),
            neg_eq_neg_one_mul (Real.sin θ), mul_pow, mul_pow]
          have hs : (-1 : ℝ)^a * (-1 : ℝ)^b = -1 := by
            rw [← pow_add]
            exact hodd.neg_one_pow
          calc ((-1:ℝ)^a * Real.cos θ ^ a) * ((-1:ℝ)^b * Real.sin θ ^ b)
              = ((-1:ℝ)^a * (-1:ℝ)^b) * (Real.cos θ ^ a * Real.sin θ ^ b) := by ring
            _ = _ := by rw [hs]; ring
        conv_lhs => rw [h1]
        simp_rw [hpt, intervalIntegral.integral_neg]
      have hzero : ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b = 0 := by linarith
      rw [hzero, mul_zero, mul_zero]

private theorem sphereLaw_azimuthal_poly (g : ℝ → ℝ) (hg : Continuous g) (a b : ℕ) :
    ∫ x, g (x 2) * (x 0)^a * (x 1)^b ∂sphereLaw =
    if Even (a + b) then
      ((1 / (2 * Real.pi)) * ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b) *
        ∫ x, g (x 2) * (1 - (x 2)^2)^((a + b) / 2) ∂sphereLaw
    else 0 := by
  let F (θ : ℝ) (x : Position) : ℝ :=
    g (x 2) * (Real.cos θ * x 0 - Real.sin θ * x 1)^a * (Real.sin θ * x 0 + Real.cos θ * x 1)^b
  have hinv (θ : ℝ) : ∫ x, F θ x ∂sphereLaw = ∫ x, g (x 2) * (x 0)^a * (x 1)^b ∂sphereLaw := by
    have hm := sphereLaw_isometry (rot2 θ)
    have hcont : Continuous (fun y : Position => g (y 2) * (y 0)^a * (y 1)^b) := by
      have c0 : Continuous (fun y : Position => y 0) :=
        (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
      have c1 : Continuous (fun y : Position => y 1) :=
        (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
      have c2 : Continuous (fun y : Position => y 2) :=
        (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
      exact ((hg.comp c2).mul (c0.pow a)).mul (c1.pow b)
    have heq : (∫ y, g (y 2) * (y 0)^a * (y 1)^b ∂(sphereLaw.map (rot2 θ))) =
        ∫ x, F θ x ∂sphereLaw := by
      rw [integral_map (rot2 θ).continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
      rfl
    rw [← heq, hm]
  have havg : ∫ x, g (x 2) * (x 0)^a * (x 1)^b ∂sphereLaw =
      (1 / (2 * Real.pi)) * ∫ θ in (0:ℝ)..(2 * Real.pi), ∫ x, F θ x ∂sphereLaw := by
    simp_rw [hinv, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  rw [havg]
  have hprod_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi))).prod sphereLaw) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
    let C : ℝ := |M| * (2:ℝ)^(a + b)
    have hcontF : Continuous (Function.uncurry F) := by
      have cθ : Continuous (fun p : ℝ × Position => p.1) := continuous_fst
      have cx : Continuous (fun p : ℝ × Position => p.2) := continuous_snd
      have c0 : Continuous (fun p : ℝ × Position => p.2 0) :=
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp cx
      have c1 : Continuous (fun p : ℝ × Position => p.2 1) :=
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp cx
      have c2 : Continuous (fun p : ℝ × Position => p.2 2) :=
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp cx
      exact ((hg.comp c2).mul ((((Real.continuous_cos.comp cθ).mul c0).sub
          ((Real.continuous_sin.comp cθ).mul c1)).pow a)).mul
        (((((Real.continuous_sin.comp cθ).mul c0).add
          ((Real.continuous_cos.comp cθ).mul c1)).pow b))
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const C).mono' hcontF.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂((volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi))).prod sphereLaw),
        ‖p.2‖ = 1 :=
      Measure.quasiMeasurePreserving_snd.ae sphereLaw_unit
    filter_upwards [hae] with ⟨θ, x⟩ hx
    have hsq := EuclideanSpace.real_norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_three] at hsq
    have hx0 : |x 0| ≤ 1 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hx1 : |x 1| ≤ 1 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1), sq_nonneg (x 0), sq_nonneg (x 2)]
    have hx2 : x 2 ∈ Set.Icc (-1:ℝ) 1 :=
      abs_le.mp (by nlinarith [sq_abs (x 2), abs_nonneg (x 2), sq_nonneg (x 0), sq_nonneg (x 1)])
    have hg_le : |g (x 2)| ≤ |M| := (hM (x 2) hx2).trans (le_abs_self M)
    have h1 : |Real.cos θ * x 0 - Real.sin θ * x 1| ≤ 2 := by
      calc |Real.cos θ * x 0 - Real.sin θ * x 1|
          ≤ |Real.cos θ * x 0| + |Real.sin θ * x 1| := abs_sub _ _
        _ = |Real.cos θ| * |x 0| + |Real.sin θ| * |x 1| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := add_le_add
            (mul_le_mul (Real.abs_cos_le_one θ) hx0 (abs_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_sin_le_one θ) hx1 (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have h2 : |Real.sin θ * x 0 + Real.cos θ * x 1| ≤ 2 := by
      calc |Real.sin θ * x 0 + Real.cos θ * x 1|
          ≤ |Real.sin θ * x 0| + |Real.cos θ * x 1| := abs_add_le _ _
        _ = |Real.sin θ| * |x 0| + |Real.cos θ| * |x 1| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := add_le_add
            (mul_le_mul (Real.abs_sin_le_one θ) hx0 (abs_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_cos_le_one θ) hx1 (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
    dsimp [F, C]
    rw [abs_mul, abs_mul, abs_pow, abs_pow, pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hg_le (pow_le_pow_left₀ (abs_nonneg _) h1 a) (by positivity) (abs_nonneg M))
      (pow_le_pow_left₀ (abs_nonneg _) h2 b) (by positivity) (by positivity)
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  have hae_eval : ∀ᵐ x ∂sphereLaw,
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioc (0:ℝ) (2 * Real.pi), F θ x =
      if Even (a + b) then
        ((1 / (2 * Real.pi)) * ∫ θ in (0:ℝ)..(2 * Real.pi), (Real.cos θ)^a * (Real.sin θ)^b) *
          (g (x 2) * (1 - (x 2)^2)^((a + b) / 2))
      else 0 := by
    filter_upwards [sphereLaw_unit] with x hx
    rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
    have hfactor : ∀ θ : ℝ, F θ x = g (x 2) * ((x 0 * Real.cos θ - x 1 * Real.sin θ)^a *
        (x 0 * Real.sin θ + x 1 * Real.cos θ)^b) := by
      intro θ; dsimp [F]; ring
    simp_rw [hfactor, intervalIntegral.integral_const_mul]
    let I := ∫ θ in (0:ℝ)..(2 * Real.pi),
      (x 0 * Real.cos θ - x 1 * Real.sin θ)^a * (x 0 * Real.sin θ + x 1 * Real.cos θ)^b
    change (1 / (2 * Real.pi)) * (g (x 2) * I) = _
    rw [show (1 / (2 * Real.pi)) * (g (x 2) * I) = g (x 2) * ((1 / (2 * Real.pi)) * I) by ring]
    dsimp only [I]
    rw [azimuthal_monomial_avg a b (x 0) (x 1)]
    have hsq := EuclideanSpace.real_norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_three] at hsq
    have hxy : (x 0)^2 + (x 1)^2 = 1 - (x 2)^2 := by linarith
    rw [hxy]
    split_ifs <;> ring
  rw [integral_congr_ae hae_eval]
  split_ifs
  · rw [integral_const_mul]
  · simp

private theorem sphereLaw_legendre_orthog_monomial {l a b c : ℕ} (hdeg : a + b + c < l) :
    ∫ x, legendre l (x 2) * (x 0)^a * (x 1)^b * (x 2)^c ∂sphereLaw = 0 := by
  have hrearr : (fun x : Position => legendre l (x 2) * (x 0)^a * (x 1)^b * (x 2)^c) =
      fun x => (legendre l (x 2) * (x 2)^c) * (x 0)^a * (x 1)^b := by
    funext x; ring
  rw [hrearr]
  have hcont : Continuous (fun t : ℝ => legendre l t * t^c) :=
    (legendrePoly l).continuous.mul (continuous_pow c)
  rw [sphereLaw_azimuthal_poly (fun t => legendre l t * t^c) hcont a b]
  split_ifs with he
  · let q : ℝ[X] := X^c * (1 - X^2)^((a + b) / 2)
    have hq_deg : q.natDegree < l := by
      have hd1 : (1 - (X : ℝ[X])^2).natDegree ≤ 2 := by
        calc (1 - (X : ℝ[X])^2).natDegree ≤ max (1 : ℝ[X]).natDegree ((X : ℝ[X])^2).natDegree :=
              natDegree_sub_le _ _
          _ = 2 := by simp
      calc q.natDegree ≤ (X^c : ℝ[X]).natDegree + ((1 - X^2)^((a + b) / 2) : ℝ[X]).natDegree :=
            natDegree_mul_le
        _ ≤ c + ((a + b) / 2) * (1 - (X : ℝ[X])^2).natDegree := by
            gcongr
            · exact natDegree_X_pow_le c
            · exact natDegree_pow_le
        _ ≤ c + ((a + b) / 2) * 2 := by gcongr
        _ < l := by rcases he with ⟨k, hk⟩; omega
    have hq_eval : (fun x : Position => legendre l (x 2) * (x 2)^c * (1 - (x 2)^2)^((a + b) / 2)) =
        fun x => (q * legendrePoly l).eval (x 2) := by
      funext x
      simp [q, legendre]
      ring
    rw [hq_eval, sphereLaw_eval_poly]
    have h0 : ∫ t in (-1:ℝ)..1, (q * legendrePoly l).eval t = 0 := by
      simpa only [eval_mul, legendre] using legendre_orthog_lt l q hq_deg
    rw [h0, mul_zero, mul_zero]
  · rfl

private theorem sphereLaw_legendre_orthog_inner_pow {l j : ℕ} (hj : j < l)
    {u : Position} (hu : ‖u‖ = 1) (a : Position) :
    ∫ x, legendre l ⟪u, x⟫_ℝ * ⟪a, x⟫_ℝ^j ∂sphereLaw = 0 := by
  let e2 : Position := PiLp.single 2 2 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  let U := (ℝ ∙ (e2 - u))ᗮ.reflection
  have hUu : U e2 = u := Submodule.reflection_sub (by rw [he2, hu])
  let b : Position := U.symm a
  have hmap : ∫ x, legendre l ⟪u, x⟫_ℝ * ⟪a, x⟫_ℝ^j ∂sphereLaw =
      ∫ x, legendre l (x 2) * ⟪b, x⟫_ℝ^j ∂sphereLaw := by
    have hcont : Continuous (fun y : Position => legendre l ⟪u, y⟫_ℝ * ⟪a, y⟫_ℝ^j) :=
      ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
        ((continuous_const.inner continuous_id).pow j)
    conv_lhs => rw [← sphereLaw_isometry U]
    rw [integral_map U.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    funext x
    have h1 : ⟪u, U x⟫_ℝ = x 2 := by
      rw [← hUu, U.inner_map_map]
      simp [e2, EuclideanSpace.inner_single_left]
    have h2 : ⟪a, U x⟫_ℝ = ⟪b, x⟫_ℝ := by
      rw [show a = U b by simp [b], U.inner_map_map]
    rw [h1, h2]
  rw [hmap]
  have hexp (x : Position) : ⟪b, x⟫_ℝ = b 0 * x 0 + b 1 * x 1 + b 2 * x 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  have hpow (x : Position) : ⟪b, x⟫_ℝ^j =
      ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (p + 1),
        ((j.choose p : ℝ) * (p.choose q : ℝ) * (b 0)^q * (b 1)^(p - q) * (b 2)^(j - p)) *
          ((x 0)^q * (x 1)^(p - q) * (x 2)^(j - p)) := by
    rw [hexp, add_pow]
    apply Finset.sum_congr rfl
    intro p _
    rw [add_pow, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_pow, mul_pow, mul_pow]
    ring
  simp_rw [hpow, Finset.mul_sum]
  have hint (p q : ℕ) : Integrable (fun x : Position =>
      legendre l (x 2) * (((j.choose p : ℝ) * (p.choose q : ℝ) * (b 0)^q * (b 1)^(p - q) * (b 2)^(j - p)) *
        ((x 0)^q * (x 1)^(p - q) * (x 2)^(j - p)))) sphereLaw := by
    have hcont : Continuous (fun x : Position =>
        legendre l (x 2) * (((j.choose p : ℝ) * (p.choose q : ℝ) * (b 0)^q * (b 1)^(p - q) * (b 2)^(j - p)) *
          ((x 0)^q * (x 1)^(p - q) * (x 2)^(j - p)))) := by
      have c0 : Continuous (fun y : Position => y 0) := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
      have c1 : Continuous (fun y : Position => y 1) := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
      have c2 : Continuous (fun y : Position => y 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
      exact ((legendrePoly l).continuous.comp c2).mul
        (continuous_const.mul (((c0.pow q).mul (c1.pow (p - q))).mul (c2.pow (j - p))))
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Position) 1).exists_bound_of_continuousOn hcont.continuousOn
    refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with x hx
    exact hM x (by simpa [Metric.mem_sphere] using hx)
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hint p q))]
  apply Finset.sum_eq_zero
  intro p hp
  rw [integral_finsetSum _ (fun q _ => hint p q)]
  apply Finset.sum_eq_zero
  intro q hq
  have hp' : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hq' : q ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hre : (fun x : Position =>
      legendre l (x 2) * (((j.choose p : ℝ) * (p.choose q : ℝ) * (b 0)^q * (b 1)^(p - q) * (b 2)^(j - p)) *
        ((x 0)^q * (x 1)^(p - q) * (x 2)^(j - p)))) =
      fun x => ((j.choose p : ℝ) * (p.choose q : ℝ) * (b 0)^q * (b 1)^(p - q) * (b 2)^(j - p)) *
        (legendre l (x 2) * (x 0)^q * (x 1)^(p - q) * (x 2)^(j - p)) := by
    funext x; ring
  rw [hre, integral_const_mul, sphereLaw_legendre_orthog_monomial (by omega), mul_zero]

private theorem sphereLaw_legendre_axis_poly (l : ℕ) :
    ∃ H : ℝ[X], H.natDegree ≤ l ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ∫ x, legendre l (x 2) * legendre l (Real.sqrt (1 - t^2) * x 0 + t * x 2) ∂sphereLaw =
        H.eval t := by
  let P := legendrePoly l
  let coeff_ij (k m : ℕ) : ℝ :=
    if Even m then
      P.coeff k * (k.choose m : ℝ) *
        ∫ x, legendre l (x 2) * (x 0)^m * (x 2)^(k - m) ∂sphereLaw
    else 0
  let H : ℝ[X] :=
    ∑ k ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (k + 1),
      C (coeff_ij k m) * (1 - X^2)^(m / 2) * X^(k - m)
  refine ⟨H, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    apply natDegree_sum_le_of_forall_le
    intro m hm
    have hk' : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases he : Even m
    · have hd1 : (1 - (X : ℝ[X])^2).natDegree ≤ 2 := by
        calc (1 - (X : ℝ[X])^2).natDegree ≤ max (1 : ℝ[X]).natDegree ((X : ℝ[X])^2).natDegree :=
              natDegree_sub_le _ _
          _ = 2 := by simp
      calc (C (coeff_ij k m) * (1 - X^2)^(m / 2) * X^(k - m)).natDegree
          ≤ (C (coeff_ij k m) * (1 - X^2)^(m / 2)).natDegree + (X^(k - m) : ℝ[X]).natDegree :=
            natDegree_mul_le
        _ ≤ ((C (coeff_ij k m)).natDegree + ((1 - X^2)^(m / 2) : ℝ[X]).natDegree) + (k - m) := by
            gcongr; exact natDegree_mul_le; exact natDegree_X_pow_le _
        _ ≤ 0 + (m / 2) * (1 - (X : ℝ[X])^2).natDegree + (k - m) := by
            simp only [natDegree_C]; gcongr; exact natDegree_pow_le
        _ ≤ 0 + (m / 2) * 2 + (k - m) := by gcongr
        _ ≤ l := by rcases he with ⟨r, rfl⟩; omega
    · simp [coeff_ij, he]
  · intro t ht
    have h1t : 0 ≤ 1 - t^2 := by
      have : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
      linarith
    have hexp (x : Position) :
        legendre l (x 2) * legendre l (Real.sqrt (1 - t^2) * x 0 + t * x 2) =
        ∑ k ∈ Finset.range (l + 1), ∑ m ∈ Finset.range (k + 1),
          (P.coeff k * (k.choose m : ℝ) * (Real.sqrt (1 - t^2))^m * t^(k - m)) *
            (legendre l (x 2) * (x 0)^m * (x 2)^(k - m)) := by
      have hPl : legendre l (Real.sqrt (1 - t^2) * x 0 + t * x 2) =
          ∑ k ∈ Finset.range (l + 1), P.coeff k * (Real.sqrt (1 - t^2) * x 0 + t * x 2)^k := by
        unfold legendre; rw [eval_eq_sum_range, natDegree_legendrePoly l]
      rw [hPl, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [add_pow, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_pow, mul_pow]
      ring
    simp_rw [hexp]
    have hint (k m : ℕ) : Integrable (fun x : Position =>
        (P.coeff k * (k.choose m : ℝ) * (Real.sqrt (1 - t^2))^m * t^(k - m)) *
          (legendre l (x 2) * (x 0)^m * (x 2)^(k - m))) sphereLaw := by
      have hcont : Continuous (fun x : Position =>
          (P.coeff k * (k.choose m : ℝ) * (Real.sqrt (1 - t^2))^m * t^(k - m)) *
            (legendre l (x 2) * (x 0)^m * (x 2)^(k - m))) := by
        have c0 : Continuous (fun y : Position => y 0) := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
        have c2 : Continuous (fun y : Position => y 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
        exact continuous_const.mul ((((legendrePoly l).continuous.comp c2).mul (c0.pow m)).mul (c2.pow (k - m)))
      obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Position) 1).exists_bound_of_continuousOn hcont.continuousOn
      refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [sphereLaw_unit] with x hx
      exact hM x (by simpa [Metric.mem_sphere] using hx)
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun m _ => hint k m))]
    simp only [H, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_finsetSum _ (fun m _ => hint k m)]
    apply Finset.sum_congr rfl
    intro m _
    rw [integral_const_mul]
    by_cases he : Even m
    · rcases he with ⟨r, rfl⟩
      have hsq : (Real.sqrt (1 - t^2))^(r + r) = (1 - t^2)^((r + r) / 2) := by
        rw [show r + r = 2 * r by omega, show (2 * r) / 2 = r by omega, pow_mul, Real.sq_sqrt h1t]
      have hev : Even (r + r) := ⟨r, rfl⟩
      simp only [coeff_ij, ite_eq_left hev]
      rw [hsq]
      ring
    · simp only [coeff_ij, ite_eq_right he, zero_mul]
      have hre : (fun x : Position => legendre l (x 2) * (x 0)^m * (x 2)^(k - m)) =
          fun x => (legendre l (x 2) * (x 2)^(k - m)) * (x 0)^m * (x 1)^0 := by
        funext x; simp; ring
      rw [hre, sphereLaw_azimuthal_poly (fun s => legendre l s * s^(k - m))
        ((legendrePoly l).continuous.mul (continuous_pow (k - m))) m 0]
      simp [he]

private theorem sphereLaw_legendre_reduce_to_axis (l : ℕ) {v w : Position}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ x, legendre l ⟪v, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ ∂sphereLaw =
      ∫ x, legendre l (x 2) *
        legendre l (Real.sqrt (1 - ⟪v, w⟫_ℝ^2) * x 0 + ⟪v, w⟫_ℝ * x 2) ∂sphereLaw := by
  let e2 : Position := PiLp.single 2 2 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  let U1 := (ℝ ∙ (e2 - v))ᗮ.reflection
  have hU1 : U1 e2 = v := Submodule.reflection_sub (by rw [he2, hv])
  let w1 : Position := U1.symm w
  have hw1_norm : ‖w1‖ = 1 := by simp [w1, hw]
  have hw1_2 : w1 2 = ⟪v, w⟫_ℝ := by
    have : ⟪e2, w1⟫_ℝ = ⟪v, w⟫_ℝ := by
      rw [show w1 = U1.symm w from rfl, ← hU1, ← U1.inner_map_map]
      simp
    simpa [e2, EuclideanSpace.inner_single_left] using this
  let z : ℂ := ⟨w1 0, w1 1⟩
  let θ := Complex.arg z
  let V := (rot2 θ).trans U1
  have hV_e2 : V e2 = v := by
    have hr : rot2 θ e2 = e2 := by
      ext i; fin_cases i <;> simp [rot2_apply, e2]
    simp [V, hr, hU1]
  have hV_w : V.symm w = WithLp.toLp 2 ![Real.sqrt (1 - ⟪v, w⟫_ℝ^2), 0, ⟪v, w⟫_ℝ] := by
    have hrot : (rot2 θ).symm w1 = WithLp.toLp 2 ![Real.sqrt (1 - ⟪v, w⟫_ℝ^2), 0, ⟪v, w⟫_ℝ] := by
      have hsq := EuclideanSpace.real_norm_sq_eq w1
      rw [hw1_norm, one_pow, Fin.sum_univ_three, hw1_2] at hsq
      have hrad : (w1 0)^2 + (w1 1)^2 = 1 - ⟪v, w⟫_ℝ^2 := by linarith
      have hznorm : ‖z‖ = Real.sqrt (1 - ⟪v, w⟫_ℝ^2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [z]
        rw [← sq, ← sq, hrad]
      have hc : ‖z‖ * Real.cos θ = w1 0 := Complex.norm_mul_cos_arg z
      have hs : ‖z‖ * Real.sin θ = w1 1 := Complex.norm_mul_sin_arg z
      ext i
      fin_cases i
      · change Real.cos θ * w1 0 + Real.sin θ * w1 1 = Real.sqrt (1 - ⟪v, w⟫_ℝ^2)
        rw [← hc, ← hs, ← hznorm]
        linear_combination ‖z‖ * Real.cos_sq_add_sin_sq θ
      · change -Real.sin θ * w1 0 + Real.cos θ * w1 1 = 0
        rw [← hc, ← hs]; ring
      · change w1 2 = ⟪v, w⟫_ℝ
        exact hw1_2
    simpa [V, w1] using hrot
  have hcont : Continuous (fun y : Position => legendre l ⟪v, y⟫_ℝ * legendre l ⟪w, y⟫_ℝ) :=
    ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
      ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id))
  conv_lhs => rw [← sphereLaw_isometry V]
  rw [integral_map V.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
  congr 1
  funext x
  have h1 : ⟪v, V x⟫_ℝ = x 2 := by
    rw [← hV_e2, V.inner_map_map]
    simp [e2, EuclideanSpace.inner_single_left]
  have h2 : ⟪w, V x⟫_ℝ = Real.sqrt (1 - ⟪v, w⟫_ℝ^2) * x 0 + ⟪v, w⟫_ℝ * x 2 := by
    have : ⟪w, V x⟫_ℝ = ⟪V.symm w, x⟫_ℝ := by
      conv_lhs => rw [show w = V (V.symm w) by simp]
      exact V.inner_map_map _ _
    rw [this, hV_w, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  rw [h1, h2]

theorem sphereLaw_legendre_reproducing (l : ℕ) {v w : Position} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∫ x, legendre l ⟪v, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ ∂sphereLaw =
      (1 / (2 * (l:ℝ) + 1)) * legendre l ⟪v, w⟫_ℝ := by
  obtain ⟨H, hHdeg, hHeval⟩ := sphereLaw_legendre_axis_poly l
  have hmatch (u₁ u₂ : Position) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
      ∫ x, legendre l ⟪u₁, x⟫_ℝ * legendre l ⟪u₂, x⟫_ℝ ∂sphereLaw = H.eval ⟪u₁, u₂⟫_ℝ := by
    rw [sphereLaw_legendre_reduce_to_axis l hu₁ hu₂, hHeval]
    have hdot : |⟪u₁, u₂⟫_ℝ| ≤ 1 := by
      simpa [hu₁, hu₂] using abs_real_inner_le_norm u₁ u₂
    exact abs_le.mp hdot
  -- Show H is orthogonal to all polynomials of degree < l on [-1, 1]
  have horth (j : ℕ) (hj : j < l) : ∫ t in (-1:ℝ)..1, H.eval t * t^j = 0 := by
    suffices hs : ∫ w : Position, H.eval (w 2) * (w 2)^j ∂sphereLaw = 0 by
      have hp := sphereLaw_eval_poly (H * X^j)
      simp only [eval_mul, eval_pow, eval_X] at hp
      rw [hs] at hp
      linarith
    let e2 : Position := PiLp.single 2 2 1
    have he2 : ‖e2‖ = 1 := by simp [e2]
    have hinner_e2 (y : Position) : ⟪e2, y⟫_ℝ = y 2 := by simp [e2, EuclideanSpace.inner_single_left]
    have hae : ∀ᵐ y ∂sphereLaw, H.eval (y 2) * (y 2)^j =
        ∫ x, legendre l (x 2) * (legendre l ⟪y, x⟫_ℝ * (y 2)^j) ∂sphereLaw := by
      filter_upwards [sphereLaw_unit] with y hy
      rw [← hinner_e2 y, ← hmatch e2 y he2 hy, ← integral_mul_const]
      congr 1; funext x
      rw [hinner_e2 x]
      ring
    rw [integral_congr_ae hae]
    have hint : Integrable (Function.uncurry fun y x : Position =>
        legendre l (x 2) * (legendre l ⟪y, x⟫_ℝ * (y 2)^j)) (sphereLaw.prod sphereLaw) := by
      have hcont : Continuous (Function.uncurry fun y x : Position =>
          legendre l (x 2) * (legendre l ⟪y, x⟫_ℝ * (y 2)^j)) := by
        have c2x : Continuous (fun p : Position × Position => p.2 2) :=
          ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
        have c2y : Continuous (fun p : Position × Position => p.1 2) :=
          ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst
        have cinn : Continuous (fun p : Position × Position => ⟪p.1, p.2⟫_ℝ) :=
          continuous_fst.inner continuous_snd
        exact ((legendrePoly l).continuous.comp c2x).mul
          (((legendrePoly l).continuous.comp cinn).mul (c2y.pow j))
      obtain ⟨M, hM⟩ := ((isCompact_sphere (0:Position) 1).prod
        (isCompact_sphere (0:Position) 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
      have hae1 : ∀ᵐ p ∂(sphereLaw.prod sphereLaw), ‖p.1‖ = 1 :=
        Measure.quasiMeasurePreserving_fst.ae sphereLaw_unit
      have hae2 : ∀ᵐ p ∂(sphereLaw.prod sphereLaw), ‖p.2‖ = 1 :=
        Measure.quasiMeasurePreserving_snd.ae sphereLaw_unit
      filter_upwards [hae1, hae2] with ⟨y, x⟩ hy hx
      exact hM (y, x) ⟨by simpa [Metric.mem_sphere] using hy, by simpa [Metric.mem_sphere] using hx⟩
    rw [integral_integral_swap hint]
    have hae0 : ∀ᵐ x ∂sphereLaw,
        (∫ y, legendre l (x 2) * (legendre l ⟪y, x⟫_ℝ * (y 2)^j) ∂sphereLaw) = 0 := by
      filter_upwards [sphereLaw_unit] with x hx
      rw [integral_const_mul]
      have hsymm : (fun y : Position => legendre l ⟪y, x⟫_ℝ * (y 2)^j) =
          fun y => legendre l ⟪x, y⟫_ℝ * ⟪e2, y⟫_ℝ^j := by
        funext y; rw [real_inner_comm, hinner_e2]
      rw [hsymm, sphereLaw_legendre_orthog_inner_pow hj hx e2, mul_zero]
    rw [integral_congr_ae hae0, integral_zero]
  let c : ℝ := H.coeff l / (legendrePoly l).coeff l
  let R : ℝ[X] := H - C c * legendrePoly l
  have hR_coeff : R.coeff l = 0 := by
    simp only [R, coeff_sub, coeff_C_mul, c]
    rw [div_mul_cancel₀ _ (leadingCoeff_legendrePoly_ne_zero l), sub_self]
  have hR_deg : R = 0 ∨ R.natDegree < l := by
    by_cases h0 : R = 0
    · exact Or.inl h0
    · right
      have hle : R.natDegree ≤ l := by
        calc R.natDegree ≤ max H.natDegree (C c * legendrePoly l).natDegree := natDegree_sub_le _ _
          _ ≤ max l (0 + l) := max_le_max hHdeg (natDegree_mul_le.trans (by simp [natDegree_legendrePoly]))
          _ = l := by simp
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hlc : R.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hR_coeff]
      exact h0 (leadingCoeff_eq_zero.mp hlc)
  have hR_zero : R = 0 := by
    rcases hR_deg with h0 | hlt
    · exact h0
    · have hR_orth (q : ℝ[X]) (hq : q.natDegree < l) :
          ∫ t in (-1:ℝ)..1, R.eval t * q.eval t = 0 := by
        have hHq : ∫ t in (-1:ℝ)..1, H.eval t * q.eval t = 0 := by
          have hexp (t : ℝ) : H.eval t * q.eval t =
              ∑ j ∈ Finset.range l, q.coeff j * (H.eval t * t^j) := by
            rw [eval_eq_sum_range' hq, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
          simp_rw [hexp]
          rw [intervalIntegral.integral_finsetSum]
          · apply Finset.sum_eq_zero; intro j hj
            rw [intervalIntegral.integral_const_mul, horth j (Finset.mem_range.mp hj), mul_zero]
          · intro j _
            exact (continuous_const.mul (H.continuous.mul (continuous_pow j))).intervalIntegrable _ _
        have hPq : ∫ t in (-1:ℝ)..1, (C c * legendrePoly l).eval t * q.eval t = 0 := by
          have hre (t : ℝ) : (C c * legendrePoly l).eval t * q.eval t =
              c * (q.eval t * legendre l t) := by simp [legendre]; ring
          simp_rw [hre, intervalIntegral.integral_const_mul, legendre_orthog_lt l q hq, mul_zero]
        have hsub (t : ℝ) : R.eval t * q.eval t =
            H.eval t * q.eval t - (C c * legendrePoly l).eval t * q.eval t := by
          simp [R]; ring
        simp_rw [hsub]
        have hi1 : IntervalIntegrable (fun t : ℝ => H.eval t * q.eval t) volume (-1) 1 :=
          (H.continuous.mul q.continuous).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t : ℝ => (C c * legendrePoly l).eval t * q.eval t) volume (-1) 1 :=
          ((C c * legendrePoly l).continuous.mul q.continuous).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, hHq, hPq, sub_zero]
      have hsq0 : ∫ t in (-1:ℝ)..1, (R.eval t)^2 = 0 := by
        simpa only [sq] using hR_orth R hlt
      by_contra hRne
      have hinf : (Set.Icc (-1:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
      have hfin : {t : ℝ | R.eval t = 0}.Finite := Polynomial.finite_setOfPred_isRoot hRne
      obtain ⟨t, ht_mem, ht_ne⟩ := (hinf.sdiff hfin).nonempty
      have hpos : 0 < ∫ x in (-1:ℝ)..1, (R.eval x)^2 :=
        intervalIntegral.integral_pos (by norm_num) (R.continuous.pow 2).continuousOn
          (fun x _ => sq_nonneg _) ⟨t, ht_mem, sq_pos_of_ne_zero ht_ne⟩
      linarith
  have hH_eq : H = C c * legendrePoly l := sub_eq_zero.mp hR_zero
  let e2 : Position := PiLp.single 2 2 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have h1 := hmatch e2 e2 he2 he2
  have he2_dot : ⟪e2, e2⟫_ℝ = 1 := by simp [e2]
  rw [he2_dot, hH_eq, eval_mul, eval_C] at h1
  have hl1 : (legendrePoly l).eval 1 = 1 := legendre_eval_one l
  rw [hl1, mul_one] at h1
  have hsq : ∫ x, legendre l ⟪e2, x⟫_ℝ * legendre l ⟪e2, x⟫_ℝ ∂sphereLaw = 1 / (2 * (l:ℝ) + 1) := by
    have hre : (fun x : Position => legendre l ⟪e2, x⟫_ℝ * legendre l ⟪e2, x⟫_ℝ) =
        fun x => (legendrePoly l * legendrePoly l).eval (x 2) := by
      funext x; simp [e2, EuclideanSpace.inner_single_left, legendre]
    rw [hre, sphereLaw_eval_poly]
    have hmul : (fun t : ℝ => (legendrePoly l * legendrePoly l).eval t) =
        fun t => (legendre l t)^2 := by funext t; simp [legendre, sq]
    rw [hmul]
    exact legendre_sq_integral l
  have hc_val : c = 1 / (2 * (l:ℝ) + 1) := by linarith
  rw [hmatch v w hv hw, hH_eq, hc_val, eval_mul, eval_C]
  rfl

private def dirToPos (x : Direction) : Position := WithLp.toLp 2 x

private theorem dirToPos_inner (x y : Direction) :
    ⟪dirToPos x, dirToPos y⟫_ℝ = directionDot x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dirToPos, directionDot, dotProduct, mul_comm]

private theorem dirToPos_norm (x : Direction) (hx : directionDot x x = 1) :
    ‖dirToPos x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  simpa [dirToPos, directionDot, sq] using hx

/-- Every Legendre angular kernel P_l(x · y) is positive semidefinite on S². -/
theorem legendre_psd {ι : Type*} [Fintype ι] (l : ℕ) (x : ι → Direction)
    (hx : ∀ i, directionDot (x i) (x i) = 1) :
    FinitePSD (fun i j => legendre l (directionDot (x i) (x j))) := by
  intro w
  have hpos : (0 : ℝ) < 2 * (l:ℝ) + 1 := by positivity
  have hrep (i j : ι) : legendre l (directionDot (x i) (x j)) =
      (2 * (l:ℝ) + 1) * ∫ z, legendre l ⟪dirToPos (x i), z⟫_ℝ *
        legendre l ⟪dirToPos (x j), z⟫_ℝ ∂sphereLaw := by
    rw [← dirToPos_inner,
      sphereLaw_legendre_reproducing l (dirToPos_norm (x i) (hx i)) (dirToPos_norm (x j) (hx j))]
    field_simp
  have hint (i j : ι) : Integrable (fun z : Position =>
      (w i * legendre l ⟪dirToPos (x i), z⟫_ℝ) * (w j * legendre l ⟪dirToPos (x j), z⟫_ℝ))
      sphereLaw := by
    have hcont : Continuous (fun z : Position =>
        (w i * legendre l ⟪dirToPos (x i), z⟫_ℝ) * (w j * legendre l ⟪dirToPos (x j), z⟫_ℝ)) :=
      (continuous_const.mul ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id))).mul
        (continuous_const.mul ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)))
    obtain ⟨M, hM⟩ := (isCompact_sphere (0:Position) 1).exists_bound_of_continuousOn hcont.continuousOn
    refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with z hz
    exact hM z (by simpa [Metric.mem_sphere] using hz)
  have hterm (i j : ι) : w i * w j * legendre l (directionDot (x i) (x j)) =
      (2 * (l:ℝ) + 1) * ∫ z, (w i * legendre l ⟪dirToPos (x i), z⟫_ℝ) *
        (w j * legendre l ⟪dirToPos (x j), z⟫_ℝ) ∂sphereLaw := by
    rw [hrep i j]
    have : (fun z : Position => (w i * legendre l ⟪dirToPos (x i), z⟫_ℝ) *
        (w j * legendre l ⟪dirToPos (x j), z⟫_ℝ)) =
        fun z => (w i * w j) * (legendre l ⟪dirToPos (x i), z⟫_ℝ *
          legendre l ⟪dirToPos (x j), z⟫_ℝ) := by funext z; ring
    rw [this, integral_const_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  apply mul_nonneg hpos.le
  simp_rw [← integral_finsetSum _ (fun j _ => hint _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply integral_nonneg
  intro z
  change (0 : ℝ) ≤ ∑ i, ∑ j, (w i * legendre l ⟪dirToPos (x i), z⟫_ℝ) *
      (w j * legendre l ⟪dirToPos (x j), z⟫_ℝ)
  have hsq : (∑ i, ∑ j, (w i * legendre l ⟪dirToPos (x i), z⟫_ℝ) *
      (w j * legendre l ⟪dirToPos (x j), z⟫_ℝ)) =
      (∑ i, w i * legendre l ⟪dirToPos (x i), z⟫_ℝ)^2 := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
  rw [hsq]
  exact sq_nonneg _

/-- |P_l(t)| ≤ 1 for all t ∈ [-1, 1], via positivity of ∫ (P_l(v·x) ± P_l(w·x))² dσ. -/
theorem abs_legendre_le_one (l : ℕ) {t : ℝ} (ht : |t| ≤ 1) : |legendre l t| ≤ 1 := by
  have h1t : 0 ≤ 1 - t^2 := by
    have ht' := abs_le.mp ht
    nlinarith [ht'.1, ht'.2]
  let v : Position := PiLp.single 2 2 1
  let w : Position := WithLp.toLp 2 ![Real.sqrt (1 - t^2), 0, t]
  have hv : ‖v‖ = 1 := by simp [v]
  have hw : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, one_pow, Fin.sum_univ_three]
    simp [w, Real.sq_sqrt h1t]
  have hvw : ⟪v, w⟫_ℝ = t := by simp [v, w, EuclideanSpace.inner_single_left]
  have hvv := sphereLaw_legendre_reproducing l hv hv
  have hww := sphereLaw_legendre_reproducing l hw hw
  have hvw_int := sphereLaw_legendre_reproducing l hv hw
  rw [real_inner_self_eq_norm_sq, hv, one_pow, legendre_eval_one, mul_one] at hvv
  rw [real_inner_self_eq_norm_sq, hw, one_pow, legendre_eval_one, mul_one] at hww
  rw [hvw] at hvw_int
  have hint_prod (a b : Position) : Integrable (fun x : Position =>
      legendre l ⟪a, x⟫_ℝ * legendre l ⟪b, x⟫_ℝ) sphereLaw := by
    have hc : Continuous (fun x : Position => legendre l ⟪a, x⟫_ℝ * legendre l ⟪b, x⟫_ℝ) :=
      ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).mul
        ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id))
    obtain ⟨M, hM⟩ := (isCompact_sphere (0:Position) 1).exists_bound_of_continuousOn hc.continuousOn
    refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with x hx
    exact hM x (by simpa [Metric.mem_sphere] using hx)
  have hint_add : Integrable (fun x : Position =>
      legendre l ⟪v, x⟫_ℝ * legendre l ⟪v, x⟫_ℝ + legendre l ⟪w, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ)
      sphereLaw := (hint_prod v v).add (hint_prod w w)
  have hint_2 : Integrable (fun x : Position =>
      2 * (legendre l ⟪v, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ)) sphereLaw := (hint_prod v w).const_mul 2
  have hsub : 0 ≤ ∫ x, (legendre l ⟪v, x⟫_ℝ - legendre l ⟪w, x⟫_ℝ)^2 ∂sphereLaw :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hadd : 0 ≤ ∫ x, (legendre l ⟪v, x⟫_ℝ + legendre l ⟪w, x⟫_ℝ)^2 ∂sphereLaw :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hexp1 : (fun x : Position => (legendre l ⟪v, x⟫_ℝ - legendre l ⟪w, x⟫_ℝ)^2) =
      fun x => (legendre l ⟪v, x⟫_ℝ * legendre l ⟪v, x⟫_ℝ +
        legendre l ⟪w, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ) -
        2 * (legendre l ⟪v, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ) := by funext x; ring
  have hexp2 : (fun x : Position => (legendre l ⟪v, x⟫_ℝ + legendre l ⟪w, x⟫_ℝ)^2) =
      fun x => (legendre l ⟪v, x⟫_ℝ * legendre l ⟪v, x⟫_ℝ +
        legendre l ⟪w, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ) +
        2 * (legendre l ⟪v, x⟫_ℝ * legendre l ⟪w, x⟫_ℝ) := by funext x; ring
  rw [hexp1, integral_sub hint_add hint_2,
    integral_add (hint_prod v v) (hint_prod w w), integral_const_mul, hvv, hww, hvw_int] at hsub
  rw [hexp2, integral_add hint_add hint_2,
    integral_add (hint_prod v v) (hint_prod w w), integral_const_mul, hvv, hww, hvw_int] at hadd
  have hpos : (0 : ℝ) < 1 / (2 * (l:ℝ) + 1) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

theorem sphereLaw_legendre_orthog_ne {k l : ℕ} (hne : k ≠ l) {v : Position} (hv : ‖v‖ = 1) :
    ∫ x, legendre k (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw = 0 := by
  let e2 : Position := PiLp.single 2 2 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have hinner (x : Position) : x 2 = ⟪e2, x⟫_ℝ := by simp [e2, EuclideanSpace.inner_single_left]
  suffices H : ∀ {m n : ℕ}, m < n → ∀ {a b : Position}, ‖b‖ = 1 →
      ∫ x, legendre m ⟪a, x⟫_ℝ * legendre n ⟪b, x⟫_ℝ ∂sphereLaw = 0 by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp_rw [hinner]; exact H hlt hv
    · have hcomm : (fun x : Position => legendre k (x 2) * legendre l ⟪v, x⟫_ℝ) =
          fun x => legendre l ⟪v, x⟫_ℝ * legendre k ⟪e2, x⟫_ℝ := by
        funext x; rw [hinner, mul_comm]
      rw [hcomm]; exact H hgt he2
  intro m n hmn a b hb
  have hexp (x : Position) : legendre m ⟪a, x⟫_ℝ * legendre n ⟪b, x⟫_ℝ =
      ∑ j ∈ Finset.range (m + 1), (legendrePoly m).coeff j * (legendre n ⟪b, x⟫_ℝ * ⟪a, x⟫_ℝ^j) := by
    have hPm : legendre m ⟪a, x⟫_ℝ = ∑ j ∈ Finset.range (m + 1), (legendrePoly m).coeff j * ⟪a, x⟫_ℝ^j := by
      unfold legendre; rw [eval_eq_sum_range, natDegree_legendrePoly m]
    rw [hPm, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [hexp]
  have hint (j : ℕ) : Integrable (fun x : Position =>
      (legendrePoly m).coeff j * (legendre n ⟪b, x⟫_ℝ * ⟪a, x⟫_ℝ^j)) sphereLaw := by
    have hc : Continuous (fun x : Position =>
        (legendrePoly m).coeff j * (legendre n ⟪b, x⟫_ℝ * ⟪a, x⟫_ℝ^j)) :=
      continuous_const.mul (((legendrePoly n).continuous.comp (continuous_const.inner continuous_id)).mul
        ((continuous_const.inner continuous_id).pow j))
    obtain ⟨M, hM⟩ := (isCompact_sphere (0:Position) 1).exists_bound_of_continuousOn hc.continuousOn
    refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
    filter_upwards [sphereLaw_unit] with x hx
    exact hM x (by simpa [Metric.mem_sphere] using hx)
  rw [integral_finsetSum _ (fun j _ => hint j)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul, sphereLaw_legendre_orthog_inner_pow
    (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmn) hb a, mul_zero]

theorem poly_legendre_expansion :
    ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree ≤ n →
      ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range (n + 1), C (c k) * legendrePoly k := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    have h0 : legendrePoly 0 = 1 := by
      have hd : (legendrePoly 0).natDegree = 0 := natDegree_legendrePoly 0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
      have h1 : (legendrePoly 0).coeff 0 = 1 := by
        have := legendre_zero 0
        simpa [legendre, coeff_zero_eq_eval_zero] using this
      rw [h1, map_one]
    rw [h0, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
  | succ n ih =>
    intro p hp
    let a : ℝ := p.coeff (n + 1) / (legendrePoly (n + 1)).coeff (n + 1)
    let q : ℝ[X] := p - C a * legendrePoly (n + 1)
    have hq_coeff : q.coeff (n + 1) = 0 := by
      simp only [q, coeff_sub, coeff_C_mul, a]
      rw [div_mul_cancel₀ _ (leadingCoeff_legendrePoly_ne_zero (n + 1)), sub_self]
    have hq_deg : q.natDegree ≤ n := by
      by_cases h0 : q = 0
      · simp [h0]
      · have hle : q.natDegree ≤ n + 1 := by
          calc q.natDegree ≤ max p.natDegree (C a * legendrePoly (n + 1)).natDegree := natDegree_sub_le _ _
            _ ≤ max (n + 1) (0 + (n + 1)) := max_le_max hp (natDegree_mul_le.trans (by simp [natDegree_legendrePoly]))
            _ = n + 1 := by simp
        have hne : q.natDegree ≠ n + 1 := by
          intro heq
          have hlc : q.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hq_coeff]
          exact h0 (leadingCoeff_eq_zero.mp hlc)
        omega
    obtain ⟨c, hc⟩ := ih q hq_deg
    refine ⟨fun k => if k = n + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum : ∑ k ∈ Finset.range (n + 1), C (if k = n + 1 then a else c k) * legendrePoly k = q := by
      rw [hc]
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hk))]
    rw [hsum]
    simp [q]

/-- Funk–Hecke zonal projection on S² for any polynomial density in x₂. -/
theorem sphereLaw_zonal_legendre (p : ℝ[X]) (l : ℕ) {v : Position} (hv : ‖v‖ = 1) :
    ∫ x, p.eval (x 2) * legendre l ⟪v, x⟫_ℝ ∂sphereLaw =
      legendre l (v 2) * ∫ x, p.eval (x 2) * legendre l (x 2) ∂sphereLaw := by
  let N := max p.natDegree l
  obtain ⟨c, hc⟩ := poly_legendre_expansion N p (le_max_left _ _)
  let e2 : Position := PiLp.single 2 2 1
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have hinner (x : Position) : x 2 = ⟪e2, x⟫_ℝ := by simp [e2, EuclideanSpace.inner_single_left]
  have heval (u : Position) (hu : ‖u‖ = 1) :
      ∫ x, p.eval (x 2) * legendre l ⟪u, x⟫_ℝ ∂sphereLaw =
        c l * (1 / (2 * (l:ℝ) + 1)) * legendre l (u 2) := by
    have hexp (x : Position) : p.eval (x 2) * legendre l ⟪u, x⟫_ℝ =
        ∑ k ∈ Finset.range (N + 1), c k * (legendre k (x 2) * legendre l ⟪u, x⟫_ℝ) := by
      rw [hc, eval_finsetSum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; simp [legendre]; ring
    simp_rw [hexp]
    have hint (k : ℕ) : Integrable (fun x : Position =>
        c k * (legendre k (x 2) * legendre l ⟪u, x⟫_ℝ)) sphereLaw := by
      have hcont : Continuous (fun x : Position => c k * (legendre k (x 2) * legendre l ⟪u, x⟫_ℝ)) := by
        have c2 : Continuous (fun y : Position => y 2) := (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
        exact continuous_const.mul (((legendrePoly k).continuous.comp c2).mul
          ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)))
      obtain ⟨M, hM⟩ := (isCompact_sphere (0:Position) 1).exists_bound_of_continuousOn hcont.continuousOn
      refine (integrable_const M).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [sphereLaw_unit] with x hx
      exact hM x (by simpa [Metric.mem_sphere] using hx)
    rw [integral_finsetSum _ (fun k _ => hint k)]
    have hl_mem : l ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
    rw [Finset.sum_eq_single l]
    · rw [integral_const_mul]
      have hre : (fun x : Position => legendre l (x 2) * legendre l ⟪u, x⟫_ℝ) =
          fun x => legendre l ⟪e2, x⟫_ℝ * legendre l ⟪u, x⟫_ℝ := by
        funext x; rw [hinner]
      rw [hre, sphereLaw_legendre_reproducing l he2 hu, ← hinner u]
      ring
    · intro k _ hkl
      rw [integral_const_mul, sphereLaw_legendre_orthog_ne hkl hu, mul_zero]
    · intro hnot; exact (hnot hl_mem).elim
  have hv_eq := heval v hv
  have he2_eq := heval e2 he2
  have he2_2 : e2 2 = 1 := by simp [e2]
  rw [he2_2, legendre_eval_one, mul_one] at he2_eq
  have hsame : (fun x : Position => p.eval (x 2) * legendre l ⟪e2, x⟫_ℝ) =
      fun x => p.eval (x 2) * legendre l (x 2) := by funext x; rw [← hinner]
  rw [hsame] at he2_eq
  rw [hv_eq, he2_eq]
  ring

private theorem legendrePoly_leadingCoeff (l : ℕ) :
    (legendrePoly l).coeff l = ((2 * l).choose l : ℝ) / (2 : ℝ)^l := by
  have hmap : ((shiftedLegendre l).map (Int.castRingHom ℝ)).natDegree = l := by
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre]
  have hlin : (C (1/2 : ℝ) * (1 - X : ℝ[X])) = C (-1/2 : ℝ) * X + C (1/2 : ℝ) := by
    rw [show (-1/2 : ℝ) = -(1/2) by norm_num, map_neg]; ring
  have hlin_deg : (C (-1/2 : ℝ) * X + C (1/2 : ℝ) : ℝ[X]).natDegree = 1 :=
    linear_natDegree (by norm_num)
  have hlc : (legendrePoly l).leadingCoeff =
      ((shiftedLegendre l).map (Int.castRingHom ℝ)).leadingCoeff * (-1/2 : ℝ)^l := by
    unfold legendrePoly
    rw [hlin, leadingCoeff_comp (by rw [hlin_deg]; omega), hmap, linear_leadingCoeff (by norm_num)]
  rw [Polynomial.leadingCoeff, natDegree_legendrePoly l] at hlc
  rw [hlc, Polynomial.leadingCoeff, hmap, coeff_map, coeff_shiftedLegendre]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hsign : (-1 : ℝ)^l * (-1/2 : ℝ)^l = 1 / (2:ℝ)^l := by
    rw [← mul_pow, show (-1:ℝ) * (-1/2) = 1/2 by norm_num, one_div_pow]
  have htwo : l + l = 2 * l := by omega
  rw [Nat.choose_self, htwo]
  push_cast
  calc ((-1:ℝ)^l * 1 * ((2 * l).choose l : ℝ)) * (-1/2 : ℝ)^l
      = ((2 * l).choose l : ℝ) * ((-1:ℝ)^l * (-1/2 : ℝ)^l) := by ring
    _ = ((2 * l).choose l : ℝ) / (2:ℝ)^l := by rw [hsign]; ring

private theorem legendrePoly_leadingCoeff_ratio (n : ℕ) :
    ((n:ℝ) + 1) * (legendrePoly (n + 1)).coeff (n + 1) =
      (2 * (n:ℝ) + 1) * (legendrePoly n).coeff n := by
  rw [legendrePoly_leadingCoeff (n + 1), legendrePoly_leadingCoeff n]
  have hch : (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at h1
    rw [show 2 * n - n = n by omega] at h2
    have hfact1 : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hfact2 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hmul : (n + 1) * (2 * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial * n.factorial) =
        2 * (2 * n + 1) * (2 * n).choose n * ((n + 1) * n.factorial * n.factorial) := by
      calc (n + 1) * (2 * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial * n.factorial)
          = (2 * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial) * ((n + 1) * n.factorial) := by ring
        _ = (2 * (n + 1)).factorial := by rw [← hfact2, h1]
        _ = (2 * n + 2) * (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by rw [hfact1, h2]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hchR : ((n:ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
      2 * (2 * (n:ℝ) + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast hch
  rw [pow_succ]
  field_simp
  linarith

private theorem legendre_symm (l : ℕ) (t : ℝ) : legendre l (-t) = (-1 : ℝ)^l * legendre l t := by
  rw [legendre_eq_polar, legendre_eq_polar, polarLegendre, polarLegendre]
  have h := shiftedLegendre_eval_symm l (R := ℝ) ((1 - -t) / 2)
  have heq : 1 - (1 - -t) / 2 = (1 - t) / 2 := by ring
  rw [heq] at h
  exact h

/-- Bonnet three-term recurrence for Legendre polynomials. -/
theorem legendre_recurrence (n : ℕ) (t : ℝ) :
    ((n:ℝ) + 2) * legendre (n + 2) t - (2 * (n:ℝ) + 3) * t * legendre (n + 1) t +
      ((n:ℝ) + 1) * legendre n t = 0 := by
  let Q : ℝ[X] := C ((n:ℝ) + 2) * legendrePoly (n + 2) -
    C (2 * (n:ℝ) + 3) * X * legendrePoly (n + 1) + C ((n:ℝ) + 1) * legendrePoly n
  suffices hQ : Q = 0 by
    have := congrArg (fun p : ℝ[X] => p.eval t) hQ
    simpa [Q, legendre] using this
  have hQ_coeff : Q.coeff (n + 2) = 0 := by
    have hc1 : (C (2 * (n:ℝ) + 3) * X * legendrePoly (n + 1)).coeff (n + 2) =
        (2 * (n:ℝ) + 3) * (legendrePoly (n + 1)).coeff (n + 1) := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul]
    have hc2 : (legendrePoly n).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_legendrePoly]; omega)
    simp only [Q, coeff_add, coeff_sub, coeff_C_mul, hc1, hc2, mul_zero, add_zero]
    have hr := legendrePoly_leadingCoeff_ratio (n + 1)
    push_cast at hr
    linarith
  have hQ_deg : Q.natDegree ≤ n + 1 := by
    by_cases h0 : Q = 0
    · simp [h0]
    · have hle : Q.natDegree ≤ n + 2 := by
        have d1 : (C ((n:ℝ) + 2) * legendrePoly (n + 2)).natDegree ≤ n + 2 :=
          natDegree_mul_le.trans (by simp [natDegree_legendrePoly])
        have d2 : (C (2 * (n:ℝ) + 3) * X * legendrePoly (n + 1)).natDegree ≤ n + 2 := by
          have dC : (C (2 * (n:ℝ) + 3) : ℝ[X]).natDegree = 0 := natDegree_C _
          calc (C (2 * (n:ℝ) + 3) * X * legendrePoly (n + 1)).natDegree
              ≤ (C (2 * (n:ℝ) + 3) * X).natDegree + (legendrePoly (n + 1)).natDegree := natDegree_mul_le
            _ ≤ (0 + 1) + (n + 1) := by
                gcongr
                · exact natDegree_mul_le.trans (by rw [dC, natDegree_X])
                · rw [natDegree_legendrePoly]
            _ = n + 2 := by omega
        have d3 : (C ((n:ℝ) + 1) * legendrePoly n).natDegree ≤ n + 2 :=
          natDegree_mul_le.trans (by simp [natDegree_legendrePoly])
        exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le d1 d2)) d3)
      have hne : Q.natDegree ≠ n + 2 := by
        intro heq
        exact h0 (leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hQ_coeff]))
      omega
  have hQ_orth (k : ℕ) (hk : k ≤ n + 1) : ∫ x in (-1:ℝ)..1, Q.eval x * legendre k x = 0 := by
    have hsplit (x : ℝ) : Q.eval x * legendre k x =
        (((n:ℝ) + 2) * (legendre k x * legendre (n + 2) x) -
        (2 * (n:ℝ) + 3) * ((X * legendrePoly k).eval x * legendre (n + 1) x)) +
        ((n:ℝ) + 1) * (legendre k x * legendre n x) := by
      simp [Q, legendre]; ring
    simp_rw [hsplit]
    have i1 : IntervalIntegrable (fun x : ℝ => ((n:ℝ) + 2) * (legendre k x * legendre (n + 2) x)) volume (-1) 1 :=
      (continuous_const.mul ((legendrePoly k).continuous.mul (legendrePoly (n + 2)).continuous)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x : ℝ => (2 * (n:ℝ) + 3) * ((X * legendrePoly k).eval x * legendre (n + 1) x)) volume (-1) 1 :=
      (continuous_const.mul ((X * legendrePoly k).continuous.mul (legendrePoly (n + 1)).continuous)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun x : ℝ => ((n:ℝ) + 1) * (legendre k x * legendre n x)) volume (-1) 1 :=
      (continuous_const.mul ((legendrePoly k).continuous.mul (legendrePoly n).continuous)).intervalIntegrable _ _
    have i12 : IntervalIntegrable (fun x : ℝ =>
        ((n:ℝ) + 2) * (legendre k x * legendre (n + 2) x) -
        (2 * (n:ℝ) + 3) * ((X * legendrePoly k).eval x * legendre (n + 1) x)) volume (-1) 1 := i1.sub i2
    rw [intervalIntegral.integral_add i12 i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have ht1 : ∫ x in (-1:ℝ)..1, legendre k x * legendre (n + 2) x = 0 := by
      simpa only [legendre] using legendre_orthog_lt (n + 2) (legendrePoly k)
        (by rw [natDegree_legendrePoly]; omega)
    rw [ht1, mul_zero, zero_sub]
    by_cases hkn : k < n
    · have ht2 : ∫ x in (-1:ℝ)..1, (X * legendrePoly k).eval x * legendre (n + 1) x = 0 := by
        apply legendre_orthog_lt (n + 1) (X * legendrePoly k)
        calc (X * legendrePoly k).natDegree ≤ (X : ℝ[X]).natDegree + (legendrePoly k).natDegree := natDegree_mul_le
          _ = 1 + k := by simp [natDegree_legendrePoly]
          _ < n + 1 := by omega
      have ht3 : ∫ x in (-1:ℝ)..1, legendre k x * legendre n x = 0 := by
        simpa only [legendre] using legendre_orthog_lt n (legendrePoly k)
          (by rw [natDegree_legendrePoly]; omega)
      rw [ht2, ht3]; ring
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · have ht3 : ∫ x in (-1:ℝ)..1, legendre (n + 1) x * legendre n x = 0 := by
          have hcomm : (fun x : ℝ => legendre (n + 1) x * legendre n x) =
              fun x => (legendrePoly n).eval x * legendre (n + 1) x := by funext x; simp [legendre, mul_comm]
          rw [hcomm]
          exact legendre_orthog_lt (n + 1) (legendrePoly n) (by rw [natDegree_legendrePoly]; omega)
        have ht2 : ∫ x in (-1:ℝ)..1, (X * legendrePoly (n + 1)).eval x * legendre (n + 1) x = 0 := by
          have hodd : ∀ x : ℝ, (X * legendrePoly (n + 1)).eval (-x) * legendre (n + 1) (-x) =
              -((X * legendrePoly (n + 1)).eval x * legendre (n + 1) x) := by
            intro x
            simp only [eval_mul, eval_X, show (legendrePoly (n + 1)).eval (-x) = legendre (n + 1) (-x) from rfl,
              show (legendrePoly (n + 1)).eval x = legendre (n + 1) x from rfl, legendre_symm]
            have hs : (-1 : ℝ)^(n + 1) * (-1 : ℝ)^(n + 1) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc -x * ((-1:ℝ)^(n + 1) * legendre (n + 1) x) * ((-1:ℝ)^(n + 1) * legendre (n + 1) x)
                = -(((-1:ℝ)^(n + 1) * (-1:ℝ)^(n + 1)) * (x * legendre (n + 1) x * legendre (n + 1) x)) := by ring
              _ = _ := by rw [hs, one_mul]
          have hneg := intervalIntegral.integral_comp_neg
            (fun x : ℝ => (X * legendrePoly (n + 1)).eval x * legendre (n + 1) x) (a := (-1:ℝ)) (b := 1)
          simp only [neg_neg] at hneg
          simp_rw [hodd, intervalIntegral.integral_neg] at hneg
          linarith
        rw [ht2, ht3]; ring
      · have hkeq : k = n := by omega
        subst k
        let r : ℝ := ((n:ℝ) + 1) / (2 * (n:ℝ) + 1)
        let rem : ℝ[X] := X * legendrePoly n - C r * legendrePoly (n + 1)
        have hrem_coeff : rem.coeff (n + 1) = 0 := by
          simp only [rem, coeff_sub, coeff_X_mul, coeff_C_mul, r]
          have hr := legendrePoly_leadingCoeff_ratio n
          have hpos : 2 * (n:ℝ) + 1 ≠ 0 := by positivity
          field_simp at hr ⊢
          linarith
        have hrem_deg : rem = 0 ∨ rem.natDegree < n + 1 := by
          by_cases h0 : rem = 0
          · exact Or.inl h0
          · right
            have hle : rem.natDegree ≤ n + 1 := by
              have d1 : (X * legendrePoly n).natDegree ≤ n + 1 :=
                natDegree_mul_le.trans (by simp [natDegree_legendrePoly]; omega)
              have d2 : (C r * legendrePoly (n + 1)).natDegree ≤ n + 1 :=
                natDegree_mul_le.trans (by simp [natDegree_legendrePoly])
              exact (natDegree_sub_le _ _).trans (max_le d1 d2)
            refine lt_of_le_of_ne hle ?_
            intro heq
            exact h0 (leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hrem_coeff]))
        have hrem_int : ∫ x in (-1:ℝ)..1, rem.eval x * legendre (n + 1) x = 0 := by
          rcases hrem_deg with h0 | hlt
          · simp [h0]
          · exact legendre_orthog_lt (n + 1) rem hlt
        have ht2 : ∫ x in (-1:ℝ)..1, (X * legendrePoly n).eval x * legendre (n + 1) x =
            r * (2 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
          have heq (x : ℝ) : (X * legendrePoly n).eval x * legendre (n + 1) x =
              rem.eval x * legendre (n + 1) x + r * (legendre (n + 1) x)^2 := by
            simp [rem, legendre, sq]; ring
          simp_rw [heq]
          have hiA : IntervalIntegrable (fun x : ℝ => rem.eval x * legendre (n + 1) x) volume (-1) 1 :=
            (rem.continuous.mul (legendrePoly (n + 1)).continuous).intervalIntegrable _ _
          have hiB : IntervalIntegrable (fun x : ℝ => r * (legendre (n + 1) x)^2) volume (-1) 1 :=
            (continuous_const.mul ((legendrePoly (n + 1)).continuous.pow 2)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hiA hiB, hrem_int, zero_add, intervalIntegral.integral_const_mul]
          have hsq := legendre_sq_integral (n + 1)
          have hsq2 : ∫ x in (-1:ℝ)..1, (legendre (n + 1) x)^2 = 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
            rw [show 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * (1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) by ring,
              ← hsq]; ring
          rw [hsq2]
        have ht3 : ∫ x in (-1:ℝ)..1, legendre n x * legendre n x = 2 / (2 * (n:ℝ) + 1) := by
          have hsq := legendre_sq_integral n
          simp_rw [sq] at hsq
          rw [show 2 / (2 * (n:ℝ) + 1) = 2 * (1 / (2 * (n:ℝ) + 1)) by ring, ← hsq]; ring
        rw [ht2, ht3]
        dsimp [r]
        push_cast
        have h1 : 2 * (n:ℝ) + 1 ≠ 0 := by positivity
        have h2 : 2 * ((n:ℝ) + 1) + 1 ≠ 0 := by positivity
        field_simp
        ring
  obtain ⟨c, hc⟩ := poly_legendre_expansion (n + 1) Q hQ_deg
  have hQ_sq : ∫ x in (-1:ℝ)..1, (Q.eval x)^2 = 0 := by
    have hexp (x : ℝ) : (Q.eval x)^2 =
        ∑ k ∈ Finset.range (n + 2), c k * (Q.eval x * legendre k x) := by
      rw [sq]
      conv_lhs => rhs; rw [hc]
      rw [eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; simp [legendre]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_eq_zero; intro k hk
      rw [intervalIntegral.integral_const_mul, hQ_orth k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        mul_zero]
    · intro k _
      exact (continuous_const.mul (Q.continuous.mul (legendrePoly k).continuous)).intervalIntegrable _ _
  by_contra hQne
  have hinf : (Set.Icc (-1:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have hfin : {x : ℝ | Q.eval x = 0}.Finite := Polynomial.finite_setOfPred_isRoot hQne
  obtain ⟨x, hx_mem, hx_ne⟩ := (hinf.sdiff hfin).nonempty
  have hpos : 0 < ∫ y in (-1:ℝ)..1, (Q.eval y)^2 :=
    intervalIntegral.integral_pos (by norm_num) (Q.continuous.pow 2).continuousOn
      (fun y _ => sq_nonneg _) ⟨x, hx_mem, sq_pos_of_ne_zero hx_ne⟩
  linarith

private theorem summable_nat_add_one_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun l : ℕ => ((l : ℝ) + 1) * ρ^l) := by
  let q : ℝ := (1 + ρ) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hρq : ρ < q := by dsimp [q]; linarith
  have hgap : 0 < q - ρ := sub_pos.mpr hρq
  have hgeom : Summable (fun l : ℕ => (q / (q - ρ)) * q^l) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) hgeom
  by_cases hρz : ρ = 0
  · rcases l with _ | l
    · subst hρz; simp [div_self hq0.ne']
    · subst hρz; simp [zero_pow (Nat.succ_ne_zero l)]; positivity
  · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have hratio : 1 + (q - ρ) / ρ = q / ρ := by field_simp; ring
    have hbern : 1 + (l : ℝ) * ((q - ρ) / ρ) ≤ (q / ρ)^l := by
      rw [← hratio]
      exact one_add_mul_le_pow (by linarith [div_nonneg hgap.le hρp.le]) l
    rw [div_pow, le_div_iff₀ (pow_pos hρp l)] at hbern
    have hmul : ((l : ℝ) + 1) * ρ^l * (q - ρ) ≤ q * q^l := by
      have h1 : (ρ + (l : ℝ) * (q - ρ)) * ρ^l ≤ ρ * q^l := by
        have h' := mul_le_mul_of_nonneg_left hbern hρp.le
        have hsimp : ρ * (1 + (l : ℝ) * ((q - ρ) / ρ)) = ρ + (l : ℝ) * (q - ρ) := by
          field_simp
        linarith [show ρ * ((1 + (l : ℝ) * ((q - ρ) / ρ)) * ρ^l) =
          (ρ + (l : ℝ) * (q - ρ)) * ρ^l by rw [← mul_assoc, hsimp]]
      have h2 : ρ^l ≤ q^l := pow_le_pow_left₀ hρ0 hρq.le l
      nlinarith [mul_le_mul_of_nonneg_left h2 hgap.le, mul_nonneg (pow_nonneg hρ0 l) hgap.le]
    rw [← mul_div_right_comm, le_div_iff₀ hgap]
    linarith

/-- Generating function of the Legendre polynomials: ∑ r^l P_l(t) = (1 - 2rt + r²)^(-1/2). -/
theorem hasSum_legendre_generating {r t : ℝ} (hr : |r| < 1) (ht : |t| ≤ 1) :
    HasSum (fun l => r^l * legendre l t) (1 / Real.sqrt (1 - 2 * r * t + r^2)) := by
  have hsummable (y : ℝ) (hy : |y| < 1) : Summable (fun l => y^l * legendre l t) := by
    refine Summable.of_norm_bounded (g := fun l => |y|^l)
      (summable_geometric_of_lt_one (abs_nonneg y) hy) ?_
    intro l
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg y) l) (abs_legendre_le_one l ht)
  let F (y : ℝ) : ℝ := ∑' l : ℕ, y^l * legendre l t
  have hquad_pos (y : ℝ) (hy : |y| < 1) : 0 < 1 - 2 * y * t + y^2 := by
    have h1 : |y * t| ≤ |y| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y) ht
    have h2 : y * t ≤ |y| := (le_abs_self _).trans h1
    nlinarith [sq_nonneg (1 - |y|), sq_abs y, abs_nonneg y]
  have hderiv (y : ℝ) (hy : |y| < 1) :
      HasDerivAt F (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t) y := by
    let ρ : ℝ := (|y| + 1) / 2
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith [abs_nonneg y]
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    have hyρ : y ∈ Set.Ioo (-ρ) ρ := by
      have : |y| < ρ := by dsimp [ρ]; linarith
      exact abs_lt.mp this
    have h0ρ : (0 : ℝ) ∈ Set.Ioo (-ρ) ρ := by
      have : 0 < ρ := by dsimp [ρ]; linarith [abs_nonneg y]
      exact ⟨by linarith, this⟩
    have hu : Summable (fun l : ℕ => (l : ℝ) * ρ^(l - 1)) := by
      have hshift : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) * ρ^l) := by
        simpa [Nat.cast_add, Nat.cast_one] using summable_nat_add_one_mul_pow hρ0 hρ1
      rw [← summable_nat_add_iff 1]
      exact hshift
    have hts := hasDerivAt_tsum_of_isPreconnected (u := fun l : ℕ => (l : ℝ) * ρ^(l - 1))
      (g := fun l z => z^l * legendre l t)
      (g' := fun l z => (l : ℝ) * z^(l - 1) * legendre l t)
      hu isOpen_Ioo isPreconnected_Ioo
      (fun l z _ => by
        rcases l with _ | l
        · simp [hasDerivAt_const]
        · simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (l + 1) z).mul_const (legendre (l + 1) t))
      (fun l z hz => by
        rcases l with _ | l
        · simp
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel,
            abs_of_nonneg (by positivity : (0:ℝ) ≤ (l + 1 : ℕ))]
          have hzρ : |z| ≤ ρ := (abs_lt.mpr hz).le
          calc ((l + 1 : ℕ) : ℝ) * |z|^l * |legendre (l + 1) t|
              ≤ ((l + 1 : ℕ) : ℝ) * |z|^l * 1 :=
                mul_le_mul_of_nonneg_left (abs_legendre_le_one (l + 1) ht) (by positivity)
            _ ≤ ((l + 1 : ℕ) : ℝ) * ρ^l := by
                rw [mul_one]; gcongr)
      h0ρ (hsummable 0 (by simp)) hyρ
    have hsu_y : Summable (fun l : ℕ => (l : ℝ) * y^(l - 1) * legendre l t) := by
      refine Summable.of_norm_bounded (g := fun l => (l : ℝ) * ρ^(l - 1)) hu ?_
      intro l
      rcases l with _ | l
      · simp
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ (l + 1 : ℕ))]
        have hyρ' : |y| ≤ ρ := (abs_lt.mpr hyρ).le
        calc ((l + 1 : ℕ) : ℝ) * |y|^l * |legendre (l + 1) t|
            ≤ ((l + 1 : ℕ) : ℝ) * |y|^l * 1 :=
              mul_le_mul_of_nonneg_left (abs_legendre_le_one (l + 1) ht) (by positivity)
          _ ≤ ((l + 1 : ℕ) : ℝ) * ρ^l := by rw [mul_one]; gcongr
    have hshift_sum : (∑' l : ℕ, (l : ℝ) * y^(l - 1) * legendre l t) =
        ∑' l : ℕ, ((l : ℝ) + 1) * y^l * legendre (l + 1) t := by
      rw [hsu_y.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    rwa [hshift_sum] at hts
  have hode (y : ℝ) (hy : |y| < 1) :
      (1 - 2 * y * t + y^2) * (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t) + (y - t) * F y = 0 := by
    have hsf := hsummable y hy
    have hsd : Summable (fun l : ℕ => ((l:ℝ) + 1) * y^l * legendre (l + 1) t) := by
      refine Summable.of_norm_bounded (summable_nat_add_one_mul_pow (abs_nonneg y) hy) ?_
      intro l
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (l:ℝ) + 1)]
      exact mul_le_of_le_one_right (by positivity) (abs_legendre_le_one (l + 1) ht)
    let D := ∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t
    have h1 : D = legendre 1 t + ∑' l : ℕ, ((l:ℝ) + 2) * y^(l + 1) * legendre (l + 2) t := by
      dsimp [D]
      rw [hsd.tsum_eq_zero_add]
      simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one, one_mul, Nat.cast_add, Nat.cast_one]
      congr 1; apply tsum_congr; intro l; ring
    have h2 : (-2 * y * t) * D = ∑' l : ℕ, (-2 * ((l:ℝ) + 1) * t) * y^(l + 1) * legendre (l + 1) t := by
      dsimp [D]
      rw [← tsum_mul_left]
      apply tsum_congr; intro l; rw [pow_succ]; ring
    have h3 : y^2 * D = ∑' l : ℕ, ((l:ℝ) + 1) * y^(l + 2) * legendre (l + 1) t := by
      dsimp [D]
      rw [← tsum_mul_left]
      apply tsum_congr; intro l; rw [pow_succ, pow_succ]; ring
    have hsC : Summable (fun l : ℕ => (l : ℝ) * y^(l + 1) * legendre l t) := by
      have hs : Summable (fun l : ℕ => ((l:ℝ) + 1) * y^(l + 2) * legendre (l + 1) t) := by
        have := hsd.mul_left (y^2)
        convert this using 1; funext l; rw [pow_succ, pow_succ]; ring
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hs
    have h3' : y^2 * D = ∑' l : ℕ, (l : ℝ) * y^(l + 1) * legendre l t := by
      rw [h3, hsC.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    have h4 : (-t) * F y = (-t) * legendre 0 t + ∑' l : ℕ, (-t) * y^(l + 1) * legendre (l + 1) t := by
      dsimp [F]
      rw [hsf.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
      simp only [pow_zero, one_mul]
      congr 1; apply tsum_congr; intro l; ring
    have h5 : y * F y = ∑' l : ℕ, y^(l + 1) * legendre l t := by
      dsimp [F]
      rw [← tsum_mul_left]
      apply tsum_congr; intro l; rw [pow_succ]; ring
    have hsA : Summable (fun l : ℕ => ((l:ℝ) + 2) * y^(l + 1) * legendre (l + 2) t) := by
      have := (summable_nat_add_iff 1).mpr hsd
      convert this using 1; funext l; push_cast; ring
    have hsB : Summable (fun l : ℕ => (-2 * ((l:ℝ) + 1) * t) * y^(l + 1) * legendre (l + 1) t) := by
      have := hsd.mul_left (-2 * y * t)
      convert this using 1; funext l; rw [pow_succ]; ring
    have hsD : Summable (fun l : ℕ => (-t) * y^(l + 1) * legendre (l + 1) t) := by
      have := ((summable_nat_add_iff 1).mpr hsf).mul_left (-t)
      convert this using 1; funext l; ring
    have hsE : Summable (fun l : ℕ => y^(l + 1) * legendre l t) := by
      have := hsf.mul_left y
      convert this using 1; funext l; rw [pow_succ]; ring
    have hcomb : (1 - 2 * y * t + y^2) * D + (y - t) * F y =
        (legendre 1 t - t * legendre 0 t) +
        ∑' l : ℕ, y^(l + 1) * (((l:ℝ) + 2) * legendre (l + 2) t -
          (2 * (l:ℝ) + 3) * t * legendre (l + 1) t + ((l:ℝ) + 1) * legendre l t) := by
      have hlhs : (1 - 2 * y * t + y^2) * D + (y - t) * F y =
          D + (-2 * y * t) * D + y^2 * D + (-t) * F y + y * F y := by ring
      rw [hlhs, h2, h3', h1, h4, h5]
      have htsum_eq :
          (∑' l : ℕ, ((l:ℝ) + 2) * y^(l + 1) * legendre (l + 2) t) +
          (∑' l : ℕ, (-2 * ((l:ℝ) + 1) * t) * y^(l + 1) * legendre (l + 1) t) +
          (∑' l : ℕ, (l : ℝ) * y^(l + 1) * legendre l t) +
          (∑' l : ℕ, (-t) * y^(l + 1) * legendre (l + 1) t) +
          (∑' l : ℕ, y^(l + 1) * legendre l t) =
          ∑' l : ℕ, y^(l + 1) * (((l:ℝ) + 2) * legendre (l + 2) t -
            (2 * (l:ℝ) + 3) * t * legendre (l + 1) t + ((l:ℝ) + 1) * legendre l t) := by
        rw [← hsA.tsum_add hsB, ← (hsA.add hsB).tsum_add hsC,
          ← ((hsA.add hsB).add hsC).tsum_add hsD,
          ← (((hsA.add hsB).add hsC).add hsD).tsum_add hsE]
        apply tsum_congr; intro l; ring
      linarith
    rw [hcomb, legendre_one, legendre_zero]
    simp_rw [legendre_recurrence, mul_zero, tsum_zero]
    ring
  let g (y : ℝ) : ℝ := Real.sqrt (1 - 2 * y * t + y^2) * F y
  have hg_deriv (y : ℝ) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt g 0 y := by
    have hy' : |y| < 1 := abs_lt.mpr hy
    have hqpos := hquad_pos y hy'
    have hq_deriv : HasDerivAt (fun z : ℝ => 1 - 2 * z * t + z^2) (2 * (y - t)) y := by
      have h1 : HasDerivAt (fun z : ℝ => 1 - 2 * z * t) (-2 * t) y := by
        have hlin : HasDerivAt (fun z : ℝ => 2 * z * t) (2 * 1 * t) y :=
          ((hasDerivAt_id y).const_mul 2).mul_const t
        have hsub : HasDerivAt (fun z : ℝ => (1:ℝ) - 2 * z * t) (0 - 2 * 1 * t) y :=
          (hasDerivAt_const y (1:ℝ)).sub hlin
        convert hsub using 1; ring
      have h2 : HasDerivAt (fun z : ℝ => z^2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert h1.add h2 using 1; ring
    have hsq_deriv : HasDerivAt (fun z : ℝ => Real.sqrt (1 - 2 * z * t + z^2))
        ((y - t) / Real.sqrt (1 - 2 * y * t + y^2)) y := by
      convert hq_deriv.sqrt hqpos.ne' using 1
      have hne : Real.sqrt (1 - 2 * y * t + y^2) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      field_simp
    have hprod := hsq_deriv.mul (hderiv y hy')
    convert hprod using 1
    have hne : Real.sqrt (1 - 2 * y * t + y^2) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hsq : Real.sqrt (1 - 2 * y * t + y^2)^2 = 1 - 2 * y * t + y^2 := Real.sq_sqrt hqpos.le
    have ho := hode y hy'
    symm
    calc (y - t) / Real.sqrt (1 - 2 * y * t + y^2) * F y +
          Real.sqrt (1 - 2 * y * t + y^2) * (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t)
        = (Real.sqrt (1 - 2 * y * t + y^2)^2 * (∑' l : ℕ, ((l:ℝ) + 1) * y^l * legendre (l + 1) t) +
            (y - t) * F y) / Real.sqrt (1 - 2 * y * t + y^2) := by
          field_simp; ring
      _ = 0 := by rw [hsq, ho, zero_div]
  have hg_const : g r = g 0 := by
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · have hsub : Set.Icc r 0 ⊆ Set.Ioo (-1:ℝ) 1 := by
        intro y ⟨hy1, hy2⟩
        have hr' := abs_lt.mp hr
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
        (fun y hy => (hg_deriv y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg_deriv y (hsub ⟨hy.1.le, hy.2.le⟩))
      have hne : (0 : ℝ) - r ≠ 0 := by linarith
      rw [eq_comm, div_eq_zero_iff] at hc
      linarith [hc.resolve_right hne]
    · rfl
    · have hsub : Set.Icc 0 r ⊆ Set.Ioo (-1:ℝ) 1 := by
        intro y ⟨hy1, hy2⟩
        have hr' := abs_lt.mp hr
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hgt
        (fun y hy => (hg_deriv y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy => hg_deriv y (hsub ⟨hy.1.le, hy.2.le⟩))
      have hne : r - 0 ≠ 0 := by linarith
      rw [eq_comm, div_eq_zero_iff] at hc
      linarith [hc.resolve_right hne]
  have hg0 : g 0 = 1 := by
    dsimp [g, F]
    rw [tsum_eq_single 0]
    · simp [legendre_zero]
    · intro l hl; simp [zero_pow hl]
  rw [hg0] at hg_const
  have hqpos := hquad_pos r hr
  have hFr : F r = 1 / Real.sqrt (1 - 2 * r * t + r^2) := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hqpos).ne').mpr
    dsimp [g] at hg_const
    linarith
  rw [← hFr]
  exact (hsummable r hr).hasSum

end W4Ionization.Universal
