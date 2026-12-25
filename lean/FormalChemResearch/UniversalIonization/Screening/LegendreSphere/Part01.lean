module

public import FormalChemResearch.UniversalIonization.Screening.SphereProjection
public import FormalChemResearch.UniversalIonization.Screening.AngularMoments
public import FormalChemResearch.UniversalIonization.Screening.ThreeChannelEnergy

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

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

theorem linear_natDegree {a b : ℝ} (ha : a ≠ 0) :
    (C a * X + C b : ℝ[X]).natDegree = 1 := by
  have h1 : (C a * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X a ha
  have h2 : (C b : ℝ[X]).natDegree < (C a * X : ℝ[X]).natDegree := by simp [h1]
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

theorem linear_leadingCoeff {a b : ℝ} (ha : a ≠ 0) :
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

theorem rot2_apply (θ : ℝ) (x : Position) :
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

theorem sphereLaw_legendre_orthog_inner_pow {l j : ℕ} (hj : j < l)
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

theorem sphereLaw_legendre_axis_poly (l : ℕ) :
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

end AtomicIonization.Universal
