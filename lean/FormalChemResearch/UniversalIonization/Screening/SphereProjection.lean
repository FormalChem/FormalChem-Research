module

public import FormalChemResearch.UniversalIonization.Screening.CoulombVariation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

open MeasureTheory ProbabilityTheory Polynomial
open scoped InnerProductSpace

noncomputable def unitVector (x : Position) : Position := ‖x‖⁻¹ • x

private theorem unitVector_measurable : Measurable unitVector := by
  change Measurable (fun x : Position => ‖x‖⁻¹ • x)
  fun_prop

noncomputable def sphereLaw : Measure Position := (stdGaussian Position).map unitVector

instance : IsProbabilityMeasure sphereLaw :=
  (Measure.isProbabilityMeasure_map_iff unitVector_measurable.aemeasurable).mpr inferInstance

theorem sphereLaw_unit : ∀ᵐ x ∂sphereLaw, ‖x‖ = 1 := by
  have hzero : stdGaussian Position {0} = 0 := by
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
    rw [← map_pi_eq_stdGaussian (ι := Fin 3)]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    convert measure_singleton (μ := Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) 0 using 2
    ext x
    simp
  rw [sphereLaw,ae_map_iff unitVector_measurable.aemeasurable (by measurability)]
  have ha : ∀ᵐ x ∂stdGaussian Position, x ≠ 0 := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [ha] with x hx
  simp [unitVector,norm_smul,norm_ne_zero_iff.mpr hx]

theorem sphereLaw_isometry (U : Position ≃ₗᵢ[ℝ] Position) : sphereLaw.map U = sphereLaw := by
  have comm : U ∘ unitVector = unitVector ∘ U := by
    funext x
    simp [unitVector]
  rw [sphereLaw, Measure.map_map U.continuous.measurable unitVector_measurable,comm,
    ← Measure.map_map unitVector_measurable U.continuous.measurable, stdGaussian_map]

noncomputable def axis (i : Fin 3) : Position := PiLp.single 2 i 1

private theorem axis_inner (i : Fin 3) (x : Position) : ⟪axis i,x⟫_ℝ = x i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem equal_norm_projection {v w : Position} (hvw : ‖v‖ = ‖w‖) :
    sphereLaw.map (fun x => ⟪v,x⟫_ℝ) = sphereLaw.map (fun x => ⟪w,x⟫_ℝ) := by
  let U := (ℝ ∙ (v-w))ᗮ.reflection
  have huv : U v = w := Submodule.reflection_sub hvw
  conv_rhs => rw [← sphereLaw_isometry U]
  rw [Measure.map_map (by fun_prop) U.continuous.measurable]
  congr 1
  funext x
  simp [← huv,U.inner_map_map]

noncomputable def moment (n : ℕ) : ℝ := ∫ x, (x 2)^n ∂sphereLaw

private theorem projection_moment (v : Position) (n : ℕ) :
    ∫ x, ⟪v,x⟫_ℝ^n ∂sphereLaw = ‖v‖^n*moment n := by
  let y := ‖v‖ • axis 2
  have hy : ‖y‖ = ‖v‖ := by simp [y,axis,norm_smul]
  have h := congrArg (fun μ : Measure ℝ => ∫ a, a^n ∂μ) (equal_norm_projection hy.symm)
  have pushforward (a : Position) : (∫ r, r^n ∂(sphereLaw.map (fun x => ⟪a,x⟫_ℝ))) =
      ∫ x, ⟪a,x⟫_ℝ^n ∂sphereLaw := integral_map (by fun_prop) (by fun_prop)
  change (∫ r, r^n ∂(sphereLaw.map (fun x => ⟪v,x⟫_ℝ))) =
    ∫ r, r^n ∂(sphereLaw.map (fun x => ⟪y,x⟫_ℝ)) at h
  rw [pushforward,pushforward] at h
  rw [h]
  simp [y,real_inner_smul_left,axis_inner,mul_pow,
    MeasureTheory.integral_const_mul,moment]

private theorem coord_bound (i : Fin 3) : ∀ᵐ x ∂sphereLaw, |x i| ≤ 1 := by
  filter_upwards [sphereLaw_unit] with x hx
  rw [← axis_inner i]
  simpa [axis,hx] using abs_real_inner_le_norm (axis i) x

private theorem mixed_integrable (i : Fin 3) (a b : ℕ) :
    Integrable (fun x : Position => (x i)^a*(x 2)^b) sphereLaw := by
  apply (integrable_const (μ := sphereLaw) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [coord_bound i,coord_bound 2] with x hi hj
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
  exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) hi) (pow_le_one₀ (abs_nonneg _) hj)
    (by positivity) zero_le_one).trans (by simp)

private theorem poly_projection (i : Fin 3) (n : ℕ) (z : ℝ) :
    ∫ x, (z*x i+x 2)^n ∂sphereLaw =
      ∑ k ∈ Finset.range (n+1), ((n.choose k : ℝ)*∫ x, (x i)^k*(x 2)^(n-k) ∂sphereLaw)*z^k := by
  have h (x : Position) : (z*x i+x 2)^n = ∑ k ∈ Finset.range (n+1),
      ((n.choose k:ℝ)*z^k)*((x i)^k*(x 2)^(n-k)) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow]
    ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun k _ => (mixed_integrable i k (n-k)).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [MeasureTheory.integral_const_mul]
  ring

private theorem mixed_moment (n : ℕ) (i : Fin 3) (hi : i ≠ 2) :
    (2*n+1:ℝ)*(∫ x : Position, (x i)^2*(x 2)^(2*n) ∂sphereLaw) = moment (2*(n+1)) := by
  let N := 2*(n+1)
  let f (k : ℕ) := (N.choose k:ℝ)*(∫ x : Position, (x i)^k*(x 2)^(N-k) ∂sphereLaw)
  have E (z : ℝ) : (∑ k ∈ Finset.range (N+1), f k*z^k) = (1+z^2)^(n+1)*moment N := by
    rw [← poly_projection i N z]
    let v : Position := z • axis i + axis 2
    have hh (x : Position) : z*x i+x 2 = ⟪v,x⟫_ℝ := by
      simp [v,inner_add_left,real_inner_smul_left,axis_inner]
    simp_rw [hh]
    rw [projection_moment]
    have horth : ⟪axis i,axis 2⟫_ℝ = 0 := by
      rw [axis_inner]
      simp [axis,Ne.symm hi]
    have hv : ‖v‖^2 = 1+z^2 := by
      rw [show v = z • axis i + axis 2 by rfl,norm_add_sq_real,real_inner_smul_left,horth]
      simp [axis,norm_smul,sq_abs]
      ring
    rw [show N = 2*(n+1) by rfl, pow_mul,hv]
  have pol : (∑ k ∈ Finset.range (N+1), C (f k)*X^k : ℝ[X]) =
      C (moment N)*(1+X^2)^(n+1) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X]
    rw [E z,mul_comm]
  have H := congrArg (fun p : ℝ[X] => p.coeff 2) pol
  have hx : ((1+(Polynomial.X:ℝ[X])^2)^(n+1)).coeff 2 = ((n+1:ℕ):ℝ) := by
    have hx' := Polynomial.coeff_expand_mul (R := ℝ) (by decide : 0 < 2)
      (((Polynomial.X:ℝ[X])+1)^(n+1)) 1
    rw [Polynomial.coeff_X_add_one_pow,Nat.choose_one_right] at hx'
    simpa [map_pow,map_add,Polynomial.expand_X,add_comm] using hx'
  have hn : 2 < N+1 := by dsimp [N]; omega
  have hc : ((2*(n+1)).choose 2:ℝ) = ((n:ℝ)+1)*(2*n+1) := by
    have eq : (2*(n+1)).choose 2 = (n+1)*(2*n+1) := by
      rw [Nat.choose_two_right,show 2*(n+1)-1 = 2*n+1 by omega,
        show 2*(n+1)*(2*n+1) = ((n+1)*(2*n+1))*2 by ring]
      omega
    exact_mod_cast eq
  have hp : 0 < (n:ℝ)+1 := by positivity
  apply mul_left_cancel₀ hp.ne'
  have H' : f 2 = moment N*(n+1:ℕ) := by
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul,hx,hn] using H
  dsimp [f] at H'
  rw [show N-2 = 2*n by dsimp [N]; omega] at H'
  change ((2*(n+1)).choose 2:ℝ)*_ = _ at H'
  rw [hc] at H'
  push_cast at H'
  linear_combination H'

private theorem moment_recurrence (n : ℕ) :
    (2*(n:ℝ)+3)*moment (2*(n+1)) = (2*n+1)*moment (2*n) := by
  let f (i : Fin 3) (x : Position) := (x i)^2*(x 2)^(2*n)
  have sumsq : ∀ᵐ x ∂sphereLaw, (x 2)^(2*n) = f 0 x + f 1 x + f 2 x := by
    filter_upwards [sphereLaw_unit] with x hx
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hx,Fin.sum_univ_three] at h
    dsimp [f]
    linear_combination -(x 2)^(2*n)*h.symm
  have sumint := integral_congr_ae sumsq
  have hadd01 : Integrable (fun x => f 0 x + f 1 x) sphereLaw :=
    (mixed_integrable 0 2 (2*n)).add (mixed_integrable 1 2 (2*n))
  rw [integral_add hadd01 (mixed_integrable 2 2 (2*n)),
      integral_add (mixed_integrable 0 2 (2*n)) (mixed_integrable 1 2 (2*n))] at sumint
  have hlast : (∫ x, f 2 x ∂sphereLaw) = moment (2*(n+1)) := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp [f]
    rw [← pow_add,show 2+2*n = 2*(n+1) by omega]
  rw [hlast] at sumint
  change moment (2*n) = _ at sumint
  have h0 := mixed_moment n 0 (by decide)
  have h1 := mixed_moment n 1 (by decide)
  dsimp [f] at sumint
  linear_combination -(2*(n:ℝ)+1)*sumint - h0 - h1

theorem sphereLaw_even_moment (n : ℕ) :
    ∫ x : Position, (x 2)^(2*n) ∂sphereLaw = 1/(2*(n:ℝ)+1) := by
  change moment (2*n) = _
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    have h := moment_recurrence n
    rw [ih] at h
    push_cast
    have hp : (2*(n:ℝ)+1) ≠ 0 := by positivity
    field_simp [hp] at h
    apply (eq_div_iff (by positivity)).mpr
    nlinarith only [h,show 0 < 2*(n:ℝ)+1 by positivity]

theorem sphereLaw_odd_moment (n : ℕ) :
    ∫ x : Position, (x 2)^(2*n+1) ∂sphereLaw = 0 := by
  have h := projection_moment (-(axis 2)) (2*n+1)
  simp only [inner_neg_left,axis_inner,norm_neg] at h
  have hnorm : ‖axis 2‖ = 1 := by simp [axis]
  rw [hnorm,one_pow,one_mul] at h
  have hneg (a : ℝ) : (-a)^(2*n+1) = -(a^(2*n+1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]
    ring
  simp_rw [hneg] at h
  rw [integral_neg] at h
  unfold moment at h
  linarith

end AtomicIonization.Universal
