module

public import FormalChemResearch.UniversalIonization.Screening.LegendreSphere.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal
open MeasureTheory Polynomial
open scoped InnerProductSpace ENNReal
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

def dirToPos (x : Direction) : Position := WithLp.toLp 2 x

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

theorem summable_nat_add_one_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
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

end AtomicIonization.Universal
