import PerdewSunSchurPSD6.S6TruncationSet
import PerdewSunSchurPSD6.S6HankelPair
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace ComplexConjugate ENNReal Topology
namespace PerdewSunSchurPSD6

/-- Damping factor `e^{-ε‖k‖²}` used to regularise the Newton–Yukawa expansion. -/
def damp6 (ε : ℝ) (k : PerdewSunSchurPSD.Space) : ℝ := Real.exp (-ε*‖k‖^2)

/-- The damping factor is a Gaussian, hence integrable. -/
theorem damp6_int {ε : ℝ} (hε : 0 < ε) : Integrable (damp6 ε) := by
  have h := gauss_int 0 (b := ε) hε
  show Integrable (fun k : PerdewSunSchurPSD.Space => Real.exp (-ε*‖k‖^2))
  simpa only [pow_zero, one_mul] using h

theorem damp6_nn (ε : ℝ) (k : PerdewSunSchurPSD.Space) : 0 ≤ damp6 ε k :=
  (Real.exp_pos _).le

theorem damp6_le {ε : ℝ} (hε : 0 ≤ ε) (k : PerdewSunSchurPSD.Space) : damp6 ε k ≤ 1 := by
  rw [damp6, Real.exp_le_one_iff]
  have : 0 ≤ ε * ‖k‖^2 := mul_nonneg hε (sq_nonneg _)
  linarith

/-- Yukawa form factor `a²/(a²+‖k‖²)`. -/
def yFeature6 (a : ℝ) (k : PerdewSunSchurPSD.Space) : ℝ := a^2/(a^2+‖k‖^2)

/-- Newton-type majorant `(1+A²)²/(1+‖k‖²)²`, integrable in three dimensions. -/
def yMajor6 (A : ℝ) (k : PerdewSunSchurPSD.Space) : ℝ := (1+A^2)^2 * ((1+‖k‖^2)^2)⁻¹

theorem yMajor6_int (A : ℝ) : Integrable (yMajor6 A) := by
  have hi : Integrable
      (fun k : PerdewSunSchurPSD.Space => (1+‖k‖^2)^(-(4:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [PerdewSunSchurPSD.Space])
  rw [show -(4:ℝ)/2 = -2 by norm_num] at hi
  simp_rw [fun k : PerdewSunSchurPSD.Space => Real.rpow_neg (show 0 ≤ 1+‖k‖^2 by positivity) (2:ℝ),
    Real.rpow_two] at hi
  exact hi.const_mul _

theorem yFeature6_nn (a : ℝ) (k : PerdewSunSchurPSD.Space) : 0 ≤ yFeature6 a k := by
  unfold yFeature6
  positivity

theorem yFeature6_le (a : ℝ) (k : PerdewSunSchurPSD.Space) : ‖yFeature6 a k‖ ≤ 1 := by
  unfold yFeature6
  rw [Real.norm_of_nonneg (by positivity)]
  rcases (show 0 ≤ a^2+‖k‖^2 by positivity).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- Uniform Newton majorant: the product of two Yukawa form factors with rates bounded by `A` is
dominated by the single integrable profile `yMajor6 A`, uniformly in the parameters. -/
theorem yMajor6_bound {a b A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haA : a ≤ A) (hbA : b ≤ A) (k : PerdewSunSchurPSD.Space) :
    ‖yFeature6 a k * yFeature6 b k‖ ≤ yMajor6 A k := by
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ A) : ‖yFeature6 t k‖ ≤ (1+A^2)/(1+‖k‖^2) := by
    unfold yFeature6
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht' 2) (sq_nonneg ‖k‖),
      mul_nonneg (sq_nonneg A) (sq_nonneg t)]
  rw [norm_mul, yMajor6, ← div_eq_mul_inv, ← div_pow, sq ((1+A^2)/(1+‖k‖^2))]
  exact mul_le_mul (h a ha haA) (h b hb hbA) (norm_nonneg _) (by positivity)

theorem yPair6_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable fun k : PerdewSunSchurPSD.Space => yFeature6 a k * yFeature6 b k :=
  (yMajor6_int (max a b)).mono' (by unfold yFeature6; fun_prop)
    (.of_forall (yMajor6_bound ha hb (le_max_left _ _) (le_max_right _ _)))

/-- Damped transform with the certificate normalisation `(2π)^{-3}`. -/
def dampFT6 (ε : ℝ) (f : PerdewSunSchurPSD.Space → ℝ) (w : PerdewSunSchurPSD.Space) : ℝ :=
  (∫ k, damp6 ε k * f k * Real.cos ⟪w,k⟫) / (2*Real.pi)^3

/-- Undamped transform with the certificate normalisation `(2π)^{-3}`. -/
def invCos6 (f : PerdewSunSchurPSD.Space → ℝ) (w : PerdewSunSchurPSD.Space) : ℝ :=
  (∫ k, f k * Real.cos ⟪w,k⟫) / (2*Real.pi)^3

/-- **Dominated convergence for the damping factor.**  For every integrable `f` the damped
transform converges to the undamped one as `ε → 0⁺`. -/
theorem invCos6_limit {f : PerdewSunSchurPSD.Space → ℝ} (hf : Integrable f)
    (w : PerdewSunSchurPSD.Space) :
    Tendsto (fun ε : ℝ => dampFT6 ε f w) (𝓝[>] 0) (𝓝 (invCos6 f w)) := by
  unfold dampFT6 invCos6
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun k => ‖f k‖) _ _ hf.norm
  · filter_upwards with k
    simpa [damp6] using
      (show Continuous (fun ε : ℝ => damp6 ε k * f k * Real.cos ⟪w,k⟫) by
        unfold damp6; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  · exact .of_forall fun ε => ((show Continuous (damp6 ε) by unfold damp6; fun_prop
      ).aestronglyMeasurable.mul hf.aestronglyMeasurable).mul (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with k
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (damp6_nn ε k)]
    exact (mul_le_of_le_one_right (mul_nonneg (damp6_nn ε k) (norm_nonneg _))
      (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (damp6_le hε.le k))

/-- **Single Yukawa limit.**  The damped single-column transform converges to `yukawaSingle` at every
non-zero momentum. -/
theorem yukawa_single_limit {a : ℝ} (ha : 0 < a) (w : PerdewSunSchurPSD.Space) (hw : 0 < ‖w‖) :
    Tendsto (fun ε : ℝ =>
      (∫ k : PerdewSunSchurPSD.Space, damp6 ε k * yFeature6 a k * Real.cos ⟪w,k⟫) /
        (2*Real.pi)^3) (𝓝[>] 0) (𝓝 (PerdewSunSchurPSD.yukawaSingle a ‖w‖)) :=
  PerdewSunSchurPSD.yukawa_fourier_damped_limit ha w hw

/-- **Off-diagonal pair Yukawa limit** (`a < b`). -/
theorem yukawa_pair_limit_offdiag {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (w : PerdewSunSchurPSD.Space) (hw : 0 < ‖w‖) :
    Tendsto (fun ε : ℝ =>
      (∫ k : PerdewSunSchurPSD.Space, damp6 ε k * (yFeature6 a k * yFeature6 b k) *
        Real.cos ⟪w,k⟫) / (2*Real.pi)^3) (𝓝[>] 0) (𝓝 (PerdewSunSchurPSD.yukawaPair a b ‖w‖)) := by
  have hb : 0 < b := ha.trans hab
  have hdc := invCos6_limit (yPair6_int ha hb) w
  have hval : invCos6 (fun k => yFeature6 a k * yFeature6 b k) w
      = PerdewSunSchurPSD.yukawaPair a b ‖w‖ := by
    unfold invCos6
    simp only [yFeature6]
    exact PerdewSunSchurPSD.yukawa_pair_fourier ha hb w hw
  simpa only [dampFT6, hval] using hdc

/-- **Confluent diagonal Yukawa limit** (`a = b`): the double pole contributes the squared rate and
the exact prefactor `a³/(8π)`. -/
theorem yukawa_pair_limit_diag {a : ℝ} (ha : 0 < a) (w : PerdewSunSchurPSD.Space)
    (hw : 0 < ‖w‖) :
    Tendsto (fun ε : ℝ =>
      (∫ k : PerdewSunSchurPSD.Space, damp6 ε k * (yFeature6 a k * yFeature6 a k) *
        Real.cos ⟪w,k⟫) / (2*Real.pi)^3) (𝓝[>] 0)
      (𝓝 (a^3 / (8*Real.pi) * Real.exp (-a*‖w‖))) := by
  have hdc := invCos6_limit (yPair6_int ha ha) w
  have hval : invCos6 (fun k => yFeature6 a k * yFeature6 a k) w
      = a^3 / (8*Real.pi) * Real.exp (-a*‖w‖) := by
    unfold invCos6
    simp only [yFeature6]
    rw [PerdewSunSchurPSD.yukawa_pair_fourier ha ha w hw,
      PerdewSunSchurPSD.yukawaPair_equal a ‖w‖ ha]
  simpa only [dampFT6, hval] using hdc

/-- **Uniform-in-`ε` Newton domination.**  For every `ε ∈ (0, 1]` the damped Yukawa pair factor is
dominated by the single integrable profile `yMajor6 A`, independently of `ε`. -/
theorem yukawa_uniform_domination {a b A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haA : a ≤ A) (hbA : b ≤ A) {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (k : PerdewSunSchurPSD.Space) :
    ‖damp6 ε k * yFeature6 a k * yFeature6 b k‖ ≤ yMajor6 A k := by
  have h1 : ‖damp6 ε k * yFeature6 a k * yFeature6 b k‖
      = damp6 ε k * (yFeature6 a k * yFeature6 b k) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (damp6_nn ε k),
      abs_of_nonneg (yFeature6_nn a k), abs_of_nonneg (yFeature6_nn b k)]
    ring
  rw [h1]
  have h2 : yFeature6 a k * yFeature6 b k ≤ yMajor6 A k := by
    calc yFeature6 a k * yFeature6 b k = ‖yFeature6 a k * yFeature6 b k‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (yFeature6_nn a k) (yFeature6_nn b k))]
      _ ≤ yMajor6 A k := yMajor6_bound ha hb haA hbA k
  exact (mul_le_of_le_one_left (mul_nonneg (yFeature6_nn a k) (yFeature6_nn b k))
    (damp6_le hε.le k)).trans h2

/-- **Complex-weight Newton domination.**  Complex amplitudes enter the dominating function only
through their modulus `‖c‖`. -/
theorem yukawa_complex_weight_domination {a b A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haA : a ≤ A) (hbA : b ≤ A) (c : ℂ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (k : PerdewSunSchurPSD.Space) :
    ‖c * ((damp6 ε k * yFeature6 a k * yFeature6 b k : ℝ) : ℂ)‖ ≤ ‖c‖ * yMajor6 A k := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg (damp6_nn ε k) (yFeature6_nn a k))
      (yFeature6_nn b k))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  calc damp6 ε k * yFeature6 a k * yFeature6 b k
      = ‖damp6 ε k * yFeature6 a k * yFeature6 b k‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (damp6_nn ε k)
          (yFeature6_nn a k)) (yFeature6_nn b k))]
    _ ≤ yMajor6 A k := yukawa_uniform_domination ha hb haA hbA hε hε1 k

/-- **Complex-weighted pair limit.**  A complex amplitude scales the off-diagonal pair limit. -/
theorem yukawa_pair_limit_complex {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c : ℂ) (w : PerdewSunSchurPSD.Space) (hw : 0 < ‖w‖) :
    Tendsto (fun ε : ℝ => c * (((∫ k : PerdewSunSchurPSD.Space,
        damp6 ε k * (yFeature6 a k * yFeature6 b k) * Real.cos ⟪w,k⟫) /
          (2*Real.pi)^3 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (c * (PerdewSunSchurPSD.yukawaPair a b ‖w‖ : ℂ))) := by
  have h := yukawa_pair_limit_offdiag ha hab w hw
  have hc := (Complex.continuous_ofReal.tendsto (PerdewSunSchurPSD.yukawaPair a b ‖w‖)).comp h
  simpa only [Function.comp_apply] using hc.const_mul c

/-! ## Part A: elementary analytic inputs -/

/-- **Oddness cancellation.**  A radial (even) weight integrates to zero against `sin ⟪w,·⟫`. -/
theorem integral_even_mul_sin_zero {E : PerdewSunSchurPSD.Space → ℝ}
    (hE : ∀ k, E (-k) = E k) (w : PerdewSunSchurPSD.Space) :
    ∫ k : PerdewSunSchurPSD.Space, E k * Real.sin ⟪w, k⟫ = 0 := by
  have hodd : ∀ k : PerdewSunSchurPSD.Space,
      E (-k) * Real.sin ⟪w, -k⟫ = -(E k * Real.sin ⟪w, k⟫) := by
    intro k
    rw [hE k, inner_neg_right, Real.sin_neg]
    ring
  have h1 : (∫ k : PerdewSunSchurPSD.Space, E (-k) * Real.sin ⟪w, -k⟫)
      = ∫ k : PerdewSunSchurPSD.Space, E k * Real.sin ⟪w, k⟫ :=
    integral_neg_eq_self
      (fun k : PerdewSunSchurPSD.Space => E k * Real.sin ⟪w, k⟫) volume
  simp_rw [hodd] at h1
  rw [integral_neg, neg_eq_iff_add_eq_zero, ← two_mul] at h1
  linarith [h1]

/-- **Uniform Gaussian-feature bound.**  Writing `x = ‖k‖²/(4p) ≥ 0`, the feature is `x^d e^{-x}`,
which is bounded by `d!` for **every** `p > 0` and **every** `k`.  This removes all dependence on
`p_min`/`p_max`. -/
theorem hFeature6_abs_le {p : ℝ} (hp : 0 < p) (d : ℕ) (k : PerdewSunSchurPSD.Space) :
    0 ≤ hFeature6 p d k ∧ hFeature6 p d k ≤ (Nat.factorial d : ℝ) := by
  have hshape : (‖k‖ ^ 2 / (4 * p)) ^ d * Real.exp (-(‖k‖ ^ 2 / (4 * p))) = hFeature6 p d k :=
    hFeature6_shape p d k
  have hx : (0 : ℝ) ≤ ‖k‖ ^ 2 / (4 * p) := by positivity
  have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  refine ⟨hshape ▸ mul_nonneg (pow_nonneg hx d) (Real.exp_pos _).le, hshape ▸ ?_⟩
  have h := Real.pow_div_factorial_le_exp (‖k‖ ^ 2 / (4 * p)) hx d
  rw [div_le_iff₀ hfac] at h
  have he := Real.exp_pos (‖k‖ ^ 2 / (4 * p))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he]
  linarith [h]

/-- **Three-dimensional Gaussian cosine transform.** -/
theorem gauss_cos_int6 (w : PerdewSunSchurPSD.Space) {b : ℝ} (hb : 0 < b) :
    ∫ k : PerdewSunSchurPSD.Space, Real.exp (-b * ‖k‖ ^ 2) * Real.cos ⟪w, k⟫
      = (Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-‖w‖ ^ 2 / (4 * b)) := by
  let f (k : PerdewSunSchurPSD.Space) := Complex.exp (-(b:ℂ)*‖k‖^2 + Complex.I*⟪w,k⟫)
  have hf : Integrable f :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < (b:ℂ).re from hb) _ _
  have he (k : PerdewSunSchurPSD.Space) : (f k).re = Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ := by
    simp [f, Complex.exp_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  simp_rw [← he]
  rw [show (∫ k, (f k).re) = (∫ k, f k).re from integral_re hf]
  have eq := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (show 0 < (b:ℂ).re from hb) Complex.I w
  change (∫ k, f k) = _ at eq
  rw [eq]
  have hc : (((Real.pi/b)^(3/2:ℝ):ℝ):ℂ) = ((Real.pi:ℂ)/b)^(3/2:ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  simp only [Fintype.card_fin, Nat.cast_ofNat, ← hc, Complex.I_sq, neg_one_mul]
  have hr : (-((‖w‖:ℂ)^2)/(4*b)) = ((-‖w‖^2/(4*b):ℝ):ℂ) := by push_cast; rfl
  rw [hr, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Three-dimensional Gaussian sine transform vanishes** by oddness. -/
theorem gauss_sin_int6 (w : PerdewSunSchurPSD.Space) {b : ℝ} (_hb : 0 < b) :
    ∫ k : PerdewSunSchurPSD.Space, Real.exp (-b * ‖k‖ ^ 2) * Real.sin ⟪w, k⟫ = 0 :=
  integral_even_mul_sin_zero (fun k => by simp only [norm_neg]) w

/-- Normalised unit Gaussian weight on momentum space. -/
def muWeight6 (v : PerdewSunSchurPSD.Space) : ℝ :=
  Real.exp (-‖v‖ ^ 2) / Real.pi ^ (3 / 2 : ℝ)

theorem muWeight6_nn (v : PerdewSunSchurPSD.Space) : 0 ≤ muWeight6 v := by
  unfold muWeight6; positivity

theorem muWeight6_even (v : PerdewSunSchurPSD.Space) : muWeight6 (-v) = muWeight6 v := by
  simp only [muWeight6, norm_neg]

theorem muWeight6_eq_heatKernel (v : PerdewSunSchurPSD.Space) :
    muWeight6 v = heatKernel (1 / 4) v := by
  simp only [muWeight6, heatKernel]
  rw [show 4 * Real.pi * (1 / 4) = Real.pi by ring]
  congr 2
  ring

theorem mu_mass6 : ∫ v : PerdewSunSchurPSD.Space, muWeight6 v = 1 := by
  simp_rw [muWeight6_eq_heatKernel]
  exact heat_mass (by norm_num)

/-- Scalar log-frequency attached to a complex Mellin mode, as a function of the auxiliary
Gaussian variable. -/
def omegaMode6 : CMode → PerdewSunSchurPSD.Space → ℝ
  | .phasor ω => fun _ => ω
  | .gauss β _ => fun v =>
      2 * Real.sqrt β * ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), v⟫

/-- **Three-dimensional Bochner mixing.**  The normalised Gaussian weight on `Space` realises
`∫ μ(v) e^{i omegaMode(v) log t} = factor t` for both constructors of `CMode`. -/
theorem phase_mix6 (m : CMode) (t : ℝ) :
    ∫ v : PerdewSunSchurPSD.Space, (muWeight6 v : ℂ) * phase (omegaMode6 m v) t = m.factor t := by
  cases m with
  | phasor ω =>
      simp only [omegaMode6]
      have hm : (∫ a : PerdewSunSchurPSD.Space, (↑(muWeight6 a) : ℂ)) = 1 := by
        have h0 : (∫ a : PerdewSunSchurPSD.Space, (↑(muWeight6 a) : ℂ))
            = ((∫ a : PerdewSunSchurPSD.Space, muWeight6 a : ℝ) : ℂ) := integral_ofReal
        rw [h0, mu_mass6, Complex.ofReal_one]
      rw [integral_mul_const, hm, one_mul]
      rfl
  | gauss β hβ =>
      let e : PerdewSunSchurPSD.Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      let z : PerdewSunSchurPSD.Space := (2 * Real.sqrt β * Real.log t) • e
      have he1 : ‖e‖ = 1 := by simp [e]
      have hz : ∀ v : PerdewSunSchurPSD.Space,
          omegaMode6 (.gauss β hβ) v * Real.log t = ⟪z, v⟫ := by
        intro v
        simp only [omegaMode6, z, e, real_inner_smul_left]
        ring
      have hz3 : ‖z‖ ^ 2 / 4 = β * (Real.log t) ^ 2 := by
        have hnorm : ‖z‖ = |2 * Real.sqrt β * Real.log t| := by
          simp only [z, norm_smul, Real.norm_eq_abs, he1, mul_one]
        rw [hnorm, sq_abs,
          show (2 * Real.sqrt β * Real.log t) ^ 2
              = 4 * (Real.sqrt β ^ 2) * (Real.log t) ^ 2 by ring,
          Real.sq_sqrt hβ.le]
        ring
      have hg : Integrable (fun v : PerdewSunSchurPSD.Space => muWeight6 v) :=
        Integrable.of_integral_ne_zero (by rw [mu_mass6]; exact one_ne_zero)
      have hi1 : Integrable (fun v : PerdewSunSchurPSD.Space => muWeight6 v * Real.cos ⟪z, v⟫) :=
        hg.mul_bdd (by fun_prop) (.of_forall fun _ => Real.abs_cos_le_one _)
      have hi2 : Integrable (fun v : PerdewSunSchurPSD.Space => muWeight6 v * Real.sin ⟪z, v⟫) :=
        hg.mul_bdd (by fun_prop) (.of_forall fun _ => Real.abs_sin_le_one _)
      have hkey : (∫ v : PerdewSunSchurPSD.Space, Real.exp (-‖v‖ ^ 2) * Real.cos ⟪z, v⟫)
          = Real.pi ^ (3 / 2 : ℝ) * Real.exp (-β * (Real.log t) ^ 2) := by
        have h := gauss_cos_int6 z (b := 1) one_pos
        simp only [neg_one_mul] at h
        rw [h, show (Real.pi / 1) ^ (3 / 2 : ℝ) = Real.pi ^ (3 / 2 : ℝ) by norm_num,
          show -‖z‖ ^ 2 / (4 * 1) = -(β * (Real.log t) ^ 2) from by
            rw [show -‖z‖ ^ 2 / (4 * 1) = -(‖z‖ ^ 2 / 4) by ring, hz3]]
        rw [show -(β * (Real.log t) ^ 2) = -β * Real.log t ^ 2 by ring]
      have hcos : (∫ v : PerdewSunSchurPSD.Space, muWeight6 v * Real.cos ⟪z, v⟫)
          = Real.exp (-β * (Real.log t) ^ 2) := by
        rw [show (∫ v : PerdewSunSchurPSD.Space, muWeight6 v * Real.cos ⟪z, v⟫)
            = (∫ v : PerdewSunSchurPSD.Space, Real.exp (-‖v‖ ^ 2) * Real.cos ⟪z, v⟫)
              / Real.pi ^ (3 / 2 : ℝ) from by
          rw [← integral_div]
          exact integral_congr_ae (.of_forall fun v => by
            simp only [muWeight6, div_mul_eq_mul_div])]
        rw [hkey, mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _))]
      have hsin : (∫ v : PerdewSunSchurPSD.Space, muWeight6 v * Real.sin ⟪z, v⟫) = 0 := by
        have h := gauss_sin_int6 z (b := 1) one_pos
        simp only [neg_one_mul] at h
        rw [show (∫ v : PerdewSunSchurPSD.Space, muWeight6 v * Real.sin ⟪z, v⟫)
            = (∫ v : PerdewSunSchurPSD.Space, Real.exp (-‖v‖ ^ 2) * Real.sin ⟪z, v⟫)
              / Real.pi ^ (3 / 2 : ℝ) from by
          rw [← integral_div]
          exact integral_congr_ae (.of_forall fun v => by
            simp only [muWeight6, div_mul_eq_mul_div])]
        rw [h, zero_div]
      have hsplit : ∀ v : PerdewSunSchurPSD.Space,
          (muWeight6 v : ℂ) * phase (omegaMode6 (.gauss β hβ) v) t
            = ((muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ)
              + ((muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ) * Complex.I := by
        intro v
        rw [phase_eq_cos_add_sin, hz v]
        push_cast
        ring
      have hEq : (∫ v : PerdewSunSchurPSD.Space,
            (muWeight6 v : ℂ) * phase (omegaMode6 (.gauss β hβ) v) t)
          = ∫ v : PerdewSunSchurPSD.Space, (((muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ)
              + ((muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ) * Complex.I) :=
        integral_congr_ae (.of_forall hsplit)
      have hInt : (∫ v : PerdewSunSchurPSD.Space, (((muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ)
            + ((muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ) * Complex.I))
          = ((Real.exp (-β * (Real.log t) ^ 2) : ℝ) : ℂ) := by
        rw [show (∫ v : PerdewSunSchurPSD.Space, (((muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ)
              + ((muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ) * Complex.I))
            = (∫ v : PerdewSunSchurPSD.Space, ((muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ))
              + ∫ v : PerdewSunSchurPSD.Space,
                  ((muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ) * Complex.I
            from integral_add hi1.ofReal (hi2.ofReal.mul_const Complex.I)]
        rw [show (∫ v : PerdewSunSchurPSD.Space, ((muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ))
            = ((∫ v : PerdewSunSchurPSD.Space, muWeight6 v * Real.cos ⟪z, v⟫ : ℝ) : ℂ)
            from integral_ofReal]
        rw [integral_mul_const,
          show (∫ v : PerdewSunSchurPSD.Space, ((muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ))
            = ((∫ v : PerdewSunSchurPSD.Space, muWeight6 v * Real.sin ⟪z, v⟫ : ℝ) : ℂ)
            from integral_ofReal,
          hcos, hsin, Complex.ofReal_zero, zero_mul, add_zero]
      rw [hEq, hInt]
      simp only [CMode.factor]

end PerdewSunSchurPSD6

namespace PerdewSunSchurPSD6

open PerdewSunSchurPSD

/-! ## Uniform bounds for the regular entries of the two dictionaries -/

private def spectralMass6 : ℝ := (2*Real.pi)^3

private theorem mass_pos6 : 0 < spectralMass6 := by unfold spectralMass6; positivity

private def heat6 (b r : ℝ) := (Real.pi/b)^(3/2:ℝ) * Real.exp (-r^2/(4*b)) / spectralMass6

private def heatResolvent6 (a r s : ℝ) := Real.exp (-(a^2)*s) * heat6 s r

-- Shifting the Laplace parameter puts the entire regularization in the lower limit.
private theorem damp_y6 {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (w : Space) :
    dampFT6 ε (yFeature6 a) w = a^2*Real.exp (a^2*ε) *
      (∫ t in Ioi ε, heatResolvent6 a ‖w‖ t) ∧
    IntegrableOn (heatResolvent6 a ‖w‖) (Ioi ε) := by
  let f (k : Space) (t : ℝ) := Real.exp (-(a^2)*t) * (damp6 t k * Real.cos ⟪w,k⟫)
  let C := a^2 * Real.exp (a^2*ε)
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi ε))) := by
    apply ((damp6_int he).mul_prod (integrableOn_exp_mul_Ioi
      (by exact neg_neg_of_pos (sq_pos_of_pos ha) : -(a^2) < 0) ε)).mono'
    · unfold Function.uncurry f damp6
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_Ioi (a := ε)))] with z hz
    have hle : ε < z.2 := hz
    simp only [Function.uncurry, f, damp6, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_comm (Real.exp (-(a^2)*z.2))]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
    gcongr
  have hk (k : Space) : damp6 ε k * yFeature6 a k * Real.cos ⟪w,k⟫ =
      C * ∫ t in Ioi ε, f k t := by
    have hf (t : ℝ) : f k t = Real.exp (-(a^2+‖k‖^2)*t)*Real.cos ⟪w,k⟫ := by
      unfold f damp6
      rw [← mul_assoc, ← Real.exp_add, show -(a^2)*t + -t*‖k‖^2 = -(a^2+‖k‖^2)*t by ring]
    simp_rw [hf, integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos
      (show 0 < a^2+‖k‖^2 by positivity))]
    have e : Real.exp (-ε*‖k‖^2) = Real.exp (a^2*ε) * Real.exp (-(a^2+‖k‖^2)*ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold damp6 yFeature6 C
    rw [e, neg_div_neg_eq]
    ring
  have ht : ∀ᵐ t ∂volume.restrict (Ioi ε),
      (∫ k, f k t) / (2*Real.pi)^3 = heatResolvent6 a ‖w‖ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold f damp6 heatResolvent6 heat6 spectralMass6
    rw [integral_const_mul, gauss_cos_int6 w (he.trans ht), mul_div_assoc]
  refine ⟨?_, (hi.integral_prod_right.div_const spectralMass6).congr ht⟩
  unfold dampFT6
  simp_rw [hk]
  rw [integral_const_mul, integral_integral_swap hi, mul_div_assoc, ← integral_div]
  exact congrArg (C * ·) (integral_congr_ae ht)

-- The positive tail is bounded by its limit at the origin. This uses only the
-- single-column transform and avoids evaluating the full heat integral again.
private theorem res_bound6 {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (w : Space) (hw : 0 < ‖w‖) :
    (∫ t in Ioi ε, heatResolvent6 a ‖w‖ t) ≤ Real.exp (-a*‖w‖) / (4*Real.pi*‖w‖) := by
  have hc : Tendsto (fun δ : ℝ => a^2*Real.exp (a^2*δ)) (𝓝[>] 0) (𝓝 (a^2)) := by
    simpa using (show Continuous (fun δ : ℝ => a^2*Real.exp (a^2*δ)) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
  have hl := (yukawa_single_limit ha w hw).div hc (by positivity)
  rw [show yukawaSingle a ‖w‖ / a^2 = Real.exp (-a*‖w‖) / (4*Real.pi*‖w‖) by
    unfold yukawaSingle; field_simp] at hl
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT he] with δ hδ
  obtain ⟨hd,hi⟩ := damp_y6 ha hδ.1 w
  change _ ≤ dampFT6 δ (yFeature6 a) w / (a^2 * Real.exp (a^2*δ))
  rw [hd, mul_div_cancel_left₀ _ (by positivity)]
  refine setIntegral_mono_set hi ?_ (.of_forall fun _ ht => hδ.2.trans_lt ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := hδ.1.trans ht
  change 0 ≤ heatResolvent6 a ‖w‖ t
  unfold heatResolvent6 heat6 spectralMass6
  positivity

-- The second conjunct is uniform in the endpoint scales and in 0 < ε ≤ 1.
private def FtLimit6 (n : ℝ) (f : ℝ → ℝ → Space → ℝ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → ∀ w : Space, 0 < ‖w‖ →
    Tendsto (fun ε => dampFT6 ε (f a b) w) (𝓝[>] 0) (𝓝 (K a b ‖w‖))) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → 0 < b → a ≤ n → b ≤ n →
    ∀ w : Space, 0 < ‖w‖ → ∀ ε ∈ Ioc (0:ℝ) 1, ‖dampFT6 ε (f a b) w‖ ≤ C*(1+‖w‖⁻¹)

private theorem ft_swap6 {n : ℝ} {f : ℝ → ℝ → Space → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (h : FtLimit6 n f K) : FtLimit6 n (fun a b => f b a) (fun a b => K b a) := by
  obtain ⟨hl,C,hC,hb⟩ := h
  exact ⟨fun a b ha hb' => hl b a hb' ha, C,hC,
    fun a b ha hb' ha' hb'' => hb b a hb' ha hb'' ha'⟩

private theorem damp_bound6 {f : Space → ℝ} {ε : ℝ} (he : 0 < ε) (w : Space)
    (hi : Integrable f) :
    ‖dampFT6 ε f w‖ ≤ (∫ k, ‖f k‖) / spectralMass6 := by
  unfold dampFT6
  change ‖_ / spectralMass6‖ ≤ _
  rw [norm_div, Real.norm_of_nonneg mass_pos6.le]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) mass_pos6.le
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi.norm
  filter_upwards with k
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (show 0 ≤ damp6 ε k from (Real.exp_pos _).le)]
  exact (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.abs_cos_le_one _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (damp6_le he.le k))

private theorem ft_integrable6 {n : ℝ} {f : ℝ → ℝ → Space → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a b, 0 < a → 0 < b → Integrable (f a b) ∧
      ∀ w : Space, 0 < ‖w‖ → invCos6 (f a b) w = K a b ‖w‖)
    (C : ℝ) (hC : ∀ a b, 0 < a → 0 < b → a ≤ n → b ≤ n →
      (∫ k, ‖f a b k‖) / spectralMass6 ≤ C) : FtLimit6 n f K := by
  refine ⟨fun a b ha hb w hw => ?_, |C|, abs_nonneg _, fun a b ha hb ha' hb' w _ ε hε => ?_⟩
  · rw [← (h a b ha hb).2 w hw]
    exact invCos6_limit (h a b ha hb).1 w
  · exact (damp_bound6 hε.1 w (h a b ha hb).1).trans ((hC a b ha hb ha' hb').trans
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp))))

private theorem h_norm6 {p : ℝ} (hp : 0 < p) (m : ℕ) (k : Space) :
    ‖hFeature6 p m k‖ ≤ (m.factorial : ℝ) := by
  obtain ⟨hl,hu⟩ := hFeature6_abs_le hp m k
  rwa [Real.norm_of_nonneg hl]

private theorem h_ft6 {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 6) (w : Space) :
    invCos6 (hFeature6 p m) w = hermiteSingle6 p m ‖w‖ := by
  simpa only [hFeature6_shape, invCos6] using hermite_fourier_six hp m hm w

private theorem h_mass_bound6 {p n : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 6)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ n) :
    (∫ k, ‖hFeature6 (p*a^2) m k‖) / spectralMass6 ≤
      (p*n^2/Real.pi)^(3/2:ℝ) * |(lag m).eval 0| := by
  have hp' := mul_pos hp (sq_pos_of_pos ha)
  simp_rw [fun k => Real.norm_of_nonneg ((hFeature6_abs_le hp' m k).1)]
  have hv : (∫ k, hFeature6 (p*a^2) m k) / spectralMass6 =
      (p*a^2/Real.pi)^(3/2:ℝ) * (lag m).eval 0 := by
    simpa [invCos6, hermiteSingle6, spectralMass6] using h_ft6 hp' m hm 0
  rw [hv]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _))

private theorem h_single_limit6 (n : ℝ) {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 6) :
    FtLimit6 n (fun a _ => hFeature6 (p*a^2) m) (fun a _ => hermiteSingle6 (p*a^2) m) :=
  ft_integrable6 (fun _ _ ha _ => ⟨hFeature6_int (by positivity) m,
    fun w _ => h_ft6 (by positivity) _ hm w⟩) _
      (fun _ _ ha _ ha' _ => h_mass_bound6 hp m hm ha ha')

private theorem h_pair_limit6 (n : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m l : ℕ) (hm : m ≤ 6) (hml : m+l ≤ 12) :
    FtLimit6 n (fun a b k => hFeature6 (p*a^2) m k * hFeature6 (q*b^2) l k)
      (fun a b => hermitePair6 (p*a^2) (q*b^2) m l) := by
  refine ft_integrable6 (fun a b ha hb => ⟨hFeature6_pair_integrable (by positivity) (by positivity) m l,
    fun w _ => by
      simpa only [invCos6, hFeature6_shape] using
        hermite_pair_fourier (mul_pos hp (sq_pos_of_pos ha)) (mul_pos hq (sq_pos_of_pos hb)) m l hml w⟩)
    ((p*n^2/Real.pi)^(3/2:ℝ) * |(lag m).eval 0| * l.factorial) ?_
  intro a b ha hb ha' _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h_mass_bound6 hp m hm ha ha')
    (Nat.cast_nonneg l.factorial))
  rw [div_mul_eq_mul_div, ← integral_mul_const]
  apply div_le_div_of_nonneg_right _ mass_pos6.le
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((hFeature6_int (by positivity) m).norm.mul_const _)
  filter_upwards with k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h_norm6 (by positivity) l _) (norm_nonneg _)

private theorem y_single_limit6 (n : ℝ) {p : ℝ} (hp : 0 < p) :
    FtLimit6 n (fun a _ => yFeature6 (p*a)) (fun a _ => yukawaSingle (p*a)) := by
  refine ⟨fun a _ ha _ w hw => yukawa_fourier_damped_limit (mul_pos hp ha) w hw,
    (p*n)^2 * Real.exp ((p*n)^2), by positivity, ?_⟩
  intro a _ ha _ ha' _ w hw ε hε
  have hp' := mul_pos hp ha
  have hsq : (p*a)^2 ≤ (p*n)^2 := by gcongr
  have he := hε.1
  rw [(damp_y6 hp' he w).1]
  have ht : 0 ≤ ∫ s in Ioi ε, heatResolvent6 (p*a) ‖w‖ s := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro s hs
    have hs' := he.trans hs
    unfold heatResolvent6 heat6 spectralMass6
    positivity
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul _ _ ht (by positivity)
  · exact mul_le_mul hsq (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right (sq_nonneg _) hε.2).trans hsq)) (Real.exp_pos _).le (sq_nonneg _)
  · refine (res_bound6 hp' he w hw).trans ?_
    have hh : Real.exp (-(p*a)*‖w‖) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_pos hp' hw).le)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← one_div]
    exact div_le_div₀ zero_le_one hh hw (by nlinarith [Real.pi_gt_three])

private theorem y_pair_limit6 (n : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    FtLimit6 n (fun a b k => yFeature6 (p*a) k * yFeature6 (q*b) k)
      (fun a b => yukawaPair (p*a) (q*b)) := by
  refine ft_integrable6 (fun a b ha hb => ⟨yPair6_int (mul_pos hp ha) (mul_pos hq hb),
    fun w hw => yukawa_pair_fourier (mul_pos hp ha) (mul_pos hq hb) w hw⟩)
      ((∫ k, yMajor6 (max (p*n) (q*n)) k)/spectralMass6) ?_
  intro a b ha hb ha' hb'
  exact div_le_div_of_nonneg_right (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (yMajor6_int _) (.of_forall (yMajor6_bound (mul_pos hp ha) (mul_pos hq hb)
      (le_max_of_le_left (by gcongr)) (le_max_of_le_right (by gcongr))))) mass_pos6.le

private def column6 {ι : Type} (u : ι → ℝ → Space → ℝ) (a : ℝ) (k : Space) :
    Option ι → ℝ
  | none => 1
  | some i => u i a k

private def contact6 {ι : Type} : Option ι → ℝ
  | none => 1
  | some _ => 0

private def pairColumn6 {ι : Type} (u : ι → ℝ → Space → ℝ) (i j : Option ι)
    (a b : ℝ) (k : Space) : ℝ :=
  column6 u a k i * column6 u b k j - contact6 i * contact6 j

private def CDict6 {ι : Type} (u : ι → ℝ → Space → ℝ)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) : Prop :=
  (∀ i, Measurable (fun z : ℝ × Space => u i z.1 z.2)) ∧
  (∀ i, ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∀ k, ‖u i a k‖ ≤ C) ∧
  (∀ i a k, u i a (-k) = u i a k) ∧
  ∀ n i j, FtLimit6 n (fun a b k => pairColumn6 u i j a b k) (fun a b r => K a b r i j)

private theorem ft_zero6 (n : ℝ) : FtLimit6 n (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine ft_integrable6 (fun _ _ _ _ => ⟨integrable_zero _ _ _, ?_⟩) 0 ?_
  · simp [invCos6]
  · simp

private def hermiteColumns6 {m : ℕ} (p : Fin m → ℝ) (i : Fin m × Fin 7) (a : ℝ) :=
  hFeature6 (p i.1*a^2) i.2.val

private def yukawaColumns6 {m : ℕ} (p : Fin m → ℝ) (i : Fin m) (a : ℝ) :=
  yFeature6 (p i*a)

private theorem h_dict6 {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    CDict6 (hermiteColumns6 p) (hermiteEntry6 p) := by
  refine ⟨fun i => by unfold hermiteColumns6 hFeature6; fun_prop, fun i =>
    ⟨_, fun a ha => h_norm6 (mul_pos (hp i.1) (sq_pos_of_pos ha)) i.2.val⟩,
    fun _ _ _ => by simp only [hermiteColumns6, hFeature6, norm_neg], ?_⟩
  rintro n (_|i) (_|j) <;> simp only [pairColumn6, column6, contact6, one_mul, mul_one,
    mul_zero, sub_zero, sub_self, hermiteEntry6]
  · exact ft_zero6 n
  · exact ft_swap6 (h_single_limit6 n (hp j.1) j.2.val (by omega))
  · exact h_single_limit6 n (hp i.1) i.2.val (by omega)
  · exact h_pair_limit6 n (hp i.1) (hp j.1) i.2.val j.2.val (by omega) (by omega)

private theorem y_dict6 {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    CDict6 (yukawaColumns6 p) (yukawaEntry6 p) := by
  refine ⟨fun i => by unfold yukawaColumns6 yFeature6; fun_prop,
    fun i => ⟨1, fun a _ => yFeature6_le (p i*a)⟩,
    fun _ _ _ => by simp only [yukawaColumns6, yFeature6, norm_neg], ?_⟩
  rintro n (_|i) (_|j) <;> simp only [pairColumn6, column6, contact6, one_mul, mul_one,
    mul_zero, sub_zero, sub_self, yukawaEntry6]
  · exact ft_zero6 n
  · exact ft_swap6 (y_single_limit6 n (hp j))
  · exact y_single_limit6 n (hp i)
  · exact y_pair_limit6 n (hp i) (hp j)

variable {N : ℕ}

/-! ## Truncated exchange hole and spectral measure -/

private theorem scale_meas6 (γ : FiniteRankRDM N) : AEMeasurable (densityScale γ) :=
  ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
    (density_integrable γ).aestronglyMeasurable).aemeasurable

private theorem scale_cube_eq6 (γ : FiniteRankRDM N) (x : Space) :
    densityScale γ x ^ 3 = density γ x := by
  simpa [densityScale, one_div] using
    Real.rpow_inv_natCast_pow (density_nonneg γ x) (by decide : 3 ≠ 0)

private theorem scale_four_eq6 (γ : FiniteRankRDM N) (x : Space) :
    densityScale γ x ^ 4 = density γ x ^ (4/3:ℝ) := by
  rw [densityScale, ← Real.rpow_mul_natCast (density_nonneg γ x)]
  norm_num

private theorem cut_pos6 {γ : FiniteRankRDM N} {n : ℝ} (hn : 0 < n) {x : Space}
    (hx : x ∈ mellinTruncation γ n) : 0 < densityScale γ x :=
  (one_div_pos.mpr hn).trans_le hx.2.1

private theorem cut_inv6 {γ : FiniteRankRDM N} {n : ℝ} (hn : 0 < n) {x : Space}
    (hx : x ∈ mellinTruncation γ n) : (densityScale γ x)⁻¹ ≤ n := by
  rw [inv_le_comm₀ (cut_pos6 hn hx) hn, ← one_div]
  exact hx.2.1

private def cutHole6 (γ : FiniteRankRDM N) (n : ℝ) : PairSpace → ℝ :=
  (mellinTruncation γ n ×ˢ mellinTruncation γ n).indicator
    (fun z => exchangeHole γ z.1 z.2)

private theorem cutHole_int6 (γ : FiniteRankRDM N) (n : ℝ) : Integrable (cutHole6 γ n) :=
  (exchangeHole_integrable γ).indicator₀ ((mellinTruncation_nullMeasurable γ n).prod
    (mellinTruncation_nullMeasurable γ n))

private theorem cutHole_nn6 (γ : FiniteRankRDM N) (n : ℝ) (z : PairSpace) : 0 ≤ cutHole6 γ n z :=
  indicator_nonneg (fun _ _ => exchangeHole_nonneg γ _ _) _

private theorem diff_int6 {f : Space → ℝ} {g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable fun x : Space => g ‖x‖) :
    Integrable (fun z : PairSpace => f z.1 * g ‖z.1-z.2‖) ∧
      (∫ z : PairSpace, f z.1 * g ‖z.1-z.2‖) = (∫ x, f x) * ∫ y : Space, g ‖y‖ := by
  have hi : Integrable (fun z : PairSpace => f z.1 * g ‖z.1-z.2‖) := by
    simp_rw [norm_sub_rev _ (Prod.snd _)]
    exact (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (hf.mul_prod hg)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [integral_const_mul, integral_sub_left_eq_self (fun y : Space => g ‖y‖) volume]
  rw [integral_mul_const]

private theorem cut_singular6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) :
    Integrable (fun z : PairSpace => (1+‖z.1-z.2‖⁻¹) * cutHole6 γ n z) := by
  let g (r : ℝ) := if r < 2*n+1 then r⁻¹ else 0
  have hg : Integrable (fun x : Space => g ‖x‖) := by
    have hi : IntegrableOn (fun x : Space => ‖x‖⁻¹) (Metric.ball 0 (2*n+1)) :=
      integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp [Space])
        (by norm_num [Space]) (.of_forall fun x => by simp [Real.rpow_neg (norm_nonneg _)]) (by fun_prop)
    refine (hi.integrable_indicator measurableSet_ball).congr (.of_forall fun x => ?_)
    simp [g, Set.indicator, Metric.mem_ball]
  have hH := cutHole_int6 γ n
  have hi := (diff_int6 (density_integrable γ) hg).1
  apply (hH.add (hi.const_mul (n^3))).mono'
  · exact (show Measurable (fun z : PairSpace => 1+‖z.1-z.2‖⁻¹) by fun_prop
      ).aestronglyMeasurable.mul hH.aestronglyMeasurable
  filter_upwards with z
  change ‖(1+‖z.1-z.2‖⁻¹) * cutHole6 γ n z‖ ≤ cutHole6 γ n z + n^3*(density γ z.1 * g ‖z.1-z.2‖)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cutHole_nn6 _ _ _)), add_mul, one_mul]
  apply add_le_add_right
  by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
  · have hlt : ‖z.1-z.2‖ < 2*n+1 := by linarith [norm_sub_le z.1 z.2, hz.1.1, hz.2.1]
    have hy : density γ z.2 ≤ n^3 := by
      rw [← scale_cube_eq6]
      exact pow_le_pow_left₀ (cut_pos6 hn hz.2).le hz.2.2.2 _
    simp only [cutHole6, indicator_of_mem hz, g, ite_eq_left hlt]
    rw [show n^3*(density γ z.1 * ‖z.1-z.2‖⁻¹) = ‖z.1-z.2‖⁻¹ * (density γ z.1 * n^3) by ring]
    exact mul_le_mul_of_nonneg_left ((exchangeHole_le_density_mul γ _ _).trans
      (mul_le_mul_of_nonneg_left hy (density_nonneg γ _))) (by positivity)
  · rw [cutHole6, indicator_of_notMem hz, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (density_nonneg γ _) (by unfold g; split <;> positivity))

private def cutMoment6 (γ : FiniteRankRDM N) (n : ℝ) :=
  (mellinTruncation γ n).indicator (fun x => densityScale γ x ^ 4)

private theorem cutMoment_int6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) :
    Integrable (cutMoment6 γ n) := by
  refine ((density_integrable γ).const_mul n).mono'
    (((scale_meas6 γ).pow_const (4:ℕ)).indicator₀
      (mellinTruncation_nullMeasurable γ n)).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ mellinTruncation γ n
  · rw [cutMoment6, indicator_of_mem hx, Real.norm_of_nonneg (by positivity), pow_succ',
      scale_cube_eq6]
    exact mul_le_mul_of_nonneg_right hx.2.2 (density_nonneg γ x)
  · rw [cutMoment6, indicator_of_notMem hx, norm_zero]
    exact mul_nonneg hn.le (density_nonneg γ _)

private def modeWeight6 (ε : ℝ) (q : PairSpace) :=
  (damp6 ε q.1 / spectralMass6) * muWeight6 q.2

private theorem modeWeight_int6 {ε : ℝ} (he : 0 < ε) : Integrable (modeWeight6 ε) :=
  ((damp6_int he).div_const spectralMass6).mul_prod
    (Integrable.of_integral_ne_zero (mu_mass6.trans_ne one_ne_zero))

private theorem modeWeight_nn6 (ε : ℝ) (q : PairSpace) : 0 ≤ modeWeight6 ε q := by
  unfold modeWeight6 muWeight6 damp6 spectralMass6
  positivity

private def cutInv6 (γ : FiniteRankRDM N) (n : ℝ) :=
  (mellinTruncation γ n).indicator (fun x => (densityScale γ x)⁻¹)

private theorem cutInv_meas6 (γ : FiniteRankRDM N) (n : ℝ) :
    AEMeasurable (cutInv6 γ n) :=
  (scale_meas6 γ).inv.indicator₀ (mellinTruncation_nullMeasurable γ n)

private theorem cutInv_nn6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (x : Space) :
    0 ≤ cutInv6 γ n x := indicator_nonneg (fun _ hx => (inv_pos.mpr (cut_pos6 hn hx)).le) _

private theorem cutInv_le6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (x : Space) :
    cutInv6 γ n x ≤ n := by
  by_cases hx : x ∈ mellinTruncation γ n
  · rw [cutInv6, indicator_of_mem hx]; exact cut_inv6 hn hx
  · rw [cutInv6, indicator_of_notMem hx]; exact hn.le

/-! ## One complex test for a modulated row -/

private def test6 (γ : FiniteRankRDM N) (n : ℝ) (A : PairSpace → ℝ → ℂ)
    (q : PairSpace) (x : Space) : ℂ :=
  (cutInv6 γ n x : ℂ) * A q (densityScale γ x) * planeWave q.1 x

private def spectralPair6 (γ : FiniteRankRDM N) (n ε : ℝ) (A : PairSpace → ℝ → ℂ)
    (z : PairSpace) : ℝ :=
  (∫ q, modeWeight6 ε q * (test6 γ n A q z.1 * conj (test6 γ n A q z.2)).re) *
    exchangeHole γ z.1 z.2

private theorem test_bound6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n)
    {A : PairSpace → ℝ → ℂ} {C : ℝ} (hc : 0 ≤ C) (hb : ∀ q a, 0 < a → ‖A q a‖ ≤ C)
    (q : PairSpace) (x : Space) : ‖test6 γ n A q x‖ ≤ n*C := by
  rw [test6, norm_mul, show ‖planeWave q.1 x‖ = 1 by simp [planeWave],
    mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutInv_nn6 γ hn x)]
  by_cases hx : x ∈ mellinTruncation γ n
  · exact mul_le_mul (cutInv_le6 γ hn x) (hb q _ (cut_pos6 hn hx)) (norm_nonneg _) hn.le
  · rw [cutInv6, indicator_of_notMem hx, zero_mul]
    exact mul_nonneg hn.le hc

private theorem spectral_psd6 (γ : FiniteRankRDM N) {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (A : PairSpace → ℝ → ℂ) (hm : Measurable (Function.uncurry A))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ q a, 0 < a → ‖A q a‖ ≤ C) :
    Integrable (spectralPair6 γ n ε A) ∧ 0 ≤ ∫ z, spectralPair6 γ n ε A z := by
  let P := test6 γ n A
  let H (z : PairSpace) := exchangeHole γ z.1 z.2
  have hH : Integrable H := exchangeHole_integrable γ
  have hp (q x) : ‖P q x‖ ≤ n*C := test_bound6 γ hn hc hb q x
  have hmP (q) : AEStronglyMeasurable (P q) := by
    exact (((Complex.measurable_ofReal.comp_aemeasurable (cutInv_meas6 γ n)).mul
      (hm.comp_aemeasurable (aemeasurable_const.prodMk (scale_meas6 γ)))).mul
      (show Continuous (planeWave q.1) by unfold planeWave; fun_prop).aemeasurable).aestronglyMeasurable
  let T (u : PairSpace × PairSpace) :=
    modeWeight6 ε u.1 * (P u.1 u.2.1 * conj (P u.1 u.2.2)).re * H u.2
  have hi : Integrable T := by
    refine (((modeWeight_int6 he).mul_prod hH).const_mul ((n*C)^2)).mono' ?_ ?_
    · have h1 : AEMeasurable (fun u : PairSpace × PairSpace => P u.1 u.2.1) :=
        ((Complex.measurable_ofReal.comp_aemeasurable (cutInv_meas6 γ n).comp_fst.comp_snd).mul
          (hm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
            (scale_meas6 γ).comp_fst.comp_snd))).mul (by unfold planeWave; fun_prop)
      have h2 : AEMeasurable (fun u : PairSpace × PairSpace => P u.1 u.2.2) :=
        ((Complex.measurable_ofReal.comp_aemeasurable (cutInv_meas6 γ n).comp_snd.comp_snd).mul
          (hm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
            (scale_meas6 γ).comp_snd.comp_snd))).mul (by unfold planeWave; fun_prop)
      exact (((modeWeight_int6 he).aemeasurable.comp_fst.mul
        (h1.mul (Complex.continuous_conj.measurable.comp_aemeasurable h2)).re).mul hH.aemeasurable.comp_snd).aestronglyMeasurable
    filter_upwards with u
    unfold T
    have hh : 0 ≤ H u.2 := exchangeHole_nonneg γ _ _
    have hw := modeWeight_nn6 ε u.1
    simp only [norm_mul, Real.norm_of_nonneg hh, Real.norm_of_nonneg hw]
    change _ ≤ (n*C)^2 * (modeWeight6 ε u.1 * H u.2)
    rw [← mul_assoc ((n*C)^2), mul_comm ((n*C)^2)]
    apply mul_le_mul_of_nonneg_right _ hh
    apply mul_le_mul_of_nonneg_left _ hw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hp _ _) (hp _ _) (norm_nonneg _) (by positivity)
  have ht (z : PairSpace) : (∫ q, T (q,z)) = spectralPair6 γ n ε A z := by
    simp only [T, P, H, spectralPair6, integral_mul_const]
  have hI : Integrable (spectralPair6 γ n ε A) :=
    hi.integral_prod_right.congr (.of_forall ht)
  refine ⟨hI, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hI]
  have h := schur_psd_integral_nonneg γ volume (modeWeight6 ε) (modeWeight_nn6 ε) P
    (fun q i j => by
      have ho : Integrable (fun x => γ.φ i x * conj (γ.φ j x)) := by
        simpa [mul_comm] using γ.overlap_integrable j i
      exact ho.mul_bdd (hmP q) (.of_forall (hp q)))
    (fun q => by
      have hh : Integrable (fun z : PairSpace => (H z : ℂ)) := hH.ofReal
      exact (hh.mul_bdd (hmP q).comp_fst (.of_forall fun z => hp q z.1)).mul_bdd
        (hmP q).comp_snd.star (.of_forall fun z => by simpa using hp q z.2))
    hi (fun x y => ∫ q, modeWeight6 ε q * (P q x * conj (P q y)).re) (fun _ _ => rfl)
  exact h

-- Conjugating the phase on the first endpoint produces the ratio b/a.
private def modAmp6 (m : CMode) (A : ℝ → Space → ℂ) (q : PairSpace) (a : ℝ) : ℂ :=
  star (phase (omegaMode6 m q.2) a) * A a q.1

private theorem modAmp_meas6 (m : CMode) {A : ℝ → Space → ℂ}
    (hm : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (modAmp6 m A)) := by
  have hw : Measurable (omegaMode6 m) := by cases m <;> unfold omegaMode6 <;> fun_prop
  have h : Measurable (fun z : PairSpace × ℝ => phase (omegaMode6 m z.1.2) z.2) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      ((hw.comp (measurable_snd.comp measurable_fst)).mul measurable_snd.log)).mul_const _)
  exact (continuous_star.measurable.comp h).mul (hm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))

private theorem modAmp_bound6 (m : CMode) {A : ℝ → Space → ℂ} {C : ℝ}
    (hb : ∀ a, 0 < a → ∀ k, ‖A a k‖ ≤ C) (q : PairSpace) (a : ℝ) (ha : 0 < a) :
    ‖modAmp6 m A q a‖ ≤ C := by
  rw [modAmp6, norm_mul, norm_star, phase_norm, one_mul]
  exact hb a ha q.1

private theorem wave_product6 (k x y : Space) :
    planeWave k x * conj (planeWave k y) = planeWave (x-y) k := by
  unfold planeWave
  rw [← Complex.exp_conj, ← Complex.exp_add, real_inner_comm k (x-y), inner_sub_right]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg,
    ← sub_mul, ← Complex.ofReal_sub]

private def wave6 (ε : ℝ) (w k : Space) : ℂ :=
  ((damp6 ε k / spectralMass6 : ℝ) : ℂ) * planeWave w k

private def rowTransform6 (ε : ℝ) (A : ℝ → Space → ℂ) (a b : ℝ) (w : Space) : ℂ :=
  ∫ k, wave6 ε w k * (A a k * star (A b k))

private def modulated6 (γ : FiniteRankRDM N) (n : ℝ) (m : CMode)
    (F : ℝ → ℝ → Space → ℂ) (z : PairSpace) : ℝ :=
  let a := densityScale γ z.1
  let b := densityScale γ z.2
  (m.factor (b/a) * ((a*b : ℝ) : ℂ)⁻¹ * F a b (z.1-z.2)).re * cutHole6 γ n z

private theorem test_product6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n)
    (m : CMode) (A : ℝ → Space → ℂ) {x y : Space}
    (hx : x ∈ mellinTruncation γ n) (hy : y ∈ mellinTruncation γ n)
    (ε : ℝ) (q : PairSpace) :
    let a := densityScale γ x
    let b := densityScale γ y
    (modeWeight6 ε q : ℂ) * (test6 γ n (modAmp6 m A) q x * conj (test6 γ n (modAmp6 m A) q y)) =
      ((a*b : ℝ) : ℂ)⁻¹ * ((wave6 ε (x-y) q.1 * (A a q.1 * star (A b q.1))) *
        ((muWeight6 q.2 : ℂ) * phase (omegaMode6 m q.2) (b/a))) := by
  dsimp only [test6, modAmp6, modeWeight6, wave6, cutInv6]
  rw [indicator_of_mem hx, indicator_of_mem hy, div_eq_mul_inv (densityScale γ y),
    phase_mul _ (cut_pos6 hn hy) (inv_pos.mpr (cut_pos6 hn hx)), phase_reciprocal _ (cut_pos6 hn hx),
    ← wave_product6]
  simp only [map_mul, map_inv₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_inv]
  ring

private theorem modulated_psd6 (γ : FiniteRankRDM N) {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (m : CMode) (A : ℝ → Space → ℂ) (hm : Measurable (Function.uncurry A))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ a, 0 < a → ∀ k, ‖A a k‖ ≤ C) :
    Integrable (modulated6 γ n m (rowTransform6 ε A)) ∧
      0 ≤ ∫ z, modulated6 γ n m (rowTransform6 ε A) z := by
  let P := test6 γ n (modAmp6 m A)
  have hmA := modAmp_meas6 m hm
  have hbA := modAmp_bound6 m hb
  suffices modulated6 γ n m (rowTransform6 ε A) = spectralPair6 γ n ε (modAmp6 m A) by
    rw [this]
    exact spectral_psd6 γ hn he _ hmA C hc hbA
  funext z
  by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
  · have hmP (x : Space) : Measurable (fun q => P q x) :=
      (measurable_const.mul (hmA.comp (measurable_id.prodMk measurable_const))).mul
        (by unfold planeWave; fun_prop)
    have hi : Integrable (fun q => (modeWeight6 ε q : ℂ) * (P q z.1 * conj (P q z.2))) := by
      have hw : Integrable (fun q => (modeWeight6 ε q : ℂ)) := (modeWeight_int6 he).ofReal
      refine hw.mul_bdd (c := (n*C)^2) ((hmP z.1).mul
        (Complex.continuous_conj.measurable.comp (hmP z.2))).aestronglyMeasurable ?_
      filter_upwards with q
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul (test_bound6 γ hn hc hbA q _) (test_bound6 γ hn hc hbA q _)
        (norm_nonneg _) (by positivity)
    have hr : (∫ q, ((modeWeight6 ε q : ℂ) * (P q z.1 * conj (P q z.2))).re) =
        (∫ q, (modeWeight6 ε q : ℂ) * (P q z.1 * conj (P q z.2))).re := integral_re hi
    simp only [Complex.re_ofReal_mul] at hr
    dsimp only [spectralPair6, modulated6, cutHole6]
    rw [indicator_of_mem hz, hr]
    simp_rw [P, test_product6 γ hn m A hz.1 hz.2]
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
      (fun k => wave6 ε (z.1-z.2) k * (A (densityScale γ z.1) k * star (A (densityScale γ z.2) k)))
      (fun v => (muWeight6 v : ℂ) * phase (omegaMode6 m v) (densityScale γ z.2 / densityScale γ z.1)),
      phase_mix6]
    unfold rowTransform6
    congr 2
    ring
  · simp only [Set.mem_prod, not_and_or] at hz
    rcases hz with hx | hy
    · simp [spectralPair6, modulated6, test6, cutHole6, cutInv6, hx]
    · simp [spectralPair6, modulated6, test6, cutHole6, cutInv6, hy]

/-! ## Contact term -/

private theorem heat_eq6 {ε : ℝ} (he : 0 < ε) (w : Space) :
    heat6 ε ‖w‖ = heatKernel ε w := by
  have h : (Real.pi/ε)^(3/2:ℝ) * (4*Real.pi*ε)^(3/2:ℝ) = spectralMass6 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show Real.pi/ε * (4*Real.pi*ε) = (2*Real.pi)^2 by field_simp; ring,
      ← Real.rpow_natCast (2*Real.pi) 2, ← Real.rpow_mul (by positivity)]
    norm_num [spectralMass6]
  unfold heat6 heatKernel
  rw [show -(1/(4*ε))*‖w‖^2 = -‖w‖^2/(4*ε) by ring, ← h]
  field_simp

private theorem heat_mass6 {ε : ℝ} (he : 0 < ε) : (∫ x : Space, heat6 ε ‖x‖) = 1 := by
  simp_rw [heat_eq6 he]
  exact heat_mass he

private def contactTerm6 (γ : FiniteRankRDM N) (n ε : ℝ) (m : CMode) (z : PairSpace) :=
  let a := densityScale γ z.1
  let b := densityScale γ z.2
  (m.factor (b/a)).re / (a*b) * heat6 ε ‖z.1-z.2‖ * cutHole6 γ n z

private theorem contact_meas6 (γ : FiniteRankRDM N) (n ε : ℝ) (m : CMode) :
    AEStronglyMeasurable (contactTerm6 γ n ε m) := by
  have hx : AEMeasurable (fun z : PairSpace => densityScale γ z.1) := (scale_meas6 γ).comp_fst
  have hy : AEMeasurable (fun z : PairSpace => densityScale γ z.2) := (scale_meas6 γ).comp_snd
  have hg : Measurable (fun z : PairSpace => heat6 ε ‖z.1-z.2‖) := by unfold heat6; fun_prop
  exact (((m.measurable_factor.comp_aemeasurable (hy.div hx)).re.div
    (hx.mul hy)).mul hg.aemeasurable).aestronglyMeasurable.mul (cutHole_int6 γ n).aestronglyMeasurable

-- Bound the contact energy at each positive damping before passing to the limit.
private theorem c_heat_contact6 (γ : FiniteRankRDM N) {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (m : CMode) :
    let V := contactTerm6 γ n ε m
    Integrable V ∧ (∫ z, V z) ≤ ∫ x, cutMoment6 γ n x := by
  intro V
  let D (z : PairSpace) := cutMoment6 γ n z.1 * heat6 ε ‖z.1-z.2‖
  have hi : Integrable (fun x : Space => heat6 ε ‖x‖) :=
    Integrable.of_integral_ne_zero ((heat_mass6 he).trans_ne one_ne_zero)
  obtain ⟨hd,hd'⟩ := diff_int6 (cutMoment_int6 γ hn) hi
  change Integrable D at hd
  change (∫ z, D z) = _ at hd'
  rw [heat_mass6 he, mul_one] at hd'
  have hm (x : Space) : 0 ≤ cutMoment6 γ n x :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hnD (z : PairSpace) : 0 ≤ D z :=
    mul_nonneg (hm _) (by unfold heat6 spectralMass6; positivity)
  let B (z : PairSpace) := (1/2:ℝ) * (D z + D z.swap)
  have hs : Integrable (fun z : PairSpace => D z.swap) := hd.swap
  have hB : Integrable B := (hd.add hs).const_mul _
  have hle (z : PairSpace) : ‖V z‖ ≤ B z := by
    by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
    · have hx := cut_pos6 hn hz.1
      have hy := cut_pos6 hn hz.2
      let a := densityScale γ z.1
      let b := densityScale γ z.2
      let G := heat6 ε ‖z.1-z.2‖
      have hg : 0 ≤ G := by unfold G heat6 spectralMass6; positivity
      have hq : exchangeHole γ z.1 z.2 ≤ a^3*b^3 := by
        unfold a b
        rw [scale_cube_eq6, scale_cube_eq6]
        exact exchangeHole_le_density_mul γ _ _
      simp only [V, contactTerm6, cutHole6, indicator_of_mem hz, B, D, Prod.fst_swap, Prod.snd_swap,
        cutMoment6, indicator_of_mem hz.1, indicator_of_mem hz.2, norm_sub_rev z.2 z.1,
        norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos hy,
        abs_of_nonneg (exchangeHole_nonneg γ z.1 z.2), abs_of_nonneg (show 0 ≤ heat6 ε ‖z.1-z.2‖ from hg)]
      have ha : 0 < a := hx
      have hb : 0 < b := hy
      have hf : |(m.factor (b/a)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (m.factor_norm_le_one _)
      calc
        _ ≤ 1/(a*b) * G * exchangeHole γ z.1 z.2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hf (by positivity)) hg) (exchangeHole_nonneg γ _ _)
        _ = exchangeHole γ z.1 z.2 / (a*b) * G := by ring
        _ ≤ (a^4+b^4)/2 * G := mul_le_mul_of_nonneg_right (contact_amgm_hole ha hb hq) hg
        _ = 1/2*(a^4*G+b^4*G) := by ring
    · have hv : V z = 0 := by simp only [V, contactTerm6, cutHole6, indicator_of_notMem hz, mul_zero]
      rw [hv, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (hnD _) (hnD _))
  have hV := hB.mono' (contact_meas6 γ n ε m) (.of_forall hle)
  refine ⟨hV, (integral_mono hV hB fun z => (le_abs_self _).trans (hle z)).trans_eq ?_⟩
  unfold B
  rw [integral_const_mul, integral_add hd hs, show (∫ z : PairSpace, D z.swap) = ∫ z, D z
    from integral_prod_swap D, hd']
  ring

/-! ## Real Fourier transforms inside a complex Gram row -/

private theorem wave_int6 {ε : ℝ} (he : 0 < ε) (w : Space) :
    Integrable (wave6 ε w) := by
  have hi : Integrable (fun k => ((damp6 ε k / spectralMass6 : ℝ) : ℂ)) :=
    ((damp6_int he).div_const spectralMass6).ofReal
  exact hi.mul_bdd (c := 1) (by unfold planeWave; fun_prop)
    (.of_forall fun k => by simp [planeWave])

private theorem wave_ft6 (ε : ℝ) (w : Space) {f : Space → ℝ}
    (hf : ∀ k, f (-k) = f k) (hi : Integrable fun k => wave6 ε w k * (f k : ℂ)) :
    (∫ k, wave6 ε w k * (f k : ℂ)) = (dampFT6 ε f w : ℂ) := by
  apply Complex.ext
  · have hr : (∫ k, (wave6 ε w k * (f k : ℂ)).re) =
        (∫ k, wave6 ε w k * (f k : ℂ)).re := integral_re hi
    rw [← hr, Complex.ofReal_re, dampFT6, ← integral_div]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [wave6, Complex.re_mul_ofReal, Complex.re_ofReal_mul, planeWave, Complex.exp_ofReal_mul_I_re]
    unfold spectralMass6
    ring
  · have hj : (∫ k, (wave6 ε w k * (f k : ℂ)).im) =
        (∫ k, wave6 ε w k * (f k : ℂ)).im := integral_im hi
    rw [← hj, Complex.ofReal_im, ← integral_even_mul_sin_zero
      (E := fun k => damp6 ε k / spectralMass6 * f k)
      (fun k => by simp only [damp6, norm_neg, hf]) w]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [wave6, Complex.im_mul_ofReal, Complex.im_ofReal_mul, planeWave, Complex.exp_ofReal_mul_I_im]
    ring

private theorem wave_heat6 {ε : ℝ} (he : 0 < ε) (w : Space) :
    (∫ k, wave6 ε w k) = (heat6 ε ‖w‖ : ℂ) := by
  have hi : Integrable (fun k => wave6 ε w k * ((1:ℝ):ℂ)) := (wave_int6 he w).mul_const _
  have h := wave_ft6 ε w (f := fun _ => 1) (fun _ => rfl) hi
  simpa only [Complex.ofReal_one, mul_one, dampFT6, damp6, gauss_cos_int6 w he,
    heat6, spectralMass6] using h

section Rows
variable {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
  {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ}

private def ampC6 (u : ι → ℝ → Space → ℝ) (c : Option ι → ℂ) (a : ℝ) (k : Space) : ℂ :=
  ∑ i, star (c i) * (column6 u a k i : ℂ)

private def rowRegular6 (u : ι → ℝ → Space → ℝ) (c : Option ι → ℂ)
    (ε a b : ℝ) (w : Space) : ℂ :=
  ∑ i, ∑ j, star (c i) * c j * (dampFT6 ε (pairColumn6 u i j a b) w : ℂ)

private def rowKernel6 (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (c : Option ι → ℂ)
    (a b r : ℝ) : ℂ := ∑ i, ∑ j, star (c i) * c j * (K a b r i j : ℂ)

omit [Fintype ι] in
private theorem col_meas6 (h : CDict6 u K) (i : Option ι) :
    Measurable (fun z : ℝ × Space => column6 u z.1 z.2 i) := by
  cases i with
  | none => exact measurable_const
  | some i => exact h.1 i

omit [Fintype ι] in
private theorem col_bdd6 (h : CDict6 u K) (i : Option ι) :
    ∃ C : ℝ, ∀ a, 0 < a → ∀ k, ‖column6 u a k i‖ ≤ C := by
  cases i with
  | none => exact ⟨1, fun _ _ _ => by simp [column6]⟩
  | some i => exact h.2.1 i

omit [Fintype ι] in
private theorem col_even6 (h : CDict6 u K) (i : Option ι) (a : ℝ) (k : Space) :
    column6 u a (-k) i = column6 u a k i := by
  cases i with
  | none => rfl
  | some i => exact h.2.2.1 i a k

private theorem amp_meas6 (h : CDict6 u K) (c : Option ι → ℂ) :
    Measurable (Function.uncurry (ampC6 u c)) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (Complex.measurable_ofReal.comp (col_meas6 h i)).const_mul (star (c i))

private theorem amp_bdd6 (h : CDict6 u K) (v : Option ι → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, 0 < a → ∀ k, ‖ampC6 u v a k‖ ≤ C := by
  choose C hC using col_bdd6 h
  refine ⟨∑ i, ‖v i‖*|C i|, by positivity, fun a ha k => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_star, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left ((hC i a ha k).trans (le_abs_self _)) (norm_nonneg _)

-- The contact column contributes exactly the squared norm of its coefficient.
private theorem amp_product6 (c : Option ι → ℂ) (a b : ℝ) (k : Space) :
    ampC6 u c a k * star (ampC6 u c b k) =
      (∑ i, ∑ j, star (c i) * c j * (pairColumn6 u i j a b k : ℂ)) + ((‖c none‖^2 : ℝ) : ℂ) := by
  have h0 : (∑ i, ∑ j, star (c i) * c j * ((contact6 i * contact6 j : ℝ) : ℂ)) =
      ((‖c none‖^2 : ℝ) : ℂ) := by
    simp [Fintype.sum_option, contact6, Complex.conj_mul']
  rw [← h0, ← sub_eq_iff_eq_add]
  unfold ampC6
  rw [star_sum, Finset.sum_mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, star_star, star_ofReal, pairColumn6, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring

omit [Fintype ι] in
private theorem pair_wave_int6 (h : CDict6 u K) {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < ε) (w : Space) (i j : Option ι) :
    Integrable fun k => wave6 ε w k * (pairColumn6 u i j a b k : ℂ) := by
  obtain ⟨C,hC⟩ := col_bdd6 h i
  obtain ⟨D,hD⟩ := col_bdd6 h j
  refine (wave_int6 he w).mul_bdd (c := C*D + ‖contact6 i * contact6 j‖) ?_ ?_
  · exact (Complex.measurable_ofReal.comp
      (((col_meas6 h i |>.comp (measurable_const.prodMk measurable_id)).mul
        (col_meas6 h j |>.comp (measurable_const.prodMk measurable_id))).sub
          measurable_const)).aestronglyMeasurable
  filter_upwards with k
  rw [Complex.norm_real, pairColumn6]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul]
  exact mul_le_mul (hC _ ha k) (hD _ hb k) (norm_nonneg _) ((norm_nonneg _).trans (hC _ ha k))

private theorem row_transform6 (h : CDict6 u K) (c : Option ι → ℂ) {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (w : Space) :
    rowTransform6 ε (ampC6 u c) a b w = rowRegular6 u c ε a b w +
      (heat6 ε ‖w‖ : ℂ) * ((‖c none‖^2 : ℝ) : ℂ) := by
  let T (i j : Option ι) (k : Space) := wave6 ε w k * (pairColumn6 u i j a b k : ℂ)
  let d (i j : Option ι) := star (c i) * c j
  have hi (i j : Option ι) : Integrable (T i j) := pair_wave_int6 h ha hb he w i j
  have ht (i j : Option ι) : (∫ k, T i j k) = (dampFT6 ε (pairColumn6 u i j a b) w : ℂ) :=
    wave_ft6 ε w (fun k => by simp only [pairColumn6, col_even6 h]) (hi i j)
  have heq (k : Space) : wave6 ε w k * (ampC6 u c a k * star (ampC6 u c b k)) =
      (∑ i, ∑ j, d i j * T i j k) + wave6 ε w k * ((‖c none‖^2 : ℝ) : ℂ) := by
    rw [amp_product6, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hs (i : Option ι) : Integrable (fun k => ∑ j, d i j * T i j k) :=
    integrable_finsetSum _ fun j _ => (hi i j).const_mul _
  unfold rowTransform6
  simp_rw [heq]
  rw [integral_add (integrable_finsetSum _ fun i _ => hs i) ((wave_int6 he w).mul_const _),
    integral_mul_const, wave_heat6 he, integral_finsetSum _ fun i _ => hs i]
  simp_rw [integral_finsetSum _ (fun j _ => (hi _ j).const_mul _), integral_const_mul, ht]
  rfl

end Rows

/-! ## Dominated convergence after removing the contact column -/

private theorem ae_distinct6 : ∀ᵐ z : PairSpace, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
  exact .of_forall fun x => (volume.ae_ne x).mono fun y h => Ne.symm h

private theorem mod_bound6 {a b n : ℝ} (m : CMode) (ha : 0 < a) (hb : 0 < b)
    (ha' : a⁻¹ ≤ n) (hb' : b⁻¹ ≤ n) :
    ‖m.factor (b/a) * ((a*b : ℝ) : ℂ)⁻¹‖ ≤ n^2 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos ha hb).le, mul_inv_rev]
  refine (mul_le_of_le_one_left (by positivity) (m.factor_norm_le_one _)).trans ?_
  rw [sq]
  exact mul_le_mul hb' ha' (by positivity) ((inv_pos.mpr hb).le.trans hb')

section Limit
variable {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
  {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ}

private theorem row_limit6 (h : CDict6 u K) (c : Option ι → ℂ) (n : ℝ) :
    (∀ a b : ℝ, 0 < a → 0 < b → ∀ w : Space, 0 < ‖w‖ →
      Tendsto (fun ε => rowRegular6 u c ε a b w) (𝓝[>] 0) (𝓝 (rowKernel6 K c a b ‖w‖))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → 0 < b → a ≤ n → b ≤ n →
      ∀ w : Space, 0 < ‖w‖ → ∀ ε ∈ Ioc (0:ℝ) 1, ‖rowRegular6 u c ε a b w‖ ≤ C*(1+‖w‖⁻¹) := by
  constructor
  · intro a b ha hb w hw
    unfold rowRegular6 rowKernel6
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have ht := (h.2.2.2 n i j).1 a b ha hb w hw
    exact ((Complex.continuous_ofReal.tendsto _).comp ht).const_mul _
  · choose C hC hB using fun i j => (h.2.2.2 n i j).2
    refine ⟨∑ i, ∑ j, ‖star (c i)*c j‖ * C i j, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (norm_nonneg _) (hC i j)
    intro a b ha hb ha' hb' w hw ε hε
    simp only [rowRegular6, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB i j a b ha hb ha' hb' w hw ε hε) (norm_nonneg _)

-- The diagonal is null. Away from it, the cut hole times 1 + 1/‖x-y‖ is integrable.
private theorem c_mod_limit6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (m : CMode)
    (h : CDict6 u K) (c : Option ι → ℂ)
    (hi : ∀ ε : ℝ, 0 < ε → Integrable (modulated6 γ n m (rowRegular6 u c ε))) :
    let G := modulated6 γ n m (fun a b w => rowKernel6 K c a b ‖w‖)
    Integrable G ∧ Tendsto (fun ε => ∫ z, modulated6 γ n m (rowRegular6 u c ε) z)
      (𝓝[>] 0) (𝓝 (∫ z, G z)) := by
  intro G
  let F (ε : ℝ) := modulated6 γ n m (rowRegular6 u c ε)
  obtain ⟨hl,C,hc,hb⟩ := row_limit6 h c n
  let B (z : PairSpace) := (n^2*C)*((1+‖z.1-z.2‖⁻¹) * cutHole6 γ n z)
  have hB : Integrable B := (cut_singular6 γ hn).const_mul _
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have pt (z : PairSpace) (hz : z.1 ≠ z.2) : Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (G z)) ∧
      ∀ ε ∈ Ioc (0:ℝ) 1, ‖F ε z‖ ≤ B z := by
    have hw := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    by_cases hs : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
    · have hx := cut_pos6 hn hs.1
      have hy := cut_pos6 hn hs.2
      refine ⟨?_, ?_⟩
      · have ht := (hl _ _ hx hy _ hw).const_mul
          (m.factor (densityScale γ z.2 / densityScale γ z.1) *
            ((densityScale γ z.1 * densityScale γ z.2 : ℝ) : ℂ)⁻¹)
        exact ((Complex.continuous_re.tendsto _).comp ht).mul_const _
      intro ε hε
      dsimp only [F, modulated6, B]
      rw [norm_mul, Real.norm_of_nonneg (cutHole_nn6 γ n z),
        ← mul_assoc (n^2*C), mul_assoc (n^2) C]
      refine mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (cutHole_nn6 γ n z)
      rw [norm_mul]
      exact mul_le_mul (mod_bound6 m hx hy (cut_inv6 hn hs.1) (cut_inv6 hn hs.2))
        (hb _ _ hx hy hs.1.2.2 hs.2.2.2 _ hw _ hε) (norm_nonneg _) (sq_nonneg _)
    · simp [F, modulated6, G, B, cutHole6, hs]
  have hlim : ∀ᵐ z : PairSpace, Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (G z)) :=
    ae_distinct6.mono fun z hz => (pt z hz).1
  have hgm : AEStronglyMeasurable G := by
    let J (ε : ℝ) := F (if 0 < ε then ε else 1)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (f := J)
      (fun ε => (hi _ (by split <;> positivity)).aestronglyMeasurable) ?_
    exact hlim.mono fun z hz => hz.congr' (he.mono fun ε hε => by simp [J, hε.1])
  refine ⟨hB.mono' hgm (ae_distinct6.mono fun z hz =>
    le_of_tendsto (pt z hz).1.norm (he.mono (pt z hz).2)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence B
    (he.mono fun ε hε => (hi _ hε.1).aestronglyMeasurable)
    (he.mono fun ε hε => ae_distinct6.mono fun z hz => (pt z hz).2 ε hε) hB hlim

end Limit

/-! ## Sum the row estimates over each block and over the two dictionaries -/

private def CPays (c : ℝ) (f : PairSpace → ℝ) : Prop :=
  Integrable f ∧ 0 ≤ c + ∫ z, f z

private theorem pays_sum6 {ι : Type} [Fintype ι] {c : ι → ℝ} {f : ι → PairSpace → ℝ}
    (h : ∀ i, CPays (c i) (f i)) : CPays (∑ i, c i) (fun z => ∑ i, f i z) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1), ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg (fun i _ => (h i).2)

private theorem pays_add6 {c d : ℝ} {f g : PairSpace → ℝ} (hf : CPays c f) (hg : CPays d g) :
    CPays (c+d) (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  linarith only [hf.2,hg.2]

private theorem c_row_psd6 {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
    {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ} (h : CDict6 u K)
    (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (m : CMode) (c : Option ι → ℂ) :
    CPays (‖c none‖^2 * ∫ x, cutMoment6 γ n x)
      (modulated6 γ n m (fun a b w => rowKernel6 K c a b ‖w‖)) := by
  obtain ⟨C,hc,hb⟩ := amp_bdd6 h c
  let J (ε : ℝ) := modulated6 γ n m (rowRegular6 u c ε)
  let V (ε : ℝ) := contactTerm6 γ n ε m
  let M (ε : ℝ) := modulated6 γ n m (rowTransform6 ε (ampC6 u c))
  have hp (ε : ℝ) (he : 0 < ε) : CPays (‖c none‖^2 * ∫ x, cutMoment6 γ n x) (J ε) := by
    have hi : Integrable (M ε) ∧ 0 ≤ ∫ z, M ε z :=
      modulated_psd6 γ hn he m _ (amp_meas6 h c) C hc hb
    have hj : Integrable (V ε) ∧ (∫ z, V ε z) ≤ ∫ x, cutMoment6 γ n x :=
      c_heat_contact6 γ hn he m
    have eq : J ε = fun z => M ε z - ‖c none‖^2 * V ε z := by
      funext z
      by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
      · dsimp only [J, M, V, modulated6, contactTerm6]
        rw [row_transform6 h c (cut_pos6 hn hz.1) (cut_pos6 hn hz.2) he, mul_add, Complex.add_re,
          ← mul_assoc _ (_ : ℂ) ((‖c none‖^2 : ℝ) : ℂ), Complex.re_mul_ofReal, Complex.re_mul_ofReal,
          ← Complex.ofReal_inv, Complex.re_mul_ofReal]
        ring
      · simp [J, M, V, modulated6, contactTerm6, cutHole6, hz]
    rw [eq]
    refine ⟨hi.1.sub (hj.1.const_mul _), ?_⟩
    rw [integral_sub hi.1 (hj.1.const_mul _), integral_const_mul]
    linarith only [hi.2, mul_le_mul_of_nonneg_left hj.2 (sq_nonneg ‖c none‖)]
  obtain ⟨hi,ht⟩ := c_mod_limit6 γ hn m h c (fun ε he => (hp ε he).1)
  exact ⟨hi, ge_of_tendsto (ht.const_add _) (eventually_mem_nhdsWithin.mono
    fun ε he => (hp ε he).2)⟩

private theorem c_block_psd6 {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
    {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ} (h : CDict6 u K)
    (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (B : CBlock ι) :
    CPays ((∑ l, ‖B.v0 l‖^2) * ∫ x, cutMoment6 γ n x)
      (fun z => cBlockReal B K (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ *
        cutHole6 γ n z) := by
  simp only [cBlockReal, cBlockKernel, Complex.re_sum, Finset.sum_mul]
  exact pays_sum6 (fun l => c_row_psd6 h γ hn B.mode (B.coeff l))

private def offCost6 (γ : FiniteRankRDM N) (n : ℝ) (cs : ComplexCertSpec) (z : PairSpace) :=
  complexOffDiagKernel cs (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ * cutHole6 γ n z

private theorem c_off_psd6 (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (cs : ComplexCertSpec) :
    CPays (c0C cs * ∫ x, cutMoment6 γ n x) (offCost6 γ n cs) := by
  unfold offCost6 c0C complexOffDiagKernel
  simpa only [add_mul, Finset.sum_mul] using
    pays_add6 (pays_sum6 fun i => c_block_psd6 (h_dict6 cs.p_pos) γ hn (cs.E i))
      (pays_sum6 fun i => c_block_psd6 (y_dict6 cs.y_pos) γ hn (cs.Y i))

/-- Integrability of the complex off-diagonal exchange-hole pairing on
`mellinTruncation γ n ×ˢ mellinTruncation γ n`. -/
theorem complex_contact_pair_integrable {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec) {n : ℝ} (hn : 0 < n) :
    Integrable (fun z : PerdewSunSchurPSD.PairSpace =>
      complexOffDiagKernel cs (PerdewSunSchurPSD.densityScale γ z.1)
        (PerdewSunSchurPSD.densityScale γ z.2) ‖z.1 - z.2‖ *
      (PerdewSunSchurPSD.mellinTruncation γ n ×ˢ PerdewSunSchurPSD.mellinTruncation γ n).indicator
        (fun w => PerdewSunSchurPSD.exchangeHole γ w.1 w.2) z) :=
  (c_off_psd6 γ hn cs).1

/-- Undamped complex-certificate contact inequality on the density truncation. -/
theorem complex_contact_psd_on_truncation_proved {N : ℕ}
    (γ : PerdewSunSchurPSD.FiniteRankRDM N) (cs : ComplexCertSpec) {n : ℝ} (hn : 0 < n) :
    let S := PerdewSunSchurPSD.mellinTruncation γ n
    0 ≤ c0C cs * (∫ x in S, PerdewSunSchurPSD.density γ x ^ (4 / 3 : ℝ)) +
      ∫ z : PerdewSunSchurPSD.PairSpace in S ×ˢ S,
        complexOffDiagKernel cs (PerdewSunSchurPSD.densityScale γ z.1)
          (PerdewSunSchurPSD.densityScale γ z.2) ‖z.1 - z.2‖ *
          PerdewSunSchurPSD.exchangeHole γ z.1 z.2 := by
  intro S
  have hs := mellinTruncation_nullMeasurable γ n
  have h := (c_off_psd6 γ hn cs).2
  unfold cutMoment6 offCost6 cutHole6 at h
  simp_rw [scale_four_eq6, integral_indicator₀ hs] at h
  have hs' : NullMeasurableSet (S ×ˢ S) (volume : Measure PairSpace) := hs.prod hs
  rw [← integral_indicator₀ hs']
  simp only [indicator_mul_right]
  exact h

end PerdewSunSchurPSD6
