import PerdewSunSchurPSD.SchurPSDDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate ENNReal
noncomputable section

namespace PerdewSunSchurPSD

/-- Variance of the product of two frequency-space Gaussian windows. -/
def mellinVariance (p q a b : ℝ) : ℝ :=
  (((a*p)⁻¹)^2 + ((b*q)⁻¹)^2)⁻¹

/-- The analytic Gaussian column used by `gaussian_columns`, extended by zero at vacuum. -/
def gaussMellinKernel (p q a b r : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    let v := mellinVariance p q a b
    (a*b)⁻¹^2 * (2*v / (p*q))^(5/2:ℝ) * (1-v*r^2/3) * Real.exp (-v*r^2/2)
  else 0

/-- The scale-one slice, in the order of factors used by `gaussian_columns`. -/
theorem gaussMellinKernel_slice (p q θ u : ℝ) (hθ : 0 < θ) :
    let v := (p⁻¹^2 + (θ*q)⁻¹^2)⁻¹
    gaussMellinKernel p q 1 θ u =
      (2*v/(p*q))^(5/2:ℝ) / θ^2 * (1-v*u^2/3) * Real.exp (-v*u^2/2) := by
  simp [gaussMellinKernel, mellinVariance, hθ, div_eq_mul_inv, mul_comm]

theorem gaussMellinKernel_symm (p q a b r : ℝ) :
    gaussMellinKernel p q a b r = gaussMellinKernel q p b a r := by
  simp only [gaussMellinKernel, mellinVariance, and_comm (a := 0 < a), mul_comm b a,
    mul_comm q p, add_comm (((b*q)⁻¹)^2)]

private theorem variance_scale (p q a b s : ℝ) :
    mellinVariance p q (s*a) (s*b) = s^2 * mellinVariance p q a b := by
  unfold mellinVariance
  rw [mul_assoc s a p, mul_assoc s b q]
  simp only [mul_inv_rev, mul_pow, ← mul_assoc, ← add_mul, ← inv_pow, mul_inv_rev, inv_inv]

private theorem pos_mul_rpow (s x t : ℝ) (hs : 0 < s) :
    (s*x)^t = s^t * x^t := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.mul_rpow hs.le hx
  · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hs hx),
      Real.rpow_def_of_neg hx, Real.rpow_def_of_pos hs, Real.log_mul hs.ne' hx.ne,
      add_mul, Real.exp_add, mul_assoc]

theorem gaussMellinKernel_scale (p q a b r s : ℝ) (hs : 0 < s) :
    gaussMellinKernel p q (s*a) (s*b) (r/s) = s * gaussMellinKernel p q a b r := by
  simp only [gaussMellinKernel, mul_pos_iff_of_pos_left hs, variance_scale]
  split_ifs with h
  · let v := mellinVariance p q a b
    change _ * (2*(s^2*v)/(p*q))^(5/2:ℝ) * _ * _ = _
    have e : (s^2:ℝ) ^ (5/2:ℝ) = s^5 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
      norm_num
    have er : s^2*v*(r/s)^2 = v*r^2 := by field_simp
    rw [show 2*(s^2*v)/(p*q) = s^2*(2*v/(p*q)) by ring,
      pos_mul_rpow _ _ _ (sq_pos_of_pos hs), e]
    change _ * _ * (1-s^2*v*(r/s)^2/3) * Real.exp (-(s^2*v)*(r/s)^2/2) = _
    rw [neg_mul, er]
    simp only [mul_inv_rev, mul_pow]
    dsimp only [v]
    field_simp [hs.ne']
  · simp

private theorem gaussian_cos_integral (w : Space) {b : ℝ} (hb : 0 < b) :
    ∫ k : Space, Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ =
      (Real.pi/b)^(3/2:ℝ) * Real.exp (-‖w‖^2/(4*b)) := by
  let f (k : Space) := Complex.exp (-(b:ℂ)*‖k‖^2 + Complex.I*⟪w,k⟫)
  have hf : Integrable f :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < (b:ℂ).re from hb) _ _
  have he (k : Space) : (f k).re = Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ := by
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

private theorem gaussian_second_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun k : Space => ‖k‖^2 * Real.exp (-b*‖k‖^2)) := by
  apply (integrable_fun_norm_addHaar volume (f := fun r => r^2 * Real.exp (-b*r^2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 4) (by norm_num)
  simpa [Space, ← mul_assoc, ← pow_add] using h

/-- The second Gaussian Fourier moment; the parameter derivative inserts the factor `‖k‖²`. -/
theorem gaussian_second_cos_integral (w : Space) {b : ℝ} (hb : 0 < b) :
    ∫ k : Space, ‖k‖^2 * Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ =
      (Real.pi/b)^(3/2:ℝ) * (3/(2*b)-‖w‖^2/(4*b^2)) * Real.exp (-‖w‖^2/(4*b)) := by
  let f (t : ℝ) (k : Space) := Real.exp (-t*‖k‖^2) * Real.cos ⟪w,k⟫
  let df (t : ℝ) (k : Space) := -(‖k‖^2 * Real.exp (-t*‖k‖^2) * Real.cos ⟪w,k⟫)
  have hf : Integrable (f b) := by
    let c (k : Space) := Complex.exp (-(b:ℂ)*‖k‖^2 + Complex.I*⟪w,k⟫)
    have h : Integrable c :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (show 0 < (b:ℂ).re from hb) _ _
    refine h.re.congr (.of_forall fun k => ?_)
    simp [c, f, Complex.exp_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
    (bound := fun k : Space => ‖k‖^2*Real.exp (-(b/2)*‖k‖^2))
    (Ioi_mem_nhds (show b/2 < b by linarith))
    (.of_forall fun t => (show Continuous (f t) by dsimp [f]; fun_prop).aestronglyMeasurable)
    hf (show Continuous (df b) by dsimp [df]; fun_prop).aestronglyMeasurable
    (.of_forall fun k t (ht : b/2 < t) => by
      dsimp [df]
      rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ ‖k‖^2*Real.exp (-t*‖k‖^2) by positivity)]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      gcongr)
    (gaussian_second_integrable (half_pos hb))
    (.of_forall fun k t _ => by
      convert! ((((hasDerivAt_id t).neg.mul_const (‖k‖^2)).exp).mul_const (Real.cos ⟪w,k⟫)) using 1
      dsimp [df]; ring)
  have db := ((hasDerivAt_const b Real.pi).div (hasDerivAt_id b) hb.ne').rpow_const
    (p := (3/2:ℝ)) (Or.inr (by norm_num))
  have de := ((hasDerivAt_const b (-‖w‖^2)).div ((hasDerivAt_id b).const_mul 4)
    (show 4*b ≠ 0 by positivity)).exp
  have hd' := (db.mul de).congr_of_eventuallyEq
    (f₁ := fun t => ∫ k, f t k)
    (Filter.eventually_of_mem (Ioi_mem_nhds hb) fun t ht => gaussian_cos_integral w ht)
  have h := hd.2.unique hd'
  dsimp [df, id] at h
  rw [integral_neg] at h
  have hp : (Real.pi/b)^((3/2:ℝ)-1) = (Real.pi/b)^(3/2:ℝ)/(Real.pi/b) :=
    Real.rpow_sub_one (by positivity) _
  rw [hp] at h
  apply neg_eq_iff_eq_neg.mp at h
  rw [h]
  field_simp [hb.ne', Real.pi_ne_zero]; ring

/-- Unnormalized Fourier amplitude, with Lebesgue measure as the spectral measure. -/
def gaussFeature (p a : ℝ) (k : Space) : ℝ :=
  if 0 < a then (a⁻¹^2 / p^(5/2:ℝ)) * ‖k‖ *
    Real.exp (-((a*p)⁻¹^2/2) * ‖k‖^2) else 0

def gaussFourierMass : ℝ := 3 * Real.pi^(3/2:ℝ) / 2

private theorem mellinVariance_pos {p q a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 < mellinVariance p q a b := by unfold mellinVariance; positivity

private theorem gaussFeature_product {p q a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : Space) :
    gaussFeature p a k * gaussFeature q b k =
      (a⁻¹^2/p^(5/2:ℝ) * (b⁻¹^2/q^(5/2:ℝ))) *
      (‖k‖^2*Real.exp (-(mellinVariance p q a b)⁻¹/2 * ‖k‖^2)) := by
  simp only [gaussFeature, ite_eq_left ha, ite_eq_left hb, mellinVariance, inv_inv]
  rw [show -((a*p)⁻¹^2+(b*q)⁻¹^2)/2 * ‖k‖^2 =
    -((a*p)⁻¹^2/2)*‖k‖^2 + -((b*q)⁻¹^2/2)*‖k‖^2 by ring, Real.exp_add]
  ring

private theorem gaussFeature_pair_integrable {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℝ) (w : Space) :
    Integrable (fun k => gaussFeature p a k * gaussFeature q b k * Real.cos ⟪w,k⟫) := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · simp_rw [gaussFeature_product ha hb, neg_div]
      have hv := mellinVariance_pos hp hq ha hb
      apply ((gaussian_second_integrable (show 0 < (mellinVariance p q a b)⁻¹/2 by positivity)).const_mul _).mul_bdd
      · exact (show Continuous (fun k : Space => Real.cos ⟪w,k⟫) by fun_prop).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun k => Real.abs_cos_le_one _
    · simp [gaussFeature, hb]
  · simp [gaussFeature, ha]

/-- Fourier representation with the normalization of the SDP's Gaussian columns. -/
theorem gaussMellinKernel_fourier {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℝ) (w : Space) :
    ∫ k, gaussFeature p a k * gaussFeature q b k * Real.cos ⟪w,k⟫ =
      gaussFourierMass * gaussMellinKernel p q a b ‖w‖ := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · let v := mellinVariance p q a b
      have hv : 0 < v := mellinVariance_pos hp hq ha hb
      simp_rw [gaussFeature_product ha hb, mul_assoc (a⁻¹^2/p^(5/2:ℝ) * (b⁻¹^2/q^(5/2:ℝ))), integral_const_mul]
      change _ * (∫ k : Space, ‖k‖^2*Real.exp (-v⁻¹/2*‖k‖^2)*Real.cos ⟪w,k⟫) = _
      rw [neg_div, gaussian_second_cos_integral w (show 0 < v⁻¹/2 by positivity)]
      simp only [gaussMellinKernel, ite_eq_left (And.intro ha hb), gaussFourierMass]
      change _ = gaussFourierMass * ((a*b)⁻¹^2 * (2*v/(p*q))^(5/2:ℝ) * (1-v*‖w‖^2/3) * Real.exp (-v*‖w‖^2/2))
      unfold gaussFourierMass
      have hev : -‖w‖^2/(4*(v⁻¹/2)) = -v*‖w‖^2/2 := by field_simp; ring
      have hπ : Real.pi/(v⁻¹/2) = Real.pi*(2*v) := by field_simp
      have hpow : (2*v/(p*q))^(5/2:ℝ) =
          (2*v)^(3/2:ℝ) * (2*v) / (p^(5/2:ℝ) * q^(5/2:ℝ)) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hp.le hq.le]
        congr 1
        rw [show (5/2:ℝ) = 3/2+1 by norm_num, Real.rpow_add_one (by positivity)]
      rw [hev, hπ, Real.mul_rpow Real.pi_pos.le (by positivity), hpow]
      simp only [mul_inv_rev, mul_pow]
      field_simp
      ring
    · simp [gaussFeature, gaussMellinKernel, hb]
  · simp [gaussFeature, gaussMellinKernel, ha]

/-- A signed row of the Gram factor in frequency space. -/
def mellinAmplitude {M : ℕ} (p c : Fin M → ℝ) (a : ℝ) (k : Space) :=
  ∑ i, c i * gaussFeature (p i) a k

private def mellinRowKernel {M : ℕ} (p c : Fin M → ℝ) (a b r : ℝ) :=
  ∑ i, ∑ j, c i*c j*gaussMellinKernel (p i) (p j) a b r

/-- Scale kernel for an arbitrary real Gram factor, including signed coefficients. -/
def gaussMellinGram {M R : ℕ} (p : Fin M → ℝ) (C : Fin R → Fin M → ℝ) (a b r : ℝ) :=
  ∑ l, mellinRowKernel p (C l) a b r

theorem gaussMellinGram_scale {M R : ℕ} (p : Fin M → ℝ) (C : Fin R → Fin M → ℝ)
    (a b r s : ℝ) (hs : 0 < s) :
    gaussMellinGram p C (s*a) (s*b) (r/s) = s * gaussMellinGram p C a b r := by
  simp only [gaussMellinGram, mellinRowKernel, gaussMellinKernel_scale _ _ _ _ _ _ hs,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem gaussMellinGram_symm {M R : ℕ} (p : Fin M → ℝ) (C : Fin R → Fin M → ℝ)
    (a b r : ℝ) : gaussMellinGram p C a b r = gaussMellinGram p C b a r := by
  apply Finset.sum_congr rfl
  intro l _
  unfold mellinRowKernel
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [gaussMellinKernel_symm (p j) (p i) a b r, mul_comm (C l j) (C l i)]

private theorem mellinAmplitude_expansion {M : ℕ} (p c : Fin M → ℝ) (a b : ℝ) (w k : Space) :
    mellinAmplitude p c a k * mellinAmplitude p c b k * Real.cos ⟪w,k⟫ =
      ∑ i, ∑ j, (c i*c j) *
        (gaussFeature (p i) a k * gaussFeature (p j) b k * Real.cos ⟪w,k⟫) := by
  simp only [mellinAmplitude, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mellinAmplitude_pair {M : ℕ} (p c : Fin M → ℝ) (hp : ∀ i, 0 < p i)
    (a b : ℝ) (w : Space) :
    Integrable (fun k => mellinAmplitude p c a k * mellinAmplitude p c b k * Real.cos ⟪w,k⟫) ∧
    ∫ k, mellinAmplitude p c a k * mellinAmplitude p c b k * Real.cos ⟪w,k⟫ =
      gaussFourierMass * mellinRowKernel p c a b ‖w‖ := by
  simp_rw [mellinAmplitude_expansion]
  have hi (i j) := (gaussFeature_pair_integrable (hp i) (hp j) a b w).const_mul (c i * c j)
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul,
    gaussMellinKernel_fourier (hp _) (hp _)]
  simp only [mellinRowKernel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mellinAmplitude_sq {M : ℕ} (p c : Fin M → ℝ) (hp : ∀ i, 0 < p i)
    {a : ℝ} (ha : 0 ≤ a) : Integrable (fun k => mellinAmplitude p c a k ^ 2) ∧
    ∫ k, mellinAmplitude p c a k ^ 2 = (gaussFourierMass*mellinRowKernel p c 1 1 0) * a := by
  have h := mellinAmplitude_pair p c hp a a 0
  simp only [inner_zero_left, Real.cos_zero, mul_one, norm_zero, ← sq] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rcases ha.eq_or_lt with e | hpos
  · simp [← e, mellinRowKernel, gaussMellinKernel]
  have hscale := gaussMellinGram_scale p (R := 1) (fun _ => c) 1 1 0 a hpos
  simp [gaussMellinGram] at hscale
  rw [hscale]; ring

/-- Lift the certificate inequality from the slice with the larger scale equal to one. -/
theorem mellin_majorant_lift {F : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {α : ℝ}
    (hsym : ∀ a b r, F a b r = F b a r)
    (hscale : ∀ a b r s, 0 < s → F (s*a) (s*b) (r/s) = s * F a b r)
    (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + F 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u))
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    a^3*b^3*max 0 (1/(2*r) + F a b r - α/2*(a+b)) ≤
      (a^7*g (a*r) + b^7*g (b*r))/2 := by
  have ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
      a^3*b^3*max 0 (1/(2*r) + F a b r - α/2*(a+b)) ≤
        (a^7*g (a*r) + b^7*g (b*r))/2 := by
    have ht : b/a ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos hb ha, (div_le_one ha).2 hba⟩
    have h := hred (b/a) ht (a*r) (mul_pos ha hr)
    have hF := hscale 1 (b/a) (a*r) a ha
    have he : b/a*(a*r) = b*r := by field_simp
    rw [he] at h
    rw [mul_one, mul_div_cancel₀ _ ha.ne', mul_div_cancel_left₀ _ ha.ne'] at hF
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    apply max_le
    · exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (hg _ (by positivity)))
          (mul_nonneg (by positivity) (hg _ (by positivity)))) (by norm_num)
    · have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ a^7 by positivity)
      rw [hF]
      field_simp [ha.ne', hr.ne'] at h' ⊢
      nlinarith only [h']
  rcases le_total b a with h | h
  · exact ordered ha hb h
  · simpa only [hsym b a r, mul_comm (b^3) (a^3), add_comm b a,
      add_comm (b^7*g (b*r))] using ordered hb ha h

/-- Local inverse length scale associated with the one-particle density. -/
def densityScale {N : ℕ} (γ : FiniteRankRDM N) (x : Space) : ℝ :=
  density γ x ^ (1/3:ℝ)

private theorem densityScale_measurable {N : ℕ} (γ : FiniteRankRDM N) :
    AEMeasurable (densityScale γ) :=
  ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
    (density_integrable γ).aestronglyMeasurable).aemeasurable

private theorem densityScale_nonneg {N : ℕ} (γ : FiniteRankRDM N) (x : Space) :
    0 ≤ densityScale γ x := Real.rpow_nonneg (density_nonneg γ x) _

private theorem amplitude_measurable {M : ℕ} (p c : Fin M → ℝ) :
    Measurable (fun z : ℝ × Space => mellinAmplitude p c z.1 z.2) := by
  unfold mellinAmplitude
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.const_mul
  unfold gaussFeature
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · fun_prop
  · exact measurable_const

private theorem amplitude_bounded {M : ℕ} (p c : Fin M → ℝ) (hp : ∀ i, 0 < p i) (k : Space) :
    ∃ B : ℝ, ∀ a, ‖mellinAmplitude p c a k‖ ≤ B := by
  let bound (i : Fin M) := 2*(p i)^2/((p i)^(5/2:ℝ)*‖k‖)
  refine ⟨∑ i, ‖c i‖*bound i, fun a => (norm_sum_le _ _).trans ?_⟩
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hk : k = 0
  · simp [hk, gaussFeature, bound]
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hbnd (i : Fin M) : 0 ≤ bound i := by
    dsimp [bound]; positivity [(hp i)]
  by_cases ha : 0 < a
  · let t := (a*p i)⁻¹^2/2 * ‖k‖^2
    have he : gaussFeature (p i) a k = bound i * (t*Real.exp (-t)) := by
      dsimp [gaussFeature, bound, t]; rw [ite_eq_left ha, neg_mul]
      field_simp [(hp i).ne', hn.ne', ha.ne']
    rw [he, Real.norm_of_nonneg (mul_nonneg (hbnd _) (mul_nonneg (by dsimp [t]; positivity) (Real.exp_pos _).le))]
    exact mul_le_of_le_one_right (hbnd _) ((Real.mul_exp_neg_le_exp_neg_one _).trans
      (Real.exp_le_one_iff.mpr (by norm_num)))
  · simp only [gaussFeature, ite_eq_right ha, norm_zero]
    exact hbnd _

private theorem amplitude_phase (k x y : Space) (u v : ℝ) :
    (((u:ℂ)*planeWave k x)*conj ((v:ℂ)*planeWave k y)).re =
      u*v*Real.cos ⟪x-y,k⟫ := by
  rw [map_mul, Complex.conj_ofReal]
  rw [show ((u:ℂ)*planeWave k x)*(v*(starRingEnd ℂ) (planeWave k y)) =
      ((u*v:ℝ):ℂ)*(planeWave k x*(starRingEnd ℂ) (planeWave k y)) by push_cast; ring]
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [planeWave, planeWave, ← Complex.exp_conj, ← Complex.exp_add, real_inner_comm k (x-y), inner_sub_right]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul,
    ← Complex.ofReal_sub, Complex.exp_ofReal_mul_I_re]

private theorem amplitude_on_pairs {M : ℕ} (p c : Fin M → ℝ) {s : PairSpace → ℝ}
    (hs : AEMeasurable s) : AEMeasurable (fun q : Space × PairSpace => mellinAmplitude p c (s q.2) q.1) := by
  have h₁ : AEMeasurable (fun q : Space × PairSpace => s q.2) := hs.comp_snd
  have h₂ : AEMeasurable (fun q : Space × PairSpace => q.1) := measurable_fst.aemeasurable
  exact (amplitude_measurable p c).comp_aemeasurable (h₁.prodMk h₂)

set_option maxHeartbeats 1000000 in
private theorem mellinRow_exchange {N M : ℕ} (γ : FiniteRankRDM N)
    (p c : Fin M → ℝ) (hp : ∀ i, 0 < p i) {s : Space → ℝ}
    (hs : AEMeasurable s) (hsn : ∀ x, 0 ≤ s x)
    (hweight : Integrable (fun z : PairSpace => s z.1 * exchangeHole γ z.1 z.2)) :
    let V (z : PairSpace) := mellinRowKernel p c (s z.1) (s z.2)
      ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
    Integrable V ∧ 0 ≤ ∫ z, V z := by
  let H (z : PairSpace) := exchangeHole γ z.1 z.2
  let A (k x : Space) := mellinAmplitude p c (s x) k
  let P (k x : Space) : ℂ := (A k x:ℂ)*planeWave k x
  let V (x y : Space) := mellinRowKernel p c (s x) (s y) ‖x-y‖
  have hH : Integrable H := exchangeHole_integrable γ
  have hHn (z) : 0 ≤ H z := exchangeHole_nonneg γ _ _
  have hA (k) : AEMeasurable (A k) :=
    (amplitude_measurable p c).comp_aemeasurable (hs.prodMk aemeasurable_const)
  have hP (k) : AEStronglyMeasurable (P k) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hA k).aestronglyMeasurable).mul
      (show Continuous (planeWave k) by unfold planeWave; fun_prop).aestronglyMeasurable)
  have hPn (k x) : ‖P k x‖ = ‖A k x‖ := by simp [P, planeWave]
  have hW : ∀ (proj : PairSpace → Space),
      AEMeasurable (fun z : PairSpace => s (proj z)) →
      Integrable (fun z => s (proj z)*H z) →
      Integrable (fun q : Space × PairSpace => A q.1 (proj q.2)^2 * H q.2) := by
    intro proj hsp hw
    have hm : AEMeasurable (fun q : Space × PairSpace => A q.1 (proj q.2)) :=
      amplitude_on_pairs p c hsp
    apply (integrable_prod_iff' (μ := (volume : Measure Space)) (ν := (volume : Measure PairSpace))
      (f := fun q : Space × PairSpace => A q.1 (proj q.2)^2 * H q.2)
      ((hm.pow_const (2:ℕ)).mul (hH.aemeasurable.comp_snd (μ := (volume : Measure Space)))).aestronglyMeasurable).2
    constructor
    · exact .of_forall fun z => ((mellinAmplitude_sq p c hp (hsn (proj z))).1).mul_const (H z)
    · have he (k z) : ‖A k (proj z)^2 * H z‖ = A k (proj z)^2 * H z :=
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hHn z))
      change Integrable (fun z : PairSpace => ∫ k : Space, ‖A k (proj z)^2 * H z‖)
      simp_rw [he, integral_mul_const]
      change Integrable (fun z : PairSpace => (∫ k, mellinAmplitude p c (s (proj z)) k ^ 2)*H z)
      simp_rw [fun z => (mellinAmplitude_sq p c hp (hsn (proj z))).2]
      simpa only [mul_assoc] using hw.const_mul (gaussFourierMass*mellinRowKernel p c 1 1 0)
  have hWx := hW Prod.fst hs.comp_fst hweight
  have hWy := hW Prod.snd hs.comp_snd (by
    have h := hweight.swap
    change Integrable (fun z : PairSpace => s z.2 * exchangeHole γ z.2 z.1) at h
    exact h.congr (.of_forall fun z => by
      dsimp only [H]; rw [exchangeHole_symm γ z.2 z.1]))
  let T (q : Space × PairSpace) := (P q.1 q.2.1 * conj (P q.1 q.2.2)).re * H q.2
  have hTx (q : Space × PairSpace) : T q =
      A q.1 q.2.1 * A q.1 q.2.2 * Real.cos ⟪q.2.1-q.2.2,q.1⟫ * H q.2 := by
    simp only [T, P, amplitude_phase]
  have hx : AEMeasurable (fun q : Space × PairSpace => A q.1 q.2.1) :=
    amplitude_on_pairs p c (s := fun z => s z.1) hs.comp_fst
  have hy : AEMeasurable (fun q : Space × PairSpace => A q.1 q.2.2) :=
    amplitude_on_pairs p c (s := fun z => s z.2) hs.comp_snd
  have hT : Integrable T := by
    apply (hWx.add hWy).mono'
    · simp_rw [funext hTx]
      exact ((((hx.mul hy).mul (by fun_prop)).mul hH.aemeasurable.comp_snd).aestronglyMeasurable)
    · apply Filter.Eventually.of_forall
      intro q
      rw [hTx]
      simp only [norm_mul, Real.norm_of_nonneg (hHn _)]
      change _ ≤ A _ _ ^ 2 * H _ + A _ _ ^ 2 * H _
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hHn _)
      apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.abs_cos_le_one _)).trans
      simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|A q.1 q.2.1|-|A q.1 q.2.2|), sq_abs (A q.1 q.2.1),
        sq_abs (A q.1 q.2.2), sq_nonneg (A q.1 q.2.1), sq_nonneg (A q.1 q.2.2)]
  have hrepr (x y) : gaussFourierMass * V x y = ∫ k, (P k x * conj (P k y)).re := by
    simp_rw [P, amplitude_phase]
    exact (mellinAmplitude_pair p c hp _ _ _).2.symm
  have hpair (z : PairSpace) : ∫ k, T (k,z) = gaussFourierMass*(V z.1 z.2 * H z) := by
    simp only [T, integral_mul_const, ← hrepr, mul_assoc]
  have hscaled : Integrable (fun z : PairSpace => gaussFourierMass*(V z.1 z.2 * H z)) := by
    simpa only [← hpair] using hT.integral_prod_right
  have hmass : 0 < gaussFourierMass := by unfold gaussFourierMass; positivity
  have hi := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hmass.ne') _).mp hscaled
  refine ⟨hi, ?_⟩
  have hpos := schur_psd_integral_nonneg γ (volume : Measure Space) (fun _ => 1)
    (fun _ => zero_le_one) P (fun k i j => by
      have ho : Integrable (fun x => γ.φ i x * conj (γ.φ j x)) := by
        simpa [mul_comm] using γ.overlap_integrable j i
      obtain ⟨B,hB⟩ := amplitude_bounded p c hp k
      exact ho.mul_bdd (hP k) (.of_forall fun x => (hPn k x).trans_le (hB _)))
    (fun k => by
      obtain ⟨B,hB⟩ := amplitude_bounded p c hp k
      have h : Integrable (fun z : PairSpace => (H z : ℂ)) := hH.ofReal
      exact (h.mul_bdd (hP k).comp_fst (.of_forall fun z => (hPn k z.1).trans_le (hB _))).mul_bdd
        ((hP k).comp_snd.star) (.of_forall fun z => by simpa using (hPn k z.2).trans_le (hB _)))
    (by simp only [one_mul]; exact hT) (fun x y => gaussFourierMass * V x y)
    (by simpa only [one_mul] using hrepr)
  change 0 ≤ ∫ x, ∫ y, gaussFourierMass*V x y * H (x,y) at hpos
  simp_rw [mul_assoc, integral_const_mul] at hpos
  change 0 ≤ ∫ z : PairSpace, V z.1 z.2 * H z
  rw [show (∫ z : PairSpace, V z.1 z.2 * H z) = _ from integral_prod _ hi]
  exact nonneg_of_mul_nonneg_right hpos hmass

/-- Operator positivity for a nonuniform density on the weighted-hole integrability domain. -/
theorem gaussMellin_gram_psd_of_integrable {N M R : ℕ} (γ : FiniteRankRDM N)
    (p : Fin M → ℝ) (hp : ∀ i, 0 < p i) (C : Fin R → Fin M → ℝ)
    (hi : Integrable fun z : PairSpace => densityScale γ z.1 * exchangeHole γ z.1 z.2) :
    0 ≤ ∫ x, ∫ y, gaussMellinGram p C (densityScale γ x) (densityScale γ y) ‖x-y‖ *
      exchangeHole γ x y := by
  let V (l : Fin R) (z : PairSpace) := mellinRowKernel p (C l) (densityScale γ z.1)
    (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
  have hv (l) : Integrable (V l) ∧ 0 ≤ ∫ z, V l z := mellinRow_exchange γ p (C l) hp (densityScale_measurable γ) (densityScale_nonneg γ) hi
  simp only [gaussMellinGram, Finset.sum_mul]
  change 0 ≤ ∫ x, ∫ y, ∑ l, V l (x,y)
  rw [← integral_prod (fun z => ∑ l, V l z) (integrable_finsetSum _ fun l _ => (hv l).1),
    show (∫ z : Space × Space, ∑ l, V l z ∂volume.prod volume) = _ from integral_finsetSum _ fun l _ => (hv l).1]
  exact Finset.sum_nonneg fun l _ => (hv l).2

/-- Unconditional positivity for the product-space integral. Truncating the density scale gives
bounded tests, and the full pair integrand dominates the truncations wherever it is integrable. -/
theorem gaussMellin_gram_psd_prod {N M R : ℕ} (γ : FiniteRankRDM N)
    (p : Fin M → ℝ) (hp : ∀ i, 0 < p i) (C : Fin R → Fin M → ℝ) :
    0 ≤ ∫ z : PairSpace, gaussMellinGram p C (densityScale γ z.1) (densityScale γ z.2)
      ‖z.1-z.2‖ * exchangeHole γ z.1 z.2 := by
  let s := densityScale γ
  let cut (n : ℕ) (x : Space) := if s x ≤ n then s x else 0
  let V (a : Space → ℝ) (z : PairSpace) := gaussMellinGram p C (a z.1) (a z.2)
    ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
  change 0 ≤ ∫ z, V s z
  by_cases hi : Integrable (V s)
  · have trunc (n : ℕ) : Integrable (V (cut n)) ∧ 0 ≤ ∫ z, V (cut n) z := by
      have hm : AEMeasurable (cut n) :=
        (show Measurable (fun a : ℝ => if a ≤ n then a else 0) from
          Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id measurable_const
          ).comp_aemeasurable (densityScale_measurable γ)
      have hn (x) : 0 ≤ cut n x := by dsimp [cut]; split <;> first | exact densityScale_nonneg γ _ | rfl
      have hb (x) : cut n x ≤ n := by dsimp [cut]; split <;> first | assumption | positivity
      have hw : Integrable (fun z : PairSpace => cut n z.1 * exchangeHole γ z.1 z.2) :=
        (exchangeHole_integrable γ).bdd_mul hm.aestronglyMeasurable.comp_fst
          (.of_forall fun z => (Real.norm_of_nonneg (hn z.1)).le.trans (hb _))
      let U (l : Fin R) (z : PairSpace) := mellinRowKernel p (C l) (cut n z.1) (cut n z.2)
        ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
      have hU (l) : Integrable (U l) ∧ 0 ≤ ∫ z, U l z := mellinRow_exchange γ p (C l) hp hm hn hw
      have eq : V (cut n) = fun z => ∑ l, U l z := by ext z; simp [V, U, gaussMellinGram, Finset.sum_mul]
      rw [eq, integral_finsetSum _ fun l _ => (hU l).1]
      exact ⟨integrable_finsetSum _ fun l _ => (hU l).1, Finset.sum_nonneg fun l _ => (hU l).2⟩
    apply ge_of_tendsto (tendsto_integral_of_dominated_convergence (fun z => ‖V s z‖)
      (fun n => (trunc n).1.aestronglyMeasurable) hi.norm ?_ ?_) (.of_forall fun n => (trunc n).2)
    · intro n
      apply Filter.Eventually.of_forall
      intro z
      by_cases h : s z.1 ≤ n <;> by_cases h' : s z.2 ≤ n <;>
        simp [V, cut, h, h', gaussMellinGram, mellinRowKernel, gaussMellinKernel]
    · apply Filter.Eventually.of_forall
      intro z
      obtain ⟨m,hm⟩ := exists_nat_ge (max (s z.1) (s z.2))
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
      simp [V, cut, (le_max_left _ _).trans (hm.trans hmn), (le_max_right _ _).trans (hm.trans hmn)]
  · rw [integral_undef hi]

theorem gaussMellin_gram_psd_of_pair_integrable {N M R : ℕ} (γ : FiniteRankRDM N)
    (p : Fin M → ℝ) (hp : ∀ i, 0 < p i) (C : Fin R → Fin M → ℝ)
    (hi : Integrable fun z : PairSpace => gaussMellinGram p C (densityScale γ z.1)
      (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2) :
    0 ≤ ∫ x, ∫ y, gaussMellinGram p C (densityScale γ x) (densityScale γ y) ‖x-y‖ *
      exchangeHole γ x y :=
  (gaussMellin_gram_psd_prod γ p hp C).trans_eq (integral_prod _ hi)

private theorem scale_cube {N : ℕ} (γ : FiniteRankRDM N) (x : Space) :
    densityScale γ x ^ 3 = density γ x := by
  simpa [densityScale, one_div] using
    Real.rpow_inv_natCast_pow (density_nonneg γ x) (by decide : 3 ≠ 0)

private theorem scale_four {N : ℕ} (γ : FiniteRankRDM N) (x : Space) :
    densityScale γ x ^ 4 = density γ x ^ (4/3:ℝ) := by
  rw [densityScale, ← Real.rpow_mul_natCast (density_nonneg γ x)]
  norm_num

theorem densityScale_weightedHole_integrable {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ)) :
    Integrable fun z : PairSpace => densityScale γ z.1 * exchangeHole γ z.1 z.2 := by
  let s := densityScale γ
  have hs (x) : 0 ≤ s x := Real.rpow_nonneg (density_nonneg γ _) _
  have hm : AEStronglyMeasurable s :=
    (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
      (density_integrable γ).aestronglyMeasurable
  have hH := exchangeHole_integrable γ
  apply (integrable_prod_iff (hm.comp_fst.mul hH.aestronglyMeasurable)).2
  refine ⟨hH.prod_right_ae.mono fun x hx => hx.const_mul (s x), ?_⟩
  have hn (x y) : ‖s x * exchangeHole γ x y‖ = s x * exchangeHole γ x y :=
    Real.norm_of_nonneg (mul_nonneg (hs _) (exchangeHole_nonneg γ _ _))
  change Integrable (fun x : Space => ∫ y : Space, ‖s x * exchangeHole γ x y‖)
  simp_rw [hn, integral_const_mul]
  apply hρ.mono' (hm.mul hH.integral_prod_left.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖s x * (∫ y : Space, exchangeHole γ x y)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (hs x) (integral_nonneg (exchangeHole_nonneg γ x))),
    ← scale_four γ x, pow_succ, scale_cube, mul_comm (density γ x) (densityScale γ x)]
  exact mul_le_mul_of_nonneg_left (integral_exchangeHole_le_density γ x) (hs x)

private theorem scaled_difference_qmp {s : Space → ℝ} (hs : Measurable s)
    (hne : ∀ x, s x ≠ 0) :
    QuasiMeasurePreserving (fun z : PairSpace => s z.1 • (z.1-z.2)) volume volume := by
  have hm : Measurable (fun z : PairSpace => s z.1 • (z.1-z.2)) :=
    (hs.comp measurable_fst).smul (measurable_fst.sub measurable_snd)
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun U hU hzero => ?_⟩
  rw [Measure.map_apply hm hU, Measure.volume_eq_prod, Measure.prod_apply (hm hU)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro x
  exact ((Measure.quasiMeasurePreserving_smul volume (hne x)).comp
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving).preimage_null hzero

private def scaledRadialCost (s : Space → ℝ) (g : ℝ → ℝ) (z : PairSpace) :=
  (s z.1)^7 * g (s z.1 * ‖z.1-z.2‖)

/-- Integration of one endpoint's majorant, with the Jacobian for a variable local scale. -/
private theorem scaledRadialCost_integral {s : Space → ℝ} (hs : AEStronglyMeasurable s)
    (hn : ∀ x, 0 ≤ s x) (h₄ : Integrable fun x => s x ^ 4)
    {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0)) :
    Integrable (scaledRadialCost s g) ∧
      ∫ z, scaledRadialCost s g z =
        (4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) * ∫ x, s x ^ 4 := by
  let G (z : Space) := g ‖z‖
  have hG : Integrable G := (integrable_fun_norm_addHaar volume).2 (by simpa [Space] using hgint)
  let t (x : Space) := if hs.mk s x = 0 then 1 else hs.mk s x
  have ht : Measurable t := Measurable.ite (measurableSet_eq_fun hs.measurable_mk measurable_const)
    measurable_const hs.measurable_mk
  have htn (x) : t x ≠ 0 := by dsimp [t]; split <;> simp_all
  have hm := hG.aestronglyMeasurable.comp_quasiMeasurePreserving (scaled_difference_qmp ht htn)
  have hm' : AEStronglyMeasurable (scaledRadialCost s g) := by
    refine ((hs.comp_fst.pow 7).mul hm).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space)) (ν := (volume : Measure Space))).ae hs.ae_eq_mk] with z hz
    change (s z.1)^7 * G (t z.1 • (z.1-z.2)) = _
    simp only [scaledRadialCost, G, t, ← hz, norm_smul, Real.norm_eq_abs]
    by_cases h : s z.1 = 0
    · simp [h]
    · simp [h, abs_of_nonneg (hn _)]
  have row (x : Space) : Integrable (fun y => scaledRadialCost s g (x,y)) ∧
      ∫ y, scaledRadialCost s g (x,y) = s x ^ 4 * ∫ z, G z := by
    by_cases h : s x = 0
    · simp [scaledRadialCost, h]
    let K (z : Space) := G (s x • z)
    have he (y : Space) : scaledRadialCost s g (x,y) = s x ^ 7 * K (x-y) := by
      simp [scaledRadialCost, K, G, norm_smul, abs_of_nonneg (hn _)]
    simp_rw [he]
    refine ⟨((hG.comp_smul h).comp_sub_left x).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_left_eq_self K volume x]
    have hk := Measure.integral_comp_smul_of_nonneg volume G (s x) (hR := hn x)
    simp [Space] at hk
    change (∫ z, K z) = _ at hk
    rw [hk]
    field_simp
  have hi : Integrable (scaledRadialCost s g) := by
    apply (integrable_prod_iff hm').2
    refine ⟨.of_forall fun x => (row x).1, ?_⟩
    have hn' (x y : Space) : ‖scaledRadialCost s g (x,y)‖ = scaledRadialCost s g (x,y) :=
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hn x) 7) (hg _ (mul_nonneg (hn x) (norm_nonneg _))))
    simp_rw [hn', fun x => (row x).2]
    exact h₄.mul_const _
  refine ⟨hi, ?_⟩
  rw [show (∫ z, scaledRadialCost s g z) = _ from integral_prod _ hi]
  simp_rw [fun x => (row x).2]
  rw [integral_mul_const, mul_comm, ← radial_integral_three]

/-- Scale-reduced dual bound on the absolute-integrability domain of the exchange duality. -/
private theorem mellin_exchange_estimate {N : ℕ} (γ : FiniteRankRDM N)
    {α : ℝ} (hα : 0 < α) (F : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hsym : ∀ a b r, F a b r = F b a r)
    (hscale : ∀ a b r s, 0 < s → F (s*a) (s*b) (r/s) = s * F a b r)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ))
    (hK : Integrable fun z : PairSpace =>
      F (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2)
    (hF : 0 ≤ ∫ x, ∫ y, F (densityScale γ x) (densityScale γ y) ‖x-y‖ * exchangeHole γ x y)
    (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0))
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + F 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u)) :
    (Integrable fun z : PairSpace => coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2) ∧
    exchangeMagnitude γ ≤ (α + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) *
      ∫ x, density γ x ^ (4/3:ℝ) := by
  let s := densityScale γ
  have hs (x) : 0 ≤ s x := Real.rpow_nonneg (density_nonneg γ _) _
  have hm : AEStronglyMeasurable s := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable (density_integrable γ).aestronglyMeasurable
  let L (x : Space) := α*s x
  let K (x y : Space) := F (s x) (s y) ‖x-y‖
  have hc (x) : L x * density γ x = α*s x ^ 4 := by
    rw [← scale_cube γ x]; dsimp [L, s]; ring
  have h₄ : Integrable fun x => s x ^ 4 := by
    simpa only [s, scale_four] using hρ
  obtain ⟨hD, he⟩ := scaledRadialCost_integral hm hs h₄ hg hgint
  let D := scaledRadialCost s g
  let E (z : PairSpace) := density γ z.1*density γ z.2*dualSlack L K z.1 z.2
  have hne : ∀ᵐ z : PairSpace, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact .of_forall fun x => (volume.ae_ne x).mono fun y h => Ne.symm h
  have hDpos (x y : Space) : 0 ≤ D (x,y) :=
    mul_nonneg (pow_nonneg (hs _) 7) (hg _ (mul_nonneg (hs _) (norm_nonneg _)))
  have hbound : ∀ᵐ z : PairSpace, E z ≤ (1/2:ℝ) * (D z + D z.swap) := by
    filter_upwards [hne] with ⟨x,y⟩ hxy
    change density γ x*density γ y * _ ≤ (1/2:ℝ)*(D (x,y) + D (y,x))
    rw [← scale_cube γ x, ← scale_cube γ y]
    by_cases hx : s x = 0
    · change s x ^ 3 * s y ^ 3 * _ ≤ _
      rw [hx]; simp only [zero_pow (by decide : 3 ≠ 0), zero_mul]
      positivity [hDpos x y, hDpos y x]
    by_cases hy : s y = 0
    · change s x ^ 3 * s y ^ 3 * _ ≤ _
      rw [hy]; simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul]
      positivity [hDpos x y, hDpos y x]
    have hl := mellin_majorant_lift hsym hscale hg hred
      (lt_of_le_of_ne (hs _) (Ne.symm hx)) (lt_of_le_of_ne (hs _) (Ne.symm hy))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    dsimp [dualSlack, L, K, coulombHalf, D, scaledRadialCost]
    rw [norm_sub_rev y x]
    rw [show (α*s x+α*s y)/2 = α/2*(s x+s y) by ring, one_div_mul_eq_div]
    exact hl
  change Integrable D at hD
  have hS : Integrable (fun z : PairSpace => D z.swap) := hD.swap
  have hDS : Integrable (fun z : PairSpace => D z + D z.swap) := hD.add hD.swap
  let W (z : PairSpace) := L z.1 * exchangeHole γ z.1 z.2
  let B (z : PairSpace) := K z.1 z.2 * exchangeHole γ z.1 z.2
  change Integrable B at hK
  let A (z : PairSpace) := coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  have hW : Integrable W := by
    simpa only [W, L, mul_assoc] using (densityScale_weightedHole_integrable γ hρ).const_mul α
  have hWs : Integrable (fun z : PairSpace => W z.swap) := hW.swap
  let U (z : PairSpace) := (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap) - B z
  have hU : Integrable U := (((hW.add hWs).const_mul _).add (hDS.const_mul _)).sub hK
  have hu : ∀ᵐ z : PairSpace, A z ≤ U z := by
    filter_upwards [hbound] with ⟨x,y⟩ hh
    change density γ x*density γ y*dualSlack L K x y ≤ _ at hh
    have hn := exchangeHole_nonneg γ x y
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0
      (coulombHalf x y + K x y - (L x + L y)/2)) hn
    have h₂ := mul_le_mul_of_nonneg_left (exchangeHole_le_density_mul γ x y)
      (le_max_left 0 (coulombHalf x y + K x y - (L x + L y)/2))
    dsimp only [dualSlack] at hh
    change coulombHalf x y * exchangeHole γ x y ≤
      (1/2:ℝ) * (L x * exchangeHole γ x y + L y * exchangeHole γ y x) +
      (1/2:ℝ)*(D (x,y)+D (y,x)) - K x y * exchangeHole γ x y
    change _ ≤ (1/2:ℝ)*(D (x,y)+D (y,x)) at hh
    rw [exchangeHole_symm γ y x]
    linarith only [h₁,h₂,hh]
  have hA : Integrable A := by
    apply hU.mono'
    · exact (measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)
        ).aestronglyMeasurable.mul (exchangeHole_integrable γ).aestronglyMeasurable
    · filter_upwards [hu] with z hz
      exact (Real.norm_of_nonneg (mul_nonneg (by unfold coulombHalf; positivity)
        (exchangeHole_nonneg γ _ _))).le.trans hz
  refine ⟨hA, ?_⟩
  have hb := integral_mono_ae hA hU hu
  have hbpos : 0 ≤ ∫ z : PairSpace, B z := by
    rw [show (∫ z : PairSpace, B z) = _ from integral_prod _ hK]; exact hF
  have hwcost : (∫ z : PairSpace, W z) ≤ α * ∫ x, s x ^ 4 := by
    rw [show (∫ z : PairSpace, W z) = _ from integral_prod _ hW, ← integral_const_mul]
    change (∫ x, ∫ y, L x * exchangeHole γ x y) ≤ _
    simp_rw [integral_const_mul]
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg _ (h₄.const_mul α) _
    · exact .of_forall fun x => mul_nonneg (mul_nonneg hα.le (hs x))
        (integral_nonneg (exchangeHole_nonneg γ x))
    · exact .of_forall fun x => (mul_le_mul_of_nonneg_left (integral_exchangeHole_le_density γ x)
        (mul_nonneg hα.le (hs x))).trans_eq (hc x)
  have hwSum : Integrable (fun z : PairSpace => W z + W z.swap) := hW.add hWs
  change (∫ z : PairSpace, A z) ≤ ∫ z : PairSpace,
    (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap) - B z at hb
  have hadd : Integrable (fun z : PairSpace => (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap)) :=
    (hwSum.const_mul _).add (hDS.const_mul _)
  rw [integral_sub hadd hK,
    integral_add (hwSum.const_mul _) (hDS.const_mul _), integral_const_mul, integral_const_mul,
    integral_add hW hWs, integral_add hD hS,
    show (∫ z : PairSpace, W z.swap) = ∫ z, W z from integral_prod_swap W,
    show (∫ z : PairSpace, D z.swap) = ∫ z, D z from integral_prod_swap D] at hb
  change (∫ z, D z) = _ at he
  rw [he] at hb
  simp_rw [← scale_four γ]
  change (∫ x, ∫ y, A (x,y)) ≤ _ * ∫ x, s x ^ 4
  rw [← show (∫ z : PairSpace, A z) = _ from integral_prod A hA]
  linarith only [hb, hbpos, hwcost]

/-- Scale-reduced dual bound on the absolute-integrability domain of the exchange duality. -/
theorem m1_all_density_master_bound_of_integrable {N : ℕ} (γ : FiniteRankRDM N)
    {α : ℝ} (hα : 0 < α) (F : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hsym : ∀ a b r, F a b r = F b a r)
    (hscale : ∀ a b r s, 0 < s → F (s*a) (s*b) (r/s) = s * F a b r)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ))
    (hK : Integrable fun z : PairSpace =>
      F (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2)
    (hF : 0 ≤ ∫ x, ∫ y, F (densityScale γ x) (densityScale γ y) ‖x-y‖ * exchangeHole γ x y)
    (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0))
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + F 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u)) :
    exchangeMagnitude γ ≤ (α + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) *
      ∫ x, density γ x ^ (4/3:ℝ) :=
  (mellin_exchange_estimate γ hα F g hsym hscale hρ hK hF hg hgint hred).2

/-- Gaussian certificates give the exchange bound for every RDM with finite density moment. -/
theorem m1_gaussian_mellin_all_density_bound_of_integrable {N M R : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ))
    {α : ℝ} (hα : 0 < α) (p : Fin M → ℝ) (hp : ∀ i, 0 < p i)
    (C : Fin R → Fin M → ℝ) (g : ℝ → ℝ) (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0))
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + gaussMellinGram p C 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u)) :
    exchangeMagnitude γ ≤ (α + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) *
      ∫ x, density γ x ^ (4/3:ℝ) := by
  have hw := densityScale_weightedHole_integrable γ hρ
  apply m1_all_density_master_bound_of_integrable γ hα (gaussMellinGram p C) g
    (gaussMellinGram_symm p C) (gaussMellinGram_scale p C) hρ _
    (gaussMellin_gram_psd_of_integrable γ p hp C hw) hg hgint hred
  simp only [gaussMellinGram, Finset.sum_mul]
  exact integrable_finsetSum _ fun l _ => (mellinRow_exchange γ p (C l) hp (densityScale_measurable γ) (densityScale_nonneg γ) hw).1

private def scalarKnots : Fin 5 → ℝ := ![3/8, 1/2, 13/20, 4/5, 1]
private def scalarWeights : Fin 5 → ℝ := ![36/125, 379/750, 53/300, 11/400, 1/400]

/-- Rational convex polygon used for the scalar certificate, in the variable `αu`. -/
def scalarMellinProfile (x : ℝ) := ∑ i, scalarWeights i * max 0 (scalarKnots i - x)

def scalarMellinMajorant (u : ℝ) := scalarMellinProfile (17/20*u) / u

private def scalarLine (t x : ℝ) := t^3*(1-x*(1+t)) - t^6*(1/2-x*t)

/-- Homogenize the degree-seven residual on an interval of scale ratios. -/
private theorem scalar_interval {l r x y t : ℝ} (hlr : l < r) (ht : t ∈ Set.Icc l r)
    (hc : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      0 ≤ y*(U+V)^7 - (l*U+r*V)^3*(U+V)^3*((1-x)*(U+V)-x*(l*U+r*V)) +
        (l*U+r*V)^6*((U+V)/2-x*(l*U+r*V))) : scalarLine t x ≤ y := by
  specialize hc (r-t) (t-l) (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)
  have he : l*(r-t)+r*(t-l) = (r-l)*t := by ring
  rw [he, show r-t+(t-l) = r-l by ring] at hc
  have hh : 0 ≤ (y-scalarLine t x)*(r-l)^7 := by
    convert hc using 1
    unfold scalarLine
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hh (pow_pos (sub_pos.mpr hlr) _))

local macro "scalar_interval_cert" l:term:max r:term:max : tactic =>
  `(tactic|
    (apply scalar_interval (l := $l) (r := $r) (by norm_num) (by constructor <;> linarith)
     intro U V hU hV
     ring_nf
     positivity))

private theorem scalar_nodes {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    scalarLine t 0 ≤ 1/2 ∧ scalarLine t (3/8) ≤ 1/8 ∧
    scalarLine t (1/2) ≤ 9/250 ∧ scalarLine t (13/20) ≤ 1/200 ∧
    scalarLine t (4/5) ≤ 1/2000 ∧ scalarLine t 1 ≤ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · scalar_interval_cert 0 1
  · scalar_interval_cert 0 1
  · by_cases h : t ≤ 1/2
    · scalar_interval_cert 0 (1/2)
    by_cases h' : t ≤ 3/4
    · scalar_interval_cert (1/2) (3/4)
    · scalar_interval_cert (3/4) 1
  · by_cases h : t ≤ 1/4
    · scalar_interval_cert 0 (1/4)
    by_cases h' : t ≤ 3/8
    · scalar_interval_cert (1/4) (3/8)
    by_cases h'' : t ≤ 1/2
    · scalar_interval_cert (3/8) (1/2)
    · scalar_interval_cert (1/2) 1
  · by_cases h : t ≤ 1/4
    · scalar_interval_cert 0 (1/4)
    by_cases h' : t ≤ 1/2
    · scalar_interval_cert (1/4) (1/2)
    · scalar_interval_cert (1/2) 1
  · scalar_interval_cert 0 1

private theorem scalar_line_segment {t l r m b x : ℝ}
    (hl : scalarLine t l ≤ m*l+b) (hr : scalarLine t r ≤ m*r+b) (hx : l ≤ x) (hx' : x ≤ r) :
    scalarLine t x ≤ m*x+b := by
  let slope := -t^3*(1+t) + t^7 - m
  rcases le_total 0 slope with hp | hn
  · have h := mul_nonneg hp (sub_nonneg.mpr hx')
    dsimp [scalarLine, slope] at *; linarith only [h, hr]
  · have h := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hx)
    dsimp [scalarLine, slope] at *; linarith only [h, hl]

private theorem scalar_profile_lines (x : ℝ) :
    1/2-x ≤ scalarMellinProfile x ∧
    -(89/125)*x+49/125 ≤ scalarMellinProfile x ∧
    -(31/150)*x+209/1500 ≤ scalarMellinProfile x ∧
    -(3/100)*x+49/2000 ≤ scalarMellinProfile x ∧
    -(1/400)*x+1/400 ≤ scalarMellinProfile x ∧ 0 ≤ scalarMellinProfile x := by
  simp [scalarMellinProfile, scalarKnots, scalarWeights, Fin.sum_univ_succ]
  have bounds (a : ℝ) : 0 ≤ max 0 (a-x) ∧ a-x ≤ max 0 (a-x) :=
    ⟨le_max_left .., le_max_right ..⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [bounds (3/8), bounds (1/2), bounds (13/20), bounds (4/5), bounds 1]

/-- Exact two-variable scalar certificate on the whole half-line. -/
theorem scalarMellinMajorant_reduced {t u : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) (hu : 0 < u) :
    2*t^3 * (1/(2*u) - (17/20)/2*(1+t)) ≤
      scalarMellinMajorant u + t^7*scalarMellinMajorant (t*u) := by
  let x := 17/20*u
  have hx : 0 ≤ x := by dsimp [x]; positivity
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := scalar_nodes ht.1.le ht.2
  obtain ⟨L0,L1,L2,L3,L4,L5⟩ := scalar_profile_lines x
  have hL := (scalar_profile_lines (t*x)).1
  suffices hb : t^3*(1-x*(1+t)) ≤ scalarMellinProfile x + t^6*scalarMellinProfile (t*x) by
    unfold scalarMellinMajorant
    rw [show 17/20*(t*u) = t*x by dsimp [x]; ring]
    change _ ≤ scalarMellinProfile x/u + _
    apply (le_of_mul_le_mul_right (a := u) _ hu)
    convert hb using 1 <;> dsimp [x] <;> field_simp [ht.1.ne', hu.ne']
  by_cases hx1 : x ≤ 1
  · suffices h : scalarLine t x ≤ scalarMellinProfile x by
      unfold scalarLine at h
      linarith only [h, mul_le_mul_of_nonneg_left hL (show 0 ≤ t^6 by positivity)]
    by_cases e1 : x ≤ 3/8
    · exact (scalar_line_segment (m := -1) (b := 1/2) (by linarith only [h0])
        (by linarith only [h1]) hx e1).trans (by linarith only [L0])
    by_cases e2 : x ≤ 1/2
    · exact (scalar_line_segment (m := -(89/125)) (b := 49/125) (by linarith only [h1])
        (by linarith only [h2]) (le_of_not_ge e1) e2).trans L1
    by_cases e3 : x ≤ 13/20
    · exact (scalar_line_segment (m := -(31/150)) (b := 209/1500) (by linarith only [h2])
        (by linarith only [h3]) (le_of_not_ge e2) e3).trans L2
    by_cases e4 : x ≤ 4/5
    · exact (scalar_line_segment (m := -(3/100)) (b := 49/2000) (by linarith only [h3])
        (by linarith only [h4]) (le_of_not_ge e3) e4).trans L3
    exact (scalar_line_segment (m := -(1/400)) (b := 1/400) (by linarith only [h4])
      (by linarith only [h5]) (le_of_not_ge e4) hx1).trans L4
  · have htx := (scalar_profile_lines (t*x)).2.2.2.2.2
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.1.le _) (by nlinarith [mul_nonneg hx ht.1.le])).trans
      (add_nonneg L5 (mul_nonneg (by positivity) htx))

private theorem hinge_moment {α t : ℝ} (ha : 0 < α) (ht : 0 ≤ t) :
    IntegrableOn (fun r : ℝ => r * max 0 (t-α*r)) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0:ℝ), r * max 0 (t-α*r) = t^3/(6*α^2) := by
  let S := Set.Ioc 0 (t/α)
  let P (r : ℝ) := t*r - α*r^2
  have hs : MeasurableSet S := measurableSet_Ioc
  have he : Set.EqOn (fun r => r * max 0 (t-α*r)) (S.indicator P) (Set.Ioi 0) := by
    intro r hr
    change r * max 0 (t-α*r) = S.indicator P r
    by_cases h : r ≤ t/α
    · rw [Set.indicator_of_mem (show r ∈ S from ⟨hr,h⟩),
        max_eq_right (show 0 ≤ t-α*r by linarith [(le_div_iff₀ ha).mp h])]
      unfold P; ring
    · rw [Set.indicator_of_notMem (show r ∉ S from fun z => h z.2),
        max_eq_left (show t-α*r ≤ 0 by linarith [(div_lt_iff₀ ha).mp (lt_of_not_ge h)]), mul_zero]
  have hpos : 0 ≤ t/α := div_nonneg ht ha.le
  have hi : IntegrableOn P S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpos).mp
      ((show Continuous P by unfold P; fun_prop).intervalIntegrable ..)
  refine ⟨(hi.integrable_indicator hs).integrableOn.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_indicator hs, Measure.restrict_restrict hs,
    Set.inter_eq_left.mpr (show S ⊆ Set.Ioi 0 from fun _ h => h.1)]
  change ∫ r in Set.Ioc 0 (t/α), P r = _
  rw [← intervalIntegral.integral_of_le hpos]
  unfold P
  have ht₁ : IntervalIntegrable (fun r : ℝ => t*r) volume 0 (t/α) :=
    (show Continuous (fun r : ℝ => t*r) by fun_prop).intervalIntegrable ..
  have ht₂ : IntervalIntegrable (fun r : ℝ => α*r^2) volume 0 (t/α) :=
    (show Continuous (fun r : ℝ => α*r^2) by fun_prop).intervalIntegrable ..
  rw [intervalIntegral.integral_sub ht₁ ht₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  norm_num
  field_simp [ha.ne']
  ring

/-- Integral of the rational polygon, evaluated by integrating its five positive-part terms. -/
theorem scalarMellinMajorant_moment :
    IntegrableOn (fun r : ℝ => r^2 * scalarMellinMajorant r) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0:ℝ), r^2 * scalarMellinMajorant r =
      ∑ i, scalarWeights i * scalarKnots i ^ 3 / (6*(17/20:ℝ)^2) := by
  let f (i : Fin 5) (r : ℝ) := scalarWeights i * (r * max 0 (scalarKnots i-17/20*r))
  have hi (i : Fin 5) := hinge_moment (α := 17/20) (t := scalarKnots i) (by norm_num)
    (by fin_cases i <;> norm_num [scalarKnots])
  have he (r : ℝ) : r^2 * scalarMellinMajorant r = ∑ i, f i r := by
    by_cases h : r = 0
    · simp [h, f]
    rw [scalarMellinMajorant,
      show r^2*(scalarMellinProfile (17/20*r)/r) = r*scalarMellinProfile (17/20*r) by field_simp]
    simp only [scalarMellinProfile, Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  have hf (i) : IntegrableOn (f i) (Set.Ioi 0) := (hi i).1.const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => hf i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hf i]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f, integral_const_mul, (hi i).2]; ring

private theorem scalar_exchange_estimate {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ)) :
    (Integrable fun z : PairSpace => coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2) ∧
    exchangeMagnitude γ ≤ (17/20 + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*scalarMellinMajorant u) *
      ∫ x, density γ x ^ (4/3:ℝ) :=
  mellin_exchange_estimate γ (α := 17/20) (by norm_num) (fun _ _ _ => 0)
    scalarMellinMajorant (by simp) (by simp) hρ (by simp) (by simp)
    (fun u hu => div_nonneg (scalar_profile_lines _).2.2.2.2.2 hu)
    scalarMellinMajorant_moment.1 (by intro t ht u hu; simpa using scalarMellinMajorant_reduced ht hu)

/-- Explicit all-density bound on the finite-moment domain, with coefficient below 1.27. -/
theorem m1_scalar_explicit_all_density_bound_of_integrable {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ)) :
    exchangeMagnitude γ ≤ (1267/1000:ℝ) * ∫ x, density γ x ^ (4/3:ℝ) := by
  have h := (scalar_exchange_estimate γ hρ).2
  rw [scalarMellinMajorant_moment.2] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x => Real.rpow_nonneg (density_nonneg γ x) _)
  norm_num [Fin.sum_univ_succ, scalarWeights, scalarKnots]
  linarith only [Real.pi_lt_d4]

/-- Nonnegative exchange integral, including infinite energies. -/
def extendedExchangeMagnitude {N : ℕ} (γ : FiniteRankRDM N) : ℝ≥0∞ :=
  ∫⁻ z : PairSpace, ENNReal.ofReal (coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2)

/-- Density moment, with its extended-real value for singular orbitals. -/
def extendedDensityMoment {N : ℕ} (γ : FiniteRankRDM N) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (density γ x ^ (4/3:ℝ))

private theorem extended_exchange_bound {N : ℕ} (γ : FiniteRankRDM N) {c : ℝ}
    (hc : 0 < c) (h : Integrable (fun x => density γ x ^ (4/3:ℝ)) →
      exchangeMagnitude γ ≤ c * ∫ x, density γ x ^ (4/3:ℝ)) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal c * extendedDensityMoment γ := by
  let D (x : Space) := density γ x ^ (4/3:ℝ)
  have hd (x) : 0 ≤ D x := Real.rpow_nonneg (density_nonneg γ _) _
  let E (z : PairSpace) := coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  change (∫⁻ z, ENNReal.ofReal (E z)) ≤ ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (D x)
  by_cases hi : Integrable D
  · have hE : Integrable E := (scalar_exchange_estimate γ hi).1
    have hEn (z) : 0 ≤ E z := mul_nonneg (by unfold coulombHalf; positivity) (exchangeHole_nonneg γ _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hd),
      ← ofReal_integral_eq_lintegral_ofReal hE (.of_forall hEn), ← ENNReal.ofReal_mul hc.le,
      show (∫ z, E z) = _ from integral_prod E hE]
    exact ENNReal.ofReal_le_ofReal (h hi)
  · have hm : AEStronglyMeasurable D :=
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
        (density_integrable γ).aestronglyMeasurable
    have ht : (∫⁻ x, ENNReal.ofReal (D x)) = ⊤ :=
      by
      by_contra hfin
      exact hi ((lintegral_ofReal_ne_top_iff_integrable hm (.of_forall hd)).mp hfin)
    simp [ht, (ENNReal.ofReal_pos.mpr hc).ne']

/-- General scale-reduced bound with extended integrals. The signed kernel pairing needs
absolute integrability only when the density moment is finite. -/
theorem m1_all_density_master_bound_ennreal {N : ℕ} (γ : FiniteRankRDM N)
    {α : ℝ} (hα : 0 < α) (F : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hsym : ∀ a b r, F a b r = F b a r)
    (hscale : ∀ a b r s, 0 < s → F (s*a) (s*b) (r/s) = s * F a b r)
    (hK : Integrable (fun x => density γ x ^ (4/3:ℝ)) → Integrable (fun z : PairSpace =>
      F (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2))
    (hF : 0 ≤ ∫ x, ∫ y, F (densityScale γ x) (densityScale γ y) ‖x-y‖ * exchangeHole γ x y)
    (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0))
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + F 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u)) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (α + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) *
      extendedDensityMoment γ := by
  apply extended_exchange_bound γ
  · exact add_pos_of_pos_of_nonneg hα (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
      fun x hx => mul_nonneg (sq_nonneg _) (hg x hx.le)))
  · exact fun hρ => m1_all_density_master_bound_of_integrable γ hα F g hsym hscale hρ (hK hρ)
      hF hg hgint hred

/-- For arbitrary finite rank and arbitrary density, a Gaussian certificate bounds the
nonnegative exchange integral by the nonnegative density moment. -/
theorem m1_gaussian_mellin_all_density_bound_ennreal {N M R : ℕ} (γ : FiniteRankRDM N)
    {α : ℝ} (hα : 0 < α) (p : Fin M → ℝ) (hp : ∀ i, 0 < p i)
    (C : Fin R → Fin M → ℝ) (g : ℝ → ℝ) (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0))
    (hred : ∀ θ ∈ Set.Ioc (0:ℝ) 1, ∀ u > 0,
      2*θ^3*(1/(2*u) + gaussMellinGram p C 1 θ u - α/2*(1+θ)) ≤ g u + θ^7*g (θ*u)) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (α + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) *
      extendedDensityMoment γ := by
  apply extended_exchange_bound γ
  · exact add_pos_of_pos_of_nonneg hα (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
      fun x hx => mul_nonneg (sq_nonneg _) (hg x hx.le)))
  · exact fun hρ => m1_gaussian_mellin_all_density_bound_of_integrable γ hρ hα p hp C g hg hgint hred

/-- The explicit scalar inequality, valid also when the density moment is infinite. -/
theorem m1_scalar_explicit_all_density_bound_ennreal {N : ℕ} (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (1267/1000:ℝ) * extendedDensityMoment γ :=
  extended_exchange_bound γ (by norm_num) (m1_scalar_explicit_all_density_bound_of_integrable γ)

end PerdewSunSchurPSD
