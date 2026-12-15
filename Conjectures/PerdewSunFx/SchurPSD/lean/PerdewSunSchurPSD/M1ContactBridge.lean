import PerdewSunSchurPSD.M1MellinAPI

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
namespace PerdewSunSchurPSD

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

private theorem gauss_int (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun k : Space => (‖k‖^2)^m * Real.exp (-b*‖k‖^2)) := by
  apply (integrable_fun_norm_addHaar volume (f := fun r => (r^2)^m * Real.exp (-b*r^2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := ((2+2*m:ℕ):ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _))
  simpa only [Space, smul_eq_mul, Real.rpow_natCast, finrank_euclideanSpace_fin, Nat.reduceSub,
    ← mul_assoc, ← pow_mul, ← pow_add] using h

private def gaussMoment (d : ℕ) (b r : ℝ) :=
  (Real.pi/b)^(3/2:ℝ) * (b⁻¹)^d * hermiteLaguerre d (r^2/(4*b)) * Real.exp (-(r^2/(4*b)))

-- Differentiating the Gaussian in its precision raises the radial order by one.
private theorem laguerre_step (d : ℕ) (hd : d < 4) (z : ℝ) :
    ∃ v : ℝ, HasDerivAt (hermiteLaguerre d) v z ∧
      hermiteLaguerre (d+1) z = (3/2+(d:ℝ)-z)*hermiteLaguerre d z + z*v := by
  have h := hasDerivAt_id' z
  interval_cases d
  · exact ⟨0, hasDerivAt_const _ _, by norm_num [hermiteLaguerre]⟩
  · exact ⟨_, (hasDerivAt_const z (3/2:ℝ)).sub h, by norm_num [hermiteLaguerre]; ring⟩
  · exact ⟨_, ((hasDerivAt_const z (15/4:ℝ)).sub (h.const_mul 5)).add (h.pow 2),
      by norm_num [hermiteLaguerre]; ring⟩
  · exact ⟨_, (((hasDerivAt_const z (105/8:ℝ)).sub (h.const_mul (105/4))).add
      ((h.pow 2).const_mul (21/2))).sub (h.pow 3), by norm_num [hermiteLaguerre]; ring⟩

private theorem gaussMoment_deriv (d : ℕ) (hd : d < 4) (r b : ℝ) (hb : 0 < b) :
    HasDerivAt (fun t => gaussMoment d t r) (-gaussMoment (d+1) b r) b := by
  obtain ⟨v,hv,he⟩ := laguerre_step d hd (r^2/(4*b))
  have hz := (hasDerivAt_const b (r^2)).div ((hasDerivAt_id' b).const_mul 4)
    (show 4*b ≠ 0 by positivity)
  have hp := ((hasDerivAt_const b Real.pi).div (hasDerivAt_id' b) hb.ne').rpow_const
    (p := (3/2:ℝ)) (Or.inr (by norm_num))
  have hi := ((hasDerivAt_id' b).inv hb.ne').pow d
  convert! (((hp.mul hi).mul (hv.comp b hz)).mul hz.neg.exp) using 1
  rw [gaussMoment, he, pow_succ]
  simp only [Function.comp_apply, Pi.neg_apply, Pi.inv_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
  rw [Real.rpow_sub_one (show Real.pi/b ≠ 0 by positivity)]
  by_cases h : d = 0
  · subst d
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    field_simp
    ring
  · rw [show (b⁻¹)^(d-1) = (b⁻¹)^d * b by
      conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
      field_simp]
    field_simp
    ring

private theorem gaussian_moment_cos (w : Space) (d : ℕ) (hd : d ≤ 4)
    {b : ℝ} (hb : 0 < b) :
    ∫ k : Space, (‖k‖^2)^d * Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫ =
      gaussMoment d b ‖w‖ := by
  induction d generalizing b with
  | zero => simpa [gaussMoment, hermiteLaguerre, neg_div] using gaussian_cos_integral w hb
  | succ d ih =>
    let f (t : ℝ) (k : Space) := (‖k‖^2)^d * Real.exp (-t*‖k‖^2) * Real.cos ⟪w,k⟫
    let df (t : ℝ) (k : Space) := -((‖k‖^2)^(d+1) * Real.exp (-t*‖k‖^2) * Real.cos ⟪w,k⟫)
    have hf : Integrable (f b) := (gauss_int d hb).mul_bdd
      (show Continuous (fun k : Space => Real.cos ⟪w,k⟫) by fun_prop).aestronglyMeasurable
      (.of_forall fun _ => show ‖Real.cos _‖ ≤ (1:ℝ) from Real.abs_cos_le_one _)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
      (bound := fun k : Space => (‖k‖^2)^(d+1)*Real.exp (-(b/2)*‖k‖^2))
      (Ioi_mem_nhds (show b/2 < b by linarith))
      (.of_forall fun t => (show Continuous (f t) by dsimp [f]; fun_prop).aestronglyMeasurable)
      hf (show Continuous (df b) by dsimp [df]; fun_prop).aestronglyMeasurable
      (.of_forall fun k t (ht : b/2 < t) => by
        dsimp [df]
        rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ (‖k‖^2)^(d+1)*Real.exp (-t*‖k‖^2) by positivity)]
        refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
        gcongr)
      (gauss_int (d+1) (half_pos hb))
      (.of_forall fun k t _ => by
        convert! ((((hasDerivAt_id' t).neg.mul_const (‖k‖^2)).exp.const_mul ((‖k‖^2)^d)).mul_const
          (Real.cos ⟪w,k⟫)) using 1
        simp only [df, Pi.neg_apply, pow_succ]
        ring)
    have h' := (gaussMoment_deriv d hd ‖w‖ b hb).congr_of_eventuallyEq
      (f₁ := fun t => ∫ k, f t k)
      (eventually_of_mem (Ioi_mem_nhds hb) fun _ ht => ih (by omega) ht)
    have he := h.2.unique h'
    dsimp only [df] at he
    rw [integral_neg] at he
    exact neg_injective he

private def spectralMass : ℝ := (2*Real.pi)^3

private theorem mass_pos : 0 < spectralMass := by unfold spectralMass; positivity

private def heat (b r : ℝ) := (Real.pi/b)^(3/2:ℝ) * Real.exp (-r^2/(4*b)) / spectralMass

private theorem heat_mass {b : ℝ} (hb : 0 < b) :
    (∫ x : Space, heat b ‖x‖) = 1 := by
  have he (x : Space) : heat b ‖x‖ =
      (Real.pi/b)^(3/2:ℝ) * Real.exp (-(1/(4*b))*‖x‖^2) / spectralMass := by
    unfold heat
    rw [show -(1/(4*b))*‖x‖^2 = -‖x‖^2/(4*b) by ring]
  simp_rw [he]
  rw [integral_div, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [Space, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  rw [← Real.mul_rpow (by positivity) (by positivity), show Real.pi/b * (Real.pi/(1/(4*b))) =
    (2*Real.pi)^2 by field_simp; ring, ← Real.rpow_natCast (2*Real.pi) 2,
    ← Real.rpow_mul (by positivity)]
  norm_num [spectralMass, Real.pi_ne_zero]

private def hFeature (p : ℝ) (m : ℕ) (k : Space) :=
  (1/(4*p))^m * ((‖k‖^2)^m * Real.exp (-(1/(4*p))*‖k‖^2))

private def invCos (f : Space → ℝ) (w : Space) :=
  (∫ k, f k * Real.cos ⟪w,k⟫) / spectralMass

private theorem hFeature_int {p : ℝ} (hp : 0 < p) (m : ℕ) : Integrable (hFeature p m) :=
  (gauss_int m (show 0 < 1/(4*p) by positivity)).const_mul _

/-- Inverse Fourier transform with the certificate normalization and Lebesgue frequency measure. -/
theorem hermite_fourier {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 4) (w : Space) :
    (∫ k : Space, ((‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p)))) * Real.cos ⟪w,k⟫) /
      (2*Real.pi)^3 = hermiteSingle p m ‖w‖ := by
  have e (k : Space) : (‖k‖^2/(4*p))^m * Real.exp (-(‖k‖^2/(4*p))) * Real.cos ⟪w,k⟫ =
      (1/(4*p))^m * ((‖k‖^2)^m * Real.exp (-(1/(4*p))*‖k‖^2) * Real.cos ⟪w,k⟫) := by
    rw [show ‖k‖^2/(4*p) = (1/(4*p))*‖k‖^2 by ring, mul_pow, neg_mul]
    ring
  simp_rw [e]
  rw [integral_const_mul, gaussian_moment_cos w m hm (by positivity), gaussMoment,
    show ‖w‖^2/(4*(1/(4*p))) = p*‖w‖^2 by field_simp,
    show Real.pi/(1/(4*p)) = (2*Real.pi)^2 * (p/Real.pi) by field_simp; ring,
    Real.mul_rpow (by positivity) (by positivity)]
  have h : ((2*Real.pi)^2)^(3/2:ℝ) = (2*Real.pi)^3 := by
    rw [← Real.rpow_natCast (2*Real.pi) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h, hermiteSingle, inv_pow]
  field_simp

private theorem hFeature_ft {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 4) (w : Space) :
    invCos (hFeature p m) w = hermiteSingle p m ‖w‖ := by
  rw [← hermite_fourier hp m hm]
  unfold invCos spectralMass
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  dsimp only [hFeature]
  rw [show ‖k‖^2/(4*p) = 1/(4*p)*‖k‖^2 by ring, mul_pow, neg_mul, mul_assoc]
  ring

private theorem hFeature_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ) (k : Space) :
    hFeature p m k * hFeature q n k =
      ((q/(p+q))^m * (p/(p+q))^n) * hFeature (p*q/(p+q)) (m+n) k := by
  have e (v : ℝ) (d : ℕ) : hFeature v d k =
      (1/(4*v)*‖k‖^2)^d * Real.exp (-(1/(4*v))*‖k‖^2) := by
    rw [hFeature, mul_pow, mul_assoc]
  rw [e, e, e, mul_mul_mul_comm, ← Real.exp_add, pow_add, ← mul_assoc,
    mul_mul_mul_comm ((_/_)^m) ((_/_)^n), ← mul_pow, ← mul_pow]
  congr 2
  all_goals try congr 1
  all_goals field_simp
  all_goals ring

-- The involution x ↦ a/(cx) exchanges the two terms in the Jacobian of cx−a/x.
private theorem reciprocal_gauss {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (∫ x in Ioi (0:ℝ), Real.exp (-((c*x-a/x)^2))) = Real.sqrt Real.pi / (2*c) := by
  let f (x : ℝ) := c*x-a/x
  let g (x : ℝ) := Real.exp (-(f x)^2)
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (c+a/x^2) (Ioi 0) x := by
    have hx' : 0 < x := hx
    apply HasDerivAt.hasDerivWithinAt
    convert! ((hasDerivAt_id' x).const_mul c).sub
      ((hasDerivAt_const x a).div (hasDerivAt_id' x) hx'.ne') using 1
    ring
  have hinj : InjOn f (Ioi 0) := by
    refine StrictMonoOn.injOn fun x hx y _ hxy => ?_
    unfold f
    linarith [mul_lt_mul_of_pos_left hxy hc,
      div_le_div_of_nonneg_left ha.le (show 0 < x from hx) hxy.le]
  have himage : f '' (Ioi 0) = univ := by
    refine eq_univ_of_forall fun y => ?_
    let D := Real.sqrt (y^2+4*a*c)
    have hD : D^2 = y^2+4*a*c := Real.sq_sqrt (by positivity)
    have hpos : 0 < y+D := by
      have hd0 : 0 ≤ D := Real.sqrt_nonneg _
      nlinarith [mul_pos ha hc]
    refine ⟨(y+D)/(2*c), div_pos hpos (mul_pos two_pos hc), ?_⟩
    unfold f
    field_simp
    nlinarith [congrArg (· * c) hD]
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj
    (fun y => Real.exp (-y^2))
  rw [himage, setIntegral_univ, show (∫ y : ℝ, Real.exp (-y^2)) = Real.sqrt Real.pi by
    simpa using integral_gaussian 1] at h
  have hw : (∫ x in Ioi (0:ℝ), (c+a/x^2)*g x) = Real.sqrt Real.pi := by
    refine Eq.trans (integral_congr_ae ?_) h.symm
    filter_upwards with x
    exact (congrArg (· * g x) (abs_of_nonneg (show 0 ≤ c+a/x^2 by positivity))).symm
  have hi : IntegrableOn (fun x => (c+a/x^2)*g x) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hw.trans_ne (by positivity))
  have hg : IntegrableOn (fun x => c*g x) (Ioi 0) := by
    refine hi.mono' (by unfold g f; fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ c*g x from mul_nonneg hc.le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  have hj : IntegrableOn (fun x => a/x^2*g x) (Ioi 0) := by
    exact (hi.sub hg).congr (.of_forall fun x => by dsimp; ring)
  let T (x : ℝ) := a/c/x
  have ht (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt T (-(a/c)/x^2) (Ioi 0) x := by
    apply HasDerivAt.hasDerivWithinAt
    convert! (hasDerivAt_const x (a/c)).div (hasDerivAt_id' x) (ne_of_gt hx) using 1
    ring
  have hinv (x : ℝ) : T (T x) = x := by unfold T; field_simp
  have hiT : T '' (Ioi 0) = Ioi 0 := by
    refine subset_antisymm (image_subset_iff.mpr fun x hx => div_pos (div_pos ha hc) hx)
      (fun y hy => ⟨T y, div_pos (div_pos ha hc) hy, hinv _⟩)
  have hj' := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi ht
    (show InjOn T (Ioi 0) from (show Function.LeftInverse T T from hinv).injective.injOn)
    (fun x => c*g x)
  rw [hiT] at hj'
  have he : (∫ x in Ioi (0:ℝ), c*g x) = ∫ x in Ioi (0:ℝ), a/x^2*g x := by
    refine hj'.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    have hx' : 0 < x := hx
    have eq : f (T x) = -f x := by unfold f T; field_simp; ring
    simp only [g, eq, neg_sq, smul_eq_mul, abs_div, abs_neg,
      abs_of_pos (div_pos ha hc), abs_of_nonneg (sq_nonneg x)]
    field_simp
  simp_rw [add_mul] at hw
  rw [integral_add hg hj, ← he, integral_const_mul] at hw
  change (∫ x in Ioi (0:ℝ), g x) = _
  apply (eq_div_iff (by positivity : 2*c ≠ 0)).mpr
  linarith

private def heatResolvent (a r s : ℝ) := Real.exp (-(a^2)*s) * heat s r

-- Substitute s = x⁻² to evaluate the heat resolvent away from the diagonal.
private theorem heat_resolvent {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ s in Ioi (0:ℝ), heatResolvent a r s) =
      Real.exp (-a*r) / (4*Real.pi*r) := by
  let K := 2 * Real.pi^(3/2:ℝ) * Real.exp (-a*r) / spectralMass
  rw [← integral_comp_rpow_Ioi (heatResolvent a r) (by norm_num : (-2:ℝ) ≠ 0)]
  calc
    _ = ∫ x in Ioi (0:ℝ), K * Real.exp (-((r/2*x-a/x)^2)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
      have hx' : 0 < x := hx
      have ep : (Real.pi / (x^2)⁻¹)^(3/2:ℝ) = Real.pi^(3/2:ℝ)*x^3 := by
        rw [div_inv_eq_mul, Real.mul_rpow Real.pi_pos.le (sq_nonneg _),
          ← Real.rpow_natCast x 2, ← Real.rpow_mul hx'.le]
        norm_num
      have e : Real.exp (-(a^2)*(x^2)⁻¹) * Real.exp (-r^2/(4*(x^2)⁻¹)) =
          Real.exp (-a*r) * Real.exp (-((r/2*x-a/x)^2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring
      rw [show (-2:ℝ)-1 = -3 by norm_num, Real.rpow_neg hx'.le, Real.rpow_neg hx'.le,
        Real.rpow_two, show x^(3:ℝ) = x^3 from Real.rpow_ofNat _ _, smul_eq_mul,
        heatResolvent, heat, ep]
      unfold K
      rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      field_simp
      field_simp at e
      rw [mul_comm a 2, mul_comm (x^2) (2^2)] at e
      linear_combination spectralMass⁻¹ * e
    _ = _ := by
      rw [integral_const_mul, reciprocal_gauss ha (half_pos hr)]
      have he : Real.pi^(3/2:ℝ) * Real.sqrt Real.pi = Real.pi^2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
        norm_num
      unfold K spectralMass
      field_simp
      linear_combination 4 * he

private def yFeature (a : ℝ) (k : Space) := a^2/(a^2+‖k‖^2)
private def damp (ε : ℝ) (k : Space) := Real.exp (-ε*‖k‖^2)
private def dampFT (ε : ℝ) (f : Space → ℝ) (w : Space) :=
  invCos (fun k => damp ε k * f k) w

private theorem damp_int {ε : ℝ} (he : 0 < ε) : Integrable (damp ε) := by
  unfold damp
  simpa only [pow_zero, one_mul] using gauss_int 0 he

private theorem damp_le {ε : ℝ} (he : 0 ≤ ε) (k : Space) : damp ε k ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (sq_nonneg _))

-- Shifting the Laplace parameter puts the entire regularization in the lower limit.
private theorem damp_y {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (w : Space) :
    dampFT ε (yFeature a) w = a^2*Real.exp (a^2*ε) *
      ∫ t in Ioi ε, heatResolvent a ‖w‖ t := by
  let f (k : Space) (t : ℝ) := Real.exp (-(a^2)*t) * (damp t k * Real.cos ⟪w,k⟫)
  let C := a^2 * Real.exp (a^2*ε)
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi ε))) := by
    apply ((damp_int he).mul_prod (integrableOn_exp_mul_Ioi
      (by exact neg_neg_of_pos (sq_pos_of_pos ha) : -(a^2) < 0) ε)).mono'
    · unfold Function.uncurry f damp
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_Ioi (a := ε)))] with z hz
    have hle : ε < z.2 := hz
    simp only [Function.uncurry, f, damp, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_comm (Real.exp (-(a^2)*z.2))]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
    gcongr
  have hk (k : Space) : damp ε k * yFeature a k * Real.cos ⟪w,k⟫ =
      C * ∫ t in Ioi ε, f k t := by
    have hf (t : ℝ) : f k t = Real.exp (-(a^2+‖k‖^2)*t)*Real.cos ⟪w,k⟫ := by
      unfold f damp
      rw [← mul_assoc, ← Real.exp_add, show -(a^2)*t + -t*‖k‖^2 = -(a^2+‖k‖^2)*t by ring]
    simp_rw [hf, integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos
      (show 0 < a^2+‖k‖^2 by positivity))]
    have e : Real.exp (-ε*‖k‖^2) = Real.exp (a^2*ε) * Real.exp (-(a^2+‖k‖^2)*ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold damp yFeature C
    rw [e, neg_div_neg_eq]
    ring
  have ht : ∀ᵐ t ∂volume.restrict (Ioi ε),
      (∫ k, f k t) / spectralMass = heatResolvent a ‖w‖ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold f damp heatResolvent heat
    rw [integral_const_mul, gaussian_cos_integral w (he.trans ht), mul_div_assoc]
  unfold dampFT invCos
  simp_rw [hk]
  rw [integral_const_mul, integral_integral_swap hi, mul_div_assoc, ← integral_div]
  exact congrArg (C * ·) (integral_congr_ae ht)

private theorem res_int {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (heatResolvent a r) (Ioi 0) :=
  Integrable.of_integral_ne_zero ((heat_resolvent ha hr).trans_ne (by positivity))

private theorem res_nn (a r : ℝ) : 0 ≤ᵐ[volume.restrict (Ioi 0)] heatResolvent a r := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  change 0 ≤ heatResolvent a r t
  unfold heatResolvent heat spectralMass
  positivity

private theorem res_lim {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun ε => ∫ t in Ioi ε, heatResolvent a r t) (𝓝[>] (0:ℝ))
      (𝓝 (Real.exp (-a*r) / (4*Real.pi*r))) := by
  rw [← heat_resolvent ha hr]
  let f := heatResolvent a r
  let F (ε : ℝ) := (Ioi ε).indicator f
  have hi : Integrable f (volume.restrict (Ioi 0)) := res_int ha hr
  have h := tendsto_integral_filter_of_dominated_convergence (F := F) (f := f)
    (l := 𝓝[>] (0:ℝ)) (fun t => ‖f t‖)
    (.of_forall fun ε => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun ε => .of_forall fun t => norm_indicator_le_norm_self _ _)
    hi.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tendsto_const_nhds.congr' ((eventually_lt_nhds (show 0 < t from ht)).filter_mono
        nhdsWithin_le_nhds |>.mono fun ε hε => (indicator_of_mem (show t ∈ Ioi ε from hε) f).symm))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hε.le)]

theorem yukawa_fourier_damped_limit {a : ℝ} (ha : 0 < a) (w : Space) (hw : 0 < ‖w‖) :
    Tendsto (fun ε : ℝ =>
      (∫ k : Space, Real.exp (-ε*‖k‖^2) * (a^2/(a^2+‖k‖^2)) * Real.cos ⟪w,k⟫) /
        (2*Real.pi)^3) (𝓝[>] 0) (𝓝 (yukawaSingle a ‖w‖)) := by
  have hc : Tendsto (fun ε : ℝ => a^2*Real.exp (a^2*ε)) (𝓝[>] 0) (𝓝 (a^2)) := by
    simpa using (show Continuous (fun ε : ℝ => a^2*Real.exp (a^2*ε)) by fun_prop).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
  rw [show yukawaSingle a ‖w‖ = a^2 * (Real.exp (-a*‖w‖)/(4*Real.pi*‖w‖)) by
    unfold yukawaSingle; ring]
  exact (hc.mul (res_lim ha hw)).congr' (eventually_mem_nhdsWithin.mono fun _ h => (damp_y ha h w).symm)

private theorem yFeature_le (a : ℝ) (k : Space) : ‖yFeature a k‖ ≤ 1 := by
  unfold yFeature
  rw [Real.norm_of_nonneg (by positivity)]
  rcases (show 0 ≤ a^2+‖k‖^2 by positivity).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · exact (div_le_one h).mpr (le_add_of_nonneg_right (sq_nonneg _))

-- This integrable bound is uniform across coincident rates.
private def yMajor (A : ℝ) (k : Space) := (1+A^2)^2 * ((1+‖k‖^2)^2)⁻¹

private theorem yMajor_int (A : ℝ) : Integrable (yMajor A) := by
  have hi : Integrable (fun k : Space => (1+‖k‖^2)^(-(4:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [Space])
  rw [show -(4:ℝ)/2 = -2 by norm_num] at hi
  simp_rw [fun k : Space => Real.rpow_neg (show 0 ≤ 1+‖k‖^2 by positivity) (2:ℝ),
    Real.rpow_two] at hi
  exact hi.const_mul _

private theorem yMajor_bound {a b A : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ A) (hb' : b ≤ A) (k : Space) :
    ‖yFeature a k * yFeature b k‖ ≤ yMajor A k := by
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ A) : ‖yFeature t k‖ ≤ (1+A^2)/(1+‖k‖^2) := by
    unfold yFeature
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht' 2) (sq_nonneg ‖k‖),
      mul_nonneg (sq_nonneg A) (sq_nonneg t)]
  rw [norm_mul, yMajor, ← div_eq_mul_inv, ← div_pow, sq ((1+A^2)/(1+‖k‖^2))]
  exact mul_le_mul (h a ha ha') (h b hb hb') (norm_nonneg _) (by positivity)

private theorem invCos_limit {f : Space → ℝ} (hf : Integrable f) (w : Space) :
    Tendsto (fun ε => dampFT ε f w) (𝓝[>] 0) (𝓝 (invCos f w)) := by
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun k => ‖f k‖) _ _ hf.norm
  · filter_upwards with k
    simpa [damp] using
      (show Continuous (fun ε : ℝ => damp ε k * f k * Real.cos ⟪w,k⟫) by
        unfold damp; fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  · exact .of_forall fun ε => ((show Continuous (damp ε) by unfold damp; fun_prop
      ).aestronglyMeasurable.mul hf.aestronglyMeasurable).mul (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with k
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (show 0 ≤ damp ε k from (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (damp_le hε.le k))

private theorem yPair_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable fun k => yFeature a k * yFeature b k :=
  (yMajor_int (max a b)).mono' (by unfold yFeature; fun_prop)
    (.of_forall (yMajor_bound ha hb (le_max_left _ _) (le_max_right _ _)))

private theorem damp_y_int {ε : ℝ} (he : 0 < ε) (a : ℝ) (w : Space) :
    Integrable fun k => damp ε k * yFeature a k * Real.cos ⟪w,k⟫ :=
  ((damp_int he).mul_bdd (show Measurable (yFeature a) by unfold yFeature; fun_prop
    ).aestronglyMeasurable (.of_forall (yFeature_le a))).mul_bdd
      (by fun_prop) (.of_forall fun k => show ‖Real.cos ⟪w,k⟫‖ ≤ 1 from Real.abs_cos_le_one _)

private theorem yPair_ft_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (w : Space)
    (hw : 0 < ‖w‖) :
    invCos (fun k => yFeature a k * yFeature b k) w = yukawaPair a b ‖w‖ := by
  have hb := ha.trans hab
  have hne : 0 < b^2-a^2 := sub_pos.mpr (by gcongr)
  let F (ε t : ℝ) := dampFT ε (yFeature t) w
  have he (ε : ℝ) (hε : 0 < ε) :
      (F ε a * b^2 - F ε b * a^2)/(b^2-a^2) =
        dampFT ε (fun k => yFeature a k * yFeature b k) w := by
    unfold F dampFT invCos
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_right_comm,
      ← integral_mul_const, ← integral_mul_const,
      ← integral_sub ((damp_y_int hε a w).mul_const _) ((damp_y_int hε b w).mul_const _),
      ← integral_div]
    congr 1
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only [yFeature]
    field_simp
    ring
  have ha' : Tendsto (fun ε => F ε a) (𝓝[>] 0) (𝓝 (yukawaSingle a ‖w‖)) :=
    yukawa_fourier_damped_limit ha w hw
  have hb' : Tendsto (fun ε => F ε b) (𝓝[>] 0) (𝓝 (yukawaSingle b ‖w‖)) :=
    yukawa_fourier_damped_limit hb w hw
  have ht := (((ha'.mul_const (b^2)).sub (hb'.mul_const (a^2))).div_const (b^2-a^2)).congr'
    (eventually_mem_nhdsWithin.mono fun ε hε => he ε hε)
  rw [tendsto_nhds_unique (invCos_limit (yPair_int ha hb) w) ht]
  have hd := sub_pos.mpr hab
  unfold yukawaPair yukawaSingle
  rw [min_eq_left hab.le, abs_of_pos hd, yukawaPhi_of_ne_zero (mul_pos hd hw).ne',
    show Real.exp (-b*‖w‖) = Real.exp (-a*‖w‖)*Real.exp (-((b-a)*‖w‖)) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp
  ring

theorem yukawaPhi_continuous : Continuous yukawaPhi := by
  unfold yukawaPhi
  fun_prop

private theorem yPair_ft_diag {a : ℝ} (ha : 0 < a) (w : Space) (hw : 0 < ‖w‖) :
    invCos (fun k => yFeature a k * yFeature a k) w = yukawaPair a a ‖w‖ := by
  let F (b : ℝ) (k : Space) := yFeature a k * yFeature b k * Real.cos ⟪w,k⟫
  have ht : Tendsto (fun b => ∫ k, F b k) (𝓝[>] a) (𝓝 (∫ k, F a k)) := by
    apply tendsto_integral_filter_of_dominated_convergence (yMajor (a+1)) _ _ (yMajor_int _)
    · filter_upwards with k
      have h : ContinuousAt (fun b => F b k) a := by
        unfold F yFeature
        fun_prop (disch := positivity)
      exact h.continuousWithinAt
    · exact .of_forall fun b => by unfold F yFeature; fun_prop
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show a < a+1 by linarith))] with b hb hb'
      filter_upwards with k
      unfold F
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
        (yMajor_bound ha (ha.trans hb) (by linarith) hb'.le _)
  have hc : ContinuousAt (fun b => yukawaPair a b ‖w‖) a := by
    have h := yukawaPhi_continuous
    unfold yukawaPair
    fun_prop (disch := positivity)
  exact tendsto_nhds_unique (ht.div_const spectralMass)
    (hc.continuousWithinAt.tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun b hb => (yPair_ft_lt ha hb w hw).symm))

/-- The equal-rate value follows by dominated convergence in the second rate. -/
theorem yukawa_pair_fourier {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : Space)
    (hw : 0 < ‖w‖) :
    (∫ k : Space, (a^2/(a^2+‖k‖^2) * (b^2/(b^2+‖k‖^2))) * Real.cos ⟪w,k⟫) /
      (2*Real.pi)^3 = yukawaPair a b ‖w‖ := by
  change invCos (fun k => yFeature a k * yFeature b k) w = _
  rcases lt_trichotomy a b with h | rfl | h
  · exact yPair_ft_lt ha h w hw
  · exact yPair_ft_diag ha w hw
  · simp_rw [mul_comm (yFeature a _) (yFeature b _)]
    rw [yPair_ft_lt hb h w hw]
    unfold yukawaPair
    rw [mul_comm (b^2), add_comm b a, min_comm, abs_sub_comm]

private theorem hFeature_nn {p : ℝ} (hp : 0 < p) (m : ℕ) (k : Space) :
    0 ≤ hFeature p m k := by unfold hFeature; positivity

private theorem hFeature_bound {p : ℝ} (hp : 0 < p) (m : ℕ) (k : Space) :
    ‖hFeature p m k‖ ≤ (m.factorial : ℝ) := by
  let t := 1/(4*p)*‖k‖^2
  have ht : 0 ≤ t := by unfold t; positivity
  have hm : 0 < (m.factorial : ℝ) := by positivity
  rw [Real.norm_of_nonneg (hFeature_nn hp m k), hFeature, ← mul_assoc, ← mul_pow, neg_mul,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (m.factorial : ℝ)]
  exact (div_le_iff₀ hm).mp (Real.pow_div_factorial_le_exp t ht m)

private theorem hFeature_mass {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 4) :
    (∫ k, hFeature p m k) / spectralMass = (p/Real.pi)^(3/2:ℝ) * hermiteLaguerre m 0 := by
  simpa [invCos, hermiteSingle] using hFeature_ft hp m hm 0

private theorem hPair_ft {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (m n : ℕ)
    (hmn : m+n ≤ 4) (w : Space) :
    invCos (fun k => hFeature p m k * hFeature q n k) w = hermitePair p q m n ‖w‖ := by
  simp_rw [invCos, hFeature_pair hp hq, mul_assoc (((q/(p+q))^m)*_), integral_const_mul,
    mul_div_assoc ((q/(p+q))^m * (p/(p+q))^n)]
  exact congrArg (fun x => (q/(p+q))^m * (p/(p+q))^n * x)
    (hFeature_ft (by positivity : 0 < p*q/(p+q)) _ hmn w)

-- The second conjunct is uniform in the endpoint scales and in 0 < ε ≤ 1.
private def FtLimit (n : ℝ) (f : ℝ → ℝ → Space → ℝ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → ∀ w : Space, 0 < ‖w‖ →
    Tendsto (fun ε => dampFT ε (f a b) w) (𝓝[>] 0) (𝓝 (K a b ‖w‖))) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → 0 < b → a ≤ n → b ≤ n →
    ∀ w : Space, 0 < ‖w‖ → ∀ ε ∈ Ioc (0:ℝ) 1, ‖dampFT ε (f a b) w‖ ≤ C*(1+‖w‖⁻¹)

private theorem ft_swap {n : ℝ} {f : ℝ → ℝ → Space → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (h : FtLimit n f K) : FtLimit n (fun a b => f b a) (fun a b => K b a) := by
  obtain ⟨hl,C,hC,hb⟩ := h
  exact ⟨fun a b ha hb' => hl b a hb' ha, C,hC,
    fun a b ha hb' ha' hb'' => hb b a hb' ha hb'' ha'⟩

private theorem damp_bound {f : Space → ℝ} {ε : ℝ} (he : 0 < ε) (w : Space)
    (hi : Integrable f) :
    ‖dampFT ε f w‖ ≤ (∫ k, ‖f k‖) / spectralMass := by
  unfold dampFT invCos
  rw [norm_div, Real.norm_of_nonneg mass_pos.le]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) mass_pos.le
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi.norm
  filter_upwards with k
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (show 0 ≤ damp ε k from (Real.exp_pos _).le)]
  exact (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.abs_cos_le_one _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (damp_le he.le k))

private theorem ft_integrable {n : ℝ} {f : ℝ → ℝ → Space → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ a b, 0 < a → 0 < b → Integrable (f a b) ∧
      ∀ w : Space, 0 < ‖w‖ → invCos (f a b) w = K a b ‖w‖)
    (C : ℝ) (hC : ∀ a b, 0 < a → 0 < b → a ≤ n → b ≤ n →
      (∫ k, ‖f a b k‖) / spectralMass ≤ C) : FtLimit n f K := by
  refine ⟨fun a b ha hb w hw => ?_, |C|, abs_nonneg _, fun a b ha hb ha' hb' w _ ε hε => ?_⟩
  · rw [← (h a b ha hb).2 w hw]
    exact invCos_limit (h a b ha hb).1 w
  · exact (damp_bound hε.1 w (h a b ha hb).1).trans ((hC a b ha hb ha' hb').trans
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp))))

private theorem h_mass_bound {p n : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 4)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ n) :
    (∫ k, ‖hFeature (p*a^2) m k‖) / spectralMass ≤
      (p*n^2/Real.pi)^(3/2:ℝ) * |hermiteLaguerre m 0| := by
  have hp' := mul_pos hp (sq_pos_of_pos ha)
  simp_rw [fun k => Real.norm_of_nonneg (hFeature_nn hp' m k)]
  rw [hFeature_mass hp' m hm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _))

private theorem h_single_limit (n : ℝ) {p : ℝ} (hp : 0 < p) (m : ℕ) (hm : m ≤ 4) :
    FtLimit n (fun a _ => hFeature (p*a^2) m) (fun a _ => hermiteSingle (p*a^2) m) :=
  ft_integrable (fun _ _ ha _ => ⟨hFeature_int (by positivity) m,
    fun w _ => hFeature_ft (by positivity) _ hm w⟩) _
      (fun _ _ ha _ ha' _ => h_mass_bound hp m hm ha ha')

private theorem h_pair_limit (n : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m l : ℕ) (hm : m+l ≤ 4) :
    FtLimit n (fun a b k => hFeature (p*a^2) m k * hFeature (q*b^2) l k)
      (fun a b => hermitePair (p*a^2) (q*b^2) m l) := by
  refine ft_integrable (fun a b ha hb => ⟨(hFeature_int (by positivity) m).mul_bdd
    (by unfold hFeature; fun_prop) (.of_forall (hFeature_bound (by positivity) l)),
    fun w _ => hPair_ft (by positivity) (by positivity) _ _ hm w⟩)
    ((p*n^2/Real.pi)^(3/2:ℝ) * |hermiteLaguerre m 0| * l.factorial) ?_
  intro a b ha hb ha' _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h_mass_bound hp m (by omega) ha ha')
    (Nat.cast_nonneg l.factorial))
  rw [div_mul_eq_mul_div, ← integral_mul_const]
  apply div_le_div_of_nonneg_right _ mass_pos.le
  apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((hFeature_int (by positivity) m).norm.mul_const _)
  filter_upwards with k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hFeature_bound (by positivity) l _) (norm_nonneg _)

private theorem y_single_limit (n : ℝ) {p : ℝ} (hp : 0 < p) :
    FtLimit n (fun a _ => yFeature (p*a)) (fun a _ => yukawaSingle (p*a)) := by
  refine ⟨fun a _ ha _ w hw => yukawa_fourier_damped_limit (mul_pos hp ha) w hw,
    (p*n)^2 * Real.exp ((p*n)^2), by positivity, ?_⟩
  intro a _ ha _ ha' _ w hw ε hε
  have hp' := mul_pos hp ha
  have hsq : (p*a)^2 ≤ (p*n)^2 := by gcongr
  have he := hε.1
  rw [damp_y hp' he w]
  have ht : 0 ≤ ∫ s in Ioi ε, heatResolvent (p*a) ‖w‖ s := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro s hs
    have hs' := he.trans hs
    unfold heatResolvent heat spectralMass
    positivity
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul _ _ ht (by positivity)
  · exact mul_le_mul hsq (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right (sq_nonneg _) hε.2).trans hsq)) (Real.exp_pos _).le (sq_nonneg _)
  · refine (setIntegral_mono_set (res_int hp' hw) (res_nn _ _)
      (.of_forall (fun _ h => he.trans h))).trans ?_
    rw [heat_resolvent hp' hw]
    have hh : Real.exp (-(p*a)*‖w‖) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul]; exact neg_nonpos.mpr (mul_pos hp' hw).le)
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← one_div]
    exact div_le_div₀ zero_le_one hh hw (by nlinarith [Real.pi_gt_three])

private theorem y_pair_limit (n : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    FtLimit n (fun a b k => yFeature (p*a) k * yFeature (q*b) k)
      (fun a b => yukawaPair (p*a) (q*b)) := by
  refine ft_integrable (fun a b ha hb => ⟨yPair_int (mul_pos hp ha) (mul_pos hq hb),
    fun w hw => yukawa_pair_fourier (mul_pos hp ha) (mul_pos hq hb) w hw⟩)
      ((∫ k, yMajor (max (p*n) (q*n)) k)/spectralMass) ?_
  intro a b ha hb ha' hb'
  exact div_le_div_of_nonneg_right (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (yMajor_int _) (.of_forall (yMajor_bound (mul_pos hp ha) (mul_pos hq hb)
      (le_max_of_le_left (by gcongr)) (le_max_of_le_right (by gcongr))))) mass_pos.le

private def column {ι : Type} (u : ι → ℝ → Space → ℝ) (a : ℝ) (k : Space) :
    Option ι → ℝ
  | none => 1
  | some i => u i a k

private def contact {ι : Type} : Option ι → ℝ
  | none => 1
  | some _ => 0

private def pairColumn {ι : Type} (u : ι → ℝ → Space → ℝ) (i j : Option ι)
    (a b : ℝ) (k : Space) : ℝ :=
  column u a k i * column u b k j - contact i * contact j

private def Dictionary {ι : Type} (u : ι → ℝ → Space → ℝ)
    (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) : Prop :=
  (∀ i, Measurable (fun z : ℝ × Space => u i z.1 z.2)) ∧
  (∀ i, ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∀ k, ‖u i a k‖ ≤ C) ∧
  ∀ n i j, FtLimit n (fun a b k => pairColumn u i j a b k) (fun a b r => K a b r i j)

private theorem ft_zero (n : ℝ) : FtLimit n (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine ft_integrable (fun _ _ _ _ => ⟨integrable_zero _ _ _, ?_⟩) 0 ?_
  · simp [invCos]
  · simp

private def hermiteColumns {m : ℕ} (p : Fin m → ℝ) (i : Fin m × Fin 3) (a : ℝ) :=
  hFeature (p i.1*a^2) i.2.val

private def yukawaColumns {m : ℕ} (p : Fin m → ℝ) (i : Fin m) (a : ℝ) :=
  yFeature (p i*a)

private theorem h_dict {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    Dictionary (hermiteColumns p) (hermiteEntry p) := by
  refine ⟨fun i => by unfold hermiteColumns hFeature; fun_prop, fun i =>
    ⟨_, fun a ha => hFeature_bound (mul_pos (hp i.1) (sq_pos_of_pos ha)) i.2.val⟩, ?_⟩
  rintro n (_|i) (_|j) <;> simp only [pairColumn, column, contact, one_mul, mul_one,
    mul_zero, sub_zero, sub_self, hermiteEntry]
  · exact ft_zero n
  · exact ft_swap (h_single_limit n (hp j.1) j.2.val (by omega))
  · exact h_single_limit n (hp i.1) i.2.val (by omega)
  · exact h_pair_limit n (hp i.1) (hp j.1) i.2.val j.2.val (by omega)

private theorem y_dict {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    Dictionary (yukawaColumns p) (yukawaEntry p) := by
  refine ⟨fun i => by unfold yukawaColumns yFeature; fun_prop,
    fun i => ⟨1, fun a _ => yFeature_le (p i*a)⟩, ?_⟩
  rintro n (_|i) (_|j) <;> simp only [pairColumn, column, contact, one_mul, mul_one,
    mul_zero, sub_zero, sub_self, yukawaEntry]
  · exact ft_zero n
  · exact ft_swap (y_single_limit n (hp j))
  · exact y_single_limit n (hp i)
  · exact y_pair_limit n (hp i) (hp j)

variable {N : ℕ}

/-- Both density thresholds and the spatial radius use the same truncation parameter. -/
def mellinTruncation (γ : FiniteRankRDM N) (n : ℝ) : Set Space :=
  {x | ‖x‖ ≤ n ∧ 1/n ≤ densityScale γ x ∧ densityScale γ x ≤ n}

private theorem scale_meas (γ : FiniteRankRDM N) : AEMeasurable (densityScale γ) :=
  ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable
    (density_integrable γ).aestronglyMeasurable).aemeasurable

private theorem scale_cube_eq (γ : FiniteRankRDM N) (x : Space) :
    densityScale γ x ^ 3 = density γ x := by
  simpa [densityScale, one_div] using
    Real.rpow_inv_natCast_pow (density_nonneg γ x) (by decide : 3 ≠ 0)

private theorem scale_four_eq (γ : FiniteRankRDM N) (x : Space) :
    densityScale γ x ^ 4 = density γ x ^ (4/3:ℝ) := by
  rw [densityScale, ← Real.rpow_mul_natCast (density_nonneg γ x)]
  norm_num

theorem mellinTruncation_nullMeasurable (γ : FiniteRankRDM N) (n : ℝ) :
    NullMeasurableSet (mellinTruncation γ n) volume :=
  (measurableSet_le measurable_norm measurable_const).nullMeasurableSet.inter
    ((nullMeasurableSet_le aemeasurable_const (scale_meas γ)).inter
      (nullMeasurableSet_le (scale_meas γ) aemeasurable_const))

private theorem cut_pos {γ : FiniteRankRDM N} {n : ℝ} (hn : 0 < n) {x : Space}
    (hx : x ∈ mellinTruncation γ n) : 0 < densityScale γ x :=
  (one_div_pos.mpr hn).trans_le hx.2.1

private theorem cut_inv {γ : FiniteRankRDM N} {n : ℝ} (hn : 0 < n) {x : Space}
    (hx : x ∈ mellinTruncation γ n) : (densityScale γ x)⁻¹ ≤ n := by
  rw [inv_le_comm₀ (cut_pos hn hx) hn, ← one_div]
  exact hx.2.1

private def cutHole (γ : FiniteRankRDM N) (n : ℝ) : PairSpace → ℝ :=
  (mellinTruncation γ n ×ˢ mellinTruncation γ n).indicator
    (fun z => exchangeHole γ z.1 z.2)

private theorem cutHole_int (γ : FiniteRankRDM N) (n : ℝ) : Integrable (cutHole γ n) :=
  (exchangeHole_integrable γ).indicator₀ ((mellinTruncation_nullMeasurable γ n).prod
    (mellinTruncation_nullMeasurable γ n))

private theorem cutHole_nn (γ : FiniteRankRDM N) (n : ℝ) (z : PairSpace) : 0 ≤ cutHole γ n z :=
  indicator_nonneg (fun _ _ => exchangeHole_nonneg γ _ _) _

private theorem diff_int {f : Space → ℝ} {g : ℝ → ℝ}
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

private theorem cut_singular (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) :
    Integrable (fun z : PairSpace => (1+‖z.1-z.2‖⁻¹) * cutHole γ n z) := by
  let g (r : ℝ) := if r < 2*n+1 then r⁻¹ else 0
  have hg : Integrable (fun x : Space => g ‖x‖) := by
    have hi : IntegrableOn (fun x : Space => ‖x‖⁻¹) (Metric.ball 0 (2*n+1)) :=
      integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp [Space])
        (by norm_num [Space]) (.of_forall fun x => by simp [Real.rpow_neg (norm_nonneg _)]) (by fun_prop)
    refine (hi.integrable_indicator measurableSet_ball).congr (.of_forall fun x => ?_)
    simp [g, Set.indicator, Metric.mem_ball]
  have hH := cutHole_int γ n
  have hi := (diff_int (density_integrable γ) hg).1
  apply (hH.add (hi.const_mul (n^3))).mono'
  · exact (show Measurable (fun z : PairSpace => 1+‖z.1-z.2‖⁻¹) by fun_prop
      ).aestronglyMeasurable.mul hH.aestronglyMeasurable
  filter_upwards with z
  change ‖(1+‖z.1-z.2‖⁻¹) * cutHole γ n z‖ ≤ cutHole γ n z + n^3*(density γ z.1 * g ‖z.1-z.2‖)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cutHole_nn _ _ _)), add_mul, one_mul]
  apply add_le_add_right
  by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
  · have hlt : ‖z.1-z.2‖ < 2*n+1 := by linarith [norm_sub_le z.1 z.2, hz.1.1, hz.2.1]
    have hy : density γ z.2 ≤ n^3 := by
      rw [← scale_cube_eq]
      exact pow_le_pow_left₀ (cut_pos hn hz.2).le hz.2.2.2 _
    simp only [cutHole, indicator_of_mem hz, g, ite_eq_left hlt]
    rw [show n^3*(density γ z.1 * ‖z.1-z.2‖⁻¹) = ‖z.1-z.2‖⁻¹ * (density γ z.1 * n^3) by ring]
    exact mul_le_mul_of_nonneg_left ((exchangeHole_le_density_mul γ _ _).trans
      (mul_le_mul_of_nonneg_left hy (density_nonneg γ _))) (by positivity)
  · rw [cutHole, indicator_of_notMem hz, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (density_nonneg γ _) (by unfold g; split <;> positivity))

private def cutMoment (γ : FiniteRankRDM N) (n : ℝ) :=
  (mellinTruncation γ n).indicator (fun x => densityScale γ x ^ 4)

private theorem cutMoment_int (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) :
    Integrable (cutMoment γ n) := by
  refine ((density_integrable γ).const_mul n).mono'
    (((scale_meas γ).pow_const (4:ℕ)).indicator₀
      (mellinTruncation_nullMeasurable γ n)).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ mellinTruncation γ n
  · rw [cutMoment, indicator_of_mem hx, Real.norm_of_nonneg (by positivity), pow_succ',
      scale_cube_eq]
    exact mul_le_mul_of_nonneg_right hx.2.2 (density_nonneg γ x)
  · rw [cutMoment, indicator_of_notMem hx, norm_zero]
    exact mul_nonneg hn.le (density_nonneg γ _)

private def omegaMode (m : ModMode) (v : Space) : ℝ :=
  match m with
  | .base => 0
  | .cos ω => ω
  | .gauss β _ => 2*Real.sqrt β * ⟪EuclideanSpace.single (0:Fin 3) (1:ℝ),v⟫

private def muWeight (v : Space) := damp 1 v / Real.pi^(3/2:ℝ)

private theorem mu_mass : (∫ v, muWeight v) = 1 := by
  have h := gaussian_cos_integral 0 (by norm_num : (0:ℝ) < 1)
  unfold muWeight damp
  rw [integral_div]
  exact (div_eq_one_iff_eq (by positivity)).mpr (by simpa using h)

-- A standard Gaussian in three dimensions also realizes the scalar log-scale modulation.
private theorem bochner (m : ModMode) (t : ℝ) :
    (∫ v, muWeight v * Real.cos (omegaMode m v * Real.log t)) = m.eval t := by
  cases m with
  | base => simpa [omegaMode, ModMode.eval] using mu_mass
  | cos ω => simp only [omegaMode, integral_mul_const, mu_mass, one_mul, ModMode.eval]
  | gauss β hb =>
    let e : Space := EuclideanSpace.single (0:Fin 3) (1:ℝ)
    let z := 2*Real.sqrt β * Real.log t
    have h (v : Space) : omegaMode (.gauss β hb) v * Real.log t = ⟪z • e,v⟫ := by
      rw [real_inner_smul_left]; unfold omegaMode z e; ring
    simp_rw [h, muWeight, div_mul_eq_mul_div, integral_div]
    unfold damp
    rw [gaussian_cos_integral _ zero_lt_one, div_one, mul_div_cancel_left₀ _ (by positivity)]
    have he : ‖e‖ = 1 := by simp [e]
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs, ModMode.eval]
    congr 1
    unfold z
    rw [mul_pow, mul_pow, Real.sq_sqrt hb.le]
    ring

private def modeWeight (ε : ℝ) (q : PairSpace) :=
  (damp ε q.1 / spectralMass) * muWeight q.2

private theorem modeWeight_int {ε : ℝ} (he : 0 < ε) : Integrable (modeWeight ε) :=
  ((damp_int he).div_const spectralMass).mul_prod
    ((damp_int zero_lt_one).div_const (Real.pi^(3/2:ℝ)))

private theorem modeWeight_nn (ε : ℝ) (q : PairSpace) : 0 ≤ modeWeight ε q := by
  unfold modeWeight muWeight damp spectralMass
  positivity

private def cutInv (γ : FiniteRankRDM N) (n : ℝ) :=
  (mellinTruncation γ n).indicator (fun x => (densityScale γ x)⁻¹)

private theorem cutInv_meas (γ : FiniteRankRDM N) (n : ℝ) :
    AEMeasurable (cutInv γ n) :=
  (scale_meas γ).inv.indicator₀ (mellinTruncation_nullMeasurable γ n)

private theorem cutInv_nn (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (x : Space) :
    0 ≤ cutInv γ n x := indicator_nonneg (fun _ hx => (inv_pos.mpr (cut_pos hn hx)).le) _

private theorem cutInv_le (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (x : Space) :
    cutInv γ n x ≤ n := by
  by_cases hx : x ∈ mellinTruncation γ n
  · rw [cutInv, indicator_of_mem hx]; exact cut_inv hn hx
  · rw [cutInv, indicator_of_notMem hx]; exact hn.le

private theorem mode_phase (k x y : Space) (u v : ℝ) :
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

private def trigTerm (γ : FiniteRankRDM N) (n ε : ℝ) (A : PairSpace → ℝ → ℝ)
    (z : PairSpace) : ℝ :=
  (∫ q, modeWeight ε q * ((cutInv γ n z.1 * A q (densityScale γ z.1)) *
      (cutInv γ n z.2 * A q (densityScale γ z.2)) * Real.cos ⟪z.1-z.2,q.1⟫)) *
    exchangeHole γ z.1 z.2

set_option maxHeartbeats 700000 in
private theorem trig_psd (γ : FiniteRankRDM N) {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (A : PairSpace → ℝ → ℝ) (hm : Measurable (Function.uncurry A))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ q a, 0 < a → ‖A q a‖ ≤ C) :
    Integrable (trigTerm γ n ε A) ∧ 0 ≤ ∫ z, trigTerm γ n ε A z := by
  let s := densityScale γ
  let H (z : PairSpace) := exchangeHole γ z.1 z.2
  let f (q : PairSpace) (x : Space) := cutInv γ n x * A q (s x)
  let P (q : PairSpace) (x : Space) : ℂ := (f q x : ℂ) * planeWave q.1 x
  have hH : Integrable H := exchangeHole_integrable γ
  have hfn (q x) : ‖f q x‖ ≤ n*C := by
    unfold f
    by_cases hx : x ∈ mellinTruncation γ n
    · rw [norm_mul, Real.norm_of_nonneg (cutInv_nn γ hn x)]
      exact mul_le_mul (cutInv_le γ hn x) (hb q _ (cut_pos hn hx)) (norm_nonneg _) hn.le
    · rw [cutInv, indicator_of_notMem hx, zero_mul, norm_zero]
      exact mul_nonneg hn.le hc
  have hp (q x) : ‖P q x‖ ≤ n*C := by simpa [P, planeWave] using hfn q x
  have hmP (q) : AEStronglyMeasurable (P q) := by
    have hf : AEMeasurable (f q) := (cutInv_meas γ n).mul
      (hm.comp_aemeasurable (aemeasurable_const.prodMk (scale_meas γ)))
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (show Continuous (planeWave q.1) by unfold planeWave; fun_prop).aestronglyMeasurable
  let T (u : PairSpace × PairSpace) :=
    modeWeight ε u.1 * (P u.1 u.2.1 * conj (P u.1 u.2.2)).re * H u.2
  have ht (u : PairSpace × PairSpace) : T u =
      modeWeight ε u.1 * (f u.1 u.2.1 * f u.1 u.2.2 * Real.cos ⟪u.2.1-u.2.2,u.1.1⟫) * H u.2 := by
    simp only [T, P, mode_phase]
  have hi : Integrable T := by
    refine (((modeWeight_int he).mul_prod hH).const_mul ((n*C)^2)).mono' ?_ ?_
    · have h1 : AEMeasurable (fun u : PairSpace × PairSpace => f u.1 u.2.1) :=
        (cutInv_meas γ n).comp_fst.comp_snd.mul (hm.comp_aemeasurable
          (measurable_fst.aemeasurable.prodMk (scale_meas γ).comp_fst.comp_snd))
      have h2 : AEMeasurable (fun u : PairSpace × PairSpace => f u.1 u.2.2) :=
        (cutInv_meas γ n).comp_snd.comp_snd.mul (hm.comp_aemeasurable
          (measurable_fst.aemeasurable.prodMk (scale_meas γ).comp_snd.comp_snd))
      rw [funext ht]
      exact ((modeWeight_int he).aemeasurable.comp_fst.mul
        ((h1.mul h2).mul (by fun_prop)) |>.mul hH.aemeasurable.comp_snd).aestronglyMeasurable
    filter_upwards with u
    rw [ht]
    have hh : 0 ≤ H u.2 := exchangeHole_nonneg γ _ _
    have hw := modeWeight_nn ε u.1
    simp only [norm_mul, Real.norm_of_nonneg hh, Real.norm_of_nonneg hw]
    change _ ≤ (n*C)^2 * (modeWeight ε u.1 * H u.2)
    rw [← mul_assoc ((n*C)^2), mul_comm ((n*C)^2)]
    apply mul_le_mul_of_nonneg_right _ hh
    apply mul_le_mul_of_nonneg_left _ hw
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (by rw [sq]; exact mul_le_mul (hfn _ _) (hfn _ _) (norm_nonneg _) (by positivity))
  have ht' (z : PairSpace) : (∫ q, T (q,z)) = trigTerm γ n ε A z := by
    simp only [ht, integral_mul_const, trigTerm, f, s, H]
  have hI : Integrable (trigTerm γ n ε A) :=
    hi.integral_prod_right.congr (.of_forall ht')
  refine ⟨hI, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ hI]
  have h := schur_psd_integral_nonneg γ volume (modeWeight ε) (modeWeight_nn ε) P
    (fun q i j => by
      have ho : Integrable (fun x => γ.φ i x * conj (γ.φ j x)) := by
        simpa [mul_comm] using γ.overlap_integrable j i
      exact ho.mul_bdd (hmP q) (.of_forall (hp q)))
    (fun q => by
      have hh : Integrable (fun z : PairSpace => (H z : ℂ)) := hH.ofReal
      exact (hh.mul_bdd (hmP q).comp_fst (.of_forall fun z => hp q z.1)).mul_bdd
        (hmP q).comp_snd.star (.of_forall fun z => by simpa using hp q z.2))
    hi (fun x y => ∫ q, modeWeight ε q * (f q x * f q y * Real.cos ⟪x-y,q.1⟫))
    (by intro x y; simp only [P, mode_phase])
  exact h

private def modTrig (m : ModMode) (f : ℝ → ℝ) (A : ℝ → Space → ℝ)
    (q : PairSpace) (a : ℝ) := A a q.1 * f (omegaMode m q.2 * Real.log a)

private theorem modTrig_meas (m : ModMode) {f : ℝ → ℝ} (hf : Measurable f)
    {A : ℝ → Space → ℝ} (hm : Measurable (Function.uncurry A)) :
    Measurable (Function.uncurry (modTrig m f A)) := by
  have hw : Measurable (omegaMode m) := by cases m <;> unfold omegaMode <;> fun_prop
  exact (hm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
    (hf.comp ((hw.comp (measurable_snd.comp measurable_fst)).mul measurable_snd.log))

private def modulated (γ : FiniteRankRDM N) (n : ℝ) (m : ModMode)
    (F : ℝ → ℝ → Space → ℝ) (z : PairSpace) :=
  let a := densityScale γ z.1
  let b := densityScale γ z.2
  m.eval (b/a) / (a*b) * F a b (z.1-z.2) * cutHole γ n z

private theorem trig_integral (m : ModMode) {ε : ℝ} (he : 0 < ε)
    (A : ℝ → Space → ℝ) (hm : Measurable (Function.uncurry A))
    (C : ℝ) (hb : ∀ a, 0 < a → ∀ k, ‖A a k‖ ≤ C)
    (a b : ℝ) (ha : 0 < a) (hb' : 0 < b) (w : Space) (x y : ℝ) :
    let T (f : ℝ → ℝ) (q : PairSpace) := modeWeight ε q *
      ((x * modTrig m f A q a) * (y * modTrig m f A q b) * Real.cos ⟪w,q.1⟫)
    (∫ q, T Real.cos q) + (∫ q, T Real.sin q) =
      x*y * dampFT ε (fun k => A a k * A b k) w * m.eval (b/a) := by
  intro T
  have h (f : ℝ → ℝ) (hf : Measurable f) (hf' : ∀ t, |f t| ≤ 1) : Integrable (T f) := by
    apply ((modeWeight_int he).mul_bdd (c := ‖x‖*C*(‖y‖*C)))
    · have hM := modTrig_meas m hf hm
      exact (((measurable_const.mul (hM.comp (measurable_id.prodMk measurable_const))).mul
        (measurable_const.mul (hM.comp (measurable_id.prodMk measurable_const)))).mul
          (by fun_prop)).aestronglyMeasurable
    filter_upwards with q
    have B (z c : ℝ) (hc : 0 < c) : ‖z * modTrig m f A q c‖ ≤ ‖z‖*C := by
      rw [norm_mul, modTrig, norm_mul]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) (hf' _)).trans
        (hb c hc q.1)) (norm_nonneg _)
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul (B x a ha) (B y b hb') (norm_nonneg _) ((norm_nonneg _).trans (B x a ha)))
  rw [← integral_add (h _ Real.measurable_cos Real.abs_cos_le_one)
    (h _ Real.measurable_sin Real.abs_sin_le_one), ← bochner m, dampFT, invCos,
    ← integral_div, ← integral_const_mul (x*y), ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only [T, modeWeight, modTrig]
  rw [Real.log_div hb'.ne' ha.ne', mul_sub, Real.cos_sub]
  ring

private theorem modulated_psd (γ : FiniteRankRDM N) {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (m : ModMode) (A : ℝ → Space → ℝ) (hm : Measurable (Function.uncurry A))
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ a, 0 < a → ∀ k, ‖A a k‖ ≤ C) :
    let F a b := dampFT ε (fun k => A a k * A b k)
    Integrable (modulated γ n m F) ∧ 0 ≤ ∫ z, modulated γ n m F z := by
  intro F
  have h (f : ℝ → ℝ) (hf : Measurable f) (hf' : ∀ t, |f t| ≤ 1) :=
    trig_psd γ hn he _ (modTrig_meas m hf hm) C hc (fun q a ha => by
      rw [modTrig, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hf' _)).trans (hb a ha _))
  obtain ⟨hc₁,hc₂⟩ := h _ Real.measurable_cos Real.abs_cos_le_one
  obtain ⟨hs₁,hs₂⟩ := h _ Real.measurable_sin Real.abs_sin_le_one
  have heq : modulated γ n m F = fun z =>
      trigTerm γ n ε (modTrig m Real.cos A) z + trigTerm γ n ε (modTrig m Real.sin A) z := by
    funext z
    by_cases hx : z.1 ∈ mellinTruncation γ n
    · by_cases hy : z.2 ∈ mellinTruncation γ n
      · unfold trigTerm
        rw [← add_mul, trig_integral m he A hm C hb _ _ (cut_pos hn hx) (cut_pos hn hy)]
        simp only [modulated, cutHole, Set.mem_prod, hx, hy, and_self, indicator_of_mem,
          cutInv, F, div_eq_mul_inv, mul_inv_rev]
        ring
      · simp [modulated, cutHole, hy, trigTerm, cutInv]
    · simp [modulated, cutHole, hx, trigTerm, cutInv]
  rw [heq]
  exact ⟨hc₁.add hs₁, by rw [integral_add hc₁ hs₁]; exact add_nonneg hc₂ hs₂⟩

private theorem mode_meas (m : ModMode) : Measurable m.eval := by
  cases m <;> unfold ModMode.eval <;> fun_prop

private theorem mod_meas (γ : FiniteRankRDM N) (n : ℝ) (m : ModMode)
    {F : ℝ → ℝ → Space → ℝ}
    (hm : Measurable (fun z : (ℝ × ℝ) × Space => F z.1.1 z.1.2 z.2)) :
    AEStronglyMeasurable (modulated γ n m F) := by
  have hx : AEMeasurable (fun z : PairSpace => densityScale γ z.1) := (scale_meas γ).comp_fst
  have hy : AEMeasurable (fun z : PairSpace => densityScale γ z.2) := (scale_meas γ).comp_snd
  exact ((((mode_meas m).comp_aemeasurable (hy.div hx)).div (hx.mul hy)).mul
    (hm.comp_aemeasurable ((hx.prodMk hy).prodMk (measurable_fst.sub measurable_snd).aemeasurable))
    ).aestronglyMeasurable.mul (cutHole_int γ n).aestronglyMeasurable

-- Bound the contact energy at each positive damping before passing to the limit.
private theorem heat_contact (γ : FiniteRankRDM N) {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (m : ModMode) :
    let V := modulated γ n m (fun _ _ w => heat ε ‖w‖)
    Integrable V ∧ (∫ z, V z) ≤ ∫ x, cutMoment γ n x := by
  intro V
  let D (z : PairSpace) := cutMoment γ n z.1 * heat ε ‖z.1-z.2‖
  have hi : Integrable (fun x : Space => heat ε ‖x‖) :=
    Integrable.of_integral_ne_zero ((heat_mass he).trans_ne one_ne_zero)
  obtain ⟨hd,hd'⟩ := diff_int (cutMoment_int γ hn) hi
  change Integrable D at hd
  change (∫ z, D z) = _ at hd'
  rw [heat_mass he, mul_one] at hd'
  have hm (x : Space) : 0 ≤ cutMoment γ n x :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hnD (z : PairSpace) : 0 ≤ D z :=
    mul_nonneg (hm _) (by unfold heat spectralMass; positivity)
  let B (z : PairSpace) := (1/2:ℝ) * (D z + D z.swap)
  have hs : Integrable (fun z : PairSpace => D z.swap) := hd.swap
  have hB : Integrable B := (hd.add hs).const_mul _
  have hle (z : PairSpace) : ‖V z‖ ≤ B z := by
    by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
    · have hx := cut_pos hn hz.1
      have hy := cut_pos hn hz.2
      let a := densityScale γ z.1
      let b := densityScale γ z.2
      let G := heat ε ‖z.1-z.2‖
      have hg : 0 ≤ G := by unfold G heat spectralMass; positivity
      have hq : exchangeHole γ z.1 z.2 ≤ a^3*b^3 := by
        unfold a b
        rw [scale_cube_eq, scale_cube_eq]
        exact exchangeHole_le_density_mul γ _ _
      have h : |m.eval (b/a)|/(a*b) * G * exchangeHole γ z.1 z.2 ≤
          1/(a*b) * G * (a^3*b^3) := by
        have ha : 0 < a := hx
        have hb : 0 < b := hy
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (modMode_abs_le_one _ _) (by positivity)) hg) hq
          (exchangeHole_nonneg γ _ _) (by positivity)
      simp only [V, modulated, cutHole, indicator_of_mem hz, B, D, Prod.fst_swap, Prod.snd_swap,
        cutMoment, indicator_of_mem hz.1, indicator_of_mem hz.2, norm_sub_rev z.2 z.1,
        norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos hy,
        abs_of_nonneg (exchangeHole_nonneg γ z.1 z.2), abs_of_nonneg (show 0 ≤ heat ε ‖z.1-z.2‖ from hg)]
      refine h.trans ?_
      change 1/(a*b) * G * (a^3*b^3) ≤ 1/2*(a^4*G+b^4*G)
      have ha : 0 < a := hx
      have hb : 0 < b := hy
      rw [show 1/(a*b) * G * (a^3*b^3) = a^2*b^2*G by field_simp]
      nlinarith only [mul_nonneg (sq_nonneg (a^2-b^2)) hg]
    · have hv : V z = 0 := by simp only [V, modulated, cutHole, indicator_of_notMem hz, mul_zero]
      rw [hv, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (hnD _) (hnD _))
  have hV := hB.mono' (show AEStronglyMeasurable V from mod_meas γ n m (F := fun _ _ w => heat ε ‖w‖)
    (by unfold heat; fun_prop)) (.of_forall hle)
  refine ⟨hV, (integral_mono hV hB fun z => (le_abs_self _).trans (hle z)).trans_eq ?_⟩
  unfold B
  rw [integral_const_mul, integral_add hd hs, show (∫ z : PairSpace, D z.swap) = ∫ z, D z
    from integral_prod_swap D, hd']
  ring

private theorem damp_integrable_of_bdd {ε : ℝ} (he : 0 < ε) {f : Space → ℝ} (hm : Measurable f)
    {C : ℝ} (h : ∀ k, ‖f k‖ ≤ C) (w : Space) :
    Integrable fun k => damp ε k * f k * Real.cos ⟪w,k⟫ :=
  ((damp_int he).mul_bdd hm.aestronglyMeasurable (.of_forall h)).mul_bdd
    (by fun_prop) (.of_forall fun _ => show ‖Real.cos _‖ ≤ (1:ℝ) from Real.abs_cos_le_one _)

section Rows
variable {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
  {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ}

private def amp (u : ι → ℝ → Space → ℝ) (v : Option ι → ℝ) (a : ℝ) (k : Space) : ℝ :=
  ∑ i, v i * column u a k i

private def rowOff (u : ι → ℝ → Space → ℝ) (v : Option ι → ℝ) (a b : ℝ) (k : Space) :=
  amp u v a k * amp u v b k - v none ^ 2

private def rowK (K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ) (v : Option ι → ℝ)
    (a b r : ℝ) := ∑ i, ∑ j, v i * v j * K a b r i j

omit [Fintype ι] in
private theorem col_meas (h : Dictionary u K) (i : Option ι) :
    Measurable (fun z : ℝ × Space => column u z.1 z.2 i) := by
  cases i with
  | none => exact measurable_const
  | some i => exact h.1 i

private theorem amp_meas (h : Dictionary u K) (v : Option ι → ℝ) :
    Measurable (Function.uncurry (amp u v)) :=
  Finset.measurable_fun_sum _ fun i _ => (col_meas h i).const_mul (v i)

omit [Fintype ι] in
private theorem col_bdd (h : Dictionary u K) (i : Option ι) :
    ∃ C : ℝ, ∀ a, 0 < a → ∀ k, ‖column u a k i‖ ≤ C := by
  cases i with
  | none => exact ⟨1, fun _ _ _ => by simp [column]⟩
  | some i => exact h.2.1 i

private theorem amp_bdd (h : Dictionary u K) (v : Option ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, 0 < a → ∀ k, ‖amp u v a k‖ ≤ C := by
  choose C hC using col_bdd h
  refine ⟨∑ i, ‖v i‖*|C i|, by positivity, fun a ha k => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hC i a ha k).trans (le_abs_self _)) (norm_nonneg _)

private theorem rowOff_eq (v : Option ι → ℝ) (a b : ℝ) (k : Space) :
    rowOff u v a b k = ∑ i, ∑ j, v i * v j * pairColumn u i j a b k := by
  have e : (∑ i, v i * contact i) = v none := by simp [Fintype.sum_option, contact]
  unfold rowOff amp
  rw [sq, show v none * v none = (∑ i, v i * contact i)*(∑ i, v i * contact i) by rw [e]]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    unfold pairColumn; ring

private theorem rowOff_ft (h : Dictionary u K) (v : Option ι → ℝ) {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (w : Space) :
    dampFT ε (rowOff u v a b) w =
      ∑ i, ∑ j, v i * v j * dampFT ε (pairColumn u i j a b) w := by
  let t (i j : Option ι) (k : Space) := damp ε k * pairColumn u i j a b k * Real.cos ⟪w,k⟫
  have hi (i j : Option ι) : Integrable (t i j) := by
    obtain ⟨C,hC⟩ := col_bdd h i
    obtain ⟨D,hD⟩ := col_bdd h j
    apply damp_integrable_of_bdd he (C := C*D + ‖contact i * contact j‖)
    · exact ((col_meas h i |>.comp (measurable_const.prodMk measurable_id)).mul
        (col_meas h j |>.comp (measurable_const.prodMk measurable_id))).sub measurable_const
    intro k
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul]
    exact mul_le_mul (hC _ ha k) (hD _ hb k) (norm_nonneg _) ((norm_nonneg _).trans (hC _ ha k))
  have e (k : Space) :
      damp ε k * rowOff u v a b k * Real.cos ⟪w,k⟫ =
        ∑ i, ∑ j, v i * v j * t i j k := by
    simp only [rowOff_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold t; ring
  unfold dampFT invCos
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun j _ => (hi i j).const_mul (v i * v j))]
  simp_rw [integral_finsetSum _ (fun j _ => (hi _ j).const_mul _), integral_const_mul,
    Finset.sum_div, mul_div_assoc]
  rfl

private theorem row_limit (h : Dictionary u K) (v : Option ι → ℝ) (n : ℝ) :
    FtLimit n (rowOff u v) (rowK K v) := by
  constructor
  · intro a b ha hb w hw
    refine Tendsto.congr' (f₁ := fun ε => ∑ i, ∑ j,
      v i * v j * dampFT ε (pairColumn u i j a b) w)
      (eventually_mem_nhdsWithin.mono fun ε hε => (rowOff_ft h v ha hb hε w).symm) ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((h.2.2 n i j).1 a b ha hb w hw).const_mul _
  · choose C hC hB using fun i j => (h.2.2 n i j).2
    refine ⟨∑ i, ∑ j, ‖v i*v j‖ * C i j, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (norm_nonneg _) (hC i j)
    intro a b ha hb ha' hb' w hw ε hε
    rw [rowOff_ft h v ha hb hε.1]
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB i j a b ha hb ha' hb' w hw ε hε) (norm_nonneg _)

end Rows


private theorem ae_distinct : ∀ᵐ z : PairSpace, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
  exact .of_forall fun x => (volume.ae_ne x).mono fun y h => Ne.symm h

private theorem mod_bound {a b n : ℝ} (m : ModMode) (ha : 0 < a) (hb : 0 < b)
    (ha' : a⁻¹ ≤ n) (hb' : b⁻¹ ≤ n) :
    ‖m.eval (b/a)/(a*b)‖ ≤ n^2 := by
  rw [div_eq_mul_inv, mul_inv_rev, norm_mul, Real.norm_of_nonneg (show 0 ≤ b⁻¹*a⁻¹ by positivity)]
  refine (mul_le_of_le_one_left (show 0 ≤ b⁻¹*a⁻¹ by positivity) (modMode_abs_le_one m (b/a))).trans ?_
  rw [sq]
  exact mul_le_mul hb' ha' (by positivity) ((inv_pos.mpr hb).le.trans hb')

-- Only the regular part of each Gram row passes through dominated convergence.
private theorem mod_limit (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (m : ModMode)
    {f : ℝ → ℝ → Space → ℝ} {K : ℝ → ℝ → ℝ → ℝ} (h : FtLimit n f K)
    (hi : ∀ ε : ℝ, 0 < ε → Integrable (modulated γ n m (fun a b => dampFT ε (f a b)))) :
    let G := modulated γ n m (fun a b w => K a b ‖w‖)
    Integrable G ∧ Tendsto
      (fun ε => ∫ z, modulated γ n m (fun a b => dampFT ε (f a b)) z)
      (𝓝[>] 0) (𝓝 (∫ z, G z)) := by
  intro G
  let F (ε : ℝ) := modulated γ n m (fun a b => dampFT ε (f a b))
  obtain ⟨hl,C,hc,hb⟩ := h
  let B (z : PairSpace) := (n^2*C)*((1+‖z.1-z.2‖⁻¹) * cutHole γ n z)
  have hB : Integrable B := (cut_singular γ hn).const_mul _
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have pt (z : PairSpace) (hz : z.1 ≠ z.2) : Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (G z)) ∧
      ∀ ε ∈ Ioc (0:ℝ) 1, ‖F ε z‖ ≤ B z := by
    have hw := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    by_cases hs : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
    · have hx := cut_pos hn hs.1
      have hy := cut_pos hn hs.2
      refine ⟨((hl _ _ hx hy _ hw).const_mul _).mul_const _, ?_⟩
      intro ε hε
      dsimp only [F, modulated, B]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (cutHole_nn γ n z),
        ← mul_assoc (n^2*C), mul_assoc (n^2) C]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mod_bound m hx hy (cut_inv hn hs.1) (cut_inv hn hs.2))
          (hb _ _ hx hy hs.1.2.2 hs.2.2.2 _ hw _ hε) (norm_nonneg _) (sq_nonneg _))
        (cutHole_nn γ n z)
    · simp [F, modulated, G, B, cutHole, hs]
  have hlim : ∀ᵐ z : PairSpace, Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (G z)) :=
    ae_distinct.mono fun z hz => (pt z hz).1
  have hgm : AEStronglyMeasurable G := by
    let J (ε : ℝ) := F (if 0 < ε then ε else 1)
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (f := J)
      (fun ε => (hi _ (by split <;> positivity)).aestronglyMeasurable) ?_
    exact hlim.mono fun z hz => hz.congr' (he.mono fun ε hε => by simp [J, hε.1])
  refine ⟨hB.mono' hgm (ae_distinct.mono fun z hz =>
    le_of_tendsto (pt z hz).1.norm (he.mono (pt z hz).2)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence B
    (he.mono fun ε hε => (hi _ hε.1).aestronglyMeasurable)
    (he.mono fun ε hε => ae_distinct.mono fun z hz => (pt z hz).2 ε hε) hB hlim

private theorem damp_row {A : ℝ → Space → ℝ} (hm : Measurable (Function.uncurry A))
    {C : ℝ} (h : ∀ a, 0 < a → ∀ k, ‖A a k‖ ≤ C)
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (c : ℝ) (w : Space) :
    dampFT ε (fun k => A a k * A b k - c) w =
      dampFT ε (fun k => A a k * A b k) w - c * heat ε ‖w‖ := by
  have hi : Integrable (fun k => damp ε k * (A a k*A b k) * Real.cos ⟪w,k⟫) :=
    by
      apply damp_integrable_of_bdd he (C := C*C)
      · exact (hm.comp (measurable_const.prodMk measurable_id)).mul
          (hm.comp (measurable_const.prodMk measurable_id))
      intro k
      rw [norm_mul]
      exact mul_le_mul (h _ ha k) (h _ hb k) (norm_nonneg _) ((norm_nonneg _).trans (h a ha k))
  have hj : Integrable (fun k => damp ε k * c * Real.cos ⟪w,k⟫) :=
    damp_integrable_of_bdd he measurable_const (fun _ => le_rfl) w
  unfold dampFT invCos heat
  simp_rw [mul_sub, sub_mul]
  rw [integral_sub hi hj, sub_div]
  simp_rw [mul_right_comm (damp ε _) c, integral_mul_const]
  unfold damp
  rw [gaussian_cos_integral w he]
  ring

private def Pays (c : ℝ) (f : PairSpace → ℝ) : Prop :=
  Integrable f ∧ 0 ≤ c + ∫ z, f z

private theorem pays_sum {ι : Type} [Fintype ι] {c : ι → ℝ} {f : ι → PairSpace → ℝ}
    (h : ∀ i, Pays (c i) (f i)) : Pays (∑ i, c i) (fun z => ∑ i, f i z) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1), ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg (fun i _ => (h i).2)

private theorem pays_add {c d : ℝ} {f g : PairSpace → ℝ} (hf : Pays c f) (hg : Pays d g) :
    Pays (c+d) (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1]
  linarith only [hf.2,hg.2]

private theorem row_psd {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
    {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ} (h : Dictionary u K)
    (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (m : ModMode) (v : Option ι → ℝ) :
    Pays (v none ^ 2 * ∫ x, cutMoment γ n x)
      (modulated γ n m (fun a b w => rowK K v a b ‖w‖)) := by
  obtain ⟨C,hc,hb⟩ := amp_bdd h v
  let J (ε : ℝ) := modulated γ n m (fun a b => dampFT ε (rowOff u v a b))
  let V (ε : ℝ) := modulated γ n m (fun _ _ w => heat ε ‖w‖)
  let M (ε : ℝ) := modulated γ n m
    (fun a b => dampFT ε (fun k => amp u v a k * amp u v b k))
  have hp (ε : ℝ) (he : 0 < ε) : Pays ((v none)^2 * ∫ x, cutMoment γ n x) (J ε) := by
    have hi : Integrable (M ε) ∧ 0 ≤ ∫ z, M ε z :=
      modulated_psd γ hn he m _ (amp_meas h v) C hc hb
    have hj : Integrable (V ε) ∧ (∫ z, V ε z) ≤ ∫ x, cutMoment γ n x :=
      heat_contact γ hn he m
    have eq : J ε = fun z => M ε z - (v none)^2 * V ε z := by
      funext z
      by_cases hz : z ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
      · dsimp only [J, M, V, modulated]
        rw [show rowOff u v (densityScale γ z.1) (densityScale γ z.2) =
          fun k => amp u v (densityScale γ z.1) k * amp u v (densityScale γ z.2) k - v none ^ 2
          from rfl, damp_row (amp_meas h v) hb (cut_pos hn hz.1) (cut_pos hn hz.2) he]
        ring
      · simp [J, M, V, modulated, cutHole, hz]
    rw [eq]
    refine ⟨hi.1.sub (hj.1.const_mul _), ?_⟩
    rw [integral_sub hi.1 (hj.1.const_mul _), integral_const_mul]
    linarith only [hi.2, mul_le_mul_of_nonneg_left hj.2 (sq_nonneg (v none))]
  obtain ⟨hi,ht⟩ := mod_limit γ hn m (row_limit h v n) (fun ε he => (hp ε he).1)
  exact ⟨hi, ge_of_tendsto (ht.const_add _) (eventually_mem_nhdsWithin.mono
    fun ε he => (hp ε he).2)⟩

private theorem block_psd {ι : Type} [Fintype ι] {u : ι → ℝ → Space → ℝ}
    {K : ℝ → ℝ → ℝ → Option ι → Option ι → ℝ} (h : Dictionary u K)
    (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (B : MellinBlock ι) :
    Pays ((∑ l, (B.v0 l)^2) * ∫ x, cutMoment γ n x)
      (fun z => mellinBlockKernel B K (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ *
        cutHole γ n z) := by
  simp only [mellinBlockKernel, Finset.sum_mul]
  exact pays_sum (fun l => row_psd h γ hn B.mode (B.coeff l))

private def offCost (γ : FiniteRankRDM N) (n : ℝ) (s : MellinCertSpec) (z : PairSpace) :=
  mellinOffDiagKernel s (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ * cutHole γ n z

private theorem off_psd (γ : FiniteRankRDM N) {n : ℝ} (hn : 0 < n) (s : MellinCertSpec) :
    Pays (c0 s * ∫ x, cutMoment γ n x) (offCost γ n s) := by
  unfold offCost c0 mellinOffDiagKernel
  simpa only [add_mul, Finset.sum_mul] using
    pays_add (pays_sum fun i => block_psd (h_dict s.p_pos) γ hn (s.E i))
      (pays_sum fun i => block_psd (y_dict s.a_pos) γ hn (s.Y i))

/-- The contact charge and the signed off-diagonal pairing on the same truncation. -/
theorem mellin_contact_psd_on_truncation (γ : FiniteRankRDM N) (s : MellinCertSpec)
    {n : ℝ} (hn : 0 < n) :
    let S := mellinTruncation γ n
    0 ≤ c0 s * (∫ x in S, density γ x ^ (4/3:ℝ)) +
      ∫ z : PairSpace in S ×ˢ S,
        mellinOffDiagKernel s (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ *
          exchangeHole γ z.1 z.2 := by
  intro S
  have hs := mellinTruncation_nullMeasurable γ n
  have h := (off_psd γ hn s).2
  unfold cutMoment offCost cutHole at h
  simp_rw [scale_four_eq, integral_indicator₀ hs] at h
  have hs' : NullMeasurableSet (S ×ˢ S) (volume : Measure PairSpace) := hs.prod hs
  rw [← integral_indicator₀ hs']
  simp only [indicator_mul_right]
  exact h

-- The endpoint integration argument follows the scaled radial cost calculation in M1AllDensityMaster.
private theorem endpoint_qmp {s : Space → ℝ} (hs : Measurable s)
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

private def endpointCost (s : Space → ℝ) (g : ℝ → ℝ) (z : PairSpace) :=
  (s z.1)^7 * g (s z.1 * ‖z.1-z.2‖)

/-- Integration of one endpoint's majorant, with the Jacobian for a variable local scale. -/
private theorem endpointCost_integral {s : Space → ℝ} (hs : AEStronglyMeasurable s)
    (hn : ∀ x, 0 ≤ s x) (h₄ : Integrable fun x => s x ^ 4)
    {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Set.Ioi 0)) :
    Integrable (endpointCost s g) ∧
      ∫ z, endpointCost s g z =
        (4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*g u) * ∫ x, s x ^ 4 := by
  let G (z : Space) := g ‖z‖
  have hG : Integrable G := (integrable_fun_norm_addHaar volume).2 (by simpa [Space] using hgint)
  let t (x : Space) := if hs.mk s x = 0 then 1 else hs.mk s x
  have ht : Measurable t := Measurable.ite (measurableSet_eq_fun hs.measurable_mk measurable_const)
    measurable_const hs.measurable_mk
  have htn (x) : t x ≠ 0 := by dsimp [t]; split <;> simp_all
  have hm := hG.aestronglyMeasurable.comp_quasiMeasurePreserving (endpoint_qmp ht htn)
  have hm' : AEStronglyMeasurable (endpointCost s g) := by
    refine ((hs.comp_fst.pow 7).mul hm).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space)) (ν := (volume : Measure Space))).ae hs.ae_eq_mk] with z hz
    change (s z.1)^7 * G (t z.1 • (z.1-z.2)) = _
    simp only [endpointCost, G, t, ← hz, norm_smul, Real.norm_eq_abs]
    by_cases h : s z.1 = 0
    · simp [h]
    · simp [h, abs_of_nonneg (hn _)]
  have row (x : Space) : Integrable (fun y => endpointCost s g (x,y)) ∧
      ∫ y, endpointCost s g (x,y) = s x ^ 4 * ∫ z, G z := by
    by_cases h : s x = 0
    · simp [endpointCost, h]
    let K (z : Space) := G (s x • z)
    have he (y : Space) : endpointCost s g (x,y) = s x ^ 7 * K (x-y) := by
      simp [endpointCost, K, G, norm_smul, abs_of_nonneg (hn _)]
    simp_rw [he]
    refine ⟨((hG.comp_smul h).comp_sub_left x).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_left_eq_self K volume x]
    have hk := Measure.integral_comp_smul_of_nonneg volume G (s x) (hR := hn x)
    simp [Space] at hk
    change (∫ z, K z) = _ at hk
    rw [hk]
    field_simp
  have hi : Integrable (endpointCost s g) := by
    apply (integrable_prod_iff hm').2
    refine ⟨.of_forall fun x => (row x).1, ?_⟩
    have hn' (x y : Space) : ‖endpointCost s g (x,y)‖ = endpointCost s g (x,y) :=
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hn x) 7) (hg _ (mul_nonneg (hn x) (norm_nonneg _))))
    simp_rw [hn', fun x => (row x).2]
    exact h₄.mul_const _
  refine ⟨hi, ?_⟩
  rw [show (∫ z, endpointCost s g z) = _ from integral_prod _ hi]
  simp_rw [fun x => (row x).2]
  rw [integral_mul_const, mul_comm, ← radial_integral_three]

private def cutEnergy (γ : FiniteRankRDM N) (n : ℝ) (z : PairSpace) :=
  coulombHalf z.1 z.2 * cutHole γ n z

private theorem cutEnergy_nn (γ : FiniteRankRDM N) (n : ℝ) (z : PairSpace) :
    0 ≤ cutEnergy γ n z :=
  mul_nonneg (by unfold coulombHalf; positivity) (cutHole_nn γ n z)

private theorem cut_estimate (γ : FiniteRankRDM N) (spec : MellinCertSpec)
    {n α : ℝ} (hn : 0 < n) (hα : 0 < α) {g : ℝ → ℝ}
    (hg : ∀ u ≥ 0, 0 ≤ g u) (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Ioi 0))
    (hred : MellinReducedOK spec α g)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ)) :
    Integrable (cutEnergy γ n) ∧
    (∫ z, cutEnergy γ n z) ≤ (α + c0 spec + 4*Real.pi*∫ u in Ioi (0:ℝ), u^2*g u) *
      ∫ x, density γ x ^ (4/3:ℝ) := by
  let F := mellinOffDiagKernel spec
  have hsym := mellinOffDiagKernel_symm spec
  have hscale := mellinOffDiagKernel_scale spec
  let s := densityScale γ
  have hs (x) : 0 ≤ s x := Real.rpow_nonneg (density_nonneg γ _) _
  have hm : AEStronglyMeasurable s := (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp_aestronglyMeasurable (density_integrable γ).aestronglyMeasurable
  let L (x : Space) := α*s x
  let K (x y : Space) := F (s x) (s y) ‖x-y‖
  have hc (x) : L x * density γ x = α*s x ^ 4 := by
    rw [← scale_cube_eq γ x]; dsimp [L, s]; ring
  have h₄ : Integrable fun x => s x ^ 4 := by
    simpa only [s, scale_four_eq] using hρ
  obtain ⟨hD, he⟩ := endpointCost_integral hm hs h₄ hg hgint
  let D := endpointCost s g
  let E (z : PairSpace) := density γ z.1*density γ z.2*dualSlack L K z.1 z.2
  have hDpos (x y : Space) : 0 ≤ D (x,y) :=
    mul_nonneg (pow_nonneg (hs _) 7) (hg _ (mul_nonneg (hs _) (norm_nonneg _)))
  have hbound : ∀ᵐ z : PairSpace, E z ≤ (1/2:ℝ) * (D z + D z.swap) := by
    filter_upwards [ae_distinct] with ⟨x,y⟩ hxy
    change density γ x*density γ y * _ ≤ (1/2:ℝ)*(D (x,y) + D (y,x))
    rw [← scale_cube_eq γ x, ← scale_cube_eq γ y]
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
    dsimp [dualSlack, L, K, coulombHalf, D, endpointCost]
    rw [norm_sub_rev y x]
    rw [show (α*s x+α*s y)/2 = α/2*(s x+s y) by ring, one_div_mul_eq_div]
    exact hl
  change Integrable D at hD
  have hS : Integrable (fun z : PairSpace => D z.swap) := hD.swap
  have hDS : Integrable (fun z : PairSpace => D z + D z.swap) := hD.add hD.swap
  let W (z : PairSpace) := L z.1 * exchangeHole γ z.1 z.2
  let B := offCost γ n spec
  have hK : Integrable B := (off_psd γ hn spec).1
  let A := cutEnergy γ n
  have hW : Integrable W := by
    simpa only [W, L, mul_assoc] using (densityScale_weightedHole_integrable γ hρ).const_mul α
  have hWs : Integrable (fun z : PairSpace => W z.swap) := hW.swap
  let U (z : PairSpace) := (1/2:ℝ)*(W z+W z.swap) + (1/2:ℝ)*(D z+D z.swap) - B z
  have hU : Integrable U := (((hW.add hWs).const_mul _).add (hDS.const_mul _)).sub hK
  have hu : ∀ᵐ z : PairSpace, A z ≤ U z := by
    filter_upwards [hbound] with ⟨x,y⟩ hh
    by_cases hz : (x,y) ∈ mellinTruncation γ n ×ˢ mellinTruncation γ n
    · simp only [A, U, B, cutEnergy, offCost, cutHole, indicator_of_mem hz]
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
    · have wn (z : PairSpace) : 0 ≤ W z :=
        mul_nonneg (mul_nonneg hα.le (hs _)) (exchangeHole_nonneg γ _ _)
      simp only [A, U, B, cutEnergy, offCost, cutHole, indicator_of_notMem hz, mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg (wn _) (wn _)))
        (mul_nonneg (by norm_num) (add_nonneg (hDpos x y) (hDpos y x)))
  have hA : Integrable A := by
    apply hU.mono'
    · exact (measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)
        ).aestronglyMeasurable.mul (cutHole_int γ n).aestronglyMeasurable
    · filter_upwards [hu] with z hz
      exact (Real.norm_of_nonneg (mul_nonneg (by unfold coulombHalf; positivity)
        (cutHole_nn γ n z))).le.trans hz
  refine ⟨hA, ?_⟩
  have hb := integral_mono_ae hA hU hu
  have hcost : (∫ x, cutMoment γ n x) ≤ ∫ x, s x ^ 4 := by
    apply integral_mono (cutMoment_int γ hn) h₄
    intro x
    by_cases hx : x ∈ mellinTruncation γ n
    · rw [cutMoment, indicator_of_mem hx]
    · rw [cutMoment, indicator_of_notMem hx]; positivity
  have hbpos : 0 ≤ c0 spec * (∫ x, s x ^ 4) + ∫ z : PairSpace, B z :=
    (off_psd γ hn spec).2.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hcost (c0_nonneg spec)) _)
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
  simp_rw [← scale_four_eq γ]
  change (∫ z, A z) ≤ _ * ∫ x, s x ^ 4
  linarith only [hb, hbpos, hwcost]

private theorem truncation_mono (γ : FiniteRankRDM N) {m n : ℝ} (hm : 0 < m) (h : m ≤ n) :
    mellinTruncation γ m ⊆ mellinTruncation γ n :=
  fun _ hx => ⟨hx.1.trans h, (one_div_le_one_div_of_le hm h).trans hx.2.1, hx.2.2.trans h⟩

private theorem cut_inclusion (γ : FiniteRankRDM N) (z : PairSpace)
    (hh : 0 < exchangeHole γ z.1 z.2) :
    ∃ m : ℕ, z ∈ mellinTruncation γ ((m:ℝ)+1) ×ˢ mellinTruncation γ ((m:ℝ)+1) := by
  have h := hh.trans_le (exchangeHole_le_density_mul γ _ _)
  have hx : 0 < densityScale γ z.1 := Real.rpow_pos_of_pos
    (pos_of_mul_pos_left h (density_nonneg γ _)) _
  have hy : 0 < densityScale γ z.2 := Real.rpow_pos_of_pos
    (pos_of_mul_pos_right h (density_nonneg γ _)) _
  let A (x : Space) := max ‖x‖ (max (densityScale γ x) (densityScale γ x)⁻¹)
  obtain ⟨m,hm⟩ := exists_nat_ge (max (A z.1) (A z.2))
  have hmem (x : Space) (hax : 0 < densityScale γ x) (ha : A x ≤ m) :
      x ∈ mellinTruncation γ ((m:ℝ)+1) := by
    obtain ⟨h1,h2,h3⟩ := (show ‖x‖ ≤ m ∧ densityScale γ x ≤ m ∧
        (densityScale γ x)⁻¹ ≤ m from by simpa [A] using ha)
    refine ⟨by linarith, ?_, by linarith⟩
    rw [one_div, inv_le_comm₀ (by positivity) hax]
    linarith
  exact ⟨m, hmem _ hx (le_trans (le_max_left _ _) hm), hmem _ hy (le_trans (le_max_right _ _) hm)⟩

private theorem cut_lintegral (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤
      ⨆ m : ℕ, ∫⁻ z, ENNReal.ofReal (cutEnergy γ ((m:ℝ)+1) z) := by
  let f (m : ℕ) (z : PairSpace) := ENNReal.ofReal (cutEnergy γ ((m:ℝ)+1) z)
  have hf (m : ℕ) : AEMeasurable (f m) :=
    ((show Measurable (fun z : PairSpace => coulombHalf z.1 z.2) by
      unfold coulombHalf; fun_prop).aemeasurable.mul (cutHole_int γ _).aemeasurable).ennreal_ofReal
  have hm (z : PairSpace) : Monotone fun m => f m z := by
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    by_cases hi : z ∈ mellinTruncation γ ((i:ℝ)+1) ×ˢ mellinTruncation γ ((i:ℝ)+1)
    · have hs := truncation_mono γ (show 0 < (i:ℝ)+1 by positivity) (show (i:ℝ)+1 ≤ (j:ℝ)+1 by gcongr)
      have hj : z ∈ mellinTruncation γ ((j:ℝ)+1) ×ˢ mellinTruncation γ ((j:ℝ)+1) := ⟨hs hi.1,hs hi.2⟩
      simp only [cutEnergy, cutHole, indicator_of_mem hi, indicator_of_mem hj, le_refl]
    · exact (show cutEnergy γ ((i:ℝ)+1) z = 0 by
        simp [cutEnergy, cutHole, hi]).le.trans (cutEnergy_nn γ _ _)
  rw [← lintegral_iSup' hf (.of_forall hm)]
  apply lintegral_mono
  intro z
  rcases (exchangeHole_nonneg γ z.1 z.2).eq_or_lt with hz | hz
  · simp [← hz]
  obtain ⟨m,h⟩ := cut_inclusion γ z hz
  exact le_iSup_of_le m (by simp only [f, cutEnergy, cutHole, indicator_of_mem h, le_refl])

/-- Finite-rank exchange estimate, allowing the density moment to be infinite. -/
theorem m1_mellin_contact_bound_ennreal (γ : FiniteRankRDM N) (spec : MellinCertSpec)
    {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Ioi 0)) (hred : MellinReducedOK spec α g) :
    extendedExchangeMagnitude γ ≤
      ENNReal.ofReal (α + c0 spec + 4*Real.pi*∫ u in Ioi (0:ℝ), u^2*g u) *
        extendedDensityMoment γ := by
  let D (x : Space) := density γ x ^ (4/3:ℝ)
  let c := α + c0 spec + 4*Real.pi*∫ u in Ioi (0:ℝ), u^2*g u
  have hc : 0 < c := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hα (c0_nonneg _))
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
      fun x hx => mul_nonneg (sq_nonneg _) (hg x hx.le)))
  have hd (x) : 0 ≤ D x := Real.rpow_nonneg (density_nonneg γ _) _
  change extendedExchangeMagnitude γ ≤ ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (D x)
  by_cases hi : Integrable D
  · apply (cut_lintegral γ).trans
    apply iSup_le
    intro m
    obtain ⟨he,hle⟩ := cut_estimate γ spec (by positivity : 0 < (m:ℝ)+1) hα hg hgint hred hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hd),
      ← ofReal_integral_eq_lintegral_ofReal he (.of_forall (cutEnergy_nn γ _)),
      ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal hle
  · have hm : AEStronglyMeasurable D :=
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 4/3)).comp_aestronglyMeasurable
        (density_integrable γ).aestronglyMeasurable
    have ht : (∫⁻ x, ENNReal.ofReal (D x)) = ⊤ := by
      by_contra hfin
      exact hi ((lintegral_ofReal_ne_top_iff_integrable hm (.of_forall hd)).mp hfin)
    simp [ht, (ENNReal.ofReal_pos.mpr hc).ne']

/-- Real-valued estimate on the finite density moment domain. -/
theorem m1_mellin_contact_bound_of_integrable (γ : FiniteRankRDM N) (spec : MellinCertSpec)
    {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Ioi 0)) (hred : MellinReducedOK spec α g)
    (hρ : Integrable fun x => density γ x ^ (4/3:ℝ)) :
    exchangeMagnitude γ ≤ (α + c0 spec + 4*Real.pi*∫ u in Ioi (0:ℝ), u^2*g u) *
      ∫ x, density γ x ^ (4/3:ℝ) := by
  let E (z : PairSpace) := coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  have hm : AEStronglyMeasurable E := (measurable_const.div
    (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable.mul
      (exchangeHole_integrable γ).aestronglyMeasurable
  have hn : 0 ≤ᵐ[volume] E := .of_forall fun _ =>
    mul_nonneg (by unfold coulombHalf; positivity) (exchangeHole_nonneg γ _ _)
  have h := m1_mellin_contact_bound_ennreal γ spec hα hg hgint hred
  have hc : 0 ≤ α + c0 spec + 4*Real.pi*∫ u in Ioi (0:ℝ), u^2*g u :=
    add_nonneg (add_nonneg hα.le (c0_nonneg _)) (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (sq_nonneg _) (hg x hx.le)))
  have hd (x) : 0 ≤ density γ x ^ (4/3:ℝ) := Real.rpow_nonneg (density_nonneg γ _) _
  unfold extendedDensityMoment extendedExchangeMagnitude at h
  rw [← ofReal_integral_eq_lintegral_ofReal hρ (.of_forall hd), ← ENNReal.ofReal_mul hc] at h
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp
    (ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, show (∫ z, E z) = _ from integral_prod E hi] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hd))).mp h

/-- Countably many orthonormal orbitals and summable occupations in [0,1]. -/
structure CountableFiniteTraceRDM where
  occ : ℕ → ℝ
  occ_bounds : ∀ i, 0 ≤ occ i ∧ occ i ≤ 1
  finite_trace : Summable occ
  φ : ℕ → Space → ℂ
  overlap_integrable : ∀ i j, Integrable (fun x => conj (φ i x) * φ j x)
  orthonormal : ∀ i j, ∫ x, conj (φ i x) * φ j x = if i = j then 1 else 0

def traceSection (γ : CountableFiniteTraceRDM) (m : ℕ) : FiniteRankRDM m where
  occ i := γ.occ i.val
  occ_bounds i := γ.occ_bounds i.val
  φ i := γ.φ i.val
  overlap_integrable i j := γ.overlap_integrable i.val j.val
  orthonormal i j := by simpa [Fin.val_inj] using γ.orthonormal i.val j.val

private def traceWeight (γ : CountableFiniteTraceRDM) (i : ℕ) (x : Space) :=
  γ.occ i * ‖γ.φ i x‖^2

def countableDensity (γ : CountableFiniteTraceRDM) (x : Space) : ℝ := ∑' i, traceWeight γ i x

def countableGamma (γ : CountableFiniteTraceRDM) (x y : Space) : ℂ :=
  ∑' i, (γ.occ i : ℂ) * γ.φ i x * conj (γ.φ i y)

def countableDensityMoment (γ : CountableFiniteTraceRDM) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (countableDensity γ x ^ (4/3:ℝ))

def countableExchangeMagnitude (γ : CountableFiniteTraceRDM) : ℝ≥0∞ :=
  ∫⁻ z : PairSpace, ENNReal.ofReal (coulombHalf z.1 z.2 * ‖countableGamma γ z.1 z.2‖^2)

private theorem traceWeight_nn (γ : CountableFiniteTraceRDM) (i : ℕ) (x : Space) :
    0 ≤ traceWeight γ i x := mul_nonneg (γ.occ_bounds i).1 (sq_nonneg _)

private theorem traceWeight_sum (γ : CountableFiniteTraceRDM) :
    ∀ᵐ x, Summable fun i => traceWeight γ i x := by
  have ht (i : ℕ) : Integrable (traceWeight γ i) ∧ (∫ x, traceWeight γ i x) = γ.occ i := by
    have he (x : Space) : (conj (γ.φ i x) * γ.φ i x).re = ‖γ.φ i x‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    refine ⟨((γ.overlap_integrable i i).re.congr (.of_forall he)).const_mul _, ?_⟩
    unfold traceWeight
    simp_rw [integral_const_mul, ← he]
    rw [show (∫ x, (conj (γ.φ i x) * γ.φ i x).re) =
        (∫ x, conj (γ.φ i x) * γ.φ i x).re from integral_re (γ.overlap_integrable i i),
      γ.orthonormal]
    simp
  let d (i : ℕ) (x : Space) := ENNReal.ofReal (traceWeight γ i x)
  have hm (i) : AEMeasurable (d i) := (ht i).1.aemeasurable.ennreal_ofReal
  have he (i) : (∫⁻ x, d i x) = ENNReal.ofReal (γ.occ i) := by
    unfold d
    rw [← ofReal_integral_eq_lintegral_ofReal (ht i).1 (.of_forall (traceWeight_nn γ i)), (ht i).2]
  have hn : (∫⁻ x, ∑' i, d i x) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [he]
    exact γ.finite_trace.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hn] with x hx
  simpa only [d, ENNReal.toReal_ofReal (traceWeight_nn γ _ _)] using ENNReal.summable_toReal hx.ne

private theorem trace_partial (γ : CountableFiniteTraceRDM) (m : ℕ) (x : Space) :
    density (traceSection γ m) x = ∑ i ∈ Finset.range m, traceWeight γ i x :=
  Fin.sum_univ_eq_sum_range (fun i => traceWeight γ i x) m

theorem countable_density_convergence (γ : CountableFiniteTraceRDM) :
    ∀ᵐ x, Monotone (fun m => density (traceSection γ m) x) ∧
      Tendsto (fun m => density (traceSection γ m) x) atTop (𝓝 (countableDensity γ x)) := by
  filter_upwards [traceWeight_sum γ] with x hx
  simp_rw [trace_partial]
  exact ⟨fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => traceWeight_nn γ i x), hx.hasSum.tendsto_sum_nat⟩

theorem countable_exchangeHole_convergence (γ : CountableFiniteTraceRDM) :
    ∀ᵐ z : PairSpace, Tendsto (fun m => exchangeHole (traceSection γ m) z.1 z.2)
      atTop (𝓝 (‖countableGamma γ z.1 z.2‖^2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (traceWeight_sum γ),
    Measure.quasiMeasurePreserving_snd.ae (traceWeight_sum γ)] with z hx hy
  let f (i : ℕ) := (γ.occ i : ℂ) * γ.φ i z.1 * conj (γ.φ i z.2)
  have hf : Summable f := by
    refine (hx.add hy).of_norm_bounded ?_
    intro i
    simp only [f, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (γ.occ_bounds i).1, traceWeight]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (γ.occ_bounds i).1
    nlinarith [sq_nonneg (‖γ.φ i z.1‖ - ‖γ.φ i z.2‖), sq_nonneg ‖γ.φ i z.1‖,
      sq_nonneg ‖γ.φ i z.2‖]
  have e (m) : gamma (traceSection γ m) z.1 z.2 = ∑ i ∈ Finset.range m, f i :=
    Fin.sum_univ_eq_sum_range f m
  simp_rw [exchangeHole, e]
  exact hf.hasSum.tendsto_sum_nat.norm.pow 2

/-- Transfer a uniform bound along spectral sections without monotonicity of the exchange hole. -/
theorem countable_trace_fatou (γ : CountableFiniteTraceRDM) {C : ℝ≥0∞}
    (h : ∀ m, extendedExchangeMagnitude (traceSection γ m) ≤
      C * extendedDensityMoment (traceSection γ m)) :
    countableExchangeMagnitude γ ≤ C * countableDensityMoment γ := by
  let E (m : ℕ) (z : PairSpace) := ENNReal.ofReal (coulombHalf z.1 z.2 *
    exchangeHole (traceSection γ m) z.1 z.2)
  have hm (m) : AEMeasurable (E m) :=
    ((show Measurable (fun z : PairSpace => coulombHalf z.1 z.2) by
      unfold coulombHalf; fun_prop).aemeasurable.mul
        (exchangeHole_integrable (traceSection γ m)).aemeasurable).ennreal_ofReal
  have hle (m) : extendedDensityMoment (traceSection γ m) ≤ countableDensityMoment γ := by
    apply lintegral_mono_ae
    filter_upwards [countable_density_convergence γ] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (density_nonneg _ _)
      (ge_of_tendsto hx.2 ((eventually_ge_atTop m).mono fun _ he => hx.1 he)) (by norm_num))
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault)
      (.of_forall fun m => (h m).trans (mul_le_mul_right (hle m) C)))))
  apply lintegral_mono_ae
  filter_upwards [countable_exchangeHole_convergence γ] with z hz
  exact (ENNReal.tendsto_ofReal (hz.const_mul (coulombHalf z.1 z.2))).liminf_eq.symm.le

/-- Countable finite-trace exchange bound for any certificate satisfying the reduced inequality. -/
theorem m1_mellin_contact_bound_countable_trace (γ : CountableFiniteTraceRDM)
    (spec : MellinCertSpec) {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : ∀ u ≥ 0, 0 ≤ g u)
    (hgint : IntegrableOn (fun u : ℝ => u^2*g u) (Ioi 0)) (hred : MellinReducedOK spec α g) :
    countableExchangeMagnitude γ ≤
      ENNReal.ofReal (α + c0 spec + 4*Real.pi*∫ u in Ioi (0:ℝ), u^2*g u) *
        countableDensityMoment γ :=
  countable_trace_fatou γ fun m =>
    m1_mellin_contact_bound_ennreal (traceSection γ m) spec hα hg hgint hred
end PerdewSunSchurPSD
