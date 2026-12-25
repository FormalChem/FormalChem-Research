module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! Cubic angular majorization and the configuration inequality for s = 89/20.
The ordered estimate retains the dipole until the two orientations are paired. -/

namespace AtomicIonization.Unconditional

open AtomicIonization.Universal MeasureTheory Filter
open scoped InnerProductSpace Topology

noncomputable section

private theorem hpsDeriv (p : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => y ^ p) x =
      (∏ i ∈ Finset.range n, (p - (i : ℝ))) * x^(p-n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun y : ℝ => y ^ p) =ᶠ[𝓝 x]
        (fun y => (∏ i ∈ Finset.range n, (p - (i:ℝ))) * y^(p-n)) := by
      filter_upwards [eventually_gt_nhds hx] with y hy using ih hy
    rw [iteratedDeriv_succ,he.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := p-n) (Or.inl hx.ne')).const_mul _).deriv,
      Finset.prod_range_succ,Nat.cast_succ,sub_add_eq_sub_sub,mul_assoc]

def hpsCubic (p u h : ℝ) : ℝ :=
  u^p + p * u^(p-1) * h + p*(p-1)/2 * u^(p-2) * h^2 +
    p*(p-1)*(p-2)/6 * u^(p-3) * h^3

private theorem hpsRemainder (p : ℝ) {u h : ℝ} (hu : 0 < u) (hh : 0 < u+h) :
    ∃ y : ℝ, 0 < y ∧ (u+h)^p - hpsCubic p u h =
      p*(p-1)*(p-2)*(p-3) * y^(p-4) * h^4 / 24 := by
  by_cases he : u = u+h
  · have hz : h = 0 := by linarith
    exact ⟨u,hu,by simp [hz,hpsCubic]⟩
  have hc : ContDiffOn ℝ ((3 : ℕ) + 1) (fun t : ℝ => t^p) (Set.uIcc u (u+h)) := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le (lt_min hu hh) hx.1
    exact (Real.contDiffAt_rpow_const (n := 4) (Or.inl hx'.ne')).contDiffWithinAt
  obtain ⟨y,hy,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) he hc
  have hy' : 0 < y := (lt_min hu hh).trans hy.1
  refine ⟨y,hy',?_⟩
  have hd (n : ℕ) : iteratedDerivWithin n (fun t : ℝ => t^p) (Set.uIcc u (u+h)) u =
      (∏ i ∈ Finset.range n, (p - (i:ℝ))) * u^(p-n) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      (Real.contDiffAt_rpow_const (Or.inl hu.ne')) Set.left_mem_uIcc,hpsDeriv p n hu]
  rw [taylorWithinEval_succ _ 2,taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,
    taylor_within_zero_eval,hd,hd,hd,hpsDeriv p _ hy'] at hr
  norm_num [Finset.prod_range_succ,Nat.factorial,smul_eq_mul] at hr
  unfold hpsCubic
  linear_combination hr

private theorem hpsCubic_upper {u h : ℝ} (hu : 0 < u) (hh : 0 < u+h) :
    (u+h)^(89/40:ℝ) ≤ hpsCubic (89/40) u h := by
  obtain ⟨y,hy,he⟩ := hpsRemainder (89/40) hu hh
  rw [← sub_nonpos,he]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)) (by norm_num)

private theorem hpsCubic_lower {h : ℝ} (hh : 0 < 1+h) :
    hpsCubic (89/20) 1 h ≤ (1+h)^(89/20:ℝ) := by
  obtain ⟨y,hy,he⟩ := hpsRemainder (89/20) zero_lt_one hh
  rw [← sub_nonneg,he]
  norm_num
  positivity

/-- The cubic majorant is valid on the full angular interval. -/
theorem hpsTaylor_upper {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) (ht : |t| ≤ 1) :
    let p : ℝ := 89/40
    let u := 1 + r^2
    (u + 2*r*t)^p ≤ u^p + 2*p*r*u^(p-1)*t + 2*p*(p-1)*r^2*u^(p-2)*t^2 +
      (4/3)*p*(p-1)*(p-2)*r^3*u^(p-3)*t^3 := by
  intro p u
  have h : 4/9 ≤ u+2*r*t := by
    unfold u
    nlinarith [(abs_le.mp ht).1]
  refine (hpsCubic_upper (u := u) (h := 2*r*t) (by unfold u; positivity) (by linarith)).trans_eq ?_
  unfold hpsCubic p
  ring

/-- Legendre coefficients of the angular Taylor polynomial at p = 89/40. -/
def hpsMonopole (r : ℝ) : ℝ :=
  (1+r^2)^(89/40:ℝ) + 4361/2400 * r^2 * (1+r^2)^(9/40:ℝ)

def hpsDipole (r : ℝ) : ℝ :=
  89/20 * r * (1+r^2)^(49/40:ℝ) + 39249/80000 * r^3 * (1+r^2)^(-31/40:ℝ)

def hpsQuadrupole (r : ℝ) : ℝ := 4361/1200 * r^2 * (1+r^2)^(9/40:ℝ)

def hpsOctupole (r : ℝ) : ℝ := 13083/40000 * r^3 * (1+r^2)^(-31/40:ℝ)

theorem hpsDipole_pos {r : ℝ} (hr : 0 < r) : 0 < hpsDipole r := by
  unfold hpsDipole
  positivity

theorem hpsLegendre_cubic (r t : ℝ) :
    let p : ℝ := 89/40
    let u := 1 + r^2
    u^p + 2*p*r*u^(p-1)*t + 2*p*(p-1)*r^2*u^(p-2)*t^2 +
      (4/3)*p*(p-1)*(p-2)*r^3*u^(p-3)*t^3 =
    hpsMonopole r * legendre 0 t + hpsDipole r * legendre 1 t +
      hpsQuadrupole r * legendre 2 t + hpsOctupole r * legendre 3 t := by
  have h3 : legendre 3 t = (5*t^3-3*t)/2 := by
    have h := legendre_recurrence 1 t
    norm_num [legendre_one,legendre_two] at h
    linarith only [h]
  dsimp
  rw [h3,legendre_zero,legendre_one,legendre_two]
  unfold hpsMonopole hpsDipole hpsQuadrupole hpsOctupole
  norm_num
  ring

private theorem angular_cubic (a b c d : ℝ) :
    (1/2 : ℝ) * (∫ t in (-1:ℝ)..1, a + b*t + c*t^2 + d*t^3) = a + c/3 := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 :=
    hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow,integral_pow,smul_eq_mul]
  norm_num
  ring

theorem hpsDenominator_lower {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    1 + 2047/800*r^2 ≤ hpsAverage (69/20) r := by
  let s : ℝ := 89/20
  have ha := angular_cubic 1 (s*r) (s*(s-1)/2*r^2) (s*(s-1)*(s-2)/6*r^3)
  have he : 1 + 2047/800*r^2 = 1 + s*(s-1)/2*r^2/3 := by unfold s; ring
  rw [← hpsAverage_denominator hr,he,← ha]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop (disch := norm_num)) _ _) ?_
  intro t ht
  have hh : 0 < 1 + r*t := by nlinarith [ht.1]
  refine le_trans (le_of_eq ?_) (hpsCubic_lower hh)
  simp only [hpsCubic,Real.one_rpow,s]
  ring

theorem hpsAverage_le_monopole {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsAverage (89/20) r ≤ hpsMonopole r := by
  let p : ℝ := 89/40
  let u := 1+r^2
  have ha := angular_cubic (u^p) (2*p*r*u^(p-1)) (2*p*(p-1)*r^2*u^(p-2))
    ((4/3)*p*(p-1)*(p-2)*r^3*u^(p-3))
  have he : hpsMonopole r = u^p + 2*p*(p-1)*r^2*u^(p-2)/3 := by
    unfold hpsMonopole p u
    norm_num
    ring
  rw [← hpsAverage_interval (by norm_num) hr hr1,he,← ha,show (89:ℝ)/20/2 = 89/40 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop (disch := norm_num)) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  exact fun t ht => hpsTaylor_upper hr hr1 (abs_le.mpr ht)

private theorem hpsFractional_power (r : ℝ) :
    (1+r^2)^(9/40:ℝ) ≤ 1 + 9/40*r^2 :=
  rpow_one_add_le_one_add_mul_self (by nlinarith [sq_nonneg r]) (by norm_num) (by norm_num)

-- The same cubic upper bound at u = 1 also controls the power of 1 + r².
theorem hpsMonopole_bound {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsMonopole r ≤ 1 + 9701/2400*r^2 + 231133/128000*r^4 := by
  have hs : r^2 ≤ 1/9 := by nlinarith
  have h := hpsCubic_upper zero_lt_one (show 0 < 1+r^2 by positivity)
  simp only [hpsCubic,Real.one_rpow] at h
  unfold hpsMonopole
  have hb := mul_le_mul_of_nonneg_left (hpsFractional_power r)
    (show 0 ≤ 4361/2400*r^2 by positivity)
  have ht : r^6 ≤ r^4 * (1/9) := by
    rw [show r^6 = r^4 * r^2 by ring]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  linarith only [h,hb,ht,pow_nonneg hr.le 4]

theorem hpsMonopole_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsMonopole r ≤ (1 + 89/60*r^2) * hpsAverage (69/20) r := by
  refine (hpsMonopole_bound hr hr1).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hpsDenominator_lower hr hr1) (by positivity)))
  have h : (231133:ℝ)/128000 < 182183/48000 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right h.le (pow_nonneg hr.le 4)]

theorem hpsHigher_channels {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsQuadrupole r / 5 + hpsOctupole r / 7 ≤
      (184147/80000 - 89/60 - 2317/40000)*r^2 := by
  have hs : r^2 ≤ 1/9 := by nlinarith
  have h2 : (1+r^2)^(9/40:ℝ) ≤ 1 + (9/40)/9 :=
    (hpsFractional_power r).trans (by linarith)
  have h3 : (1+r^2)^(-31/40:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by norm_num)
  unfold hpsQuadrupole hpsOctupole
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h3 (pow_nonneg hr.le 3),
    mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)]

theorem hpsChannels_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsMonopole r + hpsQuadrupole r / 5 + hpsOctupole r / 7 ≤
      (1 + 184147/80000*r^2) * hpsAverage (69/20) r := by
  have hd : 1 ≤ hpsAverage (69/20) r :=
    le_trans (by nlinarith [sq_nonneg r]) (hpsDenominator_lower hr hr1)
  linarith only [hpsMonopole_le hr hr1,hpsHigher_channels hr hr1,
    mul_le_mul_of_nonneg_left hd (sq_nonneg r),sq_nonneg r]

/-- Radial coefficient of the dipole field at fixed separation d. -/
def hpsField (r d u : ℝ) : ℝ :=
  u^(69/20:ℝ) * min (r*u) d / max (r*u) d ^ 2

theorem hpsField_small {r d u : ℝ} (hu : 0 ≤ u) (h : r*u ≤ d) :
    hpsField r d u = r*u^(89/20:ℝ)/d^2 := by
  unfold hpsField
  rw [min_eq_left h, max_eq_right h]
  have he : u^(89/20:ℝ) = u^(69/20:ℝ)*u := by
    rw [← Real.rpow_add_one' hu (by norm_num : (69:ℝ)/20+1 ≠ 0)]
    norm_num
  rw [he]
  ring

theorem hpsField_large {r d u : ℝ} (hu : 0 < u) (h : d ≤ r*u) :
    hpsField r d u = d*u^(29/20:ℝ)/r^2 := by
  unfold hpsField
  rw [min_eq_right h,max_eq_left h]
  have he : u^(29/20:ℝ) = u^(69/20:ℝ)/u^2 := by
    rw [← Real.rpow_sub_natCast hu.ne']
    norm_num
  rw [he,mul_pow]
  ring

theorem hpsField_continuous (r : ℝ) {d : ℝ} (hd : 0 < d) : Continuous (hpsField r d) := by
  unfold hpsField
  exact Continuous.div (f := fun u => u^(69/20:ℝ) * min (r*u) d) (g := fun u => max (r*u) d ^ 2)
    (by fun_prop (disch := norm_num)) (by fun_prop)
    (fun _ => (sq_pos_of_pos (lt_of_lt_of_le hd (le_max_right _ _))).ne')

theorem hpsField_increasing {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    StrictMonoOn (hpsField r d) (Set.Ici 0) := by
  have hsmall {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : r*v ≤ d) :
      hpsField r d u < hpsField r d v := by
    rw [hpsField_small hu ((mul_le_mul_of_nonneg_left huv.le hr.le).trans hv),
      hpsField_small (hu.trans huv.le) hv]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hu huv (by norm_num)) hr) (by positivity)
  have hlarge {u v : ℝ} (hu : d ≤ r*u) (huv : u < v) :
      hpsField r d u < hpsField r d v := by
    have hu0 : 0 < u := pos_of_mul_pos_right (hd.trans_le hu) hr.le
    rw [hpsField_large hu0 hu,
      hpsField_large (hu0.trans huv) (hu.trans (mul_le_mul_of_nonneg_left huv.le hr.le))]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hu0.le huv (by norm_num)) hd) (by positivity)
  intro u hu v _ huv
  rcases le_or_gt (r*v) d with hv | hv
  · exact hsmall hu huv hv
  rcases le_or_gt d (r*u) with h | h
  · exact hlarge h huv
  have he : r*(d/r) = d := by field_simp
  have h1 : u < d/r := (lt_div_iff₀ hr).mpr (by rwa [mul_comm])
  have h2 : d/r < v := (div_lt_iff₀ hr).mpr (by rwa [mul_comm])
  exact (hsmall hu h1 he.le).trans (hlarge he.ge h2)

theorem hpsField_monotone {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (x z : Position) :
    0 ≤ ⟪hpsField r d ‖x‖ • x - hpsField r d ‖z‖ • z, x-z⟫_ℝ := by
  have hn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ hpsField r d u := by
    unfold hpsField
    positivity
  have hm : MonotoneOn (fun u => hpsField r d u * u) (Set.Ici 0) := by
    intro u hu v hv huv
    exact mul_le_mul ((hpsField_increasing hr hd).monotoneOn hu hv huv) huv hu (hn v hv)
  have hp : 0 ≤ (hpsField r d ‖x‖ * ‖x‖ - hpsField r d ‖z‖ * ‖z‖) * (‖x‖-‖z‖) := by
    rcases le_total ‖z‖ ‖x‖ with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hm (norm_nonneg z) (norm_nonneg x) h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hm (norm_nonneg x) (norm_nonneg z) h)) (sub_nonpos.mpr h)
  have hb := mul_nonneg (add_nonneg (hn _ (norm_nonneg x)) (hn _ (norm_nonneg z)))
    (sub_nonneg.mpr (real_inner_le_norm x z))
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm x z]
  linarith only [hp,hb]

def angularTerm (v c z : Position) (R : ℝ) (l : ℕ) (a : ℝ) (x : Position) : ℝ :=
  a * (legendre l ⟪v,x⟫_ℝ * (1 / ‖c + R • x - z‖))

private theorem angularTerm_integrable {v : Position} (hv : ‖v‖ = 1)
    (c z : Position) {R : ℝ} (hR : 0 < R) (l : ℕ) (a : ℝ) :
    Integrable (angularTerm v c z R l a) sphereLaw := by
  have hi := hpsSphere_potential_integrable c z hR
  rw [hpsSphere,integrable_map_measure hi.aestronglyMeasurable (by fun_prop)] at hi
  refine (hi.bdd_mul (f := fun x => legendre l ⟪v,x⟫_ℝ)
    ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    (c := 1) ?_).const_mul a
  filter_upwards [sphereLaw_unit] with x hx
  exact abs_legendre_le_one l (by simpa [hv,hx] using abs_real_inner_le_norm v x)

private theorem angularTerm_le {v c z : Position} (hv : ‖v‖ = 1) (hzc : z ≠ c)
    {R : ℝ} (hR : 0 < R) (l : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, angularTerm v c z R l a x ∂sphereLaw) ≤ a / (2*(l:ℝ)+1) / ‖z-c‖ := by
  have hd := norm_sub_pos_iff.mpr hzc
  have hw := hpsUnit_norm (sub_ne_zero.mpr hzc)
  have hb : legendre l ⟪v,hpsUnit (z-c)⟫_ℝ ≤ 1 := (abs_le.mp
    (abs_legendre_le_one l (by simpa [hv,hw] using abs_real_inner_le_norm v (hpsUnit (z-c))))).2
  have hm : 0 < min R ‖z-c‖ := lt_min hR hd
  have hM : 0 < max R ‖z-c‖ := lt_of_lt_of_le hd (le_max_right _ _)
  have hl : (min R ‖z-c‖)^l / (max R ‖z-c‖)^(l+1) ≤ 1 / ‖z-c‖ := by
    rw [div_le_div_iff₀ (by positivity) hd,one_mul,pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hm.le min_le_max _) (le_max_right _ _) hd.le (by positivity)
  unfold angularTerm
  rw [integral_const_mul,hpsSphere_projection l hv hzc hR]
  calc
    _ ≤ a * ((min R ‖z-c‖)^l / (max R ‖z-c‖)^(l+1) *
        (1 / (2*(l:ℝ)+1) * 1)) := by gcongr
    _ ≤ a * ((1/‖z-c‖) * (1 / (2*(l:ℝ)+1) * 1)) := by gcongr
    _ = _ := by ring

private theorem dipole_integral {c z : Position} (hc : c ≠ 0) (hzc : z ≠ c)
    {r : ℝ} (hr : 0 < r) :
    ‖c‖^(89/20:ℝ) *
      (∫ x, angularTerm (hpsUnit c) c z (r*‖c‖) 1 (hpsDipole r) x ∂sphereLaw) =
      hpsDipole r / (3*‖z-c‖) * ⟪hpsField r ‖z-c‖ ‖c‖ • c, z-c⟫_ℝ := by
  have hu := norm_pos_iff.mpr hc
  have he : ‖c‖^(89/20:ℝ) = ‖c‖^(69/20:ℝ)*‖c‖ := by
    rw [← Real.rpow_add_one hu.ne']
    norm_num
  unfold angularTerm
  rw [integral_const_mul,hpsSphere_projection 1 (hpsUnit_norm hc) hzc (mul_pos hr hu),
    legendre_one,hpsUnit,hpsUnit,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    hpsField,he]
  rw [mul_assoc _ ‖c‖]
  simp only [Nat.cast_one,pow_one]
  field_simp
  ring

/-- Newton's bound on the unweighted shell is applied before comparing the
numerator with the angular polynomial. The excluded point has zero shell mass. -/
private theorem interaction_le_cubic {c z : Position} (hc : c ≠ 0) (hz : z ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    let F := angularTerm (hpsUnit c) c z (r*‖c‖)
    hpsInteraction c z r ≤ ‖c‖^(89/20:ℝ) *
      ((∫ x, F 0 (hpsMonopole r) x ∂sphereLaw) + (∫ x, F 1 (hpsDipole r) x ∂sphereLaw) +
       (∫ x, F 2 (hpsQuadrupole r) x ∂sphereLaw) + (∫ x, F 3 (hpsOctupole r) x ∂sphereLaw)) := by
  intro F
  have hR := mul_pos hr (norm_pos_iff.mpr hc)
  have hv := hpsUnit_norm hc
  have hi (l : ℕ) (a : ℝ) : Integrable (F l a) sphereLaw :=
    angularTerm_integrable hv c z hR l a
  have h0 := hi 0 (hpsMonopole r)
  have h1 := hi 1 (hpsDipole r)
  have h2 := hi 2 (hpsQuadrupole r)
  have h3 := hi 3 (hpsOctupole r)
  have hint := hpsInteraction_integrable c hz hr
  have hm := hint.aestronglyMeasurable
  rw [hpsSphere,integrable_map_measure hm (by fun_prop)] at hint
  have hne := hpsSphere_ae_ne c z hR
  rw [hpsSphere,ae_map_iff (p := fun y => y ≠ z) (by fun_prop)
    (measurableSet_singleton z).compl] at hne
  rw [hpsInteraction,hpsSphere,integral_map (by fun_prop) hm,
    ← integral_add h0 h1, ← integral_add (h0.fun_add h1) h2,
    ← integral_add ((h0.fun_add h1).fun_add h2) h3, ← integral_const_mul]
  refine integral_mono_ae hint ((((h0.fun_add h1).fun_add h2).fun_add h3).const_mul _) ?_
  filter_upwards [sphereLaw_unit,hne] with x hx hxz
  let y := c + (r*‖c‖) • x
  have hd : 0 < ‖y-z‖ := norm_sub_pos_iff.mpr hxz
  have hk : 1 / max (r*‖z‖) ‖y-z‖ ≤ 1 / ‖y-z‖ := one_div_le_one_div_of_le hd (le_max_right _ _)
  have ht : |⟪hpsUnit c,x⟫_ℝ| ≤ 1 := by simpa [hv,hx] using abs_real_inner_le_norm (hpsUnit c) x
  have htay := (hpsTaylor_upper hr hr1 ht).trans_eq (hpsLegendre_cubic r _)
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ‖y‖^(89/20:ℝ))).trans ?_
  unfold y
  rw [hpsSphere_power hc hx hr,show (89:ℝ)/20/2 = 89/40 by norm_num,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right htay
    (show 0 ≤ 1 / ‖c + (r*‖c‖) • x - z‖ by positivity)).trans_eq ?_) (by positivity)
  dsimp only [F,angularTerm]
  ring

theorem hpsInteraction_ordered {c z : Position} (hc : c ≠ 0) (hz : z ≠ 0)
    (hzc : z ≠ c) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsInteraction c z r ≤ (1 + 184147/80000*r^2) * hpsAverage (69/20) r *
      (‖c‖^(89/20:ℝ) / ‖z-c‖) +
      hpsDipole r / (3*‖z-c‖) * ⟪hpsField r ‖z-c‖ ‖c‖ • c, z-c⟫_ℝ := by
  have hR := mul_pos hr (norm_pos_iff.mpr hc)
  have hd := norm_sub_pos_iff.mpr hzc
  have h0 := angularTerm_le (hpsUnit_norm hc) hzc hR 0
    (show 0 ≤ hpsMonopole r by unfold hpsMonopole; positivity)
  have h2 := angularTerm_le (hpsUnit_norm hc) hzc hR 2
    (show 0 ≤ hpsQuadrupole r by unfold hpsQuadrupole; positivity)
  have h3 := angularTerm_le (hpsUnit_norm hc) hzc hR 3
    (show 0 ≤ hpsOctupole r by unfold hpsOctupole; positivity)
  norm_num at h0 h2 h3
  refine (interaction_le_cubic hc hz hr hr1).trans ?_
  rw [← dipole_integral hc hzc hr]
  have hh := mul_le_mul_of_nonneg_right (hpsChannels_le hr hr1)
    (show 0 ≤ ‖c‖^(89/20:ℝ) / ‖z-c‖ by positivity)
  have hu := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h0 h2) h3)
    (show 0 ≤ ‖c‖^(89/20:ℝ) by positivity)
  simp only [div_eq_mul_inv] at hh hu ⊢
  linarith only [hh,hu]

/-- The signed dipole sum is nonpositive for every separation, including overlap. -/
theorem hpsInteraction_pair {c z : Position} (hc : c ≠ 0) (hz : z ≠ 0)
    (hcz : c ≠ z) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    hpsInteraction c z r + hpsInteraction z c r ≤
      (1 + 184147/80000*r^2) * hpsAverage (69/20) r *
        ((‖c‖^(89/20:ℝ) + ‖z‖^(89/20:ℝ)) / ‖c-z‖) := by
  have h1 := hpsInteraction_ordered hc hz hcz.symm hr hr1
  have h2 := hpsInteraction_ordered hz hc hcz hr hr1
  rw [norm_sub_rev z c,← neg_sub c z,inner_neg_right] at h1
  have hd := norm_sub_pos_iff.mpr hcz
  have h := mul_nonneg (div_nonneg (hpsDipole_pos hr).le
    (show 0 ≤ 3*‖c-z‖ by positivity)) (hpsField_monotone hr hd c z)
  rw [inner_sub_left] at h
  rw [add_div,mul_add]
  linarith only [h1,h2,h]

private theorem sum_off_diagonal {N : ℕ} (f : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j, f i j) =
    (∑ i, ∑ j, if i < j then f i j + f j i else 0) + ∑ i, f i i := by
  have he (i j : Fin N) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) +
      (if i = j then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,h.ne,h.not_gt]
    · subst j; simp
    · simp [h,h.ne',h.not_gt]
  calc
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0) +
          (if i = j then f i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,ite_true]
      rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0),
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> simp

/-- Pointwise HPS mean-field inequality for a nonsingular configuration.
Each unordered pair includes both ordered contributions to the trial energy. -/
theorem hpsMeanfield_pointwise {N : ℕ} (hN : 1 ≤ N) {x : Fin N → Position}
    (hx : ∀ i, x i ≠ 0) (hinj : Function.Injective x) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    (beta3D (89/20)).toReal * N * (∑ i, ‖x i‖^(69/20:ℝ)) ≤
      (1 + 184147/80000*r^2) * (∑ i, ∑ j, if i < j then
        (‖x i‖^(89/20:ℝ) + ‖x j‖^(89/20:ℝ)) / ‖x i - x j‖ else 0) +
      ((1 + 89/60*r^2)/r) * (∑ i, ‖x i‖^(69/20:ℝ)) := by
  let D := hpsAverage (69/20) r
  have hd : 0 < D := hpsAverage_pos (by norm_num) hr hr1
  have hvar := hpsMixture_variation hN hx hr hr1
  rw [sum_off_diagonal (fun i j => hpsInteraction (x i) (x j) r)] at hvar
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [mul_assoc,add_mul]
  refine hvar.trans (add_le_add ?_ ?_)
  · rw [mul_right_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · exact hpsInteraction_pair (hx i) (hx j) (hinj.ne hij.ne) hr hr1
    · simp
  · rw [mul_right_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hpsInteraction_self (hx i) hr hr1,div_mul_eq_mul_div _ r D]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((hpsAverage_le_monopole hr hr1).trans (hpsMonopole_le hr hr1)) hr.le) (by positivity)

/-- Equivalent ordered-pair convention with a factor 1/2 in the summand. -/
theorem hpsMeanfield_ordered {N : ℕ} (hN : 1 ≤ N) {x : Fin N → Position}
    (hx : ∀ i, x i ≠ 0) (hinj : Function.Injective x) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/3) :
    (beta3D (89/20)).toReal * N * (∑ i, ‖x i‖^(69/20:ℝ)) ≤
      (1 + 184147/80000*r^2) * (∑ i, ∑ j, if i ≠ j then
        (‖x i‖^(89/20:ℝ) + ‖x j‖^(89/20:ℝ)) / (2*‖x i - x j‖) else 0) +
      ((1 + 89/60*r^2)/r) * (∑ i, ‖x i‖^(69/20:ℝ)) := by
  refine (hpsMeanfield_pointwise hN hx hinj hr hr1).trans_eq ?_
  congr 2
  rw [sum_off_diagonal (fun i j => if i ≠ j then
      (‖x i‖^(89/20:ℝ) + ‖x j‖^(89/20:ℝ)) / (2*‖x i-x j‖) else 0)]
  simp only [ne_eq,not_true_eq_false,ite_false,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij,ite_true,hij.ne,hij.ne',not_false_eq_true,norm_sub_rev (x j) (x i)]
    ring
  · simp [hij]

end
end AtomicIonization.Unconditional
