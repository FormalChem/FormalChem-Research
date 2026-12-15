import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Universal.IntervalArith
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Column
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Weights
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Saddle

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian Set Universal
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000

namespace LiMesh
open LiScreen

theorem profile_cont : Continuous profile := by
  exact (continuous_id.mul (LiSTO.continuous_raw _)).div_const _

theorem raw_pos {x : ℝ} (hx : 0 ≤ x) : 0 < LiSTO.raw LiSTO.data x := by
  norm_num [LiSTO.raw, LiSTO.data, LiSTO.term]
  simp only [← neg_mul, ← neg_div]
  linarith only [Real.exp_pos ((-2:ℝ)*x), Real.exp_pos ((-4:ℝ)*x),
    Real.exp_pos ((-3:ℝ)*x), Real.exp_pos ((-9:ℝ)*x),
    Real.exp_le_exp.mpr (show -3*x ≤ -5/2*x by linarith),
    Real.exp_le_exp.mpr (show -9*x ≤ -6*x by linarith)]

theorem profile_pos {x : ℝ} (hx : 0 < x) : 0 < profile x :=
  div_pos (mul_pos hx (raw_pos hx.le)) (Real.sqrt_pos.mpr LiSTO.positive)

theorem profile_moment (n : ℕ) :
    (∫ r, r^n * profile r^2 ∂dr) = (LiSTO.moment n:ℝ)/LiSTO.moment 0 := by
  have h := (LiSTO.gram_int n LiSTO.data LiSTO.data (by rfl) (by rfl)).2
  rw [integral_radial (fun r => r^n * (LiSTO.raw LiSTO.data r * LiSTO.raw LiSTO.data r))] at h
  have he (r : ℝ) : r^n * profile r^2 =
      r^n * (LiSTO.raw LiSTO.data r * LiSTO.raw LiSTO.data r) * r^2 / LiSTO.moment 0 := by
    rw [profile, div_pow, Real.sq_sqrt LiSTO.positive.le]
    ring
  simp_rw [he,integral_div]
  exact congrArg (· / (LiSTO.moment 0:ℝ)) (mul_left_cancel₀ (by positivity : (4:ℝ)*Real.pi ≠ 0) h)

theorem profile_mass : (∫ r, profile r^2 ∂dr) = 1 := by
  simpa only [pow_zero, one_mul, div_self LiSTO.positive.ne'] using profile_moment 0

theorem profile_sq_int : Integrable (fun r => profile r^2) dr :=
  Integrable.of_integral_ne_zero (profile_mass.trans_ne one_ne_zero)

theorem profile_sq_moment :
    Integrable (fun r => r^2 * profile r^2) dr ∧ (∫ r, r^2 * profile r^2 ∂dr) ≤ 4455/10000 := by
  have h := LiSTO.moment_bounds
  have hh : (LiSTO.moment 2:ℝ)*10000 < (LiSTO.moment 0:ℝ)*4455 := by
    exact_mod_cast h.2.2.2.1
  have hp : 0 < (LiSTO.moment 2:ℝ) := by
    have hb : (LiSTO.moment 0:ℝ)*4454 < (LiSTO.moment 2:ℝ)*10000 := by exact_mod_cast h.2.2.1
    linarith [LiSTO.positive]
  refine ⟨Integrable.of_integral_ne_zero ((profile_moment 2).trans_ne
    (div_pos hp LiSTO.positive).ne'), ?_⟩
  rw [profile_moment, div_le_div_iff₀ LiSTO.positive (by norm_num)]
  linarith

theorem tail_mass : (∫ r in Ioi (6:ℝ), profile r^2) ≤ (1/40000:ℝ)^2 := by
  have e3 : 20 < Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (20:ℝ) < 2.7182818283^3).trans
      (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide))
  have hN : 10000000 ≤ Real.sqrt (LiSTO.moment 0) := by
    rw [Real.le_sqrt (by norm_num) LiSTO.positive.le]
    have h : (10000000:ℚ)^2 ≤ LiSTO.moment 0 := by decide +kernel
    exact_mod_cast h
  have hp (r : ℝ) (hr : 6 < r) : profile r ≤ 6 * Real.exp (-3/2*r-3) := by
    have he {a : ℝ} (ha : a ≤ -5/2) : 20*Real.exp (a*r) ≤ Real.exp (-2*r) := by
      apply (mul_le_mul_of_nonneg_right e3.le (Real.exp_pos _).le).trans
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have hb : LiSTO.raw LiSTO.data r ≤ 10000000 * Real.exp (-2*r) := by
      norm_num [LiSTO.raw, LiSTO.data, LiSTO.term]
      simp only [← neg_mul, ← neg_div]
      linarith only [he (a := -5/2) le_rfl,he (a := -4) (by norm_num),he (a := -6) (by norm_num),
        Real.exp_pos (-3*r), Real.exp_pos (-9*r),Real.exp_pos (-2*r)]
    rw [profile,div_le_iff₀ (Real.sqrt_pos.mpr LiSTO.positive)]
    have hg : r ≤ 6 * Real.exp (r/2-3) := by linarith [Real.add_one_le_exp (r/2-3)]
    apply (mul_le_mul hg hb (raw_pos (by linarith)).le (by positivity)).trans
    rw [show 6*Real.exp (r/2-3)*(10000000*Real.exp (-2*r)) =
        6*Real.exp (-3/2*r-3)*10000000 by
      rw [show -3/2*r-3 = r/2-3 + -2*r by ring,Real.exp_add];ring]
    gcongr
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ) < 0) 6).const_mul
    (36*Real.exp (-6))
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi ?_).trans
  · rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-3:ℝ) < 0)]
    have h : Real.exp (-6)*Real.exp (-3*6) ≤ (20:ℝ)⁻¹^8 := by
      rw [← Real.exp_add,show (-6:ℝ)+ -3*6 = -((8:ℕ)*3:ℝ) by norm_num,Real.exp_neg,
        Real.exp_nat_mul,inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) e3.le 8)
    linarith
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (6:ℝ)))] with r hr
  change 6 < r at hr
  apply (pow_le_pow_left₀ (profile_pos (by linarith : 0 < r)).le (hp r hr) 2).trans_eq
  rw [mul_pow, sq (Real.exp _),← Real.exp_add, show -3/2*r-3 + (-3/2*r-3) = -6 + -3*r by ring,
    Real.exp_add]
  ring

theorem left_nonneg (i : Cell) : 0 ≤ left i := by unfold left grid; positivity
theorem right_pos (i : Cell) : 0 < right i := lt_of_le_of_lt (left_nonneg i) (sub_pos.mp (width_pos i))

theorem mass_pos (i : Cell) : 0 < mass i :=
  intervalIntegral.integral_pos (sub_pos.mp (width_pos i)) profile_cont.continuousOn
    (fun _ hx => (profile_pos (cell_pos i hx)).le)
    ⟨right i,⟨left_le_right i,le_rfl⟩,profile_pos (right_pos i)⟩

theorem center_bounds (i : Cell) : left i < center i ∧ center i ≤ right i := by
  have hf := profile_cont.intervalIntegrable (left i) (right i) (μ := volume)
  have hg := (show Continuous (fun x => x * profile x) from continuous_id.mul profile_cont).intervalIntegrable (left i) (right i) (μ := volume)
  rw [center,lt_div_iff₀ (mass_pos i),div_le_iff₀ (mass_pos i),mass,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  constructor
  · rw [← sub_pos,← intervalIntegral.integral_sub hg (hf.const_mul _)]
    have h (x : ℝ) (hx : x ∈ cell i) : 0 < x * profile x - left i * profile x :=
      sub_pos.mpr (mul_lt_mul_of_pos_right hx.1 (profile_pos (cell_pos i hx)))
    have hr := sub_pos.mp (width_pos i)
    exact intervalIntegral.integral_pos hr (by have := profile_cont; fun_prop)
      (fun x hx => (h x hx).le) ⟨_,⟨hr.le,le_rfl⟩,h _ ⟨hr,le_rfl⟩⟩
  exact intervalIntegral.integral_mono_on_of_le_Ioo (left_le_right i) hg (hf.const_mul _)
    fun _ hx => mul_le_mul_of_nonneg_right hx.2.le
      (profile_pos ((left_nonneg i).trans_lt hx.1)).le

theorem center_pos (i : Cell) : 0 < center i := (left_nonneg i).trans_lt (center_bounds i).1
theorem center_core (i : Cell) : center i ∈ core :=
  cell_subset i (center_bounds i)

/-- The same radial tangent controls both sides of the quadrature error. -/
private theorem db_shift (D d b h : ℝ) (hD : 0 < D) (hd : 0 ≤ d)
    (he : d^2 = D^2 + 2*b*h + h^2) (hh : (d-D)^2 ≤ h^2) :
    |db d - db D - b / D / (1+D/5)^2 * h| ≤ 1/D * (h^2/2) := by
  have h₁ : 0 ≤ (d-D)/ (1+D/5)^2 - (db d - db D) ∧
      (d-D)/ (1+D/5)^2 - (db d - db D) ≤ 1/D * (h^2/2) := by
    rw [show (d-D)/ (1+D/5)^2 - (db d - db D) =
      (d-D)^2/(5*(1+D/5)^2*(1+d/5)) by unfold db; field_simp; ring]
    refine ⟨by positivity, ?_⟩
    rw [show 1/D * (h^2/2) = h^2/(2*D) by ring]
    refine div_le_div₀ (sq_nonneg _) hh (by positivity) ?_
    exact le_trans (by nlinarith [sq_nonneg D] : 2*D ≤ 5*(1+D/5)^2)
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have h₂ : 0 ≤ (d-D)/(1+D/5)^2 - b/D/(1+D/5)^2*h ∧
      (d-D)/(1+D/5)^2 - b/D/(1+D/5)^2*h ≤ 1/D*(h^2/2) := by
    rw [show (d-D)/(1+D/5)^2 - b/D/(1+D/5)^2*h =
        (h^2-(d-D)^2)/(2*D*(1+D/5)^2) by field_simp; linarith only [he],
      show 1/D*(h^2/2) = h^2/(2*D) by ring]
    refine ⟨div_nonneg (sub_nonneg.mpr hh) (by positivity),?_⟩
    exact div_le_div₀ (sq_nonneg _) (sub_le_self _ (sq_nonneg _)) (by positivity) (le_mul_of_one_le_right
      (by positivity) (by nlinarith [sq_nonneg D]))
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

private theorem sphere_integrable {f : Space → ℝ} (hf : Continuous f) :
    Integrable f sphereLaw := by
  have h := hpsSphere_integrable hf 0 1
  rw [hpsSphere,integrable_map_measure hf.aestronglyMeasurable (by fun_prop)] at h
  simpa [Function.comp_def] using h

/-- Newton's identity gives a finite integrated remainder even on the diagonal. -/
theorem shell_tangent {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∃ a : ℝ, ∀ r : ℝ, 0 < r →
      |shell r s - shell c s - a * (r-c)| ≤ 1/c * ((r-c)^2/2) := by
  let y : Space := PiLp.single 2 2 s
  have hy : ‖y‖ = s := by simp [y,abs_of_pos hs]
  have hne : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact hs)
  let F (r : ℝ) (x : Space) := db ‖r • x - y‖
  let D (x : Space) := ‖c • x-y‖
  let b (x : Space) := ⟪x, c • x-y⟫_ℝ
  let A (x : Space) := b x / D x / (1+D x/5)^2
  have cF (r : ℝ) : Continuous (F r) := db_cont (by fun_prop) (fun _ => norm_nonneg _)
  have hF (r : ℝ) (hr : 0 < r) : (∫ x, F r x ∂sphereLaw) = shell r s := by
    simpa only [hy] using sphere_shell hr hne
  have hD : ∀ᵐ x ∂sphereLaw, 0 < D x := by
    have hn := hpsSphere_ae_ne 0 y hc
    rw [hpsSphere,ae_map_iff (p := fun w => w ≠ y) (by fun_prop) (measurableSet_singleton y).compl] at hn
    filter_upwards [hn] with x hx
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using hx))
  have hA : Integrable A sphereLaw := by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold A b D; fun_prop)
    filter_upwards [hD,sphereLaw_unit] with x hx hu
    have hb : |b x| ≤ D x := (abs_real_inner_le_norm _ _).trans_eq (by rw [hu,one_mul])
    unfold A
    rw [Real.norm_eq_abs,abs_div,abs_div,abs_of_pos hx,abs_of_pos (show 0 < (1+D x/5)^2 by positivity)]
    rw [div_le_iff₀ (by positivity), one_mul]
    exact (div_le_one hx |>.mpr hb).trans (by nlinarith [sq_nonneg (D x)])
  have hn := hpsSphere_newton 0 y hc
  rw [hpsSphere,integral_map (by fun_prop) (by apply Measurable.aestronglyMeasurable;fun_prop),
    sub_zero,hy] at hn
  simp only [zero_add] at hn
  have hI : Integrable (fun x => 1/D x) sphereLaw :=
    Integrable.of_integral_ne_zero (hn.trans_ne (by positivity))
  refine ⟨∫ x, A x ∂sphereLaw, fun r hr => ?_⟩
  have hsub : Integrable (fun x => F r x - F c x) sphereLaw :=
    (sphere_integrable (cF r)).sub (sphere_integrable (cF c))
  rw [← hF r hr,← hF c hc,← integral_mul_const,← integral_sub (sphere_integrable (cF r))
    (sphere_integrable (cF c)),← integral_sub hsub (hA.mul_const _)]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hI.mul_const ((r-c)^2/2)) ?_).trans ?_
  rotate_left
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hn.trans_le (one_div_le_one_div_of_le hc (le_max_left _ _)))
      (by positivity)
  filter_upwards [hD,sphereLaw_unit] with x hx hu
  apply db_shift _ ‖r • x - y‖ (b x) (r-c) hx (norm_nonneg _)
  · rw [show r • x - y = (r-c) • x + (c • x-y) by module, norm_add_sq_real, norm_smul,hu,
      mul_one, Real.norm_eq_abs,sq_abs,real_inner_smul_left]
    unfold D b
    ring
  apply sq_le_sq.mpr
  exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right,← sub_smul,
    norm_smul,hu,mul_one,Real.norm_eq_abs])

theorem shell_swap (r s : ℝ) : shell r s = shell s r := by
  rw [shell,shell,abs_sub_comm,add_comm r s,mul_right_comm (2:ℝ)]

theorem shell_range {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ shell r s ∧ shell r s ≤ 5 := by
  let y : Space := PiLp.single 2 2 s
  have hy : ‖y‖ = s := by simp [y,abs_of_pos hs]
  have h := sphere_shell hr (y := y) (norm_pos_iff.mp (by rw [hy];exact hs))
  rw [hy] at h
  rw [← h]
  refine ⟨integral_nonneg fun _ => db_nonneg (norm_nonneg _),?_⟩
  simpa using integral_mono_of_nonneg (μ := sphereLaw) (ae_of_all _ fun _ => db_nonneg (norm_nonneg _))
    (integrable_const (5:ℝ)) (ae_of_all _ fun x => db_le (norm_nonneg (r • x-y)))

def antideriv (x : ℝ) := 5*x^2/2-25*x+125*Real.log (5+x)

theorem shell_formula {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    shell r s = (antideriv (r+s) - antideriv |r-s|)/(2*r*s) := by
  have h : |r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [shell,intervalIntegral.integral_eq_sub_of_hasDerivAt (f := antideriv) _ (int_cont (abs_nonneg _) h)]
  intro x hx
  rw [uIcc_of_le h] at hx
  have hp := (abs_nonneg _).trans hx.1
  have d := hasDerivAt_id' x
  have hd := ((((d.pow 2).const_mul 5).div_const 2).sub (d.const_mul 25)).add
    (((d.const_add 5).log (by positivity)).const_mul 125)
  convert hd using 1
  · rfl
  norm_num
  field_simp
  ring

theorem shell_ae : AEStronglyMeasurable (fun z : ℝ × ℝ => shell z.1 z.2) (dr.prod dr) := by
  refine (show Measurable (fun z : ℝ × ℝ =>
    (antideriv (z.1+z.2)-antideriv |z.1-z.2|)/(2*z.1*z.2)) by
    unfold antideriv; fun_prop).aestronglyMeasurable.congr ?_
  have hp : ∀ᵐ r ∂dr, 0 < r := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hp] with z hr hs
  exact (shell_formula hr hs).symm

theorem shell_meas {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable (fun r => shell r s) dr := by
  refine (show Measurable (fun r => (antideriv (r+s)-antideriv |r-s|)/(2*r*s)) by
    unfold antideriv;fun_prop).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  exact (shell_formula hr hs).symm

theorem series_error {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hx6 : x ≤ 6) :
    |shell x y - approx x y| ≤ 3/4000 := by
  have hx := hy.trans_le hxy
  let z := y/(5+x)
  have hz : 0 < z := by unfold z; positivity
  have hz6 : z ≤ 6/11 := by unfold z; rw [div_le_iff₀ (by positivity)];linarith
  have hz1 : |z| < 1 := by rw [abs_of_pos hz];linarith
  let f (j : ℕ) := z^(2*j+1)/(2*(j:ℝ)+1)
  have e (j : ℕ) (hj : j ∈ Finset.Icc 1 6) :
      y^(2*j) * (1/5:ℝ)^(2*j-2) / (x*(1+x/5)^(2*j+1)*(2*j+1:ℕ)) =
        125/(x*y)*f j := by
    have h₁ : 2 ≤ 2*j := by have := (Finset.mem_Icc.mp hj).1;omega
    unfold f z
    push_cast
    rw [show (1:ℝ)+x/5 = (5+x)/5 by ring,div_pow,div_pow,div_pow,
      pow_sub₀ (5:ℝ) (by norm_num) h₁,pow_succ,pow_succ,pow_succ]
    field_simp
    ring
  have hq : (5+(x+y))/(5+(x-y)) = (1+z)/(1-z) := by
    have hz' : 0 < 1-z := by linarith
    have h' : 0 < 5+(x-y) := by linarith
    rw [div_eq_div_iff h'.ne' hz'.ne']
    unfold z
    field_simp
    ring
  have hval : shell x y - approx x y =
      125/(x*y) * (1/2*Real.log ((1+z)/(1-z)) - ∑ j ∈ Finset.range 7, f j) := by
    rw [shell_formula hx hy,abs_of_nonneg (sub_nonneg.mpr hxy),approx,max_eq_left hxy,
      min_eq_right hxy,show Finset.range 7 = insert 0 (Finset.Icc 1 6) by decide,
      Finset.sum_insert (by decide : (0:ℕ) ∉ Finset.Icc 1 6), Finset.sum_congr rfl e,
      ← Finset.mul_sum, ← hq, Real.log_div (by positivity) (by linarith)]
    have f0 : f 0 = z := by simp [f]
    rw [f0]
    unfold antideriv db z
    field_simp
    ring
  rw [hval,abs_mul,abs_of_pos (show 0 < 125/(x*y) by positivity)]
  have ht := Real.sum_range_sub_log_div_le hz1 7
  rw [abs_of_pos hz] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 125/(x*y))).trans
  have hb : x/(1+x/5)^3 ≤ 20/27 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (2*x-5)) (show 0 ≤ x+20 by positivity)]
  have hz2 : z^2 ≤ 36/121 := (pow_le_pow_left₀ hz.le hz6 2).trans_eq (by norm_num)
  have hzp : 0 < 1-z^2 := by linarith
  rw [show 125/(x*y)*(z^(2*7+1)/(1-z^2)) =
      x/(1+x/5)^3 * (y/x)^2 * (z^2)^6 / (1-z^2) by
    rw [← mul_div_assoc,div_left_inj' hzp.ne']
    rw [show (2*7+1:ℕ) = 3+2*6 by decide, pow_add, pow_mul, ← mul_assoc]
    congr 1
    unfold z
    rw [show 1+x/5 = (5+x)/5 by ring]
    field_simp
    norm_num]
  have hyx : y/x ≤ 1 := (div_le_one hx).mpr hxy
  calc
    _ ≤ 20/27*(1:ℝ)^2*(36/121)^6/(1-36/121) := by gcongr
    _ ≤ 3/4000 := by norm_num

theorem approx_error (i j : Cell) :
    |shell (center i) (center j) - approx (center i) (center j)| ≤ 3/4000 := by
  rcases le_total (center i) (center j) with h|h
  · rw [shell_swap,show approx (center i) (center j) = approx (center j) (center i) by
      simp only [approx,max_comm (center i),min_comm (center i)]]
    exact series_error (center_pos i) h (center_core j).2
  exact series_error (center_pos j) h (center_core i).2

theorem shell_square {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (4/11-shell r s)^2 ≤ (4/11:ℝ)^2 + (r^2+s^2)/3 := by
  let q := Real.sqrt (r^2+s^2)
  have hq : 0 < q := by unfold q;positivity
  have e : q^2 = r^2+s^2 := Real.sq_sqrt (by positivity)
  have hu : shell r s ≤ db q := by
    let a := (2*q*(1+q/5)^2)⁻¹
    let g (x : ℝ) := db q*x + a*(x^3-q^2*x)
    let G (x : ℝ) := db q*x^2/2 + a*(x^4/4-q^2*x^2/2)
    have hd (x : ℝ) : HasDerivAt G (g x) x := by
      have d := hasDerivAt_id' x
      convert (((d.pow 2).const_mul (db q)).div_const 2).add ((((d.pow 4).div_const 4).sub
        (((d.pow 2).const_mul (q^2)).div_const 2)).const_mul a) using 1
      unfold g
      norm_num
      ring
    have hh : |r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
    have hi := (show Continuous g by unfold g;fun_prop).intervalIntegrable |r-s| (r+s) (μ := volume)
    have hb := intervalIntegral.integral_mono_on hh (int_cont (abs_nonneg _) hh) hi
      (fun x hx => by
        have hp := (abs_nonneg _).trans hx.1
        have ht := mul_le_mul_of_nonneg_right (LiScreen.tangent hp hq) hp
        rw [div_eq_mul_inv (x^2-q^2)] at ht
        unfold g a
        unfold db at ht ⊢
        rw [div_mul_eq_mul_div, ← sq] at ht
        linarith only [ht])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi] at hb
    rw [shell,div_le_iff₀ (by positivity)]
    refine hb.trans_eq ?_
    unfold G
    rw [show |r-s|^4 = (|r-s|^2)^2 by ring,sq_abs,e]
    ring
  have hp := (shell_range hr hs).1
  rcases le_total (shell r s) (4/11) with h|h
  · nlinarith [sq_nonneg r,sq_nonneg s]
  have hk := LiSTO.kernel_square hq.le
  rw [e] at hk
  nlinarith only [hk,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ db q + shell r s - 2*(4/11) by linarith)]

abbrev localMeasure (i : Cell) := dr.restrict (cell i)

theorem local_eq (i : Cell) : localMeasure i = volume.restrict (cell i) := by
  change (volume.restrict (Ioi (0:ℝ))).restrict (cell i) = _
  rw [Measure.restrict_restrict (show MeasurableSet (cell i) from measurableSet_Ioc),
    inter_eq_self_of_subset_left (cell_pos i)]

theorem local_mem (i : Cell) : ∀ᵐ x ∂localMeasure i, x ∈ cell i :=
  ae_restrict_mem measurableSet_Ioc

theorem local_int (i : Cell) : Integrable profile (localMeasure i) := by
  rw [local_eq]
  exact (profile_cont.intervalIntegrable _ _).1

theorem local_mass (i : Cell) : (∫ x, profile x ∂localMeasure i) = mass i := by
  rw [local_eq,mass,intervalIntegral.integral_of_le (left_le_right i)]
  rfl

theorem centered (i : Cell) :
    Integrable (fun x => profile x * (x-center i)) (localMeasure i) ∧
      (∫ x, profile x * (x-center i) ∂localMeasure i) = 0 := by
  rw [local_eq]
  have hi : Integrable (fun x => x*profile x) (volume.restrict (cell i)) :=
    ((show Continuous (fun x => x*profile x) from continuous_id.mul profile_cont).intervalIntegrable _ _).1
  have hj := local_int i
  rw [local_eq] at hj
  simp_rw [mul_sub, mul_comm (profile _) _]
  refine ⟨hi.sub (hj.const_mul _),?_⟩
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,← local_eq,local_mass]
  have he : (∫ x, x*profile x ∂localMeasure i) = ∫ x in left i..right i, x*profile x := by
    rw [local_eq,intervalIntegral.integral_of_le (left_le_right i)]
    rfl
  rw [he,center,div_mul_cancel₀ _ (mass_pos i).ne',sub_self]

theorem variance_budget (i : Cell) :
    (center i - left i)*(right i - center i) ≤ 2*center i*(54/100000) := by
  have hp := center_pos i
  have h := center_bounds i
  by_cases h0 : i.val = 0
  · have hl : left i = 0 := by norm_num [left,grid,h0]
    have hr : right i ≤ 2*(54/100000) := by norm_num [right,grid,h0]
    rw [hl,sub_zero]
    nlinarith
  have hw : (right i - left i)^2 ≤ 8*left i*(54/100000) := by
    have hn : (1:ℝ) ≤ i.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    unfold right left grid
    push_cast
    nlinarith only [hn,mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (i.val:ℝ) by positivity)]
  linarith only [hw,h.1,sq_nonneg (2*center i-left i-right i)]

theorem shell_local_int (i : Cell) {s : ℝ} (hs : 0 < s) :
    Integrable (fun r => profile r * shell r s) (localMeasure i) := by
  refine ((local_int i).mul_const 5).mono_nonneg
    ((local_int i).aestronglyMeasurable.mul (shell_meas hs).restrict) ?_ ?_
  · filter_upwards [local_mem i] with r hr
    exact mul_nonneg (profile_pos (cell_pos i hr)).le (shell_range (cell_pos i hr) hs).1
  filter_upwards [local_mem i] with r hr
  exact mul_le_mul_of_nonneg_left (shell_range (cell_pos i hr) hs).2 (profile_pos (cell_pos i hr)).le

theorem shell_quadrature (i : Cell) {s : ℝ} (hs : 0 < s) :
    |(∫ x, profile x * shell x s ∂localMeasure i) - mass i * shell (center i) s| ≤
      mass i * (54/100000) := by
  have hc := center_pos i
  obtain ⟨a,ha⟩ := shell_tangent hc hs
  let b := (right i+left i-2*center i)/(2*center i)
  have hB := (centered i).1
  have he := (centered i).2
  have hi := local_int i
  have hj := shell_local_int i hs
  have hsub : Integrable (fun x => profile x * shell x s - profile x * shell (center i) s)
      (localMeasure i) := hj.sub (hi.mul_const _)
  have hk := integral_mono_of_nonneg (μ := localMeasure i)
    (f := fun x => |profile x * shell x s - profile x * shell (center i) s -
      profile x * (x-center i) * a|) (ae_of_all _ fun _ => abs_nonneg _)
    ((hi.mul_const (54/100000)).add (hB.mul_const b)) (by
      filter_upwards [local_mem i] with x hx
      have hx' := cell_pos i hx
      have hp := profile_pos hx'
      rw [show profile x * shell x s - profile x * shell (center i) s -
          profile x * (x-center i) * a = profile x * (shell x s - shell (center i) s - a*(x-center i))
          by ring,abs_mul,abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left (ha x hx') hp.le).trans ?_
      simp only [Pi.add_apply]
      rw [mul_assoc (profile x) (x-center i),← mul_add]
      apply mul_le_mul_of_nonneg_left _ hp.le
      unfold b
      field_simp
      linarith only [variance_budget i,mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2)])
  have h := (abs_integral_le_integral_abs (μ := localMeasure i)
    (f := fun x => profile x * shell x s - profile x * shell (center i) s -
      profile x * (x-center i) * a)).trans hk
  rw [integral_sub hsub (hB.mul_const a),integral_sub hj (hi.mul_const _),
    integral_add' (hi.mul_const _) (hB.mul_const _)] at h
  simpa only [integral_mul_const,he,zero_mul,sub_zero,add_zero,local_mass] using h

theorem cell_pair_int (i j : Cell) :
    Integrable (fun z : ℝ × ℝ => profile z.1 * profile z.2 * shell z.1 z.2)
      ((localMeasure i).prod (localMeasure j)) := by
  have hi := (local_int i).mul_prod (local_int j)
  have ha : AEStronglyMeasurable (fun z : ℝ × ℝ => shell z.1 z.2)
      ((localMeasure i).prod (localMeasure j)) := by
    rw [localMeasure,localMeasure,Measure.prod_restrict]
    exact shell_ae.restrict
  refine (hi.mul_const 5).mono' (hi.aestronglyMeasurable.mul ha) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (local_mem i),
    Measure.quasiMeasurePreserving_snd.ae (local_mem j)] with z hx hy
  have hh := shell_range (cell_pos i hx) (cell_pos j hy)
  have hp := mul_pos (profile_pos (cell_pos i hx)) (profile_pos (cell_pos j hy))
  rw [Real.norm_of_nonneg (mul_nonneg hp.le hh.1)]
  exact mul_le_mul_of_nonneg_left hh.2 hp.le

theorem cell_pair_error (i j : Cell) :
    |(∫ z : ℝ × ℝ, profile z.1 * profile z.2 * shell z.1 z.2
      ∂(localMeasure i).prod (localMeasure j)) - mass i*mass j*approx (center i) (center j)| ≤
      mass i * mass j * (19/10000) := by
  let F (x : ℝ) := ∫ y, profile x * profile y * shell x y ∂localMeasure j
  let G (x : ℝ) := profile x * shell x (center j) * mass j
  have hF : Integrable F (localMeasure i) := (cell_pair_int i j).integral_prod_left
  have hG : Integrable G (localMeasure i) := (shell_local_int i (center_pos j)).mul_const _
  have h : |(∫ x, F x ∂localMeasure i) - ∫ x, G x ∂localMeasure i| ≤
      mass i * (mass j * (54/100000)) := by
    rw [← integral_sub hF hG,← local_mass i,← integral_mul_const]
    apply abs_integral_le_integral_abs.trans
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((local_int i).mul_const _) ?_
    filter_upwards [local_mem i] with x hx
    have he : F x - G x = profile x * ((∫ y, profile y * shell y x ∂localMeasure j)
        - mass j * shell (center j) x) := by
      unfold F G
      simp_rw [mul_assoc (profile x),shell_swap x,integral_const_mul]
      ring
    rw [he,abs_mul,abs_of_pos (profile_pos (cell_pos i hx))]
    exact mul_le_mul_of_nonneg_left (shell_quadrature j (cell_pos i hx)) (profile_pos (cell_pos i hx)).le
  rw [integral_prod _ (cell_pair_int i j)]
  change |(∫ x, F x ∂localMeasure i) - _| ≤ _
  unfold G at h
  rw [integral_mul_const] at h
  rw [abs_le] at h ⊢
  have hx := abs_le.mp (shell_quadrature i (center_pos j))
  have hy := abs_le.mp (approx_error i j)
  have hn := (mul_pos (mass_pos i) (mass_pos j)).le
  constructor <;> linarith only [hn,h.1,h.2,mul_le_mul_of_nonneg_right hx.1 (mass_pos j).le,
    mul_le_mul_of_nonneg_right hx.2 (mass_pos j).le,mul_le_mul_of_nonneg_left hy.1 hn,
    mul_le_mul_of_nonneg_left hy.2 hn]

end LiMesh

namespace Li7.Interval

/-- All arithmetic is directed outwards. The flag records successful domain
checks for reciprocals, square roots and transcendental evaluations. -/
def scale : ℤ := 10^96

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

structure Sample where
  val : ℝ
  lo : ℤ
  hi : ℤ
  ok : Bool
  bound : ok = true → (lo:ℝ) ≤ scale * val ∧ (scale:ℝ) * val ≤ hi

namespace Sample
variable (x y : Sample)

def integer (i : ℤ) : Sample :=
  ⟨i,scale*i,scale*i,true,fun _ => by simp⟩

instance (n : ℕ) : OfNat Sample n where ofNat := integer n

def add : Sample :=
  ⟨x.val+y.val,x.lo+y.lo,x.hi+y.hi,x.ok && y.ok, by
    simp only [Bool.and_eq_true,Int.cast_add,mul_add]
    rintro ⟨hx,hy⟩
    exact ⟨add_le_add (x.bound hx).1 (y.bound hy).1,add_le_add (x.bound hx).2 (y.bound hy).2⟩⟩

instance : Add Sample := ⟨add⟩

def neg : Sample :=
  ⟨-x.val,-x.hi,-x.lo,x.ok,fun h => by
    rw [Int.cast_neg,Int.cast_neg,mul_neg]
    exact ⟨neg_le_neg (x.bound h).2,neg_le_neg (x.bound h).1⟩⟩

instance : Neg Sample := ⟨neg⟩
instance : Sub Sample := ⟨fun a b => a + -b⟩

def minimum : Sample :=
  ⟨min x.val y.val,min x.lo y.lo,min x.hi y.hi,x.ok && y.ok,by
    simp only [Bool.and_eq_true,Int.cast_min,mul_min_of_nonneg _ _ scale_pos.le]
    rintro ⟨hx,hy⟩
    exact ⟨min_le_min (x.bound hx).1 (y.bound hy).1,min_le_min (x.bound hx).2 (y.bound hy).2⟩⟩

private theorem corners {a b c d u v : ℝ} (h : a ≤ u ∧ u ≤ b) (g : c ≤ v ∧ v ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ u*v ∧
    u*v ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have h₀ (x : ℝ) : min (x*c) (x*d) ≤ x*v ∧ x*v ≤ max (x*c) (x*d) := by
    rcases le_total 0 x with hx|hx
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left g.1 hx),
        le_max_of_le_right (mul_le_mul_of_nonneg_left g.2 hx)⟩
    exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left g.2 hx),
      le_max_of_le_left (mul_le_mul_of_nonpos_left g.1 hx)⟩
  rcases le_total 0 v with hv|hv
  · exact ⟨min_le_of_left_le ((h₀ a).1.trans (mul_le_mul_of_nonneg_right h.1 hv)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right h.2 hv).trans (h₀ b).2)⟩
  exact ⟨min_le_of_right_le ((h₀ b).1.trans (mul_le_mul_of_nonpos_right h.2 hv)),
    le_max_of_le_left ((mul_le_mul_of_nonpos_right h.1 hv).trans (h₀ a).2)⟩

def mul : Sample :=
  ⟨x.val*y.val,
    fdiv (min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))) scale,
    cdiv (max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))) scale,
    x.ok && y.ok,by
      simp only [Bool.and_eq_true]
      rintro ⟨hx,hy⟩
      have h := corners (x.bound hx) (y.bound hy)
      refine ⟨(fdiv_sound _ _ (by decide)).trans ?_,le_trans ?_ (cdiv_sound _ _ (by decide))⟩
      rw [div_le_iff₀ scale_pos]
      push_cast
      exact h.1.trans_eq (by ring)
      rw [le_div_iff₀ scale_pos]
      push_cast
      exact le_trans (le_of_eq (by ring)) h.2⟩

instance : Mul Sample := ⟨mul⟩

def recip : Sample :=
  ⟨x.val⁻¹, fdiv (scale*scale) x.hi, cdiv (scale*scale) x.lo, x.ok && decide (0 < x.lo),by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨hx,hl⟩
    have hb := x.bound hx
    have h₁ : 0 < (x.lo:ℝ) := by exact_mod_cast hl
    have h₂ := h₁.trans_le (hb.1.trans hb.2)
    have h₃ : 0 < x.hi := by exact_mod_cast h₂
    have hn : 0 < x.val := pos_of_mul_pos_right (h₁.trans_le hb.1) scale_pos.le
    refine ⟨(fdiv_sound _ _ h₃).trans ?_,le_trans ?_ (cdiv_sound _ _ hl)⟩
    · rw [Int.cast_mul,div_le_iff₀ h₂,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ hn]
      linarith only [mul_le_mul_of_nonneg_left hb.2 scale_pos.le]
    rw [Int.cast_mul,le_div_iff₀ h₁,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hb.1 scale_pos.le]⟩

instance : Div Sample := ⟨fun a b => a * b.recip⟩

def power : ℕ → Sample
  | 0 => 1
  | n+1 => power n * x

instance : Pow Sample ℕ := ⟨power⟩

def root : Sample :=
  ⟨Real.sqrt x.val, (x.lo*scale).toNat.sqrt, (x.hi*scale).toNat.sqrt + 1,
    x.ok && decide (0 ≤ x.lo), by
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨hx,hl⟩
      have hs := scale_pos
      have hb := x.bound hx
      have h₁ : 0 ≤ (x.lo:ℝ) := by exact_mod_cast hl
      have h₂ : 0 ≤ x.hi := by exact_mod_cast h₁.trans (hb.1.trans hb.2)
      have hn : 0 ≤ x.val := nonneg_of_mul_nonneg_right (h₁.trans hb.1) hs
      have hf (i : ℤ) (hi : 0 ≤ i) :
          (↑(i*scale).toNat.sqrt:ℝ)^2 ≤ i*(scale:ℝ) ∧
          (i:ℝ)*scale ≤ ((↑(i*scale).toNat.sqrt:ℝ)+1)^2 := by
        have he : ((i*scale).toNat:ℝ) = i*(scale:ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (mul_nonneg hi (by decide : 0 ≤ scale))
        rw [← he]
        exact_mod_cast And.intro (Nat.sqrt_le' (i*scale).toNat) (Nat.lt_succ_sqrt' (i*scale).toNat).le
      push_cast
      constructor
      · apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt hn]
        linarith only [(hf _ hl).1,mul_le_mul_of_nonneg_right hb.1 hs.le]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hn]
      linarith only [(hf _ h₂).2,mul_le_mul_of_nonneg_right hb.2 hs.le]⟩

@[simp] theorem val_integer (n : ℤ) : (integer n).val = (n:ℝ) := rfl
@[simp] theorem val_num (n : ℕ) : (ofNat(n) : Sample).val = (n:ℝ) := by
  change ((n:ℤ):ℝ) = _
  simp
@[simp] theorem val_add : (x+y).val = x.val + y.val := rfl
@[simp] theorem val_neg : (-x).val = -x.val := rfl
@[simp] theorem val_sub : (x-y).val = x.val - y.val := by rw [sub_eq_add_neg];rfl
@[simp] theorem val_mul : (x*y).val = x.val * y.val := rfl
@[simp] theorem val_div : (x/y).val = x.val / y.val := by rw [div_eq_mul_inv];rfl
@[simp] theorem val_root : x.root.val = Real.sqrt x.val := rfl
@[simp] theorem val_min : (x.minimum y).val = min x.val y.val := rfl
@[simp] theorem val_pow (n : ℕ) : (x^n).val = x.val^n := by
  change (x.power n).val = _
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,val_mul,ih,pow_succ]

/-- Directed squarings. The recursion uses natural integers throughout. -/
def sqIter (a : ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let b := sqIter a u n; b*b/10^96 + u

private theorem sqIter_bound {a b : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (ha : (a:ℝ) ≤ scale*v) (hb : (scale:ℝ)*v ≤ b) (k : ℕ) :
    (sqIter a 0 k:ℝ) ≤ scale * v^(2^k) ∧
    (scale:ℝ) * v^(2^k) ≤ sqIter b 1 k := by
  induction k with
  | zero => simpa [sqIter] using And.intro ha hb
  | succ k ih =>
    have hlo (r : ℕ) : (↑(r*r/10^96:ℕ):ℝ)*scale ≤ (r:ℝ)*r := by
      rw [show (scale:ℝ) = ((10^96:ℕ):ℝ) by norm_num [scale]]
      exact_mod_cast Nat.div_mul_le_self (r*r) (10^96)
    have hhi (r : ℕ) : (r:ℝ)*r ≤ ((↑(r*r/10^96:ℕ):ℝ)+1)*scale := by
      rw [show (scale:ℝ) = ((10^96:ℕ):ℝ) by norm_num [scale]]
      have e : r*r ≤ (r*r/10^96 + 1)*10^96 := by
        rw [Nat.add_mul,one_mul];exact (Nat.lt_div_mul_add (by decide)).le
      exact_mod_cast e
    rw [pow_succ (2:ℕ),pow_mul,sqIter,sqIter]
    push_cast
    have hs := scale_pos
    constructor
    · apply le_of_mul_le_mul_right _ hs
      linarith only [hlo (sqIter a 0 k),mul_self_le_mul_self (Nat.cast_nonneg _) ih.1]
    apply le_of_mul_le_mul_right _ hs
    linarith only [hhi (sqIter b 1 k),mul_self_le_mul_self (by positivity) ih.2]

def expNeg : Sample :=
  let r := x / integer (2^144)
  let a := 1-r
  let b := 1/(1+r)
  ⟨Real.exp (-x.val),sqIter a.lo.toNat 0 144,sqIter b.hi.toNat 1 144,
    a.ok && b.ok,by
      simp only [Bool.and_eq_true]
      rintro ⟨ha,hb⟩
      have hs := scale_pos
      have h₁ : (a.lo.toNat:ℝ) ≤ scale*Real.exp (-r.val) := by
        have hl : a.val ≤ Real.exp (-r.val) := by
          simp only [a,val_sub,val_num,Nat.cast_one]
          linarith only [Real.add_one_le_exp (-r.val)]
        rw [← Int.cast_natCast,Int.toNat_eq_max]
        push_cast
        exact max_le ((a.bound ha).1.trans (mul_le_mul_of_nonneg_left hl hs.le)) (by positivity)
      have h₂ : (scale:ℝ)*Real.exp (-r.val) ≤ b.hi.toNat := by
        have hr : 0 < 1+r.val := by
          change ((1:Sample).ok && ((1:Sample)+r).recip.ok) = true at hb
          simp only [Bool.and_eq_true] at hb
          have hx := hb.2
          simp only [recip,Bool.and_eq_true,decide_eq_true_eq] at hx
          have h₀ : 0 < (((1:Sample)+r).lo:ℝ) := by exact_mod_cast hx.2
          have ht := pos_of_mul_pos_right (h₀.trans_le (((1:Sample)+r).bound hx.1).1) hs.le
          simpa only [val_add,val_num,Nat.cast_one] using ht
        have hh : Real.exp (-r.val) ≤ b.val := by
          simp only [b,val_div,val_add,val_num,Nat.cast_one,Real.exp_neg,one_div]
          exact inv_anti₀ hr (by linarith only [Real.add_one_le_exp r.val])
        exact (mul_le_mul_of_nonneg_left hh hs.le).trans
          ((b.bound hb).2.trans (by exact_mod_cast Int.self_le_toNat _))
      have ht := sqIter_bound (Real.exp_pos _).le h₁ h₂ 144
      rw [← Real.exp_nat_mul,show (((2:ℕ)^144:ℕ):ℝ)* -r.val = -x.val by
        simp only [r,val_div,val_integer,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
        field_simp] at ht
      push_cast
      exact ht⟩

@[simp] theorem val_expNeg : x.expNeg.val = Real.exp (-x.val) := rfl

/-- The logarithm hint is checked by enclosing its exponential and
bounding the discrepancy in both directions by log z ≤ z - 1. -/
def logRatio (hint : ℤ) : Sample :=
  let g := integer hint / integer (10^40)
  let z := x * g.expNeg
  let a := g + 1 - 1/z
  let b := g + z - 1
  ⟨Real.log x.val, a.lo, b.hi, a.ok && b.ok,by
    simp only [Bool.and_eq_true]
    rintro ⟨ha,hb⟩
    have h₁ : 0 < z.val := by
      change ((g+1).ok && (1/(z:Sample)).ok) = true at ha
      simp only [Bool.and_eq_true] at ha
      have ht := ha.2
      change ((1:Sample).ok && z.recip.ok) = true at ht
      simp only [recip,Bool.and_eq_true,decide_eq_true_eq] at ht
      exact pos_of_mul_pos_right ((show 0 < (z.lo:ℝ) by exact_mod_cast ht.2.2).trans_le
        (z.bound ht.2.1).1) scale_pos.le
    have hx : x.val ≠ 0 := left_ne_zero_of_mul h₁.ne'
    have he : Real.log z.val = Real.log x.val - g.val := by
      rw [show z.val = x.val * Real.exp (-g.val) from rfl,
        Real.log_mul hx (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]
    have hu := Real.log_le_sub_one_of_pos h₁
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)
    rw [Real.log_inv] at hl
    refine ⟨(a.bound ha).1.trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le),
      (mul_le_mul_of_nonneg_left ?_ scale_pos.le).trans (b.bound hb).2⟩
    · simp only [a,val_sub,val_add,val_div,val_num,Nat.cast_one,one_div]
      linarith only [he,hl]
    simp only [b,val_add,val_sub,val_num,Nat.cast_one]
    linarith only [he,hu]⟩

@[simp] theorem val_logRatio (hint : ℤ) : (x.logRatio hint).val = Real.log x.val := rfl

/-- Tail primitives of the three monomials needed for the cell integrals.
The exponential factor is shared among all orbits at a grid point. -/
def poly (k : ℕ) (a r : Sample) :=
  if k = 0 then 1/a else if k = 1 then (1+a*r)/a^2
  else (2 + 2*a*r + a^2*r^2)/a^3

def slater (k n : ℕ) (r : Sample) :=
  poly k (integer n / 2) r * (r/2).expNeg^n

def moment (k n : ℕ) (l r : Sample) := slater k n l - slater k n r

def primitive (k : ℕ) (a x : ℝ) :=
  (if k = 0 then 1/a else if k = 1 then (1+a*x)/a^2
    else (2 + 2*a*x + a^2*x^2)/a^3) * Real.exp (-a*x)

theorem val_slater (k n : ℕ) (r : Sample) :
    (slater k n r).val = primitive k (n/2) r.val := by
  simp only [slater,poly,primitive,val_mul,val_pow,val_expNeg,val_div,val_num,val_integer,
    val_add,apply_ite Sample.val,Int.cast_natCast, Nat.cast_one,Nat.cast_ofNat,← Real.exp_nat_mul]
  rw [show (n:ℝ) * -(r.val/2) = -(n/2 : ℝ)*r.val by ring]

private theorem primitive_diff {a : ℝ} (ha : 0 < a) (x : ℝ) {k : ℕ} (hk : k ≤ 2) :
    HasDerivAt (primitive k a) (-(x^k * Real.exp (-a*x))) x := by
  have h := hasDerivAt_id' x
  have he := (h.const_mul (-a)).exp
  interval_cases k
  · convert he.const_mul (1/a) using 1
    · rfl
    norm_num
    field_simp
  · convert (((h.const_mul a).const_add 1).div_const (a^2)).mul he using 1
    · rfl
    norm_num [Pi.pow_apply,Pi.add_apply]
    field_simp
    ring
  · convert ((((h.const_mul (2*a)).const_add 2).add
      ((h.pow 2).const_mul (a^2))).div_const (a^3)).mul he using 1
    · rfl
    norm_num [Pi.pow_apply,Pi.add_apply]
    field_simp
    ring

theorem moment_integral (k n : ℕ) (l r : Sample) (hk : k ≤ 2) (hn : 0 < n) :
    (moment k n l r).val =
      ∫ x in l.val..r.val, x^k * Real.exp (-(n:ℝ)/2*x) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := l.val) (b := r.val) (fun x _ => primitive_diff
      (by positivity : 0 < (n:ℝ)/2) x hk)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_neg] at h
  rw [moment,val_sub,val_slater,val_slater,neg_div]
  linarith only [h]

/-- The two grids agree at the join and both terminate at radius twenty. -/
def point (radial : Bool) (i : ℕ) : Sample :=
  let n := if radial then 112 else 40
  let m : ℕ := if radial then 40 else 14
  let j := integer (i-n : ℕ)
  if i < n then 6 * integer i ^ 2 / integer (n*n : ℕ)
  else 6 + 7*j*(j + integer m) / integer (m*m : ℕ)

theorem point_core {i : ℕ} (hi : i ≤ 112) : (point true i).val = LiMesh.grid i := by
  rcases hi.eq_or_lt with h|h
  · subst i;norm_num [point,LiMesh.grid]
  simp [point,h,LiMesh.grid]
  ring

theorem point_last : (point true 152).val = 20 ∧ (point false 54).val = 20 := by
  norm_num [point]

def sumTo (f : ℕ → Sample) : ℕ → Sample
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem val_sumTo (f : ℕ → Sample) (n : ℕ) :
    (sumTo f n).val = ∑ i ∈ Finset.range n, (f i).val := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,val_add,ih,Finset.sum_range_succ]

end Sample
end Li7.Interval
end
end W4Ionization.Unconditional
