module

public import FormalChemResearch.UniversalIonization.Spectral.RealHylleraasCoordinates

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Hylleraas
open OAI.CoulombAtom MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

local notation "R" => ENNReal.ofReal

/-- Rational coordinates in the basis 1, log 2, π². -/
structure Coeff where
  c : ℚ
  l : ℚ
  p : ℚ
  deriving DecidableEq

def Coeff.val (x : Coeff) : ℝ := x.c + x.l * Real.log 2 + x.p * Real.pi^2

def Coeff.affine (a b : ℚ) (x : Coeff) : Coeff := ⟨a*x.c+b, a*x.l, a*x.p⟩

theorem Coeff.val_affine (a b : ℚ) (x : Coeff) :
    (x.affine a b).val = a * x.val + b := by
  simp [Coeff.val, Coeff.affine]
  ring

def base : ℕ → Coeff
  | 0 => ⟨0,0,1/4⟩
  | 1 => ⟨0,2,0⟩
  | k+2 => (base k).affine (k/(k+2 : ℚ)) (2/((k+1 : ℚ)*(k+2)))

def angle : ℕ → ℕ → Coeff
  | 0,k => base k
  | j+1,k => (angle j k).affine 1 (-2/((2*j+1 : ℚ)*(2*j+1+k)))

def summand (j k n : ℕ) : ℝ := 2/((2*((n:ℝ)+j)+1)*(2*(n+j)+1+k))

private theorem sum_zero : HasSum (summand 0 0) (base 0).val := by
  let f := fun n : ℕ => (1 : ℝ)/(n:ℝ)^2
  have he : HasSum (fun n => f (2*n)) (Real.pi^2/6/4) := by
    convert hasSum_zeta_two.div_const 4 using 1
    ext n
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have ho : Summable (fun n => f (2*n+1)) :=
    hasSum_zeta_two.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1)
      from fun a b h => by dsimp at h; omega)
  have eq := (HasSum.even_add_odd (f := f) he ho.hasSum).unique hasSum_zeta_two
  convert ho.hasSum.mul_left 2 using 1
  · ext n
    simp only [summand, f, Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat, sq, div_eq_mul_inv, one_mul]
  · norm_num [base, Coeff.val]
    linarith

private theorem sum_one : HasSum (summand 0 1) (base 1).val := by
  have eq (n : ℕ) : ∑ i ∈ Finset.range n, summand 0 1 i =
      2 * ((harmonic (2*n) : ℝ) - harmonic n) := by
    induction n with
    | zero => simp [harmonic]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rw [Nat.mul_succ, show 2*n+2 = 2*n+1+1 by omega, harmonic_succ, harmonic_succ (2*n),
        harmonic_succ n]
      unfold summand
      push_cast
      field_simp
      ring
  have ht := Real.tendsto_harmonic_sub_log
  have hh := (ht.comp (show Tendsto (fun n : ℕ => 2*n) atTop atTop from
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)).sub ht
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold summand; positivity)]
  simp_rw [eq]
  convert ((hh.add_const (Real.log 2)).const_mul 2).congr' _ using 1
  · norm_num [base, Coeff.val]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
    ring


private theorem telescope (k : ℕ) :
    HasSum (fun n : ℕ => (1 : ℝ)/(2*n+1+k) - 1/(2*(n+1)+1+k)) (1/(1+k)) := by
  let f := fun n : ℕ => (1 : ℝ)/(2*n+1+k)
  have ht : Tendsto f atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => by linarith)
      tendsto_natCast_atTop_atTop
  have eq (n : ℕ) : (1 : ℝ)/(2*n+1+k) - 1/(2*(n+1)+1+k) = f n - f (n+1) := by
    simp [f]
  simp_rw [eq]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))]
  simp_rw [Finset.sum_range_sub']
  simpa [f] using (tendsto_const_nhds (x := f 0)).sub ht

private theorem sum_base (k : ℕ) : HasSum (summand 0 k) (base k).val := by
  induction k using Nat.twoStepInduction with
  | zero => exact sum_zero
  | one => exact sum_one
  | more k ih _ =>
    convert (ih.mul_left ((k:ℝ)/(k+2))).add ((telescope k).mul_left (2/(k+2:ℝ))) using 1
    · ext n
      simp [summand]
      field_simp
      ring
    · rw [base,Coeff.val_affine]
      push_cast
      field_simp
      ring

theorem sum_angle (j k : ℕ) : HasSum (summand j k) (angle j k).val := by
  induction j with
  | zero => exact sum_base k
  | succ j ih =>
    convert (hasSum_nat_add_iff' 1).mpr ih using 1
    · ext n
      simp only [summand, Nat.cast_succ]
      ring
    · rw [angle,Coeff.val_affine]
      simp [summand]
      ring

theorem log_two_bounds :
    1302374561632216 / 1878929321474205 ≤ Real.log 2 ∧
    Real.log 2 ≤ 6931471805600 / 10000000000000 := by
  have lo := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 10
  have hi := Real.log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith

private theorem power_int (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ x ∈ Ioc a b, 0 ≤ x^n) :
    (∫⁻ x in Ioo a b, R (x^n)) = R ((b^(n+1)-a^(n+1))/(n+1:ℝ)) := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioc a b))
    (show IntegrableOn (fun x : ℝ => x^n) (Ioc a b) volume from
      (continuous_id.pow n).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hp x hx),
    ← intervalIntegral.integral_of_le hab, integral_pow]

private theorem angular_term (j k n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫⁻ u in Ioo (0 : ℝ) s, ∫⁻ t in Ioo (-u) u,
        R (t^(2*(j+n)) * u^k / (s^(2*n+2)*u))) =
      R (s^(2*j+k) / s * summand j k n) := by
  let m := 2*(j+n)
  have ht (u : ℝ) (hu : 0 < u) :
      (∫⁻ t in Ioo (-u) u, R (t^m * u^k / (s^(2*n+2)*u))) =
        R (2 / ((m+1 : ℝ)*s^(2*n+2))) * R (u^(m+k)) := by
    have e (t : ℝ) : R (t^m * u^k / (s^(2*n+2)*u)) =
        R (u^k / (s^(2*n+2)*u)) * R (t^m) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, power_int m (by linarith)
      (fun t _ => by unfold m; rw [pow_mul]; positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [pow_add u m k, pow_succ u m, pow_succ (-u) m,
      show (-u)^m = u^m by unfold m; rw [pow_mul, neg_sq, ← pow_mul]]
    field_simp
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ht u hu.1),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, power_int (m+k) hs.le
      (fun u hu => pow_nonneg hu.1.le _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [zero_pow (by omega : m+k+1 ≠ 0), sub_zero, show m+k+1 = 2*j+k+(2*n+1) by unfold m; omega,
    pow_add s (2*j+k), pow_succ s (2*n+1)]
  unfold summand m
  push_cast
  field_simp
  ring

private theorem geometric_term (j k : ℕ) {s t u : ℝ} (hu : 0 < u)
    (hus : u < s) (ht : |t| < u) :
    HasSum (fun n : ℕ => t^(2*(j+n)) * u^k / (s^(2*n+2)*u))
      (t^(2*j) * u^k / weight s t u) := by
  have hs := hu.trans hus
  have he : t^2 < s^2 := sq_lt_sq.mpr (by rw [abs_of_pos hs]; exact ht.trans hus)
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ t^2/s^2)
    ((div_lt_one (by positivity)).mpr he)
  convert hg.mul_left (t^(2*j)*u^k/(s^2*u)) using 1
  · ext n
    rw [mul_add, pow_add, pow_add, div_pow, ← pow_mul, ← pow_mul]
    field_simp
  · unfold weight
    have := sub_pos.mpr he
    field_simp

private theorem angular (j k : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫⁻ u in Ioo (0 : ℝ) s, ∫⁻ t in Ioo (-u) u,
        R (t^(2*j) * u^k / weight s t u)) = R (s^(2*j+k)/s * (angle j k).val) := by
  let g := fun (n : ℕ) (u t : ℝ) => R (t^(2*(j+n)) * u^k / (s^(2*n+2)*u))
  have h (u : ℝ) (hu : u ∈ Ioo (0:ℝ) s) :
      (∫⁻ t in Ioo (-u) u, R (t^(2*j) * u^k / weight s t u)) =
      ∑' n, ∫⁻ t in Ioo (-u) u, g n u t := by
    rw [← lintegral_tsum (fun n => by unfold g; fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hx := geometric_term j k hu.1 hu.2 (abs_lt.mpr ht)
    rw [← hx.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ hx.summable]
    · intro n
      have := hu.1
      rw [pow_mul]
      positivity
  have mg (n : ℕ) : Measurable (fun u => ∫⁻ t in Ioo (-u) u, g n u t) := by
    let A : Set (ℝ × ℝ) := {p | |p.2| < p.1}
    have mA : MeasurableSet A := measurableSet_lt measurable_snd.abs measurable_fst
    have m := Measurable.lintegral_prod_right' (ν := volume)
      ((show Measurable (Function.uncurry (g n)) by unfold Function.uncurry g; fun_prop).indicator mA)
    convert m using 1
    ext u
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : |t| < u <;> simp [A, indicator, ← abs_lt, ht]
  have ha := (sum_angle j k).mul_left (s^(2*j+k)/s)
  rw [setLIntegral_congr_fun measurableSet_Ioo h, lintegral_tsum (fun n => (mg n).aemeasurable),
    ← ha.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold summand; positivity)
      ha.summable]
  exact tsum_congr fun n => angular_term j k n hs

def kernel (i j k : ℕ) (a : ℝ) (p : Triple) : ℝ :=
  p.1^i * p.2.1^(2*j) * p.2.2^k * Real.exp (-a*p.1) / (weight p.1 p.2.1 p.2.2)^2

def moment (i j k : ℕ) (a : ℝ) : ℝ :=
  ((i+2*j+k-1).factorial : ℝ) / a^(i+2*j+k) * (angle j k).val

theorem angle_pos (j k : ℕ) : 0 < (angle j k).val := by
  have h := sum_angle j k
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos (fun n => by unfold summand; positivity) 0
    (by unfold summand; positivity)

theorem kernel_integral (i j k : ℕ) (hn : 0 < i+2*j+k) {a : ℝ} (ha : 0 < a) :
    Integrable (fun p => kernel i j k a (stu p)) ∧
    (∫ p, kernel i j k a (stu p)) = Real.pi^2 * moment i j k a := by
  have hp : ∀ᵐ p ∂(volume : Measure (Space × Space)), 0 ≤ kernel i j k a (stu p) := by
    filter_upwards with p
    simp only [kernel, stu, pow_mul]
    positivity
  have hm : Measurable (kernel i j k a) := by unfold kernel weight; fun_prop
  have hpos := angle_pos j k
  have he : (∫ p, kernel i j k a (stu p)) = Real.pi^2 * moment i j k a := by
    rw [integral_eq_lintegral_of_nonneg_ae hp
      (hm.comp (show Measurable stu by unfold stu; fun_prop)).aestronglyMeasurable,
      lintegral_stu (fun p => R (kernel i j k a p)) hm.ennreal_ofReal]
    let m := i+2*j+k-1
    have hm' : m+1 = i+2*j+k := by unfold m; omega
    have eq (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
        (∫⁻ u in Ioo (0 : ℝ) s, ∫⁻ t in Ioo (-u) u, R (Real.pi^2 * weight s t u) *
          R (kernel i j k a (s,t,u))) =
          R (Real.pi^2 * (angle j k).val) * R (s^m * Real.exp (-a*s)) := by
      have h : 0 < s := hs
      have e : R (Real.pi^2 * (angle j k).val) * R (s^m * Real.exp (-a*s)) =
          R (Real.pi^2 * s^i * Real.exp (-a*s)) * R (s^(2*j+k)/s * (angle j k).val) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_add s (2*j) k]
        have e : s^m*s = s^i*s^(2*j)*s^k := by rw [← pow_succ,hm',pow_add,pow_add]
        field_simp
        linear_combination e
      rw [e, ← angular j k h]
      simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu =>
        setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hts : |t| < |s| := by rw [abs_of_pos h]; exact (abs_lt.mpr ht).trans hu.2
      have hw : 0 < weight s t u := mul_pos (sub_pos.mpr (sq_lt_sq.mpr hts)) hu.1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      unfold kernel
      dsimp only
      congr 1
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_radial_moment m ha)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            have : 0 < r := hr
            dsimp; positivity),
      radial_moment m ha, hm', ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    unfold moment m
    ring
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by unfold moment; positivity)),he⟩

end
end AtomicIonization.Unconditional.Hylleraas
