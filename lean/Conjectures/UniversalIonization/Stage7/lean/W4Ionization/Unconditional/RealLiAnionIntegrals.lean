import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLiAnionCert
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIntegrals
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHPSSphere
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHydrogenAngular
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSlaterCondon

namespace W4Ionization.Unconditional
open OAI.CoulombAtom MeasureTheory Set Filter Universal
open scoped InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1000000

namespace RealLiAnionIntegrals
open RealLiAnionCert
open SecondPeriod.SlaterTrials (triangular)

def common : ℕ := 79200

private theorem exp_cases (u : ℕ) (hu : u < 33) :
    exp2 u = 2 ∨ exp2 u = 9 ∨ exp2 u = 16 := by
  unfold exp2
  omega

private theorem exp_dvd (u : ℕ) (hu : u < 33) : exp2 u ∣ common := by
  rcases exp_cases u hu with e|e|e <;> rw [e] <;> decide

private theorem sum_dvd (u v : ℕ) (hu : u < 33) (hv : v < 33) :
    exp2 u + exp2 v ∣ common := by
  rcases exp_cases u hu with e|e|e <;> rcases exp_cases v hv with f|f|f <;>
    rw [e,f] <;> decide

private theorem clear_div {x z t : ℕ} (hx : x ∣ common) (hz : common^(t+1) ∣ z) :
    common^t ∣ z / x ∧ (↑(z / x) : ℚ) = z / (x : ℚ) := by
  rw [pow_succ, mul_comm] at hz
  have h := (mul_dvd_mul hx (dvd_refl (common^t))).trans hz
  exact ⟨(Nat.dvd_div_iff_mul_dvd (dvd_of_mul_right_dvd h)).mpr h,
    Nat.cast_div (dvd_of_mul_right_dvd h) (by
      exact_mod_cast ne_zero_of_dvd_ne_zero (by decide : common ≠ 0) hx)⟩

private theorem scale_dvd {k : ℕ} (hk : k ≤ 37) : common^k ∣ scale := by
  rw [show scale = common^37 by decide]
  exact pow_dvd_pow common hk

private theorem moment_succ (n : ℕ) (a : ℚ) :
    SecondPeriod.SlaterTrials.moment (n+1) a =
      (n+1 : ℚ) * SecondPeriod.SlaterTrials.moment n a / a := by
  unfold SecondPeriod.SlaterTrials.moment
  rw [Nat.factorial_succ, pow_succ a (n+1)]
  push_cast
  ring

/-- Each successive division consumes one power of the common denominator. -/
theorem moment_exact {x : ℕ} (hx : x ∣ common) (n t : ℕ) (ht : n+1+t ≤ 37) :
    common^t ∣ moment x n ∧
    (moment x n : ℚ) = scale * SecondPeriod.SlaterTrials.moment n (x/2) := by
  induction n generalizing t with
  | zero =>
    rw [moment]
    obtain ⟨h,e⟩ := clear_div hx (dvd_mul_of_dvd_left (scale_dvd (by omega : t+1 ≤ 37)) 2)
    refine ⟨h, e.trans ?_⟩
    simp only [SecondPeriod.SlaterTrials.moment, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, zero_add, pow_one]
    ring
  | succ n ih =>
    rw [moment]
    obtain ⟨h,e⟩ := ih (t+1) (by omega)
    obtain ⟨hd,he⟩ := clear_div hx (dvd_mul_of_dvd_left h (2*(n+1)))
    refine ⟨hd, he.trans ?_⟩
    rw [moment_succ, Nat.cast_mul, e]
    push_cast
    ring

private theorem triangle_sum (i j : ℕ) (a b : ℚ) :
    triangular i j a b = ∑ k ∈ Finset.range (i+1), (i.choose k : ℚ) *
      SecondPeriod.SlaterTrials.moment (i-k) a *
      SecondPeriod.SlaterTrials.moment (j+k) (a+b) := by
  rw [triangular, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem triangle_succ (i j : ℕ) (a b : ℚ) :
    triangular (i+1) j a b =
      ((i+1 : ℚ) * triangular i j a b + SecondPeriod.SlaterTrials.moment (i+1+j) (a+b)) / a := by
  rw [triangle_sum, Finset.sum_range_succ, triangle_sum, add_div, Finset.mul_sum,
    Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hki := Finset.mem_range.mp hk
    have hc : (↑((i+1).choose k) : ℚ) * ((i-k : ℕ) + 1 : ℚ) =
        i.choose k * (i+1 : ℚ) := by
      exact_mod_cast (show (i+1).choose k * (i-k+1) = i.choose k * (i+1) by
        rw [Nat.choose_mul_succ_eq, show i+1-k = i-k+1 by omega])
    rw [show i+1-k = i-k+1 by omega, moment_succ, ← mul_div_assoc, ← mul_assoc, hc]
    ring
  · rw [Nat.choose_self, Nat.cast_one, Nat.sub_self, add_comm j]
    simp [SecondPeriod.SlaterTrials.moment, div_eq_mul_inv, mul_comm]

private theorem tri_exact {x y : ℕ} (hx : x ∣ common) (hxy : x+y ∣ common)
    (i j t : ℕ) (ht : i+j+2+t ≤ 37) :
    common^t ∣ tri x y j i ∧ (tri x y j i : ℚ) = scale * triangular i j (x/2) (y/2) := by
  induction i generalizing t with
  | zero =>
    rw [tri]
    obtain ⟨h,e⟩ := moment_exact hxy j (t+1) (by omega)
    obtain ⟨hd,he⟩ := clear_div hx (dvd_mul_of_dvd_left h 2)
    refine ⟨hd, he.trans ?_⟩
    rw [Nat.cast_mul, e, Nat.cast_add, add_div, triangle_sum]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
      one_mul, add_zero, Nat.cast_ofNat]
    unfold SecondPeriod.SlaterTrials.moment
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    ring
  | succ i ih =>
    rw [tri]
    obtain ⟨h,e⟩ := ih (t+1) (by omega)
    obtain ⟨hm,em⟩ := moment_exact hxy (i+1+j) (t+1) (by omega)
    obtain ⟨hd,he⟩ := clear_div hx (dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_of_dvd_right h (i+1)) hm) 2)
    refine ⟨hd, he.trans ?_⟩
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, e, em, Nat.cast_add x y,
      add_div, triangle_succ]
    push_cast
    ring

def rate (u : ℕ) : ℚ := (exp2 u : ℚ) / 2

theorem rate_pos (u : ℕ) : 0 < rate u := by
  unfold rate exp2
  positivity

private abbrev dr : Measure ℝ := volume.restrict (Ioi 0)
private def wedgeTerm (i j : ℕ) (a b : ℚ) (p : ℝ × ℝ) :=
  if p.2 < p.1 then radialPrimitive i a p.1 * radialPrimitive j b p.2 else 0

private theorem wedge_integral (i j : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (wedgeTerm i j a b) (dr.prod dr) ∧
    (∫ p, wedgeTerm i j a b p ∂dr.prod dr) = (triangular i j a b : ℝ) := by
  have hint : Integrable (wedgeTerm i j a b) (dr.prod dr) :=
    ((integrable_radial_moment i (by exact_mod_cast ha : (0 : ℝ) < a)).mul_prod
      (integrable_radial_moment j (by exact_mod_cast hb : (0 : ℝ) < b))).indicator
        (measurableSet_lt measurable_snd measurable_fst)
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint, ← integral_triangular _ _ ha hb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  change (∫ r in Ioi (0 : ℝ), (Ioi t).indicator
    (fun r => radialPrimitive i a r * radialPrimitive j b t) r) = _
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi ht.le)]

/-- Both factors include the Jacobian from the three-dimensional polar integral. -/
def radialKernel (l n m : ℕ) (a b : ℚ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
    radialPrimitive (n+2) a r * radialPrimitive (m+2) b t *
      (min r t ^ l / max r t ^ (l+1))

theorem radialKernel_triangles (l n m : ℕ) (hn : l ≤ n+1) (hm : l ≤ m+1)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    radialKernel l n m a b =
      ↑(triangular (n+1-l) (m+2+l) a b + triangular (m+1-l) (n+2+l) b a) := by
  obtain ⟨h1,e1⟩ := wedge_integral (n+1-l) (m+2+l) ha hb
  obtain ⟨h2,e2⟩ := wedge_integral (m+1-l) (n+2+l) hb ha
  have hs := h2.swap
  change Integrable (fun p : ℝ × ℝ => wedgeTerm (m+1-l) (n+2+l) b a p.swap)
    (dr.prod dr) at hs
  rw [Rat.cast_add, ← e1, ← e2, ← integral_prod_swap (wedgeTerm (m+1-l) (n+2+l) b a)]
  refine Eq.trans ?_ ((integral_prod _ (h1.add hs)).symm.trans (integral_add h1 hs))
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne dr r, ae_restrict_mem measurableSet_Ioi] with t hne ht
  have ht' : 0 < t := ht
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [max_eq_left h.le, min_eq_right h.le, Pi.add_apply, Prod.swap_prod_mk,
      wedgeTerm, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero, radialPrimitive,
      pow_add t (m+2) l]
    rw [show n+2 = (n+1-l)+(l+1) by omega, pow_add r]
    field_simp
  · simp only [max_eq_right h.le, min_eq_left h.le, Pi.add_apply, Prod.swap_prod_mk,
      wedgeTerm, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), zero_add, radialPrimitive,
      pow_add r (n+2) l]
    rw [show m+2 = (m+1-l)+(l+1) by omega, pow_add t]
    field_simp

/-- Only slots with nonnegative outer powers are used by an angular product. -/
def radialKernelReal (L u v : ℕ) : ℝ :=
  if supported L u v then radialKernel L (u%11) (v%11) (rate u) (rate v) else 0

private theorem half_eq (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33) :
    (halfK L u v : ℚ) = scale * triangular (u%11+1-L) (v%11+2+L) (rate u) (rate v) :=
  (tri_exact (exp_dvd u hu) (sum_dvd u v hu hv) _ _ 0 (by omega)).2

theorem scale_pos : 0 < (scale : ℝ) := by exact_mod_cast (by decide : 0 < scale)

theorem radial_kernel_eq_cert (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33) :
    radialKernelReal L u v = (RealLiAnionCert.kernel L u v : ℝ) / (RealLiAnionCert.scale : ℝ) := by
  unfold radialKernelReal RealLiAnionCert.kernel
  split
  · rename_i h
    simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [radialKernel_triangles _ _ _ h.1 h.2 (rate_pos u) (rate_pos v), eq_div_iff scale_pos.ne']
    have e := congrArg (fun q : ℚ => (q : ℝ))
      (congrArg₂ (· + ·) (half_eq L u v hL hu hv) (half_eq L v u hL hv hu))
    push_cast at e ⊢
    rw [e]
    ring
  · simp

/-- Solid zonal harmonics for the s, p and d blocks. -/
def Q (l : ℕ) (x y : Space) : ℝ :=
  match l with
  | 0 => 1
  | 1 => ⟪x,y⟫_ℝ
  | 2 => 3/2 * ⟪x,y⟫_ℝ^2 - 1/2 * ‖x‖^2 * ‖y‖^2
  | _ => 0

theorem Q_ray {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (r s : ℝ) (l : ℕ) (hl : l ≤ 2) :
    Q l (r • x) (s • y) = (r*s)^l * legendre l ⟪x,y⟫_ℝ := by
  interval_cases l <;>
    simp [Q, legendre_zero, legendre_one, legendre_two, real_inner_smul_left,
      real_inner_smul_right, norm_smul, hx, hy, Real.norm_eq_abs] <;> ring

theorem Q_homogeneous (x y : Space) (l : ℕ) (hl : l ≤ 2) :
    Q l x y = (‖x‖*‖y‖)^l * legendre l ⟪hpsUnit x,hpsUnit y⟫_ℝ := by
  by_cases hx : x = 0
  · subst x
    interval_cases l <;> simp [Q, legendre_zero]
  by_cases hy : y = 0
  · subst y
    interval_cases l <;> simp [Q, legendre_zero]
  have h := Q_ray (hpsUnit_norm hx) (hpsUnit_norm hy) ‖x‖ ‖y‖ l hl
  rwa [show ‖x‖ • hpsUnit x = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x,
    show ‖y‖ • hpsUnit y = y from smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y] at h

private theorem weighted_mem {P : Space → ℝ} (hc : Continuous P) {C d : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |P x| ≤ C*(1+‖x‖)^d) (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    MemLp (fun x => ((P x * radialPrimitive k ζ ‖x‖ : ℝ) : ℂ)) 2 := by
  let n := ⌈d⌉₊
  have h := ((slater_memLp k hζ).add (slater_memLp (n+k) hζ)).const_mul
    ((C * 2^(n-1) : ℝ) : ℂ)
  refine h.mono (by unfold radialPrimitive; fun_prop) (Eventually.of_forall fun x => ?_)
  have hp : |P x| ≤ C * 2^(n-1) * (1+‖x‖^n) := by
    refine (hb _).trans ?_
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+‖x‖) (Nat.le_ceil d)).trans ?_
    rw [Real.rpow_natCast]
    simpa [n] using add_pow_le (show (0:ℝ) ≤ 1 by positivity) (norm_nonneg x) n
  simp only [Pi.add_apply, slaterOrbital, ← Complex.ofReal_add, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, radialPrimitive, pow_add]
  rw [abs_of_nonneg hC, abs_of_nonneg (show (0 : ℝ) ≤ 2^(n-1) by positivity), abs_of_nonneg (by positivity :
    0 ≤ ‖x‖ ^ k), abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity :
    0 ≤ ‖x‖^k * Real.exp (-ζ * ‖x‖) + ‖x‖^n * ‖x‖^k * Real.exp (-ζ * ‖x‖))]
  exact (mul_le_mul_of_nonneg_right hp (show 0 ≤ ‖x‖^k * Real.exp (-ζ * ‖x‖)
    by positivity)).trans_eq (by ring)

def stoOrbital (P : Space → ℝ) (k : ℕ) (ζ : ℝ) : Slater.Orbital where
  f x := P x * radialPrimitive k ζ ‖x‖
  df a x := P x * (radialSlope k ζ ‖x‖ * (x a / ‖x‖)) +
    fderiv ℝ P x (spaceDirections a) * radialPrimitive k ζ ‖x‖

private theorem weighted_gradient_mem {P : Space → ℝ} (hc : Continuous P) {C d : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |P x| ≤ C*(1+‖x‖)^d) (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ)
    (a : Fin 3) :
    MemLp (fun x => (P x : ℂ) * slaterGradient k ζ a x) 2 := by
  have h := ((weighted_mem hc hC hb (k-1) hζ).const_mul (k:ℂ)).sub
    ((weighted_mem hc hC hb k hζ).const_mul (ζ:ℂ))
  refine h.mono (by unfold slaterGradient radialSlope radialPrimitive; fun_prop) ?_
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  have hle : ‖((x a / ‖x‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, norm_div, norm_norm, div_le_one (norm_pos_iff.mpr hx)]
    exact PiLp.norm_apply_le x a
  simp only [slaterGradient, radialSlope, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_natCast, Pi.sub_apply]
  rw [← mul_assoc, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans_eq (by congr 1; ring)

theorem sto_regular (P : Space → ℝ) (hP : ContDiff ℝ ∞ P)
    (hb : ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧ (∀ x, |P x| ≤ C * (1 + ‖x‖)^d) ∧
      (∀ a : Fin 3, ∀ x, |fderiv ℝ P x (spaceDirections a)| ≤ C * (1 + ‖x‖)^d))
    (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : Slater.Regular (stoOrbital P k ζ) := by
  obtain ⟨C,d,hC,_,hp,hd⟩ := hb
  have hf := weighted_mem hP.continuous hC hp k hζ
  have hg := weighted_gradient_mem hP.continuous hC hp k hζ
  have hd' := fun a => weighted_mem ((hP.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := spaceDirections a))) hC (hd a) k hζ
  refine ⟨hf, fun a => ?_, ?_⟩
  · simpa only [stoOrbital, slaterGradient, Complex.ofReal_add,
      Complex.ofReal_mul] using! (hg a).add (hd' a)
  intro a φ hφ hc
  have hw := slater_weakDerivative k hζ a (P * φ) (hP.mul hφ) hc.mul_left
  have hline (x : Space) : lineDeriv ℝ (P * φ) x (spaceDirections a) =
      P x * lineDeriv ℝ φ x (spaceDirections a) + fderiv ℝ P x (spaceDirections a) * φ x := by
    have hp' := hP.differentiable (by simp) x
    have hφ' := hφ.differentiable (by simp) x
    rw [(hp'.mul hφ').lineDeriv_eq_fderiv, fderiv_mul hp' hφ', hφ'.lineDeriv_eq_fderiv]
    simp [mul_comm]
  have he (x : Space) :
      slaterOrbital k ζ x * Complex.ofReal (lineDeriv ℝ (P * φ) x (spaceDirections a)) =
      ((P x * radialPrimitive k ζ ‖x‖ : ℝ) : ℂ) * Complex.ofReal (lineDeriv ℝ φ x (spaceDirections a)) +
      ((fderiv ℝ P x (spaceDirections a) * radialPrimitive k ζ ‖x‖ : ℝ) : ℂ) * (φ x : ℂ) := by
    rw [hline]
    simp only [slaterOrbital, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have he' (x : Space) :
      ((stoOrbital P k ζ).df a x : ℂ) * (φ x : ℂ) =
      slaterGradient k ζ a x * ((P * φ) x : ℂ) +
      ((fderiv ℝ P x (spaceDirections a) * radialPrimitive k ζ ‖x‖ : ℝ) : ℂ) * (φ x : ℂ) := by
    simp only [stoOrbital, slaterGradient, Pi.mul_apply, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hi := (hd' a).integrable_mul (test_memLp hφ hc)
  change (∫ x, slaterOrbital k ζ x * Complex.ofReal (lineDeriv ℝ (P * φ) x (spaceDirections a))) = _ at hw
  simp_rw [he] at hw
  rw [integral_add] at hw
  case hf => exact hf.integrable_mul (test_deriv_memLp hφ hc (spaceDirections a))
  case hg => exact hi
  simp_rw [he']
  rw [integral_add]
  · rw [neg_add, ← hw, add_neg_cancel_right]
    rfl
  · exact (slaterGradient_memLp k hζ a).integrable_mul (test_memLp (hP.mul hφ) hc.mul_left)
  · exact hi

theorem sto_deriv (P : Space → ℝ) (hP : ContDiff ℝ ∞ P) (k : ℕ) (ζ : ℝ)
    (a : Fin 3) (x : Space) (hx : x ≠ 0) :
    ((stoOrbital P k ζ).df a x : ℂ) =
      fderiv ℝ (fun y => ((P y * ‖y‖ ^ k * Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)) x
        (spaceDirections a) := by
  let f := fun y : Space => radialPrimitive k ζ ‖y‖
  have hf : DifferentiableAt ℝ f x :=
    (radialPrimitive_deriv k ζ _).differentiableAt.comp x
      (differentiableAt_id.norm ℝ hx)
  have hp := hP.differentiable (by simp) x
  have e : fderiv ℝ f x (spaceDirections a) = radialSlope k ζ ‖x‖ * (x a / ‖x‖) :=
    hf.lineDeriv_eq_fderiv.symm.trans (slater_lineDeriv k ζ a x hx)
  have eq : (fun y => ((P y * ‖y‖ ^ k * Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (P * f) := by
    funext y
    simp [f, radialPrimitive, mul_assoc]
  rw [eq, (Complex.ofRealCLM.hasFDerivAt.comp x (hp.mul hf).hasFDerivAt).fderiv,
    fderiv_mul hp hf]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, smul_eq_mul, Complex.ofRealCLM_apply, e, stoOrbital]
  rw [mul_comm (f x)]

theorem sto_poly_radial_sobolev (P : Space → ℝ)
    (hP : ContDiff ℝ ∞ P) (hP_poly : ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧
      (∀ x, |P x| ≤ C * (1 + ‖x‖) ^ d) ∧
      (∀ a : Fin 3, ∀ x, |fderiv ℝ P x (spaceDirections a)| ≤ C * (1 + ‖x‖) ^ d))
    (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ g : Fin 3 → Space → ℂ,
      Integrable (fun x => ((P x * ‖x‖ ^ k * Real.exp (-ζ * ‖x‖) : ℝ) : ℂ)) ∧
      (∀ a, Integrable (fun x => ‖g a x‖ ^ 2)) ∧
      (∀ a, ∀ᵐ x, g a x = fderiv ℝ (fun y => ((P y * ‖y‖ ^ k * Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)) x
        (spaceDirections a)) := by
  have h := sto_regular P hP hP_poly k hζ
  refine ⟨fun a x => ↑((stoOrbital P k ζ).df a x), ?_,
    fun a => (memLp_two_iff_integrable_sq_norm (h.2.1 a).aestronglyMeasurable).mp (h.2.1 a), fun a => ?_⟩
  · have hh := (sto_regular P hP hP_poly k (half_pos hζ)).1
    refine (hh.integrable_mul (slater_memLp 0 (half_pos hζ))).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, stoOrbital, slaterOrbital, ← Complex.ofReal_mul, mul_assoc,
      radialPrimitive_mul, add_zero, add_halves]
    simp only [radialPrimitive]
  · filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    exact sto_deriv P hP k ζ a x hx

open HydrogenAngular (Sphere surface)
open scoped ENNReal Pointwise

private def area : Measure Space := surface.map Subtype.val

private instance : IsFiniteMeasure area := by unfold area; infer_instance

private theorem area_isometry (A : Space ≃ₗᵢ[ℝ] Space) : area.map A = area := by
  ext S hS
  rw [Measure.map_apply A.continuous.measurable hS, area,
    Measure.map_apply measurable_subtype_coe (A.continuous.measurable hS),
    Measure.map_apply measurable_subtype_coe hS,
    Measure.toSphere_apply' _ (measurable_subtype_coe (A.continuous.measurable hS)),
    Measure.toSphere_apply' _ (measurable_subtype_coe hS)]
  congr 1
  have e : Ioo (0:ℝ) 1 • (Subtype.val '' ((Subtype.val : Sphere → Space) ⁻¹' (A ⁻¹' S))) =
      A ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' ((Subtype.val : Sphere → Space) ⁻¹' S))) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨s,hs,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨⟨A s.val, by simp⟩,hs,rfl⟩,(map_smul A r s.val).symm⟩
    · rintro ⟨r,hr,_,⟨s,hs,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨⟨A.symm s.val, by simp⟩,?_,rfl⟩,A.injective ?_⟩
      · change A (A.symm s.val) ∈ S
        rwa [A.apply_symm_apply]
      · rw [map_smul, A.apply_symm_apply]
        exact he
  rw [e, A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding]

private theorem char_eq {μ : Measure Space} (hi : ∀ A : Space ≃ₗᵢ[ℝ] Space, μ.map A = μ)
    {v w : Space} (h : ‖v‖ = ‖w‖) : charFun μ v = charFun μ w := by
  let A := (ℝ ∙ (v-w))ᗮ.reflection
  have hw : A v = w := Submodule.reflection_sub h
  rw [charFun_apply, charFun_apply]
  conv_rhs =>
    rw [← hi A, integral_map A.continuous.measurable.aemeasurable (by fun_prop), ← hw]
  simp_rw [A.inner_map_map]

private theorem area_real : area.real univ = 4 * Real.pi := by
  rw [Measure.real, area, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, ← Measure.real, Measure.toSphere_real_apply_univ]
  norm_num [Space, Measure.real, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  ring

/-- Identify the law of a Gaussian direction with the normalized polar measure.
Averaging the characteristic function in both unit vectors avoids coordinates. -/
theorem surface_map :
    surface.map Subtype.val = ENNReal.ofReal (4 * Real.pi) • sphereLaw := by
  change area = _
  have : IsFiniteMeasure (ENNReal.ofReal (4 * Real.pi) • sphereLaw) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.ext_of_charFun
  funext t
  let F (x y : Space) := Complex.exp (↑(⟪x, ‖t‖ • y⟫_ℝ) * Complex.I)
  have hint : Integrable (Function.uncurry F) (area.prod sphereLaw) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold Function.uncurry F; fun_prop) ?_
    exact Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le
  have ha : ∀ᵐ x ∂area, ‖x‖ = 1 := by
    rw [area, ae_map_iff measurable_subtype_coe.aemeasurable (by measurability)]
    exact Eventually.of_forall HydrogenAngular.unit
  have h1 : ∀ᵐ x ∂area, (∫ y, F x y ∂sphereLaw) = charFun sphereLaw t := by
    filter_upwards [ha] with x hx
    rw [← char_eq sphereLaw_isometry (v := ‖t‖ • x) (by simp [norm_smul,hx]), charFun_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F, real_inner_smul_right, real_inner_comm x y]
  have h2 : ∀ᵐ y ∂sphereLaw, (∫ x, F x y ∂area) = charFun area t := by
    filter_upwards [sphereLaw_unit] with y hy
    exact char_eq area_isometry (v := ‖t‖ • y) (by simp [norm_smul,hy])
  have e := integral_integral_swap hint
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_const, area_real,
    integral_const, probReal_univ, one_smul] at e
  conv_rhs =>
    rw [charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  exact e.symm

theorem surface_integral {f : Space → ℝ} (hf : Measurable f) :
    (∫ s : Sphere, f s.val ∂surface) = 4 * Real.pi * ∫ x, f x ∂sphereLaw := by
  rw [← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    surface_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem solid_reproducing {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (l : ℕ) (hl : l ≤ 2) :
    (∫ s : Sphere, Q l v s.val * Q l w s.val ∂surface) =
      4 * Real.pi * (1 / (2 * (l:ℝ) + 1) * legendre l ⟪v,w⟫_ℝ) := by
  rw [← sphereLaw_legendre_reproducing l hv hw,
    ← surface_integral (f := fun x => legendre l ⟪v,x⟫_ℝ * legendre l ⟪w,x⟫_ℝ)
      (by unfold legendre; fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have h (x : Space) (hx : ‖x‖ = 1) : Q l x s.val = legendre l ⟪x,s.val⟫_ℝ := by
    simpa using Q_ray hx (HydrogenAngular.unit s) 1 1 l hl
  dsimp only
  rw [h v hv, h w hw]

/-- The five entries multiply the five integer kernel tables in W.
The factor 35 clears the denominators of all six products. -/
def gaunt35 (a b : ℕ) : Fin 5 → ℕ :=
  match a, b with
  | 0, 0 => ![35,0,0,0,0]
  | 0, 1 | 1, 0 => ![0,35,0,0,0]
  | 0, 2 | 2, 0 => ![0,0,35,0,0]
  | 1, 1 => ![105,0,42,0,0]
  | 1, 2 | 2, 1 => ![0,70,0,45,0]
  | 2, 2 => ![175,0,50,0,50]
  | _, _ => 0

private theorem P3 (t : ℝ) : legendre 3 t = (5*t^3-3*t)/2 := by
  have h := legendre_recurrence 1 t
  norm_num [legendre_one, legendre_two] at h
  linarith only [h]

private theorem P4 (t : ℝ) : legendre 4 t = (35*t^4-30*t^2+3)/8 := by
  have h := legendre_recurrence 2 t
  norm_num [legendre_two, P3] at h
  linarith only [h]

theorem gaunt_product (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (t : ℝ) :
    35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) * legendre a t * legendre b t =
      ∑ L : Fin 5, (gaunt35 a b L : ℝ) * (2*(L.val:ℝ)+1) * legendre L.val t := by
  interval_cases a <;> interval_cases b <;>
    norm_num [Fin.sum_univ_succ, gaunt35, legendre_zero, legendre_one, legendre_two, P3, P4] <;>
    ring

private theorem projected_kernel {v : Space} (hv : ‖v‖ = 1) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (l : ℕ) :
    Integrable (fun x => legendre l ⟪v,x⟫_ℝ * (1 / ‖r • x - s • v‖)) sphereLaw ∧
    (∫ x, legendre l ⟪v,x⟫_ℝ * (1 / ‖r • x - s • v‖) ∂sphereLaw) =
      min r s ^ l / max r s ^ (l+1) * (1 / (2*(l:ℝ)+1)) := by
  have hv' : ‖s • v‖ = s := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hs.le]
  have he := hpsSphere_projection l hv (c := 0) (z := s • v)
    (norm_pos_iff.mp (hv'.symm ▸ hs : 0 < ‖s • v‖)) hr
  have hu : hpsUnit (s • v) = v := by rw [hpsUnit, hv', inv_smul_smul₀ hs.ne']
  simp only [zero_add, sub_zero, hv', hu, real_inner_self_eq_norm_sq, hv, one_pow,
    legendre_eval_one, mul_one] at he
  refine ⟨Integrable.of_integral_ne_zero (he.trans_ne ?_), he⟩
  have hmin := lt_min hr hs
  have hmax := hr.trans_le (le_max_left r s)
  positivity

theorem gaunt_coulomb {v : Space} (hv : ‖v‖ = 1) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    (∫ x, 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) * legendre a ⟪v,x⟫_ℝ *
      legendre b ⟪v,x⟫_ℝ * (1 / ‖r • x - s • v‖) ∂sphereLaw) =
      ∑ L : Fin 5, (gaunt35 a b L : ℝ) * (min r s ^ L.val / max r s ^ (L.val+1)) := by
  simp_rw [gaunt_product a b ha hb, Finset.sum_mul,
    mul_assoc (_ * (2 * (_:ℝ) + 1)) (legendre _ _) (1 / _)]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun L _ => ?_
    rw [integral_const_mul, (projected_kernel hv hr hs L.val).2]
    field_simp
  · exact fun L _ => (projected_kernel hv hr hs L.val).1.const_mul _

/-- Real, spin-independent spatial amplitudes with a Sobolev representative. -/
def Spatial {n : ℕ} (f : Configuration n → ℝ) : Prop :=
  ∃ F : FormVector n, SobolevVector F ∧ ∀ s x, F.value s x = ↑(f x)

namespace Spatial
variable {n : ℕ} {f g : Configuration n → ℝ}

theorem scale (hf : Spatial f) (c : ℝ) : Spatial (fun x => c * f x) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨scaleForm c F, hF.scale c, by simp [scaleForm,h]⟩

theorem sum {ι : Type} [Fintype ι] {v : ι → Configuration n → ℝ}
    (h : ∀ i, Spatial (v i)) : Spatial (fun x => ∑ i, v i x) := by
  unfold Spatial at h
  choose F hF he using h
  exact ⟨sumForm F, SobolevVector.sum hF, by simp [sumForm,he]⟩

theorem add (hf : Spatial f) (hg : Spatial g) : Spatial (fun x => f x + g x) := by
  have h : ∀ i : Fin 2, Spatial (![f,g] i) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using sum h

theorem congr (hf : Spatial f) (e : ∀ x, f x = g x) : Spatial g := funext e ▸ hf

theorem pair {u v : Slater.Orbital} (hu : Slater.Regular u) (hv : Slater.Regular v) :
    Spatial (fun x : Configuration 2 => u.f (x 0) * v.f (x 1)) := by
  refine ⟨tensorForm (Slater.single u) (Slater.single v),
    hu.single_sobolev.tensor hv.single_sobolev, fun s x => ?_⟩
  rw [Complex.ofReal_mul]
  rfl

theorem tensor {f g : Configuration 2 → ℝ} (hf : Spatial f) (hg : Spatial g) :
    Spatial (fun x : Configuration 4 => f ![x 0,x 1] * g ![x 2,x 3]) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,he'⟩ := hg
  refine ⟨tensorForm F G, hF.tensor hG, fun s x => ?_⟩
  have e₁ : leftList (M := 2) (N := 2) x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  have e₂ : rightList (M := 2) (N := 2) x = ![x 2,x 3] := by funext i; fin_cases i <;> rfl
  simp only [tensorForm, he, he', e₁, e₂, Complex.ofReal_mul]

end Spatial

private def coord (i : Fin 3) (x : Space) : ℝ := x i
private def quad (i j : Fin 3) (x : Space) : ℝ := x i * x j

private theorem coord_est (i : Fin 3) (x : Space) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

private theorem axis_est (i a : Fin 3) : |spaceDirections a i| ≤ 1 := by
  simpa [spaceDirections] using coord_est i (spaceDirections a)

private theorem regular_one (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    Slater.Regular (stoOrbital (fun _ => 1) k ζ) := by
  apply sto_regular _ contDiff_const _ k hζ
  exact ⟨1,0,by norm_num,le_rfl,by simp,by simp⟩

private theorem regular_coord (i : Fin 3) (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    Slater.Regular (stoOrbital (coord i) k ζ) := by
  let p : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  refine sto_regular _ p.contDiff ⟨1,1,by norm_num,by norm_num,?_,?_⟩ k hζ
  · intro x
    simp only [Real.rpow_one, one_mul]
    exact (coord_est i x).trans (le_add_of_nonneg_left zero_le_one)
  · intro a x
    rw [p.hasFDerivAt.fderiv, Real.rpow_one, one_mul]
    exact (axis_est i a).trans (le_add_of_nonneg_right (norm_nonneg x))

private theorem regular_quad (i j : Fin 3) (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    Slater.Regular (stoOrbital (quad i j) k ζ) := by
  let p : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  let q : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  refine sto_regular (⇑p * ⇑q) (p.contDiff.mul q.contDiff)
    ⟨1,2,by norm_num,by norm_num,?_,?_⟩ k hζ
  · intro x
    rw [Real.rpow_two, one_mul, Pi.mul_apply, abs_mul, sq]
    exact mul_le_mul ((coord_est i x).trans (le_add_of_nonneg_left zero_le_one))
      ((coord_est j x).trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _) (by positivity)
  · intro a x
    rw [fderiv_mul p.differentiableAt q.differentiableAt, p.hasFDerivAt.fderiv,
      q.hasFDerivAt.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Real.rpow_two, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (coord_est i x) (axis_est j a) (abs_nonneg _) (norm_nonneg x))
      (mul_le_mul (coord_est j x) (axis_est i a) (abs_nonneg _) (norm_nonneg x))).trans ?_
    nlinarith [sq_nonneg ‖x‖]

def primitivePair (l k m : ℕ) (a b : ℝ) (x : Configuration 2) :=
  Q l (x 0) (x 1) * radialPrimitive k a ‖x 0‖ * radialPrimitive m b ‖x 1‖

private theorem norm_sq_coord (x : Space) : ‖x‖^2 = ∑ i, x i * x i := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, ← sq]

theorem primitivePair_spatial (l k m : ℕ) (hl : l ≤ 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Spatial (primitivePair l k m a b) := by
  interval_cases l
  · refine (Spatial.pair (regular_one k ha) (regular_one m hb)).congr fun x => ?_
    simp [primitivePair, Q, stoOrbital]
  · refine (Spatial.sum (fun i => Spatial.pair (regular_coord i k ha)
      (regular_coord i m hb))).congr fun x => ?_
    simp only [primitivePair, Q, stoOrbital, coord, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h := Spatial.sum (fun i => Spatial.sum (fun j =>
      Spatial.pair (regular_quad i j k ha) (regular_quad i j m hb)))
    have h' := Spatial.sum (fun i => Spatial.sum (fun j =>
      Spatial.pair (regular_quad i i k ha) (regular_quad j j m hb)))
    refine ((h.scale (3/2)).add (h'.scale (-1/2))).congr fun x => ?_
    simp only [primitivePair, Q, stoOrbital, quad, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, star_trivial, norm_sq_coord, Fin.sum_univ_three]
    ring

def dimension (l : Fin 3) : ℕ := (basis[l.val]?.getD []).length
abbrev Index (l : Fin 3) := Fin (dimension l)
def code (l : Fin 3) (i : Index l) : ℕ := (basis[l.val]?.getD [])[i.val]?.getD 0
def entry (A : Blocks) (l : Fin 3) (i j : Index l) : ℤ :=
  signed (((A[l.val]?.getD [])[i.val]?.getD [])[j.val]?.getD 0)

theorem basis_bounds : ∀ (l : Fin 3) (i : Index l),
    code l i ≤ 16 ∧ l.val ≤ code l i % 11 := by decide +kernel

def zeta (u : ℕ) : ℝ := (1 + 7 * (↑(u/11) : ℝ))/2

theorem zeta_pos (u : ℕ) : 0 < zeta u := by unfold zeta; positivity

def basisPair (l : Fin 3) (i j : Index l) :=
  primitivePair l.val (code l i % 11 - l.val) (code l j % 11 - l.val)
    (zeta (code l i)) (zeta (code l j))

theorem basisPair_eq (l : Fin 3) (i j : Index l) (x : Configuration 2) :
    basisPair l i j x = legendre l.val ⟪hpsUnit (x 0),hpsUnit (x 1)⟫_ℝ *
      radialPrimitive (code l i % 11) (zeta (code l i)) ‖x 0‖ *
      radialPrimitive (code l j % 11) (zeta (code l j)) ‖x 1‖ := by
  unfold basisPair primitivePair radialPrimitive
  rw [Q_homogeneous _ _ _ (by omega), mul_pow]
  have e (u : Index l) (r : ℝ) : r^(code l u % 11) = r^l.val * r^(code l u % 11 - l.val) := by
    rw [← pow_add, Nat.add_sub_of_le (basis_bounds l u).2]
  rw [e i ‖x 0‖, e j ‖x 1‖]
  ring

def geminal (A : Blocks) (x : Configuration 2) :=
  ∑ l : Fin 3, ∑ i : Index l, ∑ j : Index l,
    ((2*(l.val:ℝ)+1) * (entry A l i j : ℝ)) * basisPair l i j x

theorem geminal_spatial (A : Blocks) : Spatial (geminal A) := by
  apply Spatial.sum
  intro l
  apply Spatial.sum
  intro i
  apply Spatial.sum
  intro j
  exact (primitivePair_spatial l.val _ _ (by omega) (zeta_pos _) (zeta_pos _)).scale _

def pairProduct (C E : Blocks) (x : Configuration 4) :=
  geminal C ![x 0,x 1] * geminal E ![x 2,x 3] + geminal E ![x 0,x 1] * geminal C ![x 2,x 3]

theorem pairProduct_spatial (C E : Blocks) : Spatial (pairProduct C E) :=
  ((geminal_spatial C).tensor (geminal_spatial E)).add
    ((geminal_spatial E).tensor (geminal_spatial C))

def spins : Spins 4 := ![0,1,0,1]

private def seed (C E : Blocks) : FormVector 4 where
  value s := (scaleForm (if s = spins then 1/2 else 0) (pairProduct_spatial C E).choose).value s
  gradient s := (scaleForm (if s = spins then 1/2 else 0) (pairProduct_spatial C E).choose).gradient s

private theorem seed_sobolev (C E : Blocks) : SobolevVector (seed C E) := by
  have h (s : Spins 4) := (pairProduct_spatial C E).choose_spec.1.scale
    (if s = spins then 1/2 else 0)
  exact ⟨fun s => (h s).1 s, fun s => (h s).2.1 s, fun s => (h s).2.2 s⟩

abbrev Perm := Equiv.Perm (Fin 4)

def antisym (T : FormVector 4) : FormVector 4 :=
  sumForm (fun p : Perm => scaleForm (Slater.parity p) (reindexForm p.symm T))

theorem antisym_value (T : FormVector 4) (s : Spins 4) (x : Configuration 4) :
    (antisym T).value s x =
      ∑ p : Perm, ((Equiv.Perm.sign p : ℤ) : ℂ) * T.value (s ∘ p) (x ∘ p) := by
  simp only [antisym, sumForm, scaleForm, reindexForm, Slater.parity, Equiv.symm_symm,
    Complex.ofReal_intCast]

theorem antisym_signed (T : FormVector 4) (q : Perm) (s : Spins 4) (x : Configuration 4) :
    (antisym T).value (s ∘ q) (x ∘ q) =
      ((Equiv.Perm.sign q : ℤ) : ℂ) * (antisym T).value s x := by
  rw [antisym_value, antisym_value, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ ?_
  intro p
  change _ * T.value (s ∘ (q*p : Perm)) (x ∘ (q*p : Perm)) = _
  rw [show (Equiv.mulLeft q) p = q * p by rfl, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Equiv.Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]

def trial (C E : Blocks) : FormVector 4 := antisym (seed C E)

theorem trial_sobolev (C E : Blocks) : SobolevFermion (trial C E) := by
  have h : SobolevVector (trial C E) :=
    SobolevVector.sum (fun p : Perm => ((seed_sobolev C E).reindex p.symm).scale _)
  exact ⟨h.1,h.2.1,h.2.2,fun p s => Eventually.of_forall (antisym_signed _ p s)⟩

def liAnion : FormVector 4 := trial X Y

theorem liAnion_sobolev : SobolevFermion liAnion := trial_sobolev X Y

private def upSwap : Perm := Equiv.swap 0 2
private def downSwap : Perm := Equiv.swap 1 3
private def stabilizer : Finset Perm := {1,upSwap,downSwap,upSwap * downSwap}

private theorem mem_stabilizer (p : Perm) (h : spins ∘ p = spins) : p ∈ stabilizer := by
  have hu (i : Fin 4) (hi : spins i = 0) : p i = 0 ∨ p i = 2 := by
    have e : spins (p i) = 0 := (congrFun h i).trans hi
    exact (show ∀ j, spins j = 0 → j = 0 ∨ j = 2 by decide) _ e
  have hd (i : Fin 4) (hi : spins i = 1) : p i = 1 ∨ p i = 3 := by
    have e : spins (p i) = 1 := (congrFun h i).trans hi
    exact (show ∀ j, spins j = 1 → j = 1 ∨ j = 3 by decide) _ e
  have u : (p 0 = 0 ∧ p 2 = 2) ∨ (p 0 = 2 ∧ p 2 = 0) := by
    have := p.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h₀ := hu 0 rfl
    have h₂ := hu 2 rfl
    grind
  have d : (p 1 = 1 ∧ p 3 = 3) ∨ (p 1 = 3 ∧ p 3 = 1) := by
    have := p.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h₁ := hd 1 rfl
    have h₃ := hd 3 rfl
    grind
  simp only [stabilizer, Finset.mem_insert, Finset.mem_singleton]
  rcases u with ⟨h₀,h₂⟩|⟨h₀,h₂⟩ <;> rcases d with ⟨h₁,h₃⟩|⟨h₁,h₃⟩
  · exact Or.inl (by apply Equiv.ext; intro i; fin_cases i <;> assumption)
  · exact Or.inr (Or.inr (Or.inl (by apply Equiv.ext; intro i; fin_cases i <;> assumption)))
  · exact Or.inr (Or.inl (by apply Equiv.ext; intro i; fin_cases i <;> assumption))
  · exact Or.inr (Or.inr (Or.inr (by apply Equiv.ext; intro i; fin_cases i <;> assumption)))

def amplitude (C E : Blocks) (x : Configuration 4) :=
  pairProduct C E x - pairProduct C E (x ∘ downSwap)

private theorem seed_value (C E : Blocks) (s : Spins 4) (x : Configuration 4) :
    (seed C E).value s x =
      if s = spins then (pairProduct C E x : ℂ)/2 else 0 := by
  simp only [seed, scaleForm, (pairProduct_spatial C E).choose_spec.2]
  split <;> push_cast <;> ring

theorem trial_value (C E : Blocks) (x : Configuration 4) :
    (trial C E).value spins x = ↑(amplitude C E x) := by
  rw [trial, antisym_value, ← Finset.sum_subset (Finset.subset_univ stabilizer)]
  · have hs : Equiv.Perm.sign upSwap = -1 :=
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2)
    have ht : Equiv.Perm.sign downSwap = -1 :=
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)
    have hswap : pairProduct C E (x ∘ upSwap) = pairProduct C E (x ∘ downSwap) := by
      simp [pairProduct, upSwap, downSwap, Equiv.swap_apply_def]
      ring
    have hboth : pairProduct C E (x ∘ (upSwap * downSwap : Perm)) = pairProduct C E x := by
      simp [pairProduct, upSwap, downSwap, Equiv.swap_apply_def]
      ring
    have e₁ : spins ∘ upSwap = spins := by decide
    have e₂ : spins ∘ downSwap = spins := by decide
    have e₃ : spins ∘ (upSwap * downSwap : Perm) = spins := by decide
    rw [stabilizer, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [seed_value, e₁, e₂, e₃, ite_true, Equiv.Perm.sign_mul, hs, ht,
      Equiv.Perm.sign_one, hswap, hboth, amplitude]
    simp
    ring
  · intro p _ hp
    have h : spins ∘ p ≠ spins := fun he => hp (mem_stabilizer p he)
    simp [seed_value, h]

theorem trial_zero (C E : Blocks) (s : Spins 4) (h : (∑ i, (s i).val) ≠ 2)
    (x : Configuration 4) : (trial C E).value s x = 0 := by
  rw [trial, antisym_value]
  refine Finset.sum_eq_zero fun p _ => ?_
  have he : s ∘ p ≠ spins := by
    intro e
    apply h
    rw [← Equiv.sum_comp p (fun i => (s i).val)]
    change (∑ i, ((s ∘ p) i).val) = _
    rw [e]
    decide
  simp [seed_value, he]

def sector (F : FormVector 4) (s : Spins 4) : FormVector 4 where
  value t := (scaleForm (if t = s then 1 else 0) F).value t
  gradient t := (scaleForm (if t = s then 1 else 0) F).gradient t

private theorem sector_sobolev {F : FormVector 4} (hf : SobolevVector F) (s : Spins 4) :
    SobolevVector (sector F s) := by
  have h (t : Spins 4) := hf.scale (if t = s then 1 else 0)
  exact ⟨fun t => (h t).1 t, fun t => (h t).2.1 t, fun t => (h t).2.2 t⟩

private theorem sector_mass (F : FormVector 4) (s : Spins 4) :
    formMass (sector F s) = ∫ x, ‖F.value s x‖^2 := by
  rw [formMass, Finset.sum_eq_single s]
  · simp [sector,scaleForm]
  · intro t _ ht
    simp [sector,scaleForm,ht]
  · simp

private theorem sector_energy (F : FormVector 4) (s : Spins 4) (Z : ℝ) :
    formEnergy Z (sector F s) =
      1/2 * (∑ i, ∑ a, ∫ x, ‖F.gradient s i a x‖^2) -
      Z * (∑ i, ∫ x, ‖F.value s x‖^2 / ‖x i‖) +
      (∑ i, ∑ j, if i < j then ∫ x, ‖F.value s x‖^2 / ‖x i - x j‖ else 0) := by
  rw [formEnergy, Finset.sum_eq_single s, Finset.sum_eq_single s, Finset.sum_eq_single s]
  · simp [sector,scaleForm]
  all_goals first | (intro t _ ht; simp [sector,scaleForm,ht]) | simp

private theorem sector_sum (F : FormVector 4) (Z : ℝ) :
    formEnergy Z F = ∑ s, formEnergy Z (sector F s) := by
  rw [formEnergy]
  simp only [sector_energy, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

private theorem forms_equal {F G : FormVector 4} (hF : SobolevVector F) (hG : SobolevVector G)
    (hv : ∀ s x, F.value s x = G.value s x) (Z : ℝ) :
    formMass F = formMass G ∧ formEnergy Z F = formEnergy Z G := by
  have e : ∀ s, F.value s =ᵐ[volume] G.value s := fun s => Eventually.of_forall (hv s)
  refine ⟨by simp only [formMass, hv], formEnergy_congr_ae Z F G e ?_⟩
  intro s i a
  exact ((hF.2.2 s i a).congr_ae (e s) EventuallyEq.rfl).unique
    (hG.2.2 s i a) (hF.2.1 s i a) (hG.2.1 s i a)

private theorem trial_vector (C E : Blocks) : SobolevVector (trial C E) :=
  ⟨(trial_sobolev C E).1, (trial_sobolev C E).2.1, (trial_sobolev C E).2.2.1⟩

private theorem sector_move (C E : Blocks) (p : Perm) (Z : ℝ) :
    formMass (sector (trial C E) (spins ∘ p)) = formMass (sector (trial C E) spins) ∧
    formEnergy Z (sector (trial C E) (spins ∘ p)) = formEnergy Z (sector (trial C E) spins) := by
  have h := sector_sobolev (trial_vector C E)
  have he (s : Spins 4) (x : Configuration 4) :
      (sector (trial C E) (spins ∘ p)).value s x =
      (scaleForm (Slater.parity p) (reindexForm p (sector (trial C E) spins))).value s x := by
    have eq : s ∘ p.symm = spins ↔ s = spins ∘ p := by
      constructor
      · intro e
        funext i
        simpa using congrFun e (p i)
      · rintro rfl
        funext i
        simp
    simp only [sector,scaleForm,reindexForm,Slater.parity,Complex.ofReal_intCast,eq]
    by_cases h' : s = spins ∘ p
    · subst s
      have e : (spins ∘ p) ∘ p.symm = spins := by funext i; simp
      have ex : (x ∘ p.symm) ∘ p = x := by funext i; simp
      simpa [e,ex,trial] using antisym_signed (seed C E) p spins (x ∘ p.symm)
    · simp [h']
  have e := forms_equal (h _) (((h spins).reindex p).scale (Slater.parity p)) he Z
  simpa only [formMass_scale, formEnergy_scale, formMass_reindex, formEnergy_reindex,
    Slater.parity, real_sign_sq, one_mul] using e

private def sectors : Finset (Spins 4) :=
  {spins, spins ∘ Equiv.swap 0 1, spins ∘ Equiv.swap 0 3, spins ∘ Equiv.swap 2 1,
    spins ∘ Equiv.swap 2 3, spins ∘ (Equiv.swap 0 1 * Equiv.swap 2 3 : Perm)}

private theorem active_sector (s : Spins 4) (hs : (∑ i, (s i).val) = 2) : s ∈ sectors := by
  have e : s = ![s 0,s 1,s 2,s 3] := by funext i; fin_cases i <;> rfl
  have h : ∀ a b c d : Fin 2, a.val + b.val + c.val + d.val = 2 →
      ![a,b,c,d] ∈ sectors := by decide
  rw [e]
  apply h
  simpa [Fin.sum_univ_succ, add_assoc] using hs

private theorem sector_count (f : Spins 4 → ℝ)
    (he : ∀ p : Perm, f (spins ∘ p) = f spins)
    (hz : ∀ s : Spins 4, (∑ i, (s i).val) ≠ 2 → f s = 0) :
    ∑ s, f s = 6 * f spins := by
  rw [← Finset.sum_subset (Finset.subset_univ sectors)
    (fun s _ hs => hz s fun h => hs (active_sector s h))]
  have h : ∀ s ∈ sectors, f s = f spins := by
    simp only [sectors, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl) <;> first | rfl | exact he _
  rw [Finset.sum_congr rfl h, Finset.sum_const, show sectors.card = 6 by decide]
  simp

theorem trial_sectors (C E : Blocks) (Z : ℝ) :
    formMass (trial C E) = 6 * formMass (sector (trial C E) spins) ∧
    formEnergy Z (trial C E) = 6 * formEnergy Z (sector (trial C E) spins) := by
  have hz (s : Spins 4) (hs : (∑ i, (s i).val) ≠ 2) :
      formMass (sector (trial C E) s) = 0 ∧ formEnergy Z (sector (trial C E) s) = 0 := by
    have h := sector_sobolev (trial_vector C E) s
    have e (t : Spins 4) (x : Configuration 4) : (sector (trial C E) s).value t x =
        (scaleForm 0 (sector (trial C E) s)).value t x := by
      by_cases ht : t = s
      · subst t
        simp [sector,scaleForm,trial_zero C E s hs]
      · simp [sector,scaleForm,ht]
    simpa [formMass_scale,formEnergy_scale] using forms_equal h (h.scale 0) e Z
  constructor
  · have e := sector_count (fun s => formMass (sector (trial C E) s))
      (fun p => (sector_move C E p Z).1) (fun s h => (hz s h).1)
    simpa only [sector_mass] using! e
  · rw [sector_sum]
    exact sector_count (fun s => formEnergy Z (sector (trial C E) s))
      (fun p => (sector_move C E p Z).2) (fun s h => (hz s h).2)

/-- Matrix element in a fixed spin sector, with the real inner product on complex fields. -/
def sectorBilinear (Z : ℝ) (F T : FormVector 4) (s : Spins 4) :=
  1/2 * (∑ i, ∑ a, ∫ x, ⟪F.gradient s i a x,T.gradient s i a x⟫_ℝ) -
    Z * (∑ i, ∫ x, ⟪F.value s x,T.value s x⟫_ℝ / ‖x i‖) +
    (∑ i, ∑ j, if i < j then ∫ x, ⟪F.value s x,T.value s x⟫_ℝ / ‖x i - x j‖ else 0)

private theorem polarization {f g t : Configuration 4 → ℂ} (w : Configuration 4 → ℝ)
    (hf : Integrable (fun x => ‖f x‖^2 / w x))
    (hg : Integrable (fun x => ‖g x‖^2 / w x))
    (ht : Integrable (fun x => ‖t x‖^2 / w x)) (he : ∀ᵐ x, t x = f x - g x) :
    (∫ x, ⟪f x,t x⟫_ℝ / w x) =
      ((∫ x, ‖t x‖^2 / w x) + (∫ x, ‖f x‖^2 / w x) - (∫ x, ‖g x‖^2 / w x)) / 2 := by
  rw [← integral_add ht hf, ← integral_sub (ht.fun_add hf) hg, ← integral_div]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

private theorem polarization_grad {f g t : Configuration 4 → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) (ht : MemLp t 2) (he : ∀ᵐ x, t x = f x - g x) :
    (∫ x, ⟪f x,t x⟫_ℝ) =
      ((∫ x, ‖t x‖^2) + (∫ x, ‖f x‖^2) - (∫ x, ‖g x‖^2)) / 2 := by
  have h {u : Configuration 4 → ℂ} (hu : MemLp u 2) :
      Integrable (fun x => ‖u x‖^2 / (1:ℝ)) := by
    simp only [div_one]
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  simpa only [div_one] using polarization (fun _ => 1) (h hf) (h hg) (h ht) he

private theorem polar_sector {F G T : FormVector 4} (hf : SobolevVector F)
    (hg : SobolevVector G) (ht : SobolevVector T) (Z : ℝ) (s : Spins 4)
    (hv : ∀ x, T.value s x = F.value s x - G.value s x) :
    sectorBilinear Z F T s = (formEnergy Z (sector T s) + formEnergy Z (sector F s) -
      formEnergy Z (sector G s)) / 2 := by
  have hd (i : Fin 4) (a : Fin 3) :
      ∀ᵐ x, T.gradient s i a x = F.gradient s i a x - G.gradient s i a x := by
    let U := sumForm ![F,scaleForm (-1) G]
    have hu : SobolevVector U := by
      apply SobolevVector.sum
      intro j
      fin_cases j
      · exact hf
      · exact hg.scale _
    have h : T.value s =ᵐ[volume] U.value s := by
      refine Eventually.of_forall fun x => ?_
      simp [hv, U, sumForm, Fin.sum_univ_two, scaleForm, sub_eq_add_neg]
    have e := ((ht.2.2 s i a).congr_ae h EventuallyEq.rfl).unique
      (hu.2.2 s i a) (ht.2.1 s i a) (hu.2.1 s i a)
    simpa [U,sumForm,Fin.sum_univ_two,scaleForm,sub_eq_add_neg,EventuallyEq] using e
  have hk (i : Fin 4) (a : Fin 3) :=
    polarization_grad (hf.2.1 s i a) (hg.2.1 s i a) (ht.2.1 s i a) (hd i a)
  have hn (i : Fin 4) := polarization (fun x => ‖x i‖)
    (hf.nuclear_integrable s i) (hg.nuclear_integrable s i) (ht.nuclear_integrable s i)
    (Eventually.of_forall hv)
  have hp (i j : Fin 4) :
      (if i < j then ∫ x, ⟪F.value s x,T.value s x⟫_ℝ / ‖x i-x j‖ else 0) =
        ((if i < j then ∫ x, ‖T.value s x‖^2 / ‖x i-x j‖ else 0) +
         (if i < j then ∫ x, ‖F.value s x‖^2 / ‖x i-x j‖ else 0) -
         (if i < j then ∫ x, ‖G.value s x‖^2 / ‖x i-x j‖ else 0)) / 2 := by
    split
    · rename_i h
      exact polarization (fun x => ‖x i-x j‖)
        (hf.pair_integrable s i j h.ne) (hg.pair_integrable s i j h.ne)
        (ht.pair_integrable s i j h.ne) (Eventually.of_forall hv)
    · norm_num
  simp only [sectorBilinear, hk, hn, hp, sector_energy, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

def unexchanged (C E : Blocks) : FormVector 4 := (pairProduct_spatial C E).choose

theorem unexchanged_value (C E : Blocks) (s : Spins 4) (x : Configuration 4) :
    (unexchanged C E).value s x = ↑(pairProduct C E x) := (pairProduct_spatial C E).choose_spec.2 s x

private theorem trial_difference (C E : Blocks) (x : Configuration 4) :
    (trial C E).value spins x = (unexchanged C E).value spins x -
      (reindexForm downSwap (unexchanged C E)).value spins x := by
  simp only [trial_value, amplitude, reindexForm, unexchanged_value, Complex.ofReal_sub,
    downSwap, Equiv.symm_swap]

/-- The two equal-spin assignments within each pair of pairs account for the
factor two in addition to the six spin sectors. -/
theorem trial_energy_reduction (C E : Blocks) (Z : ℝ) :
    formEnergy Z (trial C E) =
      12 * sectorBilinear Z (unexchanged C E) (trial C E) spins := by
  have hf : SobolevVector (unexchanged C E) := (pairProduct_spatial C E).choose_spec.1
  have h := polar_sector hf (hf.reindex downSwap) (trial_vector C E) Z spins
    (trial_difference C E)
  have hs (s : Spins 4) : s ∘ downSwap.symm = spins ↔ s = spins := by
    have he : spins ∘ downSwap = spins := by decide
    constructor
    · intro e
      rw [← he]
      funext i
      simpa using congrFun e (downSwap i)
    · rintro rfl
      exact (show spins ∘ downSwap.symm = spins by decide)
  have eq : sector (reindexForm downSwap (unexchanged C E)) spins =
      reindexForm downSwap (sector (unexchanged C E) spins) := by
    unfold sector reindexForm scaleForm
    simp only [hs]
  rw [eq, formEnergy_reindex] at h
  rw [(trial_sectors C E Z).2, h]
  ring

theorem trial_mass_reduction (C E : Blocks) :
    formMass (trial C E) = 12 * ∫ x, pairProduct C E x * amplitude C E x := by
  have hf : SobolevVector (unexchanged C E) := (pairProduct_spatial C E).choose_spec.1
  have h := polarization_grad (hf.1 spins) ((hf.reindex downSwap).1 spins)
    ((trial_vector C E).1 spins) (Eventually.of_forall (trial_difference C E))
  have he : (∫ x, ‖(reindexForm downSwap (unexchanged C E)).value spins x‖^2) =
      ∫ x, ‖(unexchanged C E).value spins x‖^2 := by
    rw [← integral_reindex downSwap (fun x => ‖(unexchanged C E).value spins x‖^2)]
    simp only [reindexForm, unexchanged_value]
  rw [he, add_sub_cancel_right] at h
  have hi (x : Configuration 4) :
      ⟪(unexchanged C E).value spins x, (trial C E).value spins x⟫_ℝ =
      pairProduct C E x * amplitude C E x := by
    have e (z : ℝ) : (z : ℂ) = z • (1 : ℂ) := by simp
    rw [unexchanged_value, trial_value, e, e (amplitude C E x), real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
  simp_rw [hi] at h
  rw [(trial_sectors C E 3).1, sector_mass, h]
  ring

theorem unit_prod {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (k l : ℕ) :
    (∫ x, legendre k ⟪v,x⟫_ℝ * legendre l ⟪w,x⟫_ℝ ∂sphereLaw) =
      if k = l then 1 / (2*(k:ℝ)+1) * legendre k ⟪v,w⟫_ℝ else 0 := by
  split
  · subst l
    exact sphereLaw_legendre_reproducing k hv hw
  · rename_i h
    let e : Space := PiLp.single 2 2 1
    let U := (ℝ ∙ (e-v))ᗮ.reflection
    have hu : U e = v := Submodule.reflection_sub (by simp [e,hv])
    have hc : Continuous (fun x => legendre k ⟪v,x⟫_ℝ * legendre l ⟪w,x⟫_ℝ) :=
      ((legendrePoly k).continuous.comp (continuous_const.inner continuous_id)).mul
        ((legendrePoly l).continuous.comp (continuous_const.inner continuous_id))
    rw [← sphereLaw_isometry U,
      integral_map U.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    have he (x : Space) : ⟪v,U x⟫_ℝ = x 2 := by
      rw [← hu,U.inner_map_map]
      simp [e, EuclideanSpace.inner_single_left]
    have he' (x : Space) : ⟪w,U x⟫_ℝ = ⟪U.symm w,x⟫_ℝ := by
      rw [← U.inner_map_map (U.symm w), U.apply_symm_apply]
    simp_rw [he,he']
    exact sphereLaw_legendre_orthog_ne h (by simpa using hw)

def zonal (l : ℕ) (v x : Space) := legendre l ⟪v,hpsUnit x⟫_ℝ

theorem hpsUnit_ray (s : Sphere) {r : ℝ} (hr : 0 < r) : hpsUnit (r • s.val) = s.val := by
  rw [hpsUnit, norm_smul, HydrogenAngular.unit s, mul_one, Real.norm_of_nonneg hr.le,
    inv_smul_smul₀ hr.ne']

theorem zonal_meas (l : ℕ) (v : Space) : Measurable (zonal l v) := by
  unfold zonal legendre hpsUnit
  fun_prop

theorem zonal_bound (l : ℕ) {v : Space} (hv : ‖v‖ = 1) (x : Space) : |zonal l v x| ≤ 1 := by
  apply abs_legendre_le_one
  by_cases hx : x = 0
  · simp [hx,hpsUnit]
  simpa [hv,hpsUnit_norm hx] using abs_real_inner_le_norm v (hpsUnit x)

theorem zonal_overlap {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (k l n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => zonal k v x * zonal l w x * radialPrimitive n a ‖x‖) ∧
    (∫ x, zonal k v x * zonal l w x * radialPrimitive n a ‖x‖) =
      4 * Real.pi * (if k = l then 1 / (2*(k:ℝ)+1) * legendre k ⟪v,w⟫_ℝ else 0) *
        ((n+2).factorial / a^(n+3)) := by
  have hi : Integrable (fun x : Space => radialPrimitive n a ‖x‖) :=
    Integrable.of_integral_ne_zero ((space_moment n ha).trans_ne (by positivity))
  have hm := ((zonal_meas k v).mul (zonal_meas l w)).aestronglyMeasurable (μ := volume)
  change AEStronglyMeasurable (fun x => zonal k v x * zonal l w x) volume at hm
  have h := hi.bdd_mul (c := 1) hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (zonal_bound k hv x) (zonal_bound l hw x) (abs_nonneg _) zero_le_one).trans
      (by norm_num))
  refine ⟨h, ?_⟩
  rw [HydrogenAngular.polar_integral h, ← radial_moment (n+2) ha, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e (s : Sphere) : radialPrimitive n a ‖r • s.val‖ = radialPrimitive n a r := by
    rw [norm_smul, HydrogenAngular.unit, mul_one, Real.norm_of_nonneg hr.le]
  simp only [e,zonal,hpsUnit_ray _ hr,smul_eq_mul]
  rw [integral_mul_const, surface_integral (f := fun x => legendre k ⟪v,x⟫_ℝ *
    legendre l ⟪w,x⟫_ℝ) (by unfold legendre; fun_prop), unit_prod hv hw]
  unfold radialPrimitive
  rw [pow_add]
  ring

theorem rate_add (l m : Fin 3) (i : Index l) (j : Index m) :
    (rate (code l i + code m j) : ℝ) = zeta (code l i) + zeta (code m j) := by
  have h : ∀ (l m : Fin 3) (i : Index l) (j : Index m),
      (code l i + code m j) / 11 = code l i / 11 + code m j / 11 := by decide +kernel
  unfold rate zeta exp2
  rw [h]
  push_cast
  ring

theorem D_pos : 0 < (D : ℝ) := by exact_mod_cast (by decide : 0 < D)

private theorem moments_data : ∀ (l : Fin 3) (i j : Index l) (k : Fin 3),
    scale ∣ rawMom (code l i) (code l j) k.val := by decide +kernel

theorem scaled_moment (l : Fin 3) (i j : Index l) (k : Fin 3) :
    (mom (code l i) (code l j) k.val : ℝ) =
      (D : ℝ) * (↑(code l i % 11 + code l j % 11 + k.val).factorial /
        (zeta (code l i) + zeta (code l j))^(code l i % 11 + code l j % 11 + k.val + 1)) := by
  have hi := (basis_bounds l i).1
  have hj := (basis_bounds l j).1
  have h := (moment_exact (exp_dvd (code l i + code l j) (by omega))
    (code l i % 11 + code l j % 11 + k.val) 0 (by omega)).2
  change _ = _ * SecondPeriod.SlaterTrials.moment _ (rate (code l i + code l j)) at h
  have e := congrArg (fun q : ℚ => (q:ℝ)) h
  dsimp only [SecondPeriod.SlaterTrials.moment] at e
  push_cast at e
  rw [rate_add] at e
  change ((↑(rawMom (code l i) (code l j) k.val / scale) : ℤ) : ℝ) = _
  rw [Int.cast_natCast, Nat.cast_div (moments_data l i j k) scale_pos.ne',
    rawMom, Nat.cast_mul, e]
  have := scale_pos
  field_simp

private theorem overlap_data : ∀ (l : Fin 3) (i j : Index l),
    entry S l i j = mom (code l i) (code l j) 2 := by decide +kernel

theorem overlap_exact (l : Fin 3) (i j : Index l) :
    (entry S l i j : ℝ) / D =
      (↑(code l i % 11 + code l j % 11 + 2).factorial /
        (zeta (code l i) + zeta (code l j))^(code l i % 11 + code l j % 11 + 3)) := by
  rw [overlap_data, div_eq_iff D_pos.ne', mul_comm _ (D : ℝ)]
  exact scaled_moment l i j 2

/-- Independent check on the signed decoding and the division by eight in H. -/
private theorem one_data : ∀ (l : Fin 3) (i j : Index l),
    let u := code l i
    let v := code l j
    let m := (↑(v%11) : ℤ)
    let y := (↑(1 + 7*(v/11)) : ℤ)
    let z := (↑(l.val*(l.val+1)) : ℤ)
    8 * entry H l i j =
      4*(z-m*(m+1))*mom u v 0 + 4*((m+1)*y-6)*mom u v 1 - y*y*mom u v 2 := by
  decide +kernel

def pairMoment (u v k : ℕ) : ℝ :=
  ↑(u % 11 + v % 11 + k).factorial / (zeta u + zeta v)^(u % 11 + v % 11 + k + 1)

theorem one_exact (l : Fin 3) (i j : Index l) :
    let u := code l i
    let v := code l j
    let m := (↑(v%11) : ℝ)
    (entry H l i j : ℝ) / D =
      (((l.val:ℝ)*(l.val+1) - m*(m+1))*pairMoment u v 0 +
      (2*(m+1)*zeta v-6)*pairMoment u v 1 - zeta v^2*pairMoment u v 2)/2 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (one_data l i j)
  dsimp only at h ⊢
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Int.cast_one] at h
  have e (k : Fin 3) : (mom (code l i) (code l j) k.val : ℝ) =
      D * pairMoment (code l i) (code l j) k.val := scaled_moment l i j k
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  norm_num at e₀ e₁ e₂
  rw [e₀,e₁,e₂] at h
  rw [div_eq_iff D_pos.ne']
  unfold zeta
  linear_combination h / 8

def masks (L : ℕ) : List ℕ :=
  match L with
  | 0 => masks0
  | 1 => masks1
  | 2 => masks2
  | 3 => masks3
  | 4 => masks4
  | _ => []

def used (L u v : ℕ) : Prop :=
  (((masks L)[min u v]?.getD 0) >>> max u v) % 2 ≠ 0

private theorem table_valid (L : ℕ) (hL : L ≤ 4) : validTable L (masks L) = true := by
  have h := liCert.1
  simp only [validKernels,Bool.and_eq_true] at h
  interval_cases L
  · exact h.1.1.1.1
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem exact_cell (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33)
    (huv : u ≤ v) (h : used L u v) :
    supported L u v = true ∧ packedKernel L u v * scale = rawK L u v := by
  have ht := table_valid L hL
  unfold used at h
  rw [min_eq_left huv, max_eq_right huv] at h
  cases e : (masks L)[u]? with
  | none => simp [e] at h
  | some m =>
    simp only [e,Option.getD_some] at h
    have hn : m ≠ 0 := by intro he; simp [he] at h
    have he : (List.zipWith (validRow L) indices (masks L))[u]? = some (validRow L u m) :=
      List.getElem?_zipWith_eq_some.mpr ⟨u,m,by simp [indices,hu],e,rfl⟩
    have hr : validRow L u m = true := (List.all_eq_true.mp ht) _ (List.mem_of_getElem? he)
    simp only [validRow, Bool.or_eq_true, beq_iff_eq, hn, false_or] at hr
    have hc := List.all_eq_true.mp hr v (by simp [indices,hv])
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      not_lt.mpr huv, h, false_or] at hc
    exact hc.1

theorem packed_kernel_eq (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33)
    (h : used L u v) :
    radialKernelReal L u v = (packedKernel L (min u v) (max u v) : ℝ) / (D : ℝ) := by
  have hh := exact_cell L (min u v) (max u v) hL (by omega) (by omega) min_le_max
    (by simpa [used, min_eq_left (min_le_max : min u v ≤ max u v), max_eq_right (min_le_max : min u v ≤ max u v)] using h)
  have hsym : kernel L u v = kernel L (min u v) (max u v) := by
    rcases le_total u v with h'|h'
    · rw [min_eq_left h', max_eq_right h']
    · rw [min_eq_right h', max_eq_left h']
      simp only [kernel,supported, Bool.and_comm, add_comm]
  rw [radial_kernel_eq_cert L u v hL hu hv, hsym, div_eq_div_iff scale_pos.ne' D_pos.ne',
    kernel, ite_eq_left hh.1]
  have hy := hh.2.symm
  unfold rawK at hy
  exact_mod_cast hy

def radial (u : ℕ) (x : Space) : ℝ := radialPrimitive (u%11) (zeta u) ‖x‖

def factor (l : Fin 3) (j : Index l) (v y : Space) : ℝ :=
  zonal l.val v y * radial (code l j) y

theorem factor_product (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (fun y => factor l i v y * factor m j w y) ∧
    (∫ y, factor l i v y * factor m j w y) =
      4 * Real.pi * (if l = m then 1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ else 0) *
        pairMoment (code l i) (code m j) 2 := by
  unfold factor radial pairMoment
  simp only [mul_mul_mul_comm (zonal _ _ _) (radialPrimitive _ _ _) (zonal _ _ _),
    radialPrimitive_mul]
  simpa only [Fin.ext_iff] using zonal_overlap hv hw l.val m.val
    (code l i % 11 + code m j % 11) (add_pos (zeta_pos (code l i)) (zeta_pos (code m j)))

theorem basisPair_factor (l : Fin 3) (i j : Index l) (x y : Space) :
    basisPair l i j ![x,y] = radial (code l i) x * factor l j (hpsUnit x) y := by
  rw [basisPair_eq]
  simp only [radial, factor, zonal, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem factor_same (l : Fin 3) (i j : Index l) {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ y, factor l i v y * factor l j w y) =
      4 * Real.pi * (1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ) *
        ((entry S l i j : ℝ) / D) := by
  rw [(factor_product l l i j hv hw).2, ite_eq_left rfl, overlap_exact]
  rfl

def merge (A B : Blocks) (l : Fin 3) (i j : Index l) : ℤ :=
  ∑ k : Index l, ∑ t : Index l, entry A l i k * entry S l k t * entry B l j t

def Merge (A B R : Blocks) : Prop :=
  ∀ (l : Fin 3) (i j : Index l), entry R l i j = merge A B l i j

def traceSum (A B : Blocks) : ℤ :=
  ∑ l : Fin 3, ∑ i : Index l, ∑ j : Index l,
    (2*(l.val:ℤ)+1) * entry A l i j * entry B l i j

private def Eval {α : Type} [MeasureSpace α] (f : α → ℝ) (c : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = c

private theorem Eval.const_mul {α : Type} [MeasureSpace α] {f : α → ℝ} {r : ℝ}
    (h : Eval f r) (c : ℝ) : Eval (fun x => c * f x) (c*r) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

private theorem Eval.sum {α ι : Type} [MeasureSpace α] [Fintype ι] {f : ι → α → ℝ}
    {r : ι → ℝ} (h : ∀ i, Eval (f i) (r i)) : Eval (fun x => ∑ i, f i x) (∑ i, r i) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    by rw [integral_finsetSum _ (fun i _ => (h i).1)]
       exact Finset.sum_congr rfl fun i _ => (h i).2⟩

private theorem Eval.eq {α : Type} [MeasureSpace α] {f g : α → ℝ} {r t : ℝ}
    (h : Eval f r) (he : ∀ x, f x = g x) (ht : r = t) : Eval g t := by
  rwa [← funext he, ← ht]

def pairFn (A : Blocks) (x y : Space) := geminal A ![x,y]

private def coeff (A : Blocks) (l : Fin 3) (i j : Index l) (x : Space) :=
  (2*(l.val:ℝ)+1) * (entry A l i j : ℝ) * radial (code l i) x

private theorem pairFn_expand (A : Blocks) (x y : Space) :
    pairFn A x y =
      ∑ l : Fin 3, ∑ i : Index l, ∑ j : Index l, coeff A l i j x * factor l j (hpsUnit x) y := by
  simp only [pairFn,geminal,basisPair_factor,coeff,mul_assoc]

private theorem half_convolution (A : Blocks) (l : Fin 3) (k : Index l)
    {x z : Space} (hx : x ≠ 0) (hz : z ≠ 0) :
    Eval (fun y => factor l k (hpsUnit x) y * pairFn A z y)
      (∑ j : Index l, ∑ t : Index l,
        coeff A l j t z * (4 * Real.pi * (1 / (2*(l.val:ℝ)+1) *
          legendre l.val ⟪hpsUnit x,hpsUnit z⟫_ℝ) * ((entry S l k t : ℝ) / D))) := by
  have hv := hpsUnit_norm hx
  have hw := hpsUnit_norm hz
  have aux (m : Fin 3) (j t : Index m) :=
    Eval.const_mul (factor_product l m k t hv hw) (coeff A m j t z)
  refine (Eval.sum fun m => Eval.sum fun j => Eval.sum fun t => aux m j t).eq
    (fun y => ?_) ?_
  · rw [pairFn_expand]
    simp only [Finset.mul_sum, mul_left_comm (factor _ _ _ _) (coeff _ _ _ _ _)]
  · rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
      rw [ite_eq_left rfl, overlap_exact]
      rfl
    · intro m _ hne
      simp [Ne.symm hne]
    · simp

theorem contract_pair {A B R : Blocks} (h : Merge A B R) {x z : Space} (hx : x ≠ 0)
    (hz : z ≠ 0) :
    (∫ y, pairFn A x y * pairFn B z y) = 4 * Real.pi / D * pairFn R x z := by
  have e := Eval.sum fun l => Eval.sum fun i => Eval.sum fun k =>
    (half_convolution B l k hx hz).const_mul (coeff A l i k x)
  refine (e.eq (g := fun y => pairFn A x y * pairFn B z y) (fun y => ?_) ?_).2
  · rw [pairFn_expand A]
    simp only [Finset.sum_mul,mul_assoc]
  · rw [pairFn_expand R]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coeff
    rw [h l i j]
    simp only [merge, Int.cast_sum, Int.cast_mul, factor, zonal, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
    have hw : 0 < 2 * (l.val:ℝ)+1 := by positivity
    have hd := D_pos
    field_simp

theorem diagonal (A : Blocks) :
    (∫ x, pairFn A x x) = 4 * Real.pi / D * (traceSum A S : ℝ) := by
  have aux (l : Fin 3) (i j : Index l) :
      Eval (fun x => basisPair l i j ![x,x])
        (4 * Real.pi * ((entry S l i j : ℝ) / D)) := by
    have e := space_moment (code l i % 11 + code l j % 11)
      (add_pos (zeta_pos (code l i)) (zeta_pos (code l j)))
    have ha := zeta_pos (code l i)
    have hb := zeta_pos (code l j)
    have hi := Integrable.of_integral_ne_zero (e.trans_ne (by positivity))
    have he : (fun x => basisPair l i j ![x,x]) =ᵐ[volume]
        (fun x => radialPrimitive (code l i % 11 + code l j % 11)
          (zeta (code l i) + zeta (code l j)) ‖x‖) := by
      filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
      simp only [basisPair_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_self_eq_norm_sq, hpsUnit_norm hx, one_pow, legendre_eval_one, one_mul,
        radialPrimitive_mul]
    refine ⟨hi.congr he.symm, (integral_congr_ae he).trans ?_⟩
    rw [overlap_exact]
    exact e.trans (by ring)
  have h := Eval.sum fun l => Eval.sum fun i => Eval.sum fun j =>
    (aux l i j).const_mul ((2*(l.val:ℝ)+1) * (entry A l i j : ℝ))
  refine h.2.trans ?_
  simp only [traceSum,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,
    Int.cast_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Spatial.mem {n : ℕ} {f : Configuration n → ℝ} (h : Spatial f) : MemLp f 2 := by
  obtain ⟨F,hF,e⟩ := h
  have he := hF.1 (fun _ => 0)
  simp_rw [show F.value (fun _ => 0) = fun x => (f x : ℂ) by funext x; rw [e]] at he
  simpa [Function.comp_def] using! Complex.reCLM.comp_memLp' he

private theorem split_two {f : Configuration 2 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ x : Space, ∫ y : Space, f ![x,y] := by
  have hp := (volume_preserving_finTwoArrow Space).symm
  rw [← hp.integral_comp' f]
  have hi := (hp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr h
  rw [Measure.volume_eq_prod] at hi ⊢
  exact integral_prod _ hi

private theorem split_four {f : Configuration 4 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ p : Configuration 2, ∫ q : Configuration 2, f ![p 0,q 0,p 1,q 1] := by
  let e : Perm := Equiv.swap 1 2
  have hp := (configurationReindex_preserving e).comp (configurationJoin_preserving 2 2)
  rw [← hp.integral_comp ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 2).toHomeomorph.measurableEmbedding) f]
  have hi := (hp.integrable_comp_emb ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 2).toHomeomorph.measurableEmbedding)).mpr h
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (show configurationReindex e (configurationJoin 2 2 (p,q)) =
    ![p 0,q 0,p 1,q 1] by funext i; fin_cases i <;> rfl)

private theorem separate (f g : Space → ℝ) :
    (∫ x : Configuration 2, f (x 0) * g (x 1)) = (∫ x, f x) * ∫ y, g y :=
  ((volume_preserving_finTwoArrow Space).integral_comp' (fun p => f p.1 * g p.2)).trans
    (integral_prod_mul f g)

theorem pair_product_integral {A B R : Blocks} (h : Merge A B R) :
    (∫ x, geminal A x * geminal B x) =
      (4 * Real.pi / D)^2 * (traceSum R S : ℝ) := by
  have hi : Integrable (fun x => geminal A x * geminal B x) :=
    (geminal_spatial A).mem.integrable_mul (geminal_spatial B).mem
  rw [split_two hi, sq, mul_assoc, ← diagonal R, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  exact contract_pair h hx hx

def productTerm (A B : Blocks) (x : Configuration 4) :=
  pairFn A (x 0) (x 1) * pairFn B (x 2) (x 3)

private theorem term_mem (A B : Blocks) : MemLp (productTerm A B) 2 :=
  ((geminal_spatial A).tensor (geminal_spatial B)).mem

private theorem direct_mass {A B C E P Q : Blocks} (hp : Merge A C P) (hq : Merge B E Q) :
    Eval (fun x => productTerm A B x * productTerm C E x)
      ((4 * Real.pi / D)^4 * (traceSum P S : ℝ) * (traceSum Q S : ℝ)) := by
  have hi : Integrable (fun x => productTerm A B x * productTerm C E x) :=
    (term_mem A B).integrable_mul (term_mem C E)
  refine ⟨hi,?_⟩
  rw [← (configurationJoin_preserving 2 2).integral_comp
      (configurationJoin 2 2).toHomeomorph.measurableEmbedding]
  have h (p : Configuration 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  have he (p : Configuration 2 × Configuration 2) :
      productTerm A B (configurationJoin 2 2 p) * productTerm C E (configurationJoin 2 2 p) =
        (geminal A p.1 * geminal C p.1) * (geminal B p.2 * geminal E p.2) := by
    change (geminal A ![p.1 0,p.1 1] * geminal B ![p.2 0,p.2 1]) *
      (geminal C ![p.1 0,p.1 1] * geminal E ![p.2 0,p.2 1]) = _
    rw [h,h]; ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x => geminal A x * geminal C x)
    (fun x => geminal B x * geminal E x), pair_product_integral hp, pair_product_integral hq]
  ring

private theorem exchange_mass {A B C E P Q R : Blocks}
    (hp : Merge A E P) (hq : Merge C B Q) (hr : Merge P Q R) :
    Eval (fun x => productTerm A B x * productTerm C E (x ∘ downSwap))
      ((4 * Real.pi / D)^4 * (traceSum R S : ℝ)) := by
  have hswap : MemLp (fun x => productTerm C E (x ∘ downSwap)) 2 := by
    simpa only [Function.comp_def, configurationReindex_apply, Equiv.symm_symm] using
      (term_mem C E).comp_measurePreserving (configurationReindex_preserving downSwap.symm)
  have hi : Integrable (fun x => productTerm A B x * productTerm C E (x ∘ downSwap)) :=
    (term_mem A B).integrable_mul hswap
  refine ⟨hi,?_⟩
  rw [split_four hi, show (4 * Real.pi / D)^4 = (4 * Real.pi / D)^2 *
    (4 * Real.pi / D)^2 by ring, mul_assoc, ← pair_product_integral hr, ← integral_const_mul]
  apply integral_congr_ae
  have ha : ∀ᵐ p : Configuration 2, p 0 ≠ 0 ∧ p 1 ≠ 0 := by
    have e : ∀ᵐ p : Space × Space, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)).and
        (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
    exact (volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae e
  filter_upwards [ha] with p h
  have e : (fun q : Configuration 2 => productTerm A B ![p 0,q 0,p 1,q 1] *
      productTerm C E (![p 0,q 0,p 1,q 1] ∘ downSwap)) =
      fun q => (pairFn A (p 0) (q 0) * pairFn E (p 1) (q 0)) *
        (pairFn C (p 0) (q 1) * pairFn B (p 1) (q 1)) := by
    funext q
    simp [productTerm,downSwap,Equiv.swap_apply_def]
    ring
  rw [e, separate (fun y => pairFn A (p 0) y * pairFn E (p 1) y)
    (fun y => pairFn C (p 0) y * pairFn B (p 1) y),
    contract_pair hp h.1 h.2, contract_pair hq h.1 h.2]
  unfold pairFn
  rw [show ![p 0,p 1] = p by funext i; fin_cases i <;> rfl]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem mergeBase (A B : Blocks) (ha : A = X ∨ A = Y) (hb : B = X ∨ B = Y) :
    Merge A B (sand A B) ∧ traceSum (sand A B) S = tr (sand A B) S := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> unfold Merge <;> decide +kernel

private def Cycle (A B C E : Blocks) : Prop :=
  Merge (sand A E) (sand C B) (sand (sand A E) (sand B C)) ∧
    traceSum (sand (sand A E) (sand B C)) S = tr (sand (sand A E) (sand B C)) S

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem mergeCycles :
    Cycle X Y X Y ∧ Cycle X Y Y X ∧ Cycle Y X X Y ∧ Cycle Y X Y X := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold Cycle Merge <;> decide +kernel

private theorem Eval.add {α : Type} [MeasureSpace α] {f g : α → ℝ} {r t : ℝ}
    (h : Eval f r) (h' : Eval g t) : Eval (fun x => f x + g x) (r+t) :=
  ⟨h.1.fun_add h'.1, by rw [integral_add h.1 h'.1,h.2,h'.2]⟩

private theorem Eval.sub {α : Type} [MeasureSpace α] {f g : α → ℝ} {r t : ℝ}
    (h : Eval f r) (h' : Eval g t) : Eval (fun x => f x - g x) (r-t) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1,h.2,h'.2]⟩

private def BaseChecks : Prop := ∀ (A B : Blocks), (A = X ∨ A = Y) → (B = X ∨ B = Y) →
    Merge A B (sand A B) ∧ traceSum (sand A B) S = tr (sand A B) S

private theorem mass_piece (hb : BaseChecks) {A B C E : Blocks}
    (ha : A = X ∨ A = Y) (hd : B = X ∨ B = Y) (hc : C = X ∨ C = Y)
    (he : E = X ∨ E = Y) (h : Cycle A B C E) :
    Eval (fun x => productTerm A B x * (productTerm C E x - productTerm C E (x ∘ downSwap)))
      ((4 * Real.pi / D)^4 * ((piece A B C E).mass : ℝ)) := by
  have h₁ := direct_mass (hb A C ha hc).1 (hb B E hd he).1
  have h₂ := exchange_mass (hb A E ha he).1 (hb C B hc hd).1 h.1
  refine (h₁.sub h₂).eq (fun x => (mul_sub _ _ _).symm) ?_
  rw [(hb A C ha hc).2, (hb B E hd he).2, h.2]
  simp only [piece,Int.cast_sub,Int.cast_mul]
  ring

private theorem mass_expand :
    mass = (piece X Y X Y).mass + (piece X Y Y X).mass +
      (piece Y X X Y).mass + (piece Y X Y X).mass := by
  have he (a b c d : Parts) : ([a,b,c,d].map Parts.mass).foldl Int.add 0 =
      a.mass + b.mass + c.mass + d.mass := by
    change 0 + a.mass + b.mass + c.mass + d.mass = _
    rw [zero_add]
  exact he _ _ _ _

private theorem mass_of_checks (hb : BaseChecks)
    (hc : Cycle X Y X Y ∧ Cycle X Y Y X ∧ Cycle Y X X Y ∧ Cycle Y X Y X) :
    (∫ x, pairProduct X Y x * amplitude X Y x) =
      (4 * Real.pi / D)^4 * (mass : ℝ) := by
  have hx : X = X ∨ X = Y := Or.inl rfl
  have hy : Y = X ∨ Y = Y := Or.inr rfl
  have e := (((mass_piece hb hx hy hx hy hc.1).add (mass_piece hb hx hy hy hx hc.2.1)).add
    (mass_piece hb hy hx hx hy hc.2.2.1)).add (mass_piece hb hy hx hy hx hc.2.2.2)
  refine (e.eq (g := fun x => pairProduct X Y x * amplitude X Y x) (fun x => ?_) ?_).2
  · simp only [amplitude, pairProduct, productTerm, pairFn]
    ring
  · rw [mass_expand]
    simp only [Int.cast_add, mul_add]

theorem li_anion_mass :
    formMass liAnion = 12 * (4 * Real.pi)^4 * (mass : ℝ) / (D : ℝ)^4 := by
  rw [liAnion, trial_mass_reduction, mass_of_checks mergeBase mergeCycles, div_pow]
  ring

theorem li_anion_mass_pos : 0 < formMass liAnion := by
  have hm : 0 < (mass : ℝ) := by exact_mod_cast liCert.2.2.2.2.2.2.1
  have := D_pos
  rw [li_anion_mass]
  positivity

def angProd (a b : ℕ) (x y : Space) : ℝ :=
  35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) * zonal a (hpsUnit x) y * zonal b (hpsUnit x) y

private theorem angProd_meas (a b : ℕ) :
    Measurable (Function.uncurry (angProd a b)) := by
  unfold Function.uncurry angProd zonal hpsUnit legendre
  fun_prop

private theorem angProd_bound (a b : ℕ) {x : Space} (hx : x ≠ 0) (y : Space) :
    ‖angProd a b x y‖ ≤ 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) := by
  unfold angProd
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1))]
  exact (mul_le_of_le_one_right (by positivity) (zonal_bound b (hpsUnit_norm hx) y)).trans
    (mul_le_of_le_one_right (by positivity) (zonal_bound a (hpsUnit_norm hx) y))

def multipole (l : ℕ) (s r : ℝ) := min s r ^ l / max s r ^ (l+1)

private theorem radial_outer {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (l n m : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      radialPrimitive (n+2) α p.1 * radialPrimitive (m+2) β p.2 * multipole l p.1 p.2) (dr.prod dr) := by
  let F (p : ℝ × ℝ) :=
    radialPrimitive (n+2) α p.1 * radialPrimitive (m+2) β p.2 * multipole l p.1 p.2
  have h : Integrable F (dr.prod dr) := by
    refine ((integrable_radial_moment (n+1) hα).mul_prod
      (integrable_radial_moment (m+2) hβ)).mono_nonneg
      (by unfold F radialPrimitive multipole; fun_prop) ?_ ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hq
      have hs : 0 < p.1 := hp
      have hr : 0 < p.2 := hq
      unfold F radialPrimitive multipole
      have := lt_min hs hr
      have := hs.trans_le (le_max_left _ p.2)
      positivity
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hq
    have hs : 0 < p.1 := hp
    have hr : 0 < p.2 := hq
    have hmax := hs.trans_le (le_max_left _ p.2)
    have hle : p.1 * multipole l p.1 p.2 ≤ 1 := by
      rw [multipole, ← mul_div_assoc, div_le_one (by positivity), pow_succ, mul_comm p.1]
      exact mul_le_mul (pow_le_pow_left₀ (le_min hs.le hr.le) min_le_max l)
        (le_max_left _ _) hs.le (by positivity)
    unfold F radialPrimitive
    rw [pow_succ p.1 (n+1)]
    convert mul_le_of_le_one_right (by positivity :
      0 ≤ p.1^(n+1) * Real.exp (-α*p.1) * (p.2^(m+2) * Real.exp (-β*p.2))) hle using 1
    ring
  exact h

private theorem gaunt_potential (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2)
    (m : ℕ) {β : ℝ} (hβ : 0 < β) {x : Space} (hx : x ≠ 0) :
    (∫ y, angProd a b x y * (radialPrimitive m β ‖y‖ / ‖x-y‖)) =
      4 * Real.pi * ∫ r in Ioi (0 : ℝ), radialPrimitive (m+2) β r *
        ∑ L : Fin 5, (gaunt35 a b L : ℝ) * multipole L.val ‖x‖ r := by
  have hn := newton_potential (radialPrimitive m β) (by unfold radialPrimitive; fun_prop)
    (radialPrimitive_weight _ _ hβ) x hx
  have hm : Measurable (angProd a b x) := by
    unfold angProd
    exact (measurable_const.mul (zonal_meas _ _)).mul (zonal_meas _ _)
  have hi := hn.1.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall (angProd_bound a b hx))
  rw [HydrogenAngular.polar_integral hi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  let v := hpsUnit x
  have hv := hpsUnit_norm hx
  have hs := norm_pos_iff.mpr hx
  have eg := gaunt_coulomb hv hr hs a b ha hb
  rw [show ‖x‖ • hpsUnit x = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x] at eg
  let f (y : Space) := 35 * (2*(a:ℝ)+1) * (2*(b:ℝ)+1) * legendre a ⟪v,y⟫_ℝ *
      legendre b ⟪v,y⟫_ℝ * (1 / ‖r • y - x‖)
  have hsurf := surface_integral (f := f) (by unfold f legendre; fun_prop)
  have e (s : Sphere) :
      angProd a b x (r • s.val) * (radialPrimitive m β ‖r • s.val‖ / ‖x - r • s.val‖) =
        radialPrimitive m β r * f s.val := by
    unfold angProd zonal f v
    rw [hpsUnit_ray s hr, norm_smul, HydrogenAngular.unit, mul_one, Real.norm_of_nonneg hr.le,
        norm_sub_rev x]
    ring
  change (∫ y, f y ∂sphereLaw) = _ at eg
  simp_rw [e]
  rw [integral_const_mul, hsurf, eg, smul_eq_mul]
  simp only [multipole,min_comm ‖x‖ r,max_comm ‖x‖ r,radialPrimitive,pow_add]
  ring

theorem angular_radial_integral (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (n m : ℕ)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ x : Space, ∫ y : Space, angProd a b x y *
      (radialPrimitive n α ‖x‖ * radialPrimitive m β ‖y‖ / ‖x-y‖)) =
      (4 * Real.pi)^2 * ∑ L : Fin 5, (gaunt35 a b L : ℝ) * radialKernel L.val n m α β := by
  have hα' : 0 < (α:ℝ) := by exact_mod_cast hα
  have hβ' : 0 < (β:ℝ) := by exact_mod_cast hβ
  have hi (L : Fin 5) := (radial_outer hα' hβ' L.val n m).const_mul (gaunt35 a b L : ℝ)
  let g (s : ℝ) := radialPrimitive n α s * (4 * Real.pi *
    ∫ r in Ioi (0 : ℝ), radialPrimitive (m+2) β r *
      ∑ L : Fin 5, (gaunt35 a b L : ℝ) * multipole L.val s r)
  have e : (∫ x : Space, ∫ y : Space, angProd a b x y *
      (radialPrimitive n α ‖x‖ * radialPrimitive m β ‖y‖ / ‖x-y‖)) = ∫ x : Space, g ‖x‖ := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
    unfold g
    rw [← gaunt_potential a b ha hb m hβ' hx, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [e, integral_radial g, sq, mul_assoc (4 * Real.pi)]
  congr 1
  unfold radialKernel
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  case hf => exact fun L _ => (hi L).integral_prod_left
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun L => (hi L).prod_right_ae)] with s hs
  rw [← integral_finsetSum]
  case hf => exact fun L _ => hs L
  unfold g
  simp only [← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold radialPrimitive multipole
  rw [pow_add s n]
  ring

theorem code_sum (l m : Fin 3) (i : Index l) (j : Index m) :
    (code l i + code m j) % 11 = code l i % 11 + code m j % 11 ∧
    code l i + code m j < 33 := by
  have hu : ∀ (l : Fin 3) (i : Index l), code l i % 11 ≤ 5 := by decide +kernel
  have hi := hu l i
  have hj := hu m j
  have hi' := (basis_bounds l i).1
  have hj' := (basis_bounds m j).1
  omega

theorem radial_pair (l m : Fin 3) (i : Index l) (j : Index m) (x : Space) :
    radial (code l i) x * radial (code m j) x =
      radialPrimitive ((code l i + code m j)%11) (rate (code l i + code m j)) ‖x‖ := by
  rw [(code_sum l m i j).1, rate_add, radial, radial, radialPrimitive_mul]

theorem gaunt_support (a b : Fin 3) (L : Fin 5) (h : gaunt35 a.val b.val L ≠ 0) :
    L.val ≤ a.val + b.val := by
  exact (show ∀ (a b : Fin 3) (L : Fin 5), gaunt35 a.val b.val L ≠ 0 →
    L.val ≤ a.val + b.val by decide +kernel) _ _ _ h

theorem pair_supported (a b : Fin 3) (i j : Index a) (k t : Index b) (L : Fin 5)
    (h : gaunt35 a.val b.val L ≠ 0) :
    supported L.val (code a i + code b k) (code a j + code b t) = true := by
  have hl := gaunt_support a b L h
  simp only [supported, Bool.and_eq_true, decide_eq_true_eq, (code_sum a b i k).1,
    (code_sum a b j t).1]
  have hi := (basis_bounds a i).2
  have hj := (basis_bounds a j).2
  have hk := (basis_bounds b k).2
  have ht := (basis_bounds b t).2
  omega

def coulombBasis (a b : Fin 3) (i j : Index a) (k t : Index b) (x y : Space) :=
  35 * (2*(a.val:ℝ)+1) * (2*(b.val:ℝ)+1) * basisPair a i j ![x,y] *
    basisPair b k t ![x,y] / ‖x-y‖

private theorem coulombBasis_fun (a b : Fin 3) (i j : Index a) (k t : Index b)
    (x y : Space) : coulombBasis a b i j k t x y =
      angProd a b x y *
      (radialPrimitive ((code a i + code b k)%11) (rate (code a i + code b k)) ‖x‖ *
       radialPrimitive ((code a j + code b t)%11) (rate (code a j + code b t)) ‖y‖ / ‖x-y‖) := by
  rw [← radial_pair, ← radial_pair, coulombBasis, basisPair_factor, basisPair_factor]
  unfold factor angProd
  ring

private theorem coulombBasis_int (a b : Fin 3) (i j : Index a) (k t : Index b) :
    Integrable (Function.uncurry (coulombBasis a b i j k t)) (volume.prod volume) := by
  have ha : 0 < (rate (code a i + code b k) : ℝ) := by exact_mod_cast rate_pos _
  have hb : 0 < (rate (code a j + code b t) : ℝ) := by exact_mod_cast rate_pos _
  have h := integrable_space_repulsion ((code a i+code b k)%11) ((code a j+code b t)%11) ha hb
  rw [Measure.volume_eq_prod] at h
  change Integrable (fun p : Space × Space => coulombBasis a b i j k t p.1 p.2) _
  simp only [coulombBasis_fun]
  exact h.bdd_mul (angProd_meas a b).aestronglyMeasurable
    ((Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne (volume : Measure Space) 0)).mono
      fun p hp => angProd_bound a b hp p.2)

theorem coulombBasis_eq (a b : Fin 3) (i j : Index a) (k t : Index b) :
    (∫ x, ∫ y, coulombBasis a b i j k t x y) =
      (4*Real.pi)^2 * ∑ L : Fin 5, (gaunt35 a b L : ℝ) *
        radialKernelReal L.val (code a i + code b k) (code a j + code b t) := by
  refine Eq.trans ?_ ((angular_radial_integral a b (by omega) (by omega)
    ((code a i + code b k)%11) ((code a j + code b t)%11) (rate_pos (code a i+code b k)) (rate_pos (code a j+code b t))).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact coulombBasis_fun a b i j k t x y
  · congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases he : gaunt35 a b L = 0
    · simp [he]
    · rw [radialKernelReal, ite_eq_left (pair_supported a b i j k t L he)]

def weightW (a b : Fin 3) (u v : ℕ) : ℤ :=
  ∑ L : Fin 5, if gaunt35 a b L = 0 then 0 else
    (gaunt35 a b L : ℤ) * (kernel L u v : ℤ)

def evalW (A B : Blocks) : ℤ :=
  ∑ a : Fin 3, ∑ i : Index a, ∑ j : Index a,
    entry A a i j * (∑ b : Fin 3, ∑ k : Index b, ∑ t : Index b,
      entry B b k t * weightW a b (code a i + code b k) (code a j + code b t))

def WExact (A B : Blocks) : Prop :=
  evalW A B * (D : ℤ) = 35 * (scale : ℤ) * W A B

private theorem coulombBasis_eval (a b : Fin 3) (i j : Index a) (k t : Index b) :
    Eval (Function.uncurry (coulombBasis a b i j k t))
      ((4*Real.pi)^2 / scale * (weightW a b (code a i + code b k) (code a j + code b t) : ℝ)) := by
  have hi := coulombBasis_int a b i j k t
  refine ⟨by rw [Measure.volume_eq_prod]; exact hi, ?_⟩
  rw [Measure.volume_eq_prod,integral_prod _ hi]
  change (∫ x, ∫ y, coulombBasis a b i j k t x y) = _
  rw [coulombBasis_eq, weightW, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [radial_kernel_eq_cert _ _ _ (by omega) (code_sum a b i k).2 (code_sum a b j t).2]
  split
  · rename_i he
    simp [he]
  · rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    ring

def withinIntegral (A B : Blocks) :=
  ∫ p : Space × Space, pairFn A p.1 p.2 * pairFn B p.1 p.2 / ‖p.1-p.2‖

private theorem within_half (A B : Blocks) (a : Fin 3) (i j : Index a) :
    Eval (fun p : Space × Space => ((2*(a.val:ℝ)+1) * (entry A a i j : ℝ) *
        basisPair a i j ![p.1,p.2]) * pairFn B p.1 p.2 / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / (35 * scale) * ((entry A a i j : ℝ) *
        ↑(∑ b : Fin 3, ∑ k : Index b, ∑ t : Index b,
         entry B b k t * weightW a b (code a i + code b k) (code a j + code b t)))) := by
  have e := Eval.sum fun b => Eval.sum fun k => Eval.sum fun t =>
      (coulombBasis_eval a b i j k t).const_mul
        ((entry A a i j : ℝ) * entry B b k t / 35)
  refine e.eq (fun p => ?_) ?_
  · simp only [pairFn,geminal,Function.uncurry,coulombBasis,Finset.mul_sum,Finset.sum_div]
    iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [Int.cast_sum, Int.cast_mul,Finset.mul_sum]
    iterate 3 refine Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem within_integral (A B : Blocks) :
    withinIntegral A B = (4*Real.pi)^2 / (35 * scale) * (evalW A B : ℝ) := by
  have e := Eval.sum fun a => Eval.sum fun i => Eval.sum fun j => within_half A B a i j
  suffices Eval (fun p : Space × Space => pairFn A p.1 p.2 * pairFn B p.1 p.2 / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / (35 * scale) * (evalW A B : ℝ)) from this.2
  refine e.eq (fun p => ?_) ?_
  · simp only [pairFn,geminal,Finset.sum_mul,Finset.sum_div]
  · simp only [evalW, Int.cast_sum, Int.cast_mul,Finset.mul_sum]

def evalJ (A B : Blocks) : ℤ :=
  ∑ a : Fin 3, ∑ i : Index a, ∑ j : Index a,
    (2*(a.val:ℤ)+1) * entry A a i j * (∑ b : Fin 3, ∑ k : Index b, ∑ t : Index b,
      (2*(b.val:ℤ)+1) * entry B b k t * (kernel 0 (code a i + code a j) (code b k + code b t) : ℤ))

def betweenIntegral (A B : Blocks) :=
  ∫ p : Space × Space, pairFn A p.1 p.1 * pairFn B p.2 p.2 / ‖p.1-p.2‖

private theorem diagonal_basis (a : Fin 3) (i j : Index a) (x : Space) (hx : x ≠ 0) :
    basisPair a i j ![x,x] = radialPrimitive ((code a i + code a j)%11)
      (rate (code a i + code a j)) ‖x‖ := by
  rw [← radial_pair, basisPair_factor, factor, zonal, real_inner_self_eq_norm_sq,
    hpsUnit_norm hx, one_pow, legendre_eval_one, one_mul]

private theorem directBasis_eval (a b : Fin 3) (i j : Index a) (k t : Index b) :
    Eval (fun p : Space × Space => basisPair a i j ![p.1,p.1] *
      basisPair b k t ![p.2,p.2] / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / scale * (kernel 0 (code a i + code a j) (code b k + code b t) : ℝ)) := by
  let u := code a i + code a j
  let v := code b k + code b t
  have ha := rate_pos u
  have hb := rate_pos v
  have hi := integrable_space_repulsion (u%11) (v%11) (by exact_mod_cast ha : (0:ℝ) < rate u)
    (by exact_mod_cast hb : (0:ℝ) < rate v)
  have he : (fun p : Space × Space => basisPair a i j ![p.1,p.1] *
      basisPair b k t ![p.2,p.2] / ‖p.1-p.2‖) =ᵐ[volume]
      fun p => radialPrimitive (u%11) (rate u) ‖p.1‖ * radialPrimitive (v%11) (rate v) ‖p.2‖ /
        ‖p.1-p.2‖ := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:Space)),
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0:Space))] with p hp hq
    rw [diagonal_basis _ _ _ _ hp,diagonal_basis _ _ _ _ hq]
  refine ⟨hi.congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  change (∫ x : Space, ∫ y : Space, radialPrimitive (u%11) (rate u) ‖x‖ *
    radialPrimitive (v%11) (rate v) ‖y‖ / ‖x-y‖) = _
  have hk := radial_kernel_eq_cert 0 u v (by decide) (code_sum a a i j).2 (code_sum b b k t).2
  rw [radialKernelReal, ite_eq_left (by simp [supported]),
    radialKernel_triangles _ _ _ (by omega) (by omega) ha hb] at hk
  simp only [Nat.sub_zero,add_zero] at hk
  rw [space_repulsion _ _ ha hb, hk]
  change _ = (4*Real.pi)^2 / scale * (kernel 0 u v : ℝ)
  ring

theorem between_integral (A B : Blocks) :
    betweenIntegral A B = (4*Real.pi)^2 / scale * (evalJ A B : ℝ) := by
  have e := Eval.sum fun a => Eval.sum fun i => Eval.sum fun j =>
    Eval.sum fun b => Eval.sum fun k => Eval.sum fun t =>
      (directBasis_eval a b i j k t).const_mul
        ((2*(a.val:ℝ)+1) * entry A a i j * ((2*(b.val:ℝ)+1) * entry B b k t))
  suffices Eval (fun p : Space × Space => pairFn A p.1 p.1 * pairFn B p.2 p.2 / ‖p.1-p.2‖)
      ((4*Real.pi)^2 / scale * (evalJ A B : ℝ)) from this.2
  refine e.eq (fun p => ?_) ?_
  · simp only [pairFn,geminal,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_div]
    iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [evalJ,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_ofNat,
      Int.cast_one,Finset.mul_sum]
    iterate 6 refine Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem pairMoment_succ (u v k : ℕ) :
    (zeta u + zeta v)*pairMoment u v (k+1) =
      (↑(u%11 + v%11 + k + 1) : ℝ)*pairMoment u v k := by
  have hu := zeta_pos u
  have hv := zeta_pos v
  unfold pairMoment
  rw [← Nat.add_assoc (u%11 + v%11) k 1, Nat.factorial_succ,
    pow_succ (zeta u + zeta v) (u%11 + v%11 + k + 1),Nat.cast_mul]
  field_simp

theorem kinetic_matrix (l : Fin 3) (i j : Index l) :
    let u := code l i
    let v := code l j
    let n := (↑(u%11) : ℝ)
    let m := (↑(v%11) : ℝ)
    (entry H l i j : ℝ) / D =
      ((n*m + (l.val:ℝ)*(l.val+1))*pairMoment u v 0 -
        (n*zeta v + m*zeta u + 6)*pairMoment u v 1 +
        zeta u*zeta v*pairMoment u v 2)/2 := by
  dsimp only
  rw [one_exact]
  have h₀ := pairMoment_succ (code l i) (code l j) 0
  have h₁ := pairMoment_succ (code l i) (code l j) 1
  norm_num at h₀ h₁
  linear_combination ((↑(code l j%11):ℝ) / 2) * h₀ - (zeta (code l j)/2) * h₁

def polyDeriv (l : ℕ) (x : ℝ) : ℝ :=
  match l with
  | 1 => 1
  | 2 => 3*x
  | _ => 0

theorem legendre_deriv (l : ℕ) (hl : l ≤ 2) (x : ℝ) :
    HasDerivAt (legendre l) (polyDeriv l x) x := by
  interval_cases l
  · simp only [show legendre 0 = fun _ => 1 from funext legendre_zero,polyDeriv]
    exact hasDerivAt_const x 1
  · simp only [show legendre 1 = id from funext legendre_one,polyDeriv]
    exact hasDerivAt_id x
  · rw [show legendre 2 = fun y => (3*y^2-1)/2 from funext legendre_two]
    convert ((((hasDerivAt_id' x).pow 2).const_mul 3).sub_const 1).div_const 2 using 1
    simp [polyDeriv]
    ring

private def dcoef (l : Fin 3) : Fin 3 → ℝ :=
  match l.val with
  | 1 => ![1,0,0]
  | 2 => ![0,3,0]
  | _ => 0

private def tcoef (l : Fin 3) : Fin 3 → ℝ :=
  match l.val with
  | 1 => ![0,1,0]
  | 2 => ![1,0,2]
  | _ => 0

private def linearP (c : Fin 3 → ℝ) (t : ℝ) := ∑ i : Fin 3, c i * legendre i.val t

private theorem dcoef_eq (l : Fin 3) (t : ℝ) : linearP (dcoef l) t = polyDeriv l t := by
  fin_cases l <;> norm_num [linearP,dcoef,Fin.sum_univ_three,legendre_zero,legendre_one,polyDeriv]

private theorem tcoef_eq (l : Fin 3) (t : ℝ) :
    linearP (tcoef l) t = t * polyDeriv l t := by
  fin_cases l <;>
    norm_num [linearP,tcoef,Fin.sum_univ_three,legendre_zero,legendre_one,legendre_two,polyDeriv]
  ring

private def pGram (c d : Fin 3 → ℝ) (t : ℝ) :=
  ∑ i, c i * d i * (1 / (2 * (i.val:ℝ) + 1) * legendre i.val t)

private theorem linearP_integral (c d : Fin 3 → ℝ) {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (fun x => linearP c ⟪v,x⟫_ℝ * linearP d ⟪w,x⟫_ℝ) sphereLaw ∧
    (∫ x, linearP c ⟪v,x⟫_ℝ * linearP d ⟪w,x⟫_ℝ ∂sphereLaw) = pGram c d ⟪v,w⟫_ℝ := by
  have hi (i j : Fin 3) : Integrable (fun x =>
      c i * legendre i.val ⟪v,x⟫_ℝ * (d j * legendre j.val ⟪w,x⟫_ℝ)) sphereLaw := by
    refine (integrable_const (|c i| * |d j|)).mono' (by unfold legendre; fun_prop) ?_
    filter_upwards [sphereLaw_unit] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h (n : ℕ) (y : Space) (hy : ‖y‖ = 1) : |legendre n ⟪y,x⟫_ℝ| ≤ 1 :=
      abs_legendre_le_one _ (by simpa [hy,hx] using abs_real_inner_le_norm y x)
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (h _ v hv))
      (mul_le_of_le_one_right (abs_nonneg _) (h _ w hw)) (by positivity) (abs_nonneg _)
  simp only [linearP,Finset.sum_mul]
  simp only [Finset.mul_sum]
  have hi' (i : Fin 3) := integrable_finsetSum Finset.univ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ (fun i _ => hi' i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp_rw [mul_mul_mul_comm (c i) (legendre _ _) (d _) (legendre _ _),
    integral_const_mul,unit_prod hv hw]
  simp [← Fin.ext_iff]

def tangentPair (a b : Fin 3) (v w x : Space) :=
  (⟪v,w⟫_ℝ - ⟪v,x⟫_ℝ * ⟪w,x⟫_ℝ) * polyDeriv a ⟪v,x⟫_ℝ * polyDeriv b ⟪w,x⟫_ℝ

theorem angular_kinetic (a b : Fin 3) {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ x, tangentPair a b v w x ∂sphereLaw) =
      if a = b then (a.val:ℝ)*(a.val+1) * (1 / (2*(a.val:ℝ)+1) * legendre a.val ⟪v,w⟫_ℝ)
      else 0 := by
  have h := linearP_integral (dcoef a) (dcoef b) hv hw
  have h' := linearP_integral (tcoef a) (tcoef b) hv hw
  have he (x : Space) : tangentPair a b v w x =
      ⟪v,w⟫_ℝ * (linearP (dcoef a) ⟪v,x⟫_ℝ * linearP (dcoef b) ⟪w,x⟫_ℝ) -
        linearP (tcoef a) ⟪v,x⟫_ℝ * linearP (tcoef b) ⟪w,x⟫_ℝ := by
    simp only [tangentPair,dcoef_eq,tcoef_eq]
    ring
  simp_rw [he]
  rw [integral_sub (h.1.const_mul _) h'.1, integral_const_mul,h.2,h'.2]
  fin_cases a <;> fin_cases b <;>
    norm_num [pGram,tcoef,dcoef,Fin.sum_univ_three,legendre_zero,legendre_one,legendre_two] <;>
    ring

theorem solid_smooth (l : Fin 3) (v : Space) : ContDiff ℝ ∞ (Q l v) := by
  fin_cases l
  · exact contDiff_const
  · exact contDiff_const.inner ℝ contDiff_id
  · change ContDiff ℝ ∞ (fun x : Space => 3/2 * ⟪v,x⟫_ℝ^2 - 1/2 * ‖v‖^2 * ‖x‖^2)
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).pow 2)).sub
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

private def solidGrad (l : ℕ) (v x : Space) (a : Fin 3) : ℝ :=
  match l with
  | 1 => v a
  | 2 => 3 * ⟪v,x⟫_ℝ * v a - ‖v‖^2 * x a
  | _ => 0

private theorem solid_derivative (l : Fin 3) (v x : Space) (a : Fin 3) :
    fderiv ℝ (Q l v) x (spaceDirections a) = solidGrad l v x a := by
  let d := spaceDirections a
  have h : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hu : HasDerivAt (fun t : ℝ => ⟪v,x+t • d⟫_ℝ) (v a) 0 := by
    simpa [d,spaceDirections,EuclideanSpace.inner_single_right] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ h
  have hn : HasDerivAt (fun t : ℝ => ‖x+t • d‖^2) (2*x a) 0 := by
    simpa [d,spaceDirections,EuclideanSpace.inner_single_right] using h.norm_sq
  rw [← ((solid_smooth l v).differentiable (by simp) x).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  fin_cases l
  · exact hasDerivAt_const _ _
  · exact hu
  · change HasDerivAt (fun t : ℝ => 3/2 * ⟪v,x+t • d⟫_ℝ^2 - 1/2 * ‖v‖^2 * ‖x+t • d‖^2)
      (3 * ⟪v,x⟫_ℝ * v a - ‖v‖^2 * x a) 0
    convert ((hu.pow 2).const_mul (3/2)).sub (hn.const_mul (1/2 * ‖v‖^2)) using 1
    simp
    ring

private theorem solid_regular (l : Fin 3) {v : Space} (hv : ‖v‖ = 1)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Slater.Regular (stoOrbital (Q l v) n a) := by
  refine sto_regular _ (solid_smooth l v) ⟨4,2,by norm_num,by norm_num,?_,?_⟩ n ha
  · intro x
    have hx : ‖hpsUnit x‖ ≤ 1 := by
      by_cases h : x = 0
      · simp [h,hpsUnit]
      · exact (hpsUnit_norm h).le
    have hu : hpsUnit v = v := by simp [hpsUnit,hv]
    rw [Q_homogeneous _ _ _ (by omega),hv,one_mul,hu,abs_mul, abs_of_nonneg
      (show 0 ≤ ‖x‖^l.val by positivity),Real.rpow_two]
    have he := abs_legendre_le_one l.val (show |⟪v,hpsUnit x⟫_ℝ| ≤ 1 by
      exact (abs_real_inner_le_norm v (hpsUnit x)).trans (by simpa [hv] using hx))
    refine (mul_le_of_le_one_right (by positivity) he).trans ?_
    fin_cases l <;> norm_num <;> nlinarith [norm_nonneg x,sq_nonneg ‖x‖]
  · intro i x
    have hx : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hv' : |v i| ≤ 1 := (show |v i| ≤ ‖v‖ from PiLp.norm_apply_le v i).trans_eq hv
    have hi : |⟪v,x⟫_ℝ| ≤ ‖x‖ := by simpa [hv] using abs_real_inner_le_norm v x
    rw [solid_derivative, Real.rpow_two]
    fin_cases l <;> norm_num [solidGrad,hv]
    · positivity
    · nlinarith [norm_nonneg x,sq_nonneg ‖x‖]
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have h := mul_le_of_le_one_right (show 0 ≤ 3 * |⟪v,x⟫_ℝ| by positivity) hv'
      nlinarith [norm_nonneg x,sq_nonneg ‖x‖]

def factorOrbital (l : Fin 3) (i : Index l) (v : Space) : Slater.Orbital :=
  stoOrbital (Q l v) (code l i % 11 - l.val) (zeta (code l i))

theorem factor_regular (l : Fin 3) (i : Index l) {v : Space} (hv : ‖v‖ = 1) :
    Slater.Regular (factorOrbital l i v) :=
  solid_regular l hv _ (zeta_pos _)

theorem factor_value (l : Fin 3) (i : Index l) {v : Space} (hv : ‖v‖ = 1) (x : Space) :
    (factorOrbital l i v).f x = factor l i v x := by
  have e : hpsUnit v = v := by simp [hpsUnit,hv]
  simp only [factorOrbital,stoOrbital,factor,zonal,radial,radialPrimitive]
  rw [Q_homogeneous _ _ _ (by omega), hv, one_mul, e,
    show ‖x‖^(code l i % 11) = ‖x‖^l.val * ‖x‖^(code l i % 11-l.val) by
      rw [← pow_add,Nat.add_sub_of_le (basis_bounds l i).2]]
  ring

def angularD (l : Fin 3) (v u : Space) (a : Fin 3) :=
  polyDeriv l ⟪v,u⟫_ℝ * (v a - ⟪v,u⟫_ℝ * u a)

def radialD (n : ℕ) (ζ r : ℝ) := (n:ℝ) - ζ*r

theorem factor_deriv_ray (l : Fin 3) (i : Index l) {v u : Space}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (a : Fin 3) {r : ℝ} (hr : 0 < r) :
    (factorOrbital l i v).df a (r • u) =
      radialPrimitive (code l i%11) (zeta (code l i)) r / r *
        (angularD l v u a + legendre l ⟪v,u⟫_ℝ * radialD (code l i%11) (zeta (code l i)) r * u a) := by
  let x := r • u
  let d := spaceDirections a
  let f := fun t : ℝ => x + t • d
  let n := code l i%11
  let ζ := zeta (code l i)
  have hx : ‖x‖ = r := by simp [x,norm_smul,hu,abs_of_pos hr]
  have h₀ : f 0 = x := by simp [f]
  have h : HasDerivAt f d 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hn : HasDerivAt (fun t => ‖f t‖) (u a) 0 := by
    have h' := h.norm_sq.sqrt (by rw [h₀,hx]; positivity)
    simp only [Real.sqrt_sq,norm_nonneg,h₀,hx,d,spaceDirections,
      EuclideanSpace.inner_single_right] at h'
    convert h' using 1
    simp [x,Real.sqrt_sq hr.le]
    field_simp
  have hv' : HasDerivAt (fun t => ⟪v, f t⟫_ℝ) (v a) 0 := by
    simpa [d,spaceDirections,EuclideanSpace.inner_single_right] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ h
  have hz : HasDerivAt (fun t => ⟪v,hpsUnit (f t)⟫_ℝ)
      ((v a-⟪v,u⟫_ℝ * u a)/r) 0 := by
    simp only [hpsUnit,real_inner_smul_right,← div_eq_inv_mul]
    convert hv'.div hn (by rw [h₀,hx]; exact hr.ne') using 1
    rw [h₀,hx,show ⟪v,x⟫_ℝ = r * ⟪v,u⟫_ℝ by simp [x,real_inner_smul_right]]
    field_simp
  have e : hpsUnit x = u := by rw [hpsUnit,hx]; exact inv_smul_smul₀ hr.ne' _
  have hline := ((legendre_deriv l.val (by omega) _).comp 0 hz).mul
    ((radialPrimitive_deriv n ζ _).comp 0 hn)
  have hL : HasLineDerivAt ℝ (factor l i v)
      (radialPrimitive n ζ r / r *
        (angularD l v u a + legendre l ⟪v,u⟫_ℝ * radialD n ζ r * u a)) x d := by
    unfold HasLineDerivAt
    convert hline using 1 <;> try rfl
    simp only [Function.comp_apply,h₀,hx,e]
    have es : radialSlope n ζ r = radialPrimitive n ζ r / r * radialD n ζ r := by
      unfold radialSlope radialPrimitive radialD
      cases n with
      | zero => simp; field_simp
      | succ n =>
        rw [Nat.succ_sub_one,pow_succ]
        field_simp
    rw [es]
    unfold angularD
    ring
  have hQ := solid_smooth l v
  have hR : DifferentiableAt ℝ (fun y : Space => radialPrimitive (n-l.val) ζ ‖y‖) x :=
    (radialPrimitive_deriv (n-l.val) ζ _).differentiableAt.comp x
      (differentiableAt_id.norm ℝ (norm_pos_iff.mp (hx.symm ▸ hr : 0 < ‖x‖)))
  have hP := hQ.differentiable (by simp) x
  rw [← show (factorOrbital l i v).f = factor l i v from funext (factor_value l i hv)] at hL
  have hf := (hP.mul hR).lineDeriv_eq_fderiv (v := d)
  have eq := hL.lineDeriv.symm.trans hf
  rw [fderiv_mul hP hR, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← hR.lineDeriv_eq_fderiv, show d = EuclideanSpace.single a 1 by rfl, slater_lineDeriv _ _ a x (norm_pos_iff.mp (hx.symm ▸ hr :
      0 < ‖x‖)), mul_comm (radialPrimitive _ _ _)] at eq
  exact eq.symm

private theorem inner_sum (u v : Space) : ∑ a, u a * v a = ⟪u,v⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

private theorem angular_orthog (l : Fin 3) (v u : Space) (hu : ‖u‖ = 1) :
    ∑ a, angularD l v u a * u a = 0 := by
  simp only [angularD, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    inner_sum,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,sub_self,mul_zero]

private theorem angular_inner (l m : Fin 3) (v w u : Space) (hu : ‖u‖ = 1) :
    ∑ a, angularD l v u a * angularD m w u a = tangentPair l m v w u := by
  have aux (a : Fin 3) : angularD l v u a * angularD m w u a =
      polyDeriv l ⟪v,u⟫_ℝ * polyDeriv m ⟪w,u⟫_ℝ * ((v a*w a - ⟪v,u⟫_ℝ * (u a*w a)) -
        ⟪w,u⟫_ℝ * (v a*u a) + ⟪v,u⟫_ℝ * ⟪w,u⟫_ℝ * (u a*u a)) := by
    unfold angularD
    ring
  simp_rw [aux]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,inner_sum,inner_sum,inner_sum,inner_sum,
    real_inner_self_eq_norm_sq,hu]
  unfold tangentPair
  rw [real_inner_comm u w]
  ring

private theorem grad_product_ray (l m : Fin 3) (i : Index l) (j : Index m)
    {v w u : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    r^2 * (∑ a, (factorOrbital l i v).df a (r • u) * (factorOrbital m j w).df a (r • u)) =
      radialPrimitive (code l i%11 + code m j%11) (zeta (code l i)+zeta (code m j)) r *
        (tangentPair l m v w u +
          radialD (code l i%11) (zeta (code l i)) r * radialD (code m j%11) (zeta (code m j)) r *
            (legendre l.val ⟪v,u⟫_ℝ * legendre m.val ⟪w,u⟫_ℝ)) := by
  let A := legendre l.val ⟪v,u⟫_ℝ * radialD (code l i%11) (zeta (code l i)) r
  let B := legendre m.val ⟪w,u⟫_ℝ * radialD (code m j%11) (zeta (code m j)) r
  have aux (a : Fin 3) :
      (angularD l v u a + A * u a)*(angularD m w u a + B * u a) =
        angularD l v u a * angularD m w u a + A * (angularD m w u a * u a) +
          B * (angularD l v u a * u a) + A * B * (u a * u a) := by ring
  unfold A B at aux
  simp_rw [factor_deriv_ray l i hv hu _ hr, factor_deriv_ray m j hw hu _ hr,
    mul_mul_mul_comm (_ / r) (_ + _) (_ / r) (_ + _),aux]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,angular_inner _ _ _ _ _ hu,
    angular_orthog _ _ _ hu,angular_orthog _ _ _ hu,inner_sum,real_inner_self_eq_norm_sq,hu,
    ← radialPrimitive_mul]
  field_simp
  ring

private theorem sphere_integrable {f : Space → ℝ} (hf : Continuous f) :
    Integrable f sphereLaw := by
  simpa [hpsSphere] using hpsSphere_integrable hf 0 1

def degree (l : Fin 3) := (l.val:ℝ)*(l.val+1)
def angularGram (l m : Fin 3) (v w : Space) :=
  if l = m then 1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ else 0

def kineticPair (l m : Fin 3) (i : Index l) (j : Index m) (v w x : Space) :=
  ∑ a, (factorOrbital l i v).df a x * (factorOrbital m j w).df a x

private theorem kineticPair_integrable (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Integrable (kineticPair l m i j v w) := by
  have h (a : Fin 3) {r : Fin 3} (p : Index r) {z : Space} (hz : ‖z‖ = 1) :
      MemLp ((factorOrbital r p z).df a) 2 := by
    simpa [Function.comp_def] using! Complex.reCLM.comp_memLp' ((factor_regular r p hz).2.1 a)
  exact integrable_finsetSum _ fun a _ => (h a i hv).integrable_mul (h a j hw)

theorem kineticPair_ray (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 < r) :
    r^2 • (∫ u : Sphere, kineticPair l m i j v w (r • u.val) ∂surface) =
      4 * Real.pi * angularGram l m v w *
        (radialPrimitive (code l i%11 + code m j%11) (zeta (code l i)+zeta (code m j)) r *
          (degree l + radialD (code l i%11) (zeta (code l i)) r *
            radialD (code m j%11) (zeta (code m j)) r)) := by
  let P (x : Space) := legendre l.val ⟪v,x⟫_ℝ * legendre m.val ⟪w,x⟫_ℝ
  let c := radialD (code l i%11) (zeta (code l i)) r * radialD (code m j%11) (zeta (code m j)) r
  let R := radialPrimitive (code l i%11 + code m j%11) (zeta (code l i)+zeta (code m j)) r
  have hp : Continuous P :=
    ((legendrePoly _).continuous.comp (continuous_const.inner continuous_id)).mul
      ((legendrePoly _).continuous.comp (continuous_const.inner continuous_id))
  have hpoly (n : ℕ) : Continuous (polyDeriv n) := by
    match n with
    | 0 | 1 | _+3 => exact continuous_const
    | 2 => exact continuous_const.mul continuous_id
  have ht : Continuous (tangentPair l m v w) :=
    ((continuous_const.sub ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id))).mul
      ((hpoly l.val).comp (continuous_const.inner continuous_id))).mul
        ((hpoly m.val).comp (continuous_const.inner continuous_id))
  have e (s : Sphere) : r^2 * kineticPair l m i j v w (r • s.val) =
      R * (tangentPair l m v w s.val + c * P s.val) :=
    grad_product_ray l m i j hv hw (HydrogenAngular.unit s) hr
  rw [smul_eq_mul, ← integral_const_mul]
  simp_rw [e]
  rw [surface_integral (f := fun x => R * (tangentPair l m v w x + c * P x))
    (by fun_prop), integral_const_mul, integral_add (sphere_integrable ht)
      ((sphere_integrable hp).const_mul _),integral_const_mul,angular_kinetic l m hv hw]
  have hP : (∫ x, P x ∂sphereLaw) = angularGram l m v w := by
    simpa only [angularGram,Fin.ext_iff,P] using unit_prod hv hw l.val m.val
  rw [hP]
  unfold R c degree angularGram
  split <;> ring

private theorem integrate_poly (n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (A B C : ℝ) :
    (∫ r in Ioi (0:ℝ), radialPrimitive n ζ r * (A + B*r + C*r^2)) =
      A*(n.factorial/ζ^(n+1)) + B*((n+1).factorial/ζ^(n+2)) + C*((n+2).factorial/ζ^(n+3)) := by
  have h₀ := (integrable_radial_moment n hζ).const_mul A
  have h₁ := (integrable_radial_moment (n+1) hζ).const_mul B
  have h₂ := (integrable_radial_moment (n+2) hζ).const_mul C
  have e (r : ℝ) : radialPrimitive n ζ r * (A+B*r+C*r^2) =
      A*(r^n * Real.exp (-ζ*r)) + B*(r^(n+1) * Real.exp (-ζ*r)) +
        C*(r^(n+2) * Real.exp (-ζ*r)) := by
    unfold radialPrimitive
    ring
  simp_rw [e]
  rw [integral_add (h₀.fun_add h₁) h₂,integral_add h₀ h₁]
  simp only [integral_const_mul, radial_moment _ hζ]

theorem kineticPair_integral (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    let u := code l i
    let t := code m j
    let n := (↑(u%11) : ℝ)
    let p := (↑(t%11) : ℝ)
    (∫ x, kineticPair l m i j v w x) = 4 * Real.pi * angularGram l m v w *
      ((n*p + degree l)*pairMoment u t 0 - (n*zeta t+p*zeta u)*pairMoment u t 1 +
        zeta u*zeta t*pairMoment u t 2) := by
  dsimp only
  rw [HydrogenAngular.polar_integral (kineticPair_integrable l m i j hv hw)]
  let u := code l i
  let t := code m j
  have h := integrate_poly (u%11+t%11) (add_pos (zeta_pos u) (zeta_pos t))
    ((↑(u%11):ℝ)*↑(t%11) + degree l) (-((↑(u%11):ℝ)*zeta t + ↑(t%11)*zeta u))
    (zeta u*zeta t)
  rw [neg_mul,← sub_eq_add_neg] at h
  refine Eq.trans ?_ (congrArg (fun q => 4 * Real.pi * angularGram l m v w * q) h)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [kineticPair_ray _ _ _ _ hv hw hr]
  unfold radialD u t
  ring

theorem nuclearPair_integral (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ y, factor l i v y * factor m j w y / ‖y‖) =
      4 * Real.pi * angularGram l m v w * pairMoment (code l i) (code m j) 1 := by
  let n := code l i%11 + code m j%11
  let ζ := zeta (code l i) + zeta (code m j)
  have hζ := add_pos (zeta_pos (code l i)) (zeta_pos (code m j))
  have hi : Integrable (fun y : Space => radialPrimitive n ζ ‖y‖ / ‖y‖) :=
    Integrable.of_integral_ne_zero ((space_moment_div_norm n hζ).trans_ne (by positivity))
  have hm : Measurable (fun y => zonal l v y * zonal m w y) :=
    (zonal_meas _ _).mul (zonal_meas _ _)
  have he (y : Space) : factor l i v y * factor m j w y / ‖y‖ =
      zonal l v y * zonal m w y * (radialPrimitive n ζ ‖y‖ / ‖y‖) := by
    unfold factor radial n ζ
    rw [← radialPrimitive_mul]
    ring
  have h := hi.bdd_mul (c := 1) hm.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (zonal_bound l hv y) (zonal_bound m hw y) (abs_nonneg _) zero_le_one).trans
      (by norm_num))
  simp_rw [he]
  rw [HydrogenAngular.polar_integral h]
  change _ = 4 * Real.pi * angularGram l m v w * (↑(n+1).factorial / ζ^(n+2))
  rw [← radial_moment (n+1) hζ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hn (s : Sphere) : ‖r • s.val‖ = r := by simp [norm_smul,abs_of_pos hr]
  simp only [hn,zonal,hpsUnit_ray _ hr,smul_eq_mul]
  rw [integral_mul_const, surface_integral (f := fun x => legendre l ⟪v,x⟫_ℝ *
    legendre m ⟪w,x⟫_ℝ) (by unfold legendre; fun_prop), unit_prod hv hw]
  unfold radialPrimitive angularGram
  simp only [Fin.ext_iff, ζ, pow_succ r n]
  field_simp

theorem one_body_integral (l : Fin 3) (i j : Index l) {v w : Space}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫ x, kineticPair l l i j v w x) / 2 - 3*(∫ y, factor l i v y * factor l j w y / ‖y‖) =
      4 * Real.pi * angularGram l l v w * ((entry H l i j : ℝ) / D) := by
  rw [kineticPair_integral l l i j hv hw,nuclearPair_integral l l i j hv hw,kinetic_matrix]
  unfold degree
  ring

def wCell (a b : Fin 3) (u v : ℕ) : ℤ :=
  match a.val, b.val with
  | 0, 0 => 35 * (kernel 0 u v : ℤ)
  | 0, 1 | 1, 0 => 35 * (kernel 1 u v : ℤ)
  | 0, 2 | 2, 0 => 35 * (kernel 2 u v : ℤ)
  | 1, 1 => 105 * (kernel 0 u v : ℤ) + 42 * (kernel 2 u v : ℤ)
  | 1, 2 | 2, 1 => 70 * (kernel 1 u v : ℤ) + 45 * (kernel 3 u v : ℤ)
  | 2, 2 => 175 * (kernel 0 u v : ℤ) + 50 * (kernel 2 u v : ℤ) + 50 * (kernel 4 u v : ℤ)
  | _, _ => 0

def evalBlock (A B : Blocks) (a b : Fin 3) : ℤ :=
  ∑ i : Index a, ∑ j : Index a, entry A a i j * (∑ k : Index b, ∑ t : Index b,
    entry B b k t * wCell a b (code a i + code b k) (code a j + code b t))

private theorem wCell_eq (a b : Fin 3) (u v : ℕ) : weightW a b u v = wCell a b u v := by
  fin_cases a <;> fin_cases b <;> norm_num [weightW,wCell,gaunt35,Fin.sum_univ_succ]
  ring

def evalDirectBlock (A B : Blocks) (a b : Fin 3) : ℤ :=
  ∑ i : Index a, ∑ j : Index a,
    (2*(a.val:ℤ)+1) * entry A a i j * (∑ k : Index b, ∑ t : Index b,
      (2*(b.val:ℤ)+1) * entry B b k t * (kernel 0 (code a i + code a j) (code b k + code b t) : ℤ))

private theorem blocks_perm {n : ℕ} (f : Fin n → Fin n → Fin 3 → ℤ) :
    (∑ i, ∑ j, ∑ b, f i j b) = ∑ b, ∑ i, ∑ j, f i j b := by
  simp_rw [show ∀ i, ∑ j, ∑ b, f i j b = ∑ b, ∑ j, f i j b from fun i => Finset.sum_comm]
  exact Finset.sum_comm

theorem evalW_blocks (A B : Blocks) : evalW A B =
    ∑ a : Fin 3, ∑ b : Fin 3, evalBlock A B a b := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [evalBlock, wCell_eq, Finset.mul_sum]
  exact blocks_perm _

theorem evalJ_blocks (A B : Blocks) : evalJ A B =
    ∑ a : Fin 3, ∑ b : Fin 3, evalDirectBlock A B a b := by
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [evalDirectBlock, Finset.mul_sum]
  exact blocks_perm _

def JExact (A B : Blocks) : Prop := evalJ A B * (D : ℤ) = (scale : ℤ) * J A B

theorem within_scaled {A B : Blocks} (h : WExact A B) :
    withinIntegral A B = (4*Real.pi)^2 / D * (W A B : ℝ) := by
  unfold WExact at h
  have he := congrArg (fun n : ℤ => (n : ℝ)) h
  push_cast at he
  have hd := D_pos
  have hs := scale_pos
  rw [within_integral]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hd.ne']
  linear_combination ((4*Real.pi)^2) * he

theorem between_scaled {A B : Blocks} (h : JExact A B) :
    betweenIntegral A B = (4*Real.pi)^2 / D * (J A B : ℝ) := by
  unfold JExact at h
  have he := congrArg (fun n : ℤ => (n : ℝ)) h
  push_cast at he
  have hd := D_pos
  have hs := scale_pos
  rw [between_integral]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hd.ne']
  linear_combination ((4*Real.pi)^2) * he

def PieceChecks (A B C E : Blocks) : Prop :=
  WExact A C ∧ WExact A (sand (sand C B) E) ∧ WExact (sand A E) (sand C B) ∧
    JExact (sand A C) (sand B E) ∧
    Merge (sand C B) E (sand (sand C B) E) ∧
    traceSum (sand A C) H = tr (sand A C) H ∧
    traceSum (sand (sand A E) (sand B C)) H = tr (sand (sand A E) (sand B C)) H

def SymmetricPairs (A : Blocks) : Prop := ∀ (l : Fin 3) (i j : Index l), entry A l i j = entry A l j i

theorem symmetric_X : SymmetricPairs X := by unfold SymmetricPairs; decide +kernel
theorem symmetric_Y : SymmetricPairs Y := by unfold SymmetricPairs; decide +kernel

theorem pairFn_symm {A : Blocks} (ha : SymmetricPairs A) (x y : Space) :
    pairFn A x y = pairFn A y x := by
  unfold pairFn geminal
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ha l i j, basisPair_eq, basisPair_eq]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [real_inner_comm (hpsUnit x) (hpsUnit y)]
  ring

private theorem Spatial.reindex {f : Configuration 4 → ℝ} (hf : Spatial f) (p : Perm) :
    Spatial (fun x => f (x ∘ p)) := by
  obtain ⟨T,hT,e⟩ := hf
  exact ⟨reindexForm p.symm T,hT.reindex _, by simp only [reindexForm,Equiv.symm_symm,e,
    implies_true]⟩

private theorem Spatial.pair_int {f g : Configuration 4 → ℝ} (hf : Spatial f) (hg : Spatial g)
    {i j : Fin 4} (hij : i ≠ j) :
    Integrable (fun x => f x * g x / ‖x i-x j‖) := by
  have h {u : Configuration 4 → ℝ} (hu : Spatial u) :
      Integrable (fun x => u x ^ 2 / ‖x i-x j‖) := by
    obtain ⟨F,hF,he⟩ := hu
    simpa only [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hF.pair_integrable spins i j hij
  refine ((((h (hf.add hg)).sub (h hf)).sub (h hg)).div_const 2).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

private theorem term_spatial (A B : Blocks) : Spatial (productTerm A B) :=
  (geminal_spatial A).tensor (geminal_spatial B)

private theorem integrate_charges (A B : Blocks) :
    (∫ p : Configuration 2, pairFn A (p 0) (p 1) * pairFn B (p 0) (p 1) / ‖p 0-p 1‖) =
      withinIntegral A B :=
  (volume_preserving_finTwoArrow Space).integral_comp' (fun p =>
    pairFn A p.1 p.2 * pairFn B p.1 p.2 / ‖p.1-p.2‖)

private theorem fee_direct {A B C E Q : Blocks} (hq : Merge B E Q) :
    (∫ x, productTerm A B x * productTerm C E x / ‖x 0-x 1‖) =
    withinIntegral A C * ((4 * Real.pi / D)^2 * (traceSum Q S : ℝ)) := by
  rw [← (configurationJoin_preserving 2 2).integral_comp
      (configurationJoin 2 2).toHomeomorph.measurableEmbedding]
  have h (p : Configuration 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  have he (p : Configuration 2 × Configuration 2) :
      productTerm A B (configurationJoin 2 2 p) * productTerm C E (configurationJoin 2 2 p) /
        ‖configurationJoin 2 2 p 0 - configurationJoin 2 2 p 1‖ =
        (pairFn A (p.1 0) (p.1 1) * pairFn C (p.1 0) (p.1 1) / ‖p.1 0-p.1 1‖) *
          (geminal B p.2 * geminal E p.2) := by
    change (pairFn A (p.1 0) (p.1 1) * geminal B ![p.2 0,p.2 1]) *
      (pairFn C (p.1 0) (p.1 1) * geminal E ![p.2 0,p.2 1]) / ‖p.1 0-p.1 1‖ = _
    rw [h]; ring
  simp_rw [he]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun p : Configuration 2 =>
    pairFn A (p 0) (p 1) * pairFn C (p 0) (p 1) / ‖p 0-p 1‖)
    (fun x => geminal B x * geminal E x), integrate_charges, pair_product_integral hq]

private theorem ae_two_ne :
    ∀ᵐ p : Configuration 2, p 0 ≠ 0 ∧ p 1 ≠ 0 := by
  have e : ∀ᵐ p : Space × Space, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)).and
      (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
  exact (volume_preserving_finTwoArrow Space).quasiMeasurePreserving.ae e

private theorem direct_across {A B C E P Q : Blocks}
    (hp : Merge A C P) (hq : Merge B E Q) :
    (∫ x, productTerm A B x * productTerm C E x / ‖x 0-x 2‖) =
      (4*Real.pi/D)^2 * betweenIntegral P Q := by
  rw [split_four ((term_spatial A B).pair_int (term_spatial C E)
    (by decide : (0:Fin 4) ≠ 2))]
  have he : betweenIntegral P Q =
      ∫ p : Configuration 2, pairFn P (p 0) (p 0) * pairFn Q (p 1) (p 1) / ‖p 0-p 1‖ :=
    ((volume_preserving_finTwoArrow Space).integral_comp' (fun p =>
      pairFn P p.1 p.1 * pairFn Q p.2 p.2 / ‖p.1-p.2‖)).symm
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne] with p h
  have e : (fun q : Configuration 2 => productTerm A B ![p 0,q 0,p 1,q 1] *
      productTerm C E ![p 0,q 0,p 1,q 1] / ‖(![p 0,q 0,p 1,q 1] : Configuration 4) 0 -
        (![p 0,q 0,p 1,q 1] : Configuration 4) 2‖) =
      fun q => ((pairFn A (p 0) (q 0) * pairFn C (p 0) (q 0)) *
        (pairFn B (p 1) (q 1) * pairFn E (p 1) (q 1))) / ‖p 0-p 1‖ := by
    funext q
    simp [productTerm]
    ring
  rw [e, integral_div, separate (fun y => pairFn A (p 0) y * pairFn C (p 0) y)
    (fun y => pairFn B (p 1) y * pairFn E (p 1) y),
    contract_pair hp h.1 h.1, contract_pair hq h.2 h.2]
  ring

private theorem exchange_across {A B C E P Q : Blocks}
    (hp : Merge A E P) (hq : Merge C B Q) :
    (∫ x, productTerm A B x * productTerm C E (x ∘ downSwap) / ‖x 0-x 2‖) =
      (4*Real.pi/D)^2 * withinIntegral P Q := by
  rw [split_four ((term_spatial A B).pair_int ((term_spatial C E).reindex downSwap)
    (by decide : (0:Fin 4) ≠ 2)), ← integrate_charges,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne] with p h
  have e : (fun q : Configuration 2 => productTerm A B ![p 0,q 0,p 1,q 1] *
      productTerm C E (![p 0,q 0,p 1,q 1] ∘ downSwap) /
        ‖(![p 0,q 0,p 1,q 1] : Configuration 4) 0 - (![p 0,q 0,p 1,q 1] : Configuration 4) 2‖) =
      fun q => ((pairFn A (p 0) (q 0) * pairFn E (p 1) (q 0)) *
        (pairFn C (p 0) (q 1) * pairFn B (p 1) (q 1))) / ‖p 0-p 1‖ := by
    funext q
    simp [productTerm,downSwap,Equiv.swap_apply_def]
    ring
  rw [e, integral_div, separate (fun y => pairFn A (p 0) y * pairFn E (p 1) y)
    (fun y => pairFn C (p 0) y * pairFn B (p 1) y),
    contract_pair hp h.1 h.2, contract_pair hq h.1 h.2]
  ring

private theorem adjacent_split {f : Configuration 4 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ p : Configuration 2, ∫ q : Configuration 2, f ![p 0,p 1,q 0,q 1] := by
  have hp := configurationJoin_preserving 2 2
  have hi := (hp.integrable_comp_emb (configurationJoin 2 2).toHomeomorph.measurableEmbedding).mpr h
  rw [← hp.integral_comp (configurationJoin 2 2).toHomeomorph.measurableEmbedding f]
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (show configurationJoin 2 2 (p,q) =
    ![p 0,p 1,q 0,q 1] by funext i; fin_cases i <;> rfl)

private theorem exchange_inside {A B C E P R : Blocks}
    (hs : SymmetricPairs E) (hp : Merge C B P) (hr : Merge P E R) :
    (∫ x, productTerm A B x * productTerm C E (x ∘ downSwap) / ‖x 0-x 1‖) =
      (4*Real.pi/D)^2 * withinIntegral A R := by
  have hi := (term_spatial A B).pair_int ((term_spatial C E).reindex downSwap)
    (by decide : (0:Fin 4) ≠ 1)
  have hi' := ((configurationJoin_preserving 2 2).integrable_comp_emb
    (configurationJoin 2 2).toHomeomorph.measurableEmbedding).mpr hi
  rw [Measure.volume_eq_prod] at hi'
  rw [adjacent_split hi, ← integrate_charges, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne, hi'.prod_right_ae] with p h hint
  have ee (q : Configuration 2) : configurationJoin 2 2 (p,q) = ![p 0,p 1,q 0,q 1] := by
    funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply,ee] at hint
  rw [split_two hint]
  simp only [productTerm,downSwap,Function.comp_apply,Equiv.swap_apply_def]
  have he (z w : Space) :
      pairFn A (p 0) (p 1) * pairFn B z w * (pairFn C (p 0) w * pairFn E z (p 1)) / ‖p 0-p 1‖ =
        pairFn A (p 0) (p 1) / ‖p 0-p 1‖ *
        ((pairFn C (p 0) w * pairFn B z w) * pairFn E (p 1) z) := by
    rw [pairFn_symm hs z (p 1)]
    ring
  change (∫ z : Space, ∫ w : Space, pairFn A (p 0) (p 1) * pairFn B z w *
      (pairFn C (p 0) w * pairFn E z (p 1)) / ‖p 0-p 1‖) = _
  simp_rw [he,integral_const_mul,integral_mul_const]
  have he' : (∫ z, (∫ w, pairFn C (p 0) w * pairFn B z w) * pairFn E (p 1) z) =
      (4*Real.pi/D) * ∫ z, pairFn P (p 0) z * pairFn E (p 1) z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with z hz
    rw [contract_pair hp h.1 hz, mul_assoc]
  rw [he',contract_pair hr h.1 h.2]
  ring

private abbrev T := pairProduct X Y
private def Tx (x : Configuration 4) := T (x ∘ downSwap)
private def exchangePairs : Perm := upSwap * downSwap
private def reversePairs : Perm := Equiv.swap 0 1 * Equiv.swap 2 3

private theorem T_exchange (x : Configuration 4) : T (x ∘ exchangePairs) = T x := by
  simp [T,pairProduct,exchangePairs,upSwap,downSwap,Equiv.swap_apply_def]
  ring

private theorem T_first (x : Configuration 4) : T (x ∘ Equiv.swap 0 1) = T x := by
  have h (A : Blocks) (ha : SymmetricPairs A) :
      geminal A ![x 1,x 0] = geminal A ![x 0,x 1] := pairFn_symm ha _ _
  simp [T,pairProduct,Equiv.swap_apply_def,h _ symmetric_X,h _ symmetric_Y]

private theorem T_second (x : Configuration 4) : T (x ∘ Equiv.swap 2 3) = T x := by
  have h (A : Blocks) (ha : SymmetricPairs A) :
      geminal A ![x 3,x 2] = geminal A ![x 2,x 3] := pairFn_symm ha _ _
  simp [T,pairProduct,Equiv.swap_apply_def,h _ symmetric_X,h _ symmetric_Y]

private theorem T_reverse (x : Configuration 4) : T (x ∘ reversePairs) = T x :=
  (T_second (x ∘ Equiv.swap 0 1)).trans (T_first x)

private theorem Tx_exchange (x : Configuration 4) : Tx (x ∘ exchangePairs) = Tx x := by
  have e : (x ∘ exchangePairs) ∘ downSwap = (x ∘ downSwap) ∘ exchangePairs := by
    funext i; fin_cases i <;> rfl
  rw [Tx,e,T_exchange]
  rfl

private theorem Tx_reverse (x : Configuration 4) : Tx (x ∘ reversePairs) = Tx x := by
  have e : (x ∘ reversePairs) ∘ downSwap = ((x ∘ downSwap) ∘ exchangePairs) ∘ reversePairs := by
    funext i; fin_cases i <;> rfl
  rw [Tx,e,T_reverse,T_exchange]
  rfl

private def charge (f : Configuration 4 → ℝ) (i j : Fin 4) :=
  ∫ x, f x / ‖x i-x j‖

private theorem charge_move (f : Configuration 4 → ℝ) (p : Perm)
    (h : ∀ x, f (x ∘ p) = f x) (i j : Fin 4) : charge f i j = charge f (p i) (p j) := by
  rw [charge, ← integral_reindex p.symm]
  simp only [Equiv.symm_symm, h, Function.comp_apply, charge]

private theorem charge_flip (f : Configuration 4 → ℝ) (i j : Fin 4) :
    charge f i j = charge f j i := by
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [norm_sub_rev (x i) (x j)])

private def density (x : Configuration 4) := T x * T x
private def cyclicDensity (x : Configuration 4) := T x * Tx x

private def price (f : Configuration 4 → ℝ) :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then charge f i j else 0

private theorem price_six (f : Configuration 4 → ℝ) :
    price f = charge f 0 1 + charge f 0 2 + charge f 0 3 + charge f 1 2 +
      charge f 1 3 + charge f 2 3 := by
  norm_num [price,Fin.sum_univ_succ]
  ring

private theorem price_direct : price density = 2 * charge density 0 1 + 4 * charge density 0 2 := by
  have h₁ := charge_move density exchangePairs (by simp [density,T_exchange]) 0 1
  have h₂ := charge_move density (Equiv.swap 2 3) (by simp [density,T_second]) 0 2
  have h₃ := charge_move density (Equiv.swap 0 1) (by simp [density,T_first]) 0 2
  have h₄ := charge_move density reversePairs (by simp [density,T_reverse]) 0 2
  change charge density 0 1 = charge density 2 3 at h₁
  change charge density 0 2 = charge density 0 3 at h₂
  change charge density 0 2 = charge density 1 2 at h₃
  change charge density 0 2 = charge density 1 3 at h₄
  rw [price_six,← h₁,← h₂,← h₃,← h₄]
  ring

private theorem price_cycle :
    price cyclicDensity = 4 * charge cyclicDensity 0 1 + 2 * charge cyclicDensity 0 2 := by
  have hd (x : Configuration 4) : cyclicDensity (x ∘ downSwap) = cyclicDensity x := by
    have e : (x ∘ downSwap) ∘ downSwap = x := by funext i; simp [downSwap]
    simp only [cyclicDensity,Tx,e,mul_comm]
  have h₁ := charge_move cyclicDensity exchangePairs
    (by simp [cyclicDensity,T_exchange,Tx_exchange]) 0 1
  have h₂ := charge_move cyclicDensity downSwap hd 0 1
  have h₃ := charge_move cyclicDensity downSwap hd 2 3
  have h₄ := charge_move cyclicDensity reversePairs
    (by simp [cyclicDensity,T_reverse,Tx_reverse]) 0 2
  change charge cyclicDensity 0 1 = charge cyclicDensity 2 3 at h₁
  change charge cyclicDensity 0 1 = charge cyclicDensity 0 3 at h₂
  change charge cyclicDensity 2 3 = charge cyclicDensity 2 1 at h₃
  change charge cyclicDensity 0 2 = charge cyclicDensity 1 3 at h₄
  rw [price_six,charge_flip cyclicDensity 1 2,← h₃,← h₁,← h₂,← h₄]
  ring

private theorem spatial_T : Spatial T := pairProduct_spatial X Y
private theorem spatial_Tx : Spatial Tx := spatial_T.reindex downSwap

private def repulsionSector :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
    ∫ x, ⟪(unexchanged X Y).value spins x,liAnion.value spins x⟫_ℝ / ‖x i - x j‖ else 0

private theorem amplitudes_inner (x : Configuration 4) :
    ⟪(unexchanged X Y).value spins x,liAnion.value spins x⟫_ℝ = T x * (T x - Tx x) := by
  have e (z : ℝ) : (z : ℂ) = z • (1 : ℂ) := by simp
  rw [unexchanged_value, liAnion, trial_value, e, e (amplitude X Y x), real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
  rfl

private theorem repulsion_price : repulsionSector = price density - price cyclicDensity := by
  simp only [repulsionSector,price,← Finset.sum_sub_distrib,amplitudes_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    simp only [charge,density,cyclicDensity,mul_sub,sub_div]
    exact integral_sub (spatial_T.pair_int spatial_T h.ne)
      (spatial_T.pair_int spatial_Tx h.ne)
  · simp

private def termCharge (A B C E : Blocks) (p : Perm) (i j : Fin 4) :=
  charge (fun x => productTerm A B x * productTerm C E (x ∘ p)) i j

private theorem charge_expand (p : Perm) (i j : Fin 4) (hne : i ≠ j) :
    charge (fun x => T x * T (x ∘ p)) i j =
      termCharge X Y X Y p i j + termCharge X Y Y X p i j +
      termCharge Y X X Y p i j + termCharge Y X Y X p i j := by
  have hi (A B C E : Blocks) := (term_spatial A B).pair_int ((term_spatial C E).reindex p) hne
  have he (x : Configuration 4) : T x = productTerm X Y x + productTerm Y X x := rfl
  unfold termCharge charge
  simp_rw [he]
  rw [← integral_add (hi X Y X Y) (hi X Y Y X),
    ← integral_add ((hi X Y X Y).fun_add (hi X Y Y X)) (hi Y X X Y),
    ← integral_add (((hi X Y X Y).fun_add (hi X Y Y X)).fun_add (hi Y X X Y)) (hi Y X Y X)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

private def pieceRepulsion (A B C E : Blocks) :=
  2 * termCharge A B C E 1 0 1 + 4 * termCharge A B C E 1 0 2 -
    4 * termCharge A B C E downSwap 0 1 - 2 * termCharge A B C E downSwap 0 2

private theorem repulsion_expand :
    repulsionSector = pieceRepulsion X Y X Y + pieceRepulsion X Y Y X +
      pieceRepulsion Y X X Y + pieceRepulsion Y X Y X := by
  have h (i j : Fin 4) (hne : i ≠ j) :
      charge density i j = termCharge X Y X Y 1 i j + termCharge X Y Y X 1 i j +
        termCharge Y X X Y 1 i j + termCharge Y X Y X 1 i j := charge_expand 1 i j hne
  rw [repulsion_price,price_direct,price_cycle,h 0 1 (by decide),h 0 2 (by decide)]
  unfold cyclicDensity Tx
  rw [charge_expand downSwap 0 1 (by decide),charge_expand downSwap 0 2 (by decide)]
  unfold pieceRepulsion
  ring

private def small (A : Blocks) := A = X ∨ A = Y

private theorem small.symm {A : Blocks} (ha : small A) : SymmetricPairs A := by
  rcases ha with rfl|rfl
  · exact symmetric_X
  · exact symmetric_Y

private theorem repulsion_piece {A B C E : Blocks} (ha : small A) (hb : small B)
    (hc : small C) (he : small E) (h : PieceChecks A B C E) :
    pieceRepulsion A B C E =
      (4 * Real.pi / D)^4 * (((piece A B C E).within : ℝ) + ((piece A B C E).between : ℝ)) := by
  have h₁ := fee_direct (A := A) (C := C) (mergeBase B E hb he).1
  have h₂ := direct_across (mergeBase A C ha hc).1 (mergeBase B E hb he).1
  have h₃ := exchange_inside (A := A) he.symm (mergeBase C B hc hb).1 h.2.2.2.2.1
  have h₄ := exchange_across (mergeBase A E ha he).1 (mergeBase C B hc hb).1
  unfold pieceRepulsion termCharge charge
  simp only [Equiv.Perm.coe_one, Function.comp_id]
  rw [h₁,h₂,h₃,h₄, (mergeBase B E hb he).2,within_scaled h.1,
    within_scaled h.2.1,within_scaled h.2.2.1,between_scaled h.2.2.2.1]
  simp only [piece,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  have := D_pos
  field_simp
  ring

private theorem total_expand (f : Parts → ℤ) :
    total f = f (piece X Y X Y) + f (piece X Y Y X) + f (piece Y X X Y) + f (piece Y X Y X) := by
  have he (a b c d : Parts) : ([a,b,c,d].map f).foldl Int.add 0 =
      f a + f b + f c + f d := by
    change 0 + f a + f b + f c + f d = _
    rw [zero_add]
  exact he _ _ _ _

private theorem repulsion_eval
    (h : PieceChecks X Y X Y ∧ PieceChecks X Y Y X ∧ PieceChecks Y X X Y ∧ PieceChecks Y X Y X) :
    repulsionSector = (4 * Real.pi / D)^4 * ((within : ℝ) + (between : ℝ)) := by
  have hx : small X := Or.inl rfl
  have hy : small Y := Or.inr rfl
  rw [repulsion_expand, repulsion_piece hx hy hx hy h.1,repulsion_piece hx hy hy hx h.2.1,
    repulsion_piece hy hx hx hy h.2.2.1,repulsion_piece hy hx hy hx h.2.2.2,
    within,between,total_expand,total_expand]
  simp only [Int.cast_add]
  ring

private def localEnergy {n : ℕ} (F G : FormVector n) (s : Spins n) (i : Fin n) :=
  (1/2:ℝ) * (∑ a : Fin 3, ∫ x, ⟪F.gradient s i a x,G.gradient s i a x⟫_ℝ) -
    3 * (∫ x, ⟪F.value s x,G.value s x⟫_ℝ / ‖x i‖)

private theorem real_inner_cast (x y : ℝ) : ⟪(x:ℂ),(y:ℂ)⟫_ℝ = x*y := by
  have e (z : ℝ) : (z : ℂ) = z • (1 : ℂ) := by simp
  rw [e, e y,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_one,one_pow,mul_one]

private theorem grad_int {n : ℕ} {F G : FormVector n} (hf : SobolevVector F)
    (hg : SobolevVector G) (s : Spins n) (i : Fin n) (a : Fin 3) :
    Integrable (fun x => ⟪F.gradient s i a x,G.gradient s i a x⟫_ℝ) := by
  have hf' := hf.2.1 s i a
  have hg' := hg.2.1 s i a
  exact (hf'.norm.integrable_mul hg'.norm).mono'
    (hf'.aestronglyMeasurable.inner hg'.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm _ _)

private theorem nuc_int {n : ℕ} {F G : FormVector n} (hf : SobolevVector F)
    (hg : SobolevVector G) (s : Spins n) (i : Fin n) :
    Integrable (fun x => ⟪F.value s x,G.value s x⟫_ℝ / ‖x i‖) := by
  have h := (hf.nuclear_integrable s i).add (hg.nuclear_integrable s i)
  have hm : AEStronglyMeasurable (fun x => ⟪F.value s x,G.value s x⟫_ℝ / ‖x i‖) volume :=
    (((hf.1 s).aestronglyMeasurable.inner
      (hg.1 s).aestronglyMeasurable).aemeasurable.div
      ((measurable_pi_apply i).norm.aemeasurable)).aestronglyMeasurable
  refine h.mono' hm (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply,norm_div,norm_norm,← add_div]
  exact div_le_div_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (by nlinarith [sq_nonneg (‖F.value s x‖ - ‖G.value s x‖)])) (norm_nonneg _)

private theorem local_flip {n : ℕ} (F G : FormVector n) (s : Spins n) (i : Fin n) :
    localEnergy F G s i = localEnergy G F s i := by
  simp only [localEnergy,real_inner_comm]

private theorem local_sum {n : ℕ} {ι : Type} [Fintype ι]
    {F : ι → FormVector n} {G : FormVector n} (hf : ∀ k, SobolevVector (F k))
    (hg : SobolevVector G) (s : Spins n) (i : Fin n) :
    localEnergy (sumForm F) G s i = ∑ k, localEnergy (F k) G s i := by
  have he (a : Fin 3) := integral_finsetSum Finset.univ (fun k _ => grad_int (hf k) hg s i a)
  simp only [localEnergy, sumForm, sum_inner, Finset.sum_div, he,
    integral_finsetSum Finset.univ (fun k _ => nuc_int (hf k) hg s i), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem local_scale {n : ℕ} (F G : FormVector n) (c : ℝ) (s : Spins n) (i : Fin n) :
    localEnergy (scaleForm c F) G s i = c * localEnergy F G s i := by
  simp only [localEnergy,scaleForm,← Complex.real_smul,real_inner_smul_left,
    mul_div_assoc,integral_const_mul,← Finset.mul_sum]
  ring

private theorem local_congr {n : ℕ} {F G : FormVector n} (hf : SobolevVector F)
    (hg : SobolevVector G) {s t : Spins n} (e : ∀ x, F.value s x = G.value t x)
    {F' G' : FormVector n} (hf' : SobolevVector F') (hg' : SobolevVector G')
    (e' : ∀ x, F'.value s x = G'.value t x) (i : Fin n) :
    localEnergy F F' s i = localEnergy G G' t i := by
  simp only [localEnergy,e,e']
  congr 2
  refine Finset.sum_congr rfl fun a _ => integral_congr_ae ?_
  have h := ((hf.2.2 s i a).congr_ae (Eventually.of_forall e) EventuallyEq.rfl).unique
    (hg.2.2 t i a) (hf.2.1 s i a) (hg.2.1 t i a)
  have h' := ((hf'.2.2 s i a).congr_ae (Eventually.of_forall e') EventuallyEq.rfl).unique
    (hg'.2.2 t i a) (hf'.2.1 s i a) (hg'.2.1 t i a)
  filter_upwards [h,h'] with x hx hx'
  rw [hx,hx']

private theorem local_move (F G : FormVector 4) (p : Perm) (s : Spins 4) (i : Fin 4) :
    localEnergy (reindexForm p F) (reindexForm p G) s i = localEnergy F G (s ∘ p.symm) (p i) := by
  have h (a : Fin 3) := integral_reindex p (fun x =>
    ⟪F.gradient (s ∘ p.symm) (p i) a x,G.gradient (s ∘ p.symm) (p i) a x⟫_ℝ)
  have hn := integral_reindex p (fun x =>
    ⟪F.value (s ∘ p.symm) x,G.value (s ∘ p.symm) x⟫_ℝ / ‖x (p i)‖)
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hn
  simp only [localEnergy,reindexForm,h,hn]

private theorem local_invariant (p : Perm) (ht : ∀ x, T (x ∘ p.symm) = T x)
    (ha : ∀ x, Tx (x ∘ p.symm) = Tx x) :
    localEnergy (unexchanged X Y) liAnion spins 0 =
      localEnergy (unexchanged X Y) liAnion spins (p 0) := by
  have hf : SobolevVector (unexchanged X Y) := spatial_T.choose_spec.1
  have hg := trial_vector X Y
  have hs : (spins ∘ p) ∘ p.symm = spins := by funext i; simp
  have h := local_congr (hf.reindex p) hf (s := spins ∘ p) (t := spins)
    (fun x => by simp only [reindexForm,unexchanged_value]; exact congrArg Complex.ofReal (ht x))
    (hg.reindex p) hg (fun x => by
      simp only [reindexForm,hs,trial_value,amplitude]
      change ((T (x ∘ p.symm) - Tx (x ∘ p.symm) : ℝ) : ℂ) = _
      rw [ht,ha]; rfl) 0
  rw [local_move,hs] at h
  exact h.symm

private theorem one_and_repulsion :
    sectorBilinear 3 (unexchanged X Y) liAnion spins =
      4 * localEnergy (unexchanged X Y) liAnion spins 0 + repulsionSector := by
  let L := localEnergy (unexchanged X Y) liAnion spins
  have h₁ : L 0 = L 1 := by
    have h : reversePairs.symm = reversePairs := by apply Equiv.ext; intro i; fin_cases i <;> rfl
    exact local_invariant reversePairs (h.symm ▸ T_reverse) (h.symm ▸ Tx_reverse)
  have h₂ : L 0 = L 2 := by
    have h : exchangePairs.symm = exchangePairs := by apply Equiv.ext; intro i; fin_cases i <;> rfl
    exact local_invariant exchangePairs (h.symm ▸ T_exchange) (h.symm ▸ Tx_exchange)
  have h₃ : L 0 = L 3 := by
    let p : Perm := reversePairs * exchangePairs
    have h : p.symm = p := by apply Equiv.ext; intro i; fin_cases i <;> rfl
    exact local_invariant p
      (fun x => by rw [h]; exact (T_exchange (x ∘ reversePairs)).trans (T_reverse x))
      (fun x => by rw [h]; exact (Tx_exchange (x ∘ reversePairs)).trans (Tx_reverse x))
  have he : ∑ i, L i = 4*L 0 := by
    rw [Fin.sum_univ_four,← h₁,← h₂,← h₃]
    ring
  change _ = 4 * L 0 + _
  rw [← he]
  simp only [L,localEnergy,sectorBilinear,repulsionSector,Finset.sum_sub_distrib,
    ← Finset.mul_sum]

private def s0 : Spins 1 := ![0]
private def s3 : Spins 3 := ![1,0,1]

private theorem slice_int {f : Configuration 4 → ℝ} (h : Integrable f) :
    Integrable (fun y : Configuration 3 => ∫ x : Configuration 1, f (joinLists x y)) ∧
    (∫ z, f z) = ∫ y : Configuration 3, ∫ x : Configuration 1, f (joinLists x y) := by
  have hp := configurationJoin_preserving 1 3
  have hi := (hp.integrable_comp_emb (configurationJoin 1 3).toHomeomorph.measurableEmbedding).mpr h
  rw [← hp.integral_comp (configurationJoin 1 3).toHomeomorph.measurableEmbedding f]
  rw [Measure.volume_eq_prod] at hi ⊢
  have e (p : Configuration 1 × Configuration 3) : configurationJoin 1 3 p =
      joinLists p.1 p.2 := configurationJoin_apply _ _
  simp only [Function.comp_def, e] at hi
  simp_rw [e]
  exact ⟨hi.integral_prod_right,integral_prod_symm _ hi⟩

private theorem local_slices {F G : FormVector 4} (hf : SobolevVector F) (hg : SobolevVector G) :
    Integrable (fun y : Configuration 3 =>
      localEnergy (coreSlice F s3 y) (coreSlice G s3 y) s0 0) ∧
    localEnergy F G spins 0 = ∫ y : Configuration 3,
      localEnergy (coreSlice F s3 y) (coreSlice G s3 y) s0 0 := by
  have hs : joinLists s0 s3 = spins := by funext i; fin_cases i <;> rfl
  have he : finSumFinEquiv (m := 1) (n := 3) (Sum.inl 0) = 0 := rfl
  have hj (x : Configuration 1) (y : Configuration 3) : joinLists x y 0 = x 0 := rfl
  have hkin := fun a => slice_int (grad_int hf hg spins 0 a)
  have hn := slice_int (nuc_int hf hg spins 0)
  simp only [hj] at hn
  simp only [localEnergy,coreSlice,hs,he]
  have hk := integrable_finsetSum Finset.univ (fun a _ => (hkin a).1)
  refine ⟨(hk.const_mul _).sub (hn.1.const_mul _),?_⟩
  rw [integral_sub (hk.const_mul _) (hn.1.const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun a _ => (hkin a).1), hn.2]
  simp_rw [fun a => (hkin a).2]

private theorem local_sum_right {n : ℕ} {ι : Type} [Fintype ι]
    {F : FormVector n} {G : ι → FormVector n} (hf : SobolevVector F)
    (hg : ∀ k, SobolevVector (G k)) (s : Spins n) (i : Fin n) :
    localEnergy F (sumForm G) s i = ∑ k, localEnergy F (G k) s i := by
  rw [local_flip,local_sum hg hf]
  exact Finset.sum_congr rfl fun k _ => local_flip _ _ _ _

private theorem local_scale_right {n : ℕ} (F G : FormVector n) (c : ℝ)
    (s : Spins n) (i : Fin n) :
    localEnergy F (scaleForm c G) s i = c * localEnergy F G s i := by
  rw [local_flip,local_scale,local_flip G F]

private theorem one_coord (f : Space → ℝ) :
    (∫ x : Configuration 1, f (x 0)) = ∫ x : Space, f x :=
  (volume_preserving_piUnique (fun _ : Fin 1 => Space)).integral_comp' f

private def atom (l : Fin 3) (i : Index l) (v : Space) := Slater.single (factorOrbital l i v)

private theorem atom_sobolev (l : Fin 3) (i : Index l) {v : Space} (hv : ‖v‖ = 1) :
    SobolevVector (atom l i v) := (factor_regular l i hv).single_sobolev

private theorem local_atom (l m : Fin 3) (i : Index l) (j : Index m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    localEnergy (atom l i v) (atom m j w) s0 0 =
      (∫ x, kineticPair l m i j v w x) / 2 -
        3 * (∫ x, factor l i v x * factor m j w x / ‖x‖) := by
  have he (a : Fin 3) (x : Configuration 1) :
      ⟪(atom l i v).gradient s0 0 a x,(atom m j w).gradient s0 0 a x⟫_ℝ =
        (factorOrbital l i v).df a (x 0) * (factorOrbital m j w).df a (x 0) := real_inner_cast _ _
  unfold localEnergy
  rw [← integral_finsetSum _ (fun a _ => grad_int (atom_sobolev l i hv)
    (atom_sobolev m j hw) s0 0 a)]
  simp_rw [he]
  have e (x : Configuration 1) :
      ⟪(atom l i v).value s0 x,(atom m j w).value s0 x⟫_ℝ =
        factor l i v (x 0) * factor m j w (x 0) := by
    rw [← factor_value _ _ hv,← factor_value _ _ hw]
    exact real_inner_cast _ _
  simp_rw [e]
  change 1/2 * (∫ x : Configuration 1, kineticPair l m i j v w (x 0)) - _ = _
  rw [one_coord (kineticPair l m i j v w),one_coord (fun x => factor l i v x * factor m j w x / ‖x‖)]
  ring

private theorem local_atom_ne {l m : Fin 3} (i : Index l) (j : Index m) (h : l ≠ m)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    localEnergy (atom l i v) (atom m j w) s0 0 = 0 := by
  rw [local_atom _ _ _ _ hv hw, kineticPair_integral _ _ _ _ hv hw,
    nuclearPair_integral _ _ _ _ hv hw]
  simp [angularGram,h]

private theorem local_atom_same (l : Fin 3) (i j : Index l)
    {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    localEnergy (atom l i v) (atom l j w) s0 0 =
      4 * Real.pi * (1 / (2*(l.val:ℝ)+1) * legendre l.val ⟪v,w⟫_ℝ) *
        ((entry H l i j : ℝ) / D) := by
  rw [local_atom _ _ _ _ hv hw, one_body_integral _ _ _ hv hw]
  simp only [angularGram,ite_true]

private def orbitalSum (A : Blocks) (x : Space) : FormVector 1 :=
  sumForm fun l : Fin 3 => sumForm fun i : Index l => sumForm fun j : Index l =>
    scaleForm (coeff A l i j x) (atom l j (hpsUnit x))

private theorem orbitalSum_sobolev (A : Blocks) {x : Space} (hx : x ≠ 0) :
    SobolevVector (orbitalSum A x) :=
  SobolevVector.sum fun l => SobolevVector.sum fun _ => SobolevVector.sum fun j =>
    (atom_sobolev l j (hpsUnit_norm hx)).scale _

private theorem orbitalSum_value (A : Blocks) {x : Space} (hx : x ≠ 0)
    (u : Configuration 1) : (orbitalSum A x).value s0 u = ↑(pairFn A x (u 0)) := by
  simp only [orbitalSum,sumForm,scaleForm,atom,Slater.single,factor_value _ _ (hpsUnit_norm hx),
    coeff,pairFn,geminal,basisPair_factor,Complex.ofReal_sum,Complex.ofReal_mul,mul_assoc]

def MergeH (A B R : Blocks) : Prop :=
  ∀ (l : Fin 3) (i j : Index l), entry R l i j =
    ∑ k : Index l, ∑ t : Index l, entry A l i k * entry H l k t * entry B l j t

private theorem orbital_atom (B : Blocks) (l : Fin 3) (k : Index l)
    {x z : Space} (hx : x ≠ 0) (hz : z ≠ 0) :
    localEnergy (atom l k (hpsUnit x)) (orbitalSum B z) s0 0 =
      ∑ j : Index l, ∑ t : Index l,
        coeff B l j t z * (4 * Real.pi * (1 / (2*(l.val:ℝ)+1) *
          legendre l.val ⟪hpsUnit x,hpsUnit z⟫_ℝ) * ((entry H l k t : ℝ) / D)) := by
  have hv := hpsUnit_norm hx
  have hw := hpsUnit_norm hz
  have ha := atom_sobolev l k hv
  have hb (m : Fin 3) (j t : Index m) :=
    (atom_sobolev m t hw).scale (coeff B m j t z)
  have hs (m : Fin 3) (j : Index m) := SobolevVector.sum (hb m j)
  have hs' (m : Fin 3) := SobolevVector.sum (hs m)
  rw [orbitalSum,local_sum_right ha hs']
  simp_rw [fun m => local_sum_right ha (hs m) s0 0, fun m j => local_sum_right ha (hb m j) s0 0,
    local_scale_right]
  rw [Finset.sum_eq_single l]
  · simp_rw [fun t => local_atom_same l k t hv hw]
  · intro m _ hne
    simp only [fun t => local_atom_ne k t hne.symm hv hw,mul_zero,Finset.sum_const_zero]
  · simp

theorem orbital_contraction {A B R : Blocks} (h : MergeH A B R) {x z : Space}
    (hx : x ≠ 0) (hz : z ≠ 0) :
    localEnergy (orbitalSum A x) (orbitalSum B z) s0 0 = 4 * Real.pi / D * pairFn R x z := by
  have hg := orbitalSum_sobolev B hz
  have ha (l : Fin 3) (i k : Index l) :=
    (atom_sobolev l k (hpsUnit_norm hx)).scale (coeff A l i k x)
  have hs (l : Fin 3) (i : Index l) := SobolevVector.sum (ha l i)
  have hs' (l : Fin 3) := SobolevVector.sum (hs l)
  rw [orbitalSum,local_sum hs' hg]
  simp_rw [fun l => local_sum (hs l) hg s0 0,fun l i => local_sum (ha l i) hg s0 0,
    local_scale,fun l k => orbital_atom B l k hx hz]
  rw [pairFn_expand R]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coeff
  rw [h l i j]
  simp only [Int.cast_sum,Int.cast_mul,factor,zonal,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  have hw : 0 < 2 * (l.val:ℝ)+1 := by positivity
  have hd := D_pos
  field_simp

private def sectorTerm (A B : Blocks) := (term_spatial A B).choose

private theorem sectorTerm_sobolev (A B : Blocks) : SobolevVector (sectorTerm A B) :=
  (term_spatial A B).choose_spec.1

private theorem sectorTerm_value (A B : Blocks) (s : Spins 4) (x : Configuration 4) :
    (sectorTerm A B).value s x = ↑(productTerm A B x) :=
  (term_spatial A B).choose_spec.2 s x

private theorem three_ne :
    ∀ᵐ p : Configuration 3, p 0 ≠ 0 ∧ p 2 ≠ 0 := by
  have h (i : Fin 3) : ∀ᵐ p : Configuration 3, p i ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure Space)) i).ae (Measure.ae_ne volume 0)
  exact (h 0).and (h 2)

private theorem slice_term_value {A B : Blocks} (ha : SymmetricPairs A)
    {p : Configuration 3} (hp : p 0 ≠ 0) (x : Configuration 1) :
    (coreSlice (sectorTerm A B) s3 p).value s0 x =
      (scaleForm (pairFn B (p 1) (p 2)) (orbitalSum A (p 0))).value s0 x := by
  simp only [coreSlice,sectorTerm_value,scaleForm,orbitalSum_value A hp]
  change ((pairFn A (x 0) (p 0) * pairFn B (p 1) (p 2) : ℝ) : ℂ) = _
  rw [pairFn_symm ha, mul_comm, Complex.ofReal_mul]

private theorem slice_swap_value {C E : Blocks} (hc : SymmetricPairs C)
    {p : Configuration 3} (hp : p 2 ≠ 0) (x : Configuration 1) :
    (coreSlice (reindexForm downSwap (sectorTerm C E)) s3 p).value s0 x =
      (scaleForm (pairFn E (p 1) (p 0)) (orbitalSum C (p 2))).value s0 x := by
  simp only [coreSlice,reindexForm,sectorTerm_value,scaleForm,orbitalSum_value C hp]
  change ((pairFn C (x 0) (p 2) * pairFn E (p 1) (p 0) : ℝ) : ℂ) = _
  rw [pairFn_symm hc, mul_comm, Complex.ofReal_mul]

private theorem three_split {f : Configuration 3 → ℝ} (h : Integrable f) :
    (∫ x, f x) = ∫ p : Configuration 2, ∫ z : Space, f ![p 0,z,p 1] := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hp := (configurationReindex_preserving e).comp (configurationJoin_preserving 2 1)
  have hi := (hp.integrable_comp_emb ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 1).toHomeomorph.measurableEmbedding)).mpr h
  rw [← hp.integral_comp ((configurationReindex e).toHomeomorph.measurableEmbedding.comp
    (configurationJoin 2 1).toHomeomorph.measurableEmbedding) f]
  rw [Measure.volume_eq_prod] at hi ⊢
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← one_coord (fun z => f ![p 0,z,p 1])]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg f (show configurationReindex e (configurationJoin 2 1 (p,q)) =
    ![p 0,q 0,p 1] by funext i; fin_cases i <;> rfl)

private theorem direct_three {B E R Q : Blocks} (hq : Merge B E Q) :
    (∫ y : Configuration 3, pairFn R (y 0) (y 0) * (pairFn B (y 1) (y 2) * pairFn E (y 1) (y 2))) =
      (4 * Real.pi/D * (traceSum R S : ℝ)) *
      ((4 * Real.pi/D)^2 * (traceSum Q S : ℝ)) := by
  rw [← (configurationJoin_preserving 1 2).integral_comp
    (configurationJoin 1 2).toHomeomorph.measurableEmbedding,Measure.volume_eq_prod]
  have h (p : Configuration 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  change (∫ p : Configuration 1 × Configuration 2, pairFn R (p.1 0) (p.1 0) *
    (geminal B ![p.2 0,p.2 1] * geminal E ![p.2 0,p.2 1]) ∂volume.prod volume) = _
  simp_rw [h]
  rw [integral_prod_mul (fun x : Configuration 1 => pairFn R (x 0) (x 0))
    (fun y => geminal B y * geminal E y),one_coord (fun x => pairFn R x x),diagonal,
    pair_product_integral hq]

private theorem local_direct {A B C E R Q : Blocks}
    (ha : SymmetricPairs A) (hc : SymmetricPairs C)
    (hr : MergeH A C R) (hq : Merge B E Q) :
    localEnergy (sectorTerm A B) (sectorTerm C E) spins 0 =
      (4 * Real.pi/D)^4 * (traceSum R S : ℝ) * (traceSum Q S : ℝ) := by
  have hf := sectorTerm_sobolev A B
  have hg := sectorTerm_sobolev C E
  have e := (local_slices hf hg).2
  rw [e]
  have eq : (∫ y : Configuration 3, localEnergy (coreSlice (sectorTerm A B) s3 y)
      (coreSlice (sectorTerm C E) s3 y) s0 0) = (4*Real.pi/D) *
        ∫ y : Configuration 3, pairFn R (y 0) (y 0) * (pairFn B (y 1) (y 2) * pairFn E (y 1) (y 2)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [three_ne,hf.ae_coreSlice s3,hg.ae_coreSlice s3] with y hy hF hG
    rw [local_congr hF ((orbitalSum_sobolev A hy.1).scale _) (slice_term_value ha hy.1)
      hG ((orbitalSum_sobolev C hy.1).scale _) (slice_term_value hc hy.1) 0,
      local_scale,local_scale_right,orbital_contraction hr hy.1 hy.1]
    ring
  rw [eq,direct_three hq]
  ring

private theorem local_exchange {A B C E R Q P : Blocks}
    (ha : SymmetricPairs A) (hb : SymmetricPairs B) (hc : SymmetricPairs C)
    (he : SymmetricPairs E) (hr : MergeH A C R) (hq : Merge E B Q) (hp : Merge R Q P) :
    localEnergy (sectorTerm A B) (reindexForm downSwap (sectorTerm C E)) spins 0 =
      (4 * Real.pi/D)^4 * (traceSum P S : ℝ) := by
  have hf := sectorTerm_sobolev A B
  have hg := (sectorTerm_sobolev C E).reindex downSwap
  obtain ⟨hi,e⟩ := local_slices hf hg
  have eq : (fun y : Configuration 3 => localEnergy (coreSlice (sectorTerm A B) s3 y)
      (coreSlice (reindexForm downSwap (sectorTerm C E)) s3 y) s0 0) =ᵐ[volume]
      fun y => (4*Real.pi/D) * pairFn R (y 0) (y 2) *
        (pairFn E (y 0) (y 1) * pairFn B (y 2) (y 1)) := by
    filter_upwards [three_ne,hf.ae_coreSlice s3,hg.ae_coreSlice s3] with y hy hF hG
    rw [local_congr hF ((orbitalSum_sobolev A hy.1).scale _) (slice_term_value ha hy.1)
      hG ((orbitalSum_sobolev C hy.2).scale _) (slice_swap_value hc hy.2) 0,
      local_scale,local_scale_right,orbital_contraction hr hy.1 hy.2,
      pairFn_symm hb (y 1) (y 2),pairFn_symm he (y 1) (y 0)]
    ring
  rw [e,integral_congr_ae eq,three_split (hi.congr eq)]
  rw [show (4 * Real.pi / D)^4 = (4 * Real.pi / D)^2 * (4 * Real.pi / D)^2 by ring,
    mul_assoc,← pair_product_integral hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_two_ne] with p h
  change (∫ z : Space, 4*Real.pi/D * pairFn R (p 0) (p 1) *
    (pairFn E (p 0) z * pairFn B (p 1) z)) = _
  rw [integral_const_mul,contract_pair hq h.1 h.2]
  unfold pairFn
  rw [show ![p 0,p 1] = p by funext i; fin_cases i <;> rfl]
  ring

def sandH (A C : Blocks) := mm (mm A H) C

private def EnergyChecks (A B C E : Blocks) : Prop :=
  MergeH A C (sandH A C) ∧ traceSum (sandH A C) S = tr (sand A C) H ∧
  Merge (sandH A C) (sand E B) (sand (sandH A C) (sand B E)) ∧
  traceSum (sand (sandH A C) (sand B E)) S = tr (sand (sand A E) (sand B C)) H

private def singlePiece (A B C E : Blocks) :=
  4 * (localEnergy (sectorTerm A B) (sectorTerm C E) spins 0 -
    localEnergy (sectorTerm A B) (reindexForm downSwap (sectorTerm C E)) spins 0)

private theorem one_piece {A B C E : Blocks} (ha : small A) (hb : small B)
    (hc : small C) (he : small E) (h : EnergyChecks A B C E) :
    singlePiece A B C E = (4*Real.pi/D)^4 * ((piece A B C E).one : ℝ) := by
  rw [singlePiece,local_direct ha.symm hc.symm h.1 (mergeBase B E hb he).1,
    local_exchange ha.symm hb.symm hc.symm he.symm h.1 (mergeBase E B he hb).1 h.2.2.1,
    h.2.1, (mergeBase B E hb he).2,h.2.2.2]
  simp only [piece,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring

private def plus (F G : FormVector 4) := sumForm ![F,G]

private theorem plus_sobolev {F G : FormVector 4}
    (hf : SobolevVector F) (hg : SobolevVector G) : SobolevVector (plus F G) := by
  apply SobolevVector.sum
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem plus_value (F G : FormVector 4) (s : Spins 4) (x : Configuration 4) :
    (plus F G).value s x = F.value s x + G.value s x := by simp [plus,sumForm,Fin.sum_univ_two]

private theorem plus_local {F G H : FormVector 4} (hf : SobolevVector F) (hg : SobolevVector G)
    (hh : SobolevVector H) :
    localEnergy (plus F G) H spins 0 =
      localEnergy F H spins 0 + localEnergy G H spins 0 := by
  have h : ∀ i : Fin 2, SobolevVector (![F,G] i) := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  rw [plus,local_sum h hh,Fin.sum_univ_two]
  rfl

private theorem local_plus {F G H : FormVector 4} (hf : SobolevVector F) (hg : SobolevVector G)
    (hh : SobolevVector H) :
    localEnergy H (plus F G) spins 0 =
      localEnergy H F spins 0 + localEnergy H G spins 0 := by
  rw [local_flip,plus_local hf hg hh,local_flip F H,local_flip G H]

private theorem one_expand :
    4 * localEnergy (unexchanged X Y) liAnion spins 0 =
      singlePiece X Y X Y + singlePiece X Y Y X + singlePiece Y X X Y + singlePiece Y X Y X := by
  let F := sectorTerm X Y
  let G := sectorTerm Y X
  let U := reindexForm downSwap F
  let V := reindexForm downSwap G
  let A := plus F G
  let B := plus A (scaleForm (-1) (plus U V))
  have hf := sectorTerm_sobolev X Y
  have hg := sectorTerm_sobolev Y X
  have hu := hf.reindex downSwap
  have hv := hg.reindex downSwap
  have ha : SobolevVector A := plus_sobolev hf hg
  have hb : SobolevVector B := plus_sobolev ha ((plus_sobolev hu hv).scale _)
  have e (x : Configuration 4) : (unexchanged X Y).value spins x = A.value spins x := by
    simp only [A,plus_value,F,G,sectorTerm_value,unexchanged_value,pairProduct,Complex.ofReal_add]
    rfl
  have e' (x : Configuration 4) : liAnion.value spins x = B.value spins x := by
    simp only [liAnion,trial_value,amplitude,B,plus_value,scaleForm,← e,U,V,
      reindexForm,downSwap,Equiv.symm_swap,F,G,sectorTerm_value,unexchanged_value]
    change ((T x - Tx x : ℝ) : ℂ) = (T x : ℂ) + ((-1:ℝ) : ℂ) *
      ((productTerm X Y (x ∘ downSwap) : ℂ) + (productTerm Y X (x ∘ downSwap) : ℂ))
    have h : Tx x = productTerm X Y (x ∘ downSwap) + productTerm Y X (x ∘ downSwap) := rfl
    rw [h]
    push_cast
    ring
  rw [local_congr (F := unexchanged X Y) (F' := liAnion) spatial_T.choose_spec.1 ha e
    (trial_vector X Y) hb e' 0]
  unfold B
  rw [local_plus ha ((plus_sobolev hu hv).scale _) ha,local_scale_right]
  unfold A
  rw [plus_local hf hg ha,plus_local hf hg (plus_sobolev hu hv),
    local_plus hf hg hf,local_plus hf hg hg,local_plus hu hv hf,local_plus hu hv hg]
  unfold singlePiece
  ring

private theorem one_eval
    (h : EnergyChecks X Y X Y ∧ EnergyChecks X Y Y X ∧ EnergyChecks Y X X Y ∧ EnergyChecks Y X Y X) :
    4 * localEnergy (unexchanged X Y) liAnion spins 0 = (4 * Real.pi/D)^4 * (one : ℝ) := by
  have hx : small X := Or.inl rfl
  have hy : small Y := Or.inr rfl
  rw [one_expand,one_piece hx hy hx hy h.1,one_piece hx hy hy hx h.2.1,
    one_piece hy hx hx hy h.2.2.1,one_piece hy hx hy hx h.2.2.2,one,total_expand]
  simp only [Int.cast_add,mul_add]

private theorem numerator_of_checks
    (hp : PieceChecks X Y X Y ∧ PieceChecks X Y Y X ∧ PieceChecks Y X X Y ∧ PieceChecks Y X Y X)
    (he : EnergyChecks X Y X Y ∧ EnergyChecks X Y Y X ∧ EnergyChecks Y X X Y ∧ EnergyChecks Y X Y X) :
    sectorBilinear 3 (unexchanged X Y) liAnion spins =
      (4 * Real.pi)^4 * (numerator : ℝ) / (D : ℝ)^4 := by
  rw [one_and_repulsion,one_eval he,repulsion_eval hp,numerator]
  simp only [Int.cast_add,div_pow]
  ring

/- Each signed contraction is checked in nine angular blocks. The following
   integers are witnesses only. Each equality is computed from the orbitals,
   the angular coefficients and the two radial recurrences in the kernel. -/

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_X_X : WExact X X := by
  have h00 : evalBlock X X 0 0 =
      10967228891546935175669186960481151663015651002512144227002036851968574182189459530470890468127291583805804885136784949347572157963920192079916087661253623808000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X X 0 1 =
      -155211757971358706431511323948349697527974477612181999372600882736474282363150126026216617793603876814314540698207562439380559059070659645839029788230394314752000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X X 0 2 =
      -19706842653285847293077632742489724127670105225678721777434979485296124238549254134339453211150165748637975838353203797806058344232450048174455694764063850496000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X X 1 0 =
      -155211757971358706431511323948349697527974477612181999372600882736474282363150126026216617793603876814314540698207562439380559059070659645839029788230394314752000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X X 1 1 =
      21741352520070046860876910877094039043614025011104252647130457344503561200059643466178648816560976576810873473799103995932168328199662764545035706346185424896000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X X 1 2 =
      2130299784186360456261836524821011253309717847773863631099031881882640339429541820965212875124342310797280381296162278092709601960462826168347236805958959104000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X X 2 0 =
      -19706842653285847293077632742489724127670105225678721777434979485296124238549254134339453211150165748637975838353203797806058344232450048174455694764063850496000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X X 2 1 =
      2130299784186360456261836524821011253309717847773863631099031881882640339429541820965212875124342310797280381296162278092709601960462826168347236805958959104000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X X 2 2 =
      1177373119588081484616413154011968966540051961587811320981476437511054915856191350996254065442610983786493367898079232000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_X_XYY : WExact X (sand (sand X Y) Y) := by
  have h00 : evalBlock X (sand (sand X Y) Y) 0 0 =
      282494743207081412966683942749657501482763634320752773241669696952792780594617042642769378101197037652849239979488107312508963202078638469670922126591705533199899324512744457021005241166762607768350860638787053489204147444654043616143583330120881257159676290662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X (sand (sand X Y) Y) 0 1 =
      -268431772930537379340492828070671803883819708816008847503719682540986516168511067244928859927177172293274049237126916972757995398905221835056870335900329561507067119983384464235493732499818562832622918448930449730071426897222036586618574317045499694618212606935040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X (sand (sand X Y) Y) 0 2 =
      -449594950310600930284458891793117240340874214304469311250006850791580186580709890725711288718959469078064596098640722429188668577699622076459955267997641198681227094827155266958299618877838279022338723238414436375186860980935231450685092166713145819136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X (sand (sand X Y) Y) 1 0 =
      -3585267548176279250409454972899646005199642685350017004989885768328084929161108976086345126318324774160144390750520828437960126764864158918696827287883210533776193110299489110269346593603054127155681940309203158922226916933817866698121502884293987122255001498419200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X (sand (sand X Y) Y) 1 1 =
      44987386576822715824328251227061316796779023177457798819202020036570448286894127846236809717414884841633904130155378946326446401379238177514911373185117517013275922518247469661144151446566032143646071314694997216342727069706718127539894107668219315306879317442560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X (sand (sand X Y) Y) 1 2 =
      56306218429644209143602809089491507994170714696112020159221295682809839774788235125885749345941283466952309595427907020963587055845321628021558311465355899788919972753659603854528895251055317367204415062322156781301029717797648401536387180112237297664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X (sand (sand X Y) Y) 2 0 =
      -471041911449609493976289513282983433335303902642581911146184253115883201472668452766796217336998544313197470538203628710435456171884756979918591023550409997606833164674459764558026619278634521881493562315322158949918453192124899571223197509413756167214115428761600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X (sand (sand X Y) Y) 2 1 =
      4284847565854993415860786801180209978190045951082729430916144730473054574637488520097066654883906328343356104306694016011529488131866877912156741555882268467847350408191891408116091517104113445858771325127629767823844187274923584716711227907163004193569819852800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X (sand (sand X Y) Y) 2 2 =
      32514268139137733463282353759615387650801242149380879239748279171743759686890303344136709024959504091021856072668681284673857395820626804810323203085650800423568155597627807231371038948149186084626694388908967329792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_XY_XY : WExact (sand X Y) (sand X Y) := by
  have h00 : evalBlock (sand X Y) (sand X Y) 0 0 =
      83264472175178813871924795475020126526585712741028892039779713629352188636753356544233460602861351182353594263578144930251302568772480023134112910076583450221596337409870374832536441418681284729139888230657441873298022447112171848513914964052608074583861152972800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand X Y) (sand X Y) 0 1 =
      83654085985146576777657775628594262402692917971071881795936036151744570460083665256444664846398288536021933788986991668090570649826426967445691167905791055660032615891212540979630115809358422757296680696080725936251947988110812147412439801984079071464459190927360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand X Y) (sand X Y) 0 2 =
      -33710141298770698312083933848885709624496727902641336886682712981966423586212808392155248659764239397886793334102679853987502227634365631820648391228331078419540994308384836356068095640217588455319016737054063331208761975698219007381447300617319207439171584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand X Y) (sand X Y) 1 0 =
      83654085985146576777657775628594262402692917971071881795936036151744570460083665256444664846398288536021933788986991668090570649826426967445691167905791055660032615891212540979630115809358422757296680696080725936251947988110812147412439801984079071464459190927360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand X Y) (sand X Y) 1 1 =
      9237361912371104718426800070680958874046628564437652722292742013960104102612584972872866018902174047893437635467791091324177534165098473965640127992175451390069823753583994729410448341702379862872665843023832901170352994386912206659349097120580909182966824960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand X Y) (sand X Y) 1 2 =
      -1129913239507316681109873807787482710432485393817711155910659075810706452008736176222135066598348049271156422883606340459008253702364706941840683625620523608670596587255266899241151967573521690986370697947259429810936657915391109053310184772772562993152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand X Y) (sand X Y) 2 0 =
      -33710141298770698312083933848885709624496727902641336886682712981966423586212808392155248659764239397886793334102679853987502227634365631820648391228331078419540994308384836356068095640217588455319016737054063331208761975698219007381447300617319207439171584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand X Y) (sand X Y) 2 1 =
      -1129913239507316681109873807787482710432485393817711155910659075810706452008736176222135066598348049271156422883606340459008253702364706941840683625620523608670596587255266899241151967573521690986370697947259429810936657915391109053310184772772562993152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand X Y) (sand X Y) 2 2 =
      26363100016279340805437888590509287685399436578313981378436637220913060654070926885061058292573024315207250962320146396237734843279311773868527532723901572394869726148739619085486159810420982686550754114425575178240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkJ_XX_YY : JExact (sand X X) (sand Y Y) := by
  have h00 : evalDirectBlock (sand X X) (sand Y Y) 0 0 =
      359097271887263002155995499965802180434897682517635030984504099169886371125962084979122836996121969600302831995531541294349706739788345484917446180694212725075802844664115760560515844276355907199228807278802424352596565087976755671251628507052185647348333181665280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand X X) (sand Y Y) 0 1 =
      44755644421910753950302814663232932126090900497537240879811139605847735458426027996338508089772549083696030964728866505632589730979403883441085455087960747778229642744155211680839779972128359422570784283481652370758821316171208759242453295644586604522454741961146368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand X X) (sand Y Y) 0 2 =
      822695683761787770524914960242338120406405467412063102145103546409100282008400139946963233058471564286169345408658102136741493216334325695331832833940019606768672058340877177879771720646675111565599787162054362526922204182391531532442535158783431960342560768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand X X) (sand Y Y) 1 0 =
      640361916237774584898888971046742944460731948976070763588573595720575041056673954259560089523335301341572514304205752787182856480530339659740248747876713262832865668976036597558642275842701482801320072828822920829104521926671286043436207405294225223124624372400128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand X X) (sand Y Y) 1 1 =
      79798827120336932815297661935464256504641608931686626993739059107316933530489379394143439202513831758732875276947599334492529525388111490457234444804931695379208276076429112027936059018292664846216610196587240851115949587505605082929726914175294155390342962085888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand X X) (sand Y Y) 1 2 =
      1464430723972682649896517424862659869256224388885813502322431098660000585218611762388221655866991786081148473476355830026618248121332002773367722946685951183322097660519984054885000821169741701983347213080947993256718531664111009232116480349033701826363392000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand X X) (sand Y Y) 2 0 =
      33718145340094448469669577787437849517365809554342736386098942321930345635144844507042696910993238948427296447216767346280507440503374748439542811824758291776408014019571460099460162442654085142492772897159811697912451572362625775214985263133501498426196702003200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand X X) (sand Y Y) 2 1 =
      4201528703446317837739020087715852272626235117554549860670047516426673618530953884937146109600054502609901956050960667392866268390435934188548648501163582901516765462084638890220756836618411358523486252121302718184471500706520163483670985537772859689032640102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand X X) (sand Y Y) 2 2 =
      77029601121804805653355381725695195630840373126346189862670775304414685556461781594498579728353270796199082965850379755263848942517518039851929529861010203997181025485436562871694401713370445592967209326954120478720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_X_Y : WExact X Y := by
  have h00 : evalBlock X Y 0 0 =
      35754789137593563865312231263589962815616113323505177914702900280545751241044220317104269825939611151623162779244285284440190740572745192968469769208463360000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X Y 0 1 =
      -5085094313339069175310701242389128961756817457619043935080973490981352893626679693575589379867698724167789180045135321238180869425324975289375469745733212569600000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X Y 0 2 =
      131135006425023130992949057921571007754682514412301953004406286836732027122520531069275782502395133450360096167304084859706477888363009129550230315566366720000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X Y 1 0 =
      -826054549553175947451827059175967384942081087844304313607231693557149732227458896786179637045856790337175083444411627856644594050570817909483300149373435904000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X Y 1 1 =
      956173995590236634368977926264506055165868284584386490797395697728341131764529635418444359797510544975799796614963841167979942290624856614592619749730313830400000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X Y 1 2 =
      -17341847399810924199695793919278427110232816625992094116840892412790551577693038882795168815486925255277420262423558823144913946360329371014282240883425280000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X Y 2 0 =
      -146182185585649835030139921804718719821451747013739477543000966366439561872763018285000138120652056692270548990546945068518761759432317337349661826788360192000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X Y 2 1 =
      117721811860642010234288645503755857939282099718305922922007626076702541728756597635370340882077342688497654803238534721431595620139333516804555122273157120000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X Y 2 2 =
      -10260413077404174993234864924593482414724069246042072796693476811489099049360919438986014535317759218870970229771468800000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_X_YYX : WExact X (sand (sand Y Y) X) := by
  have h00 : evalBlock X (sand (sand Y Y) X) 0 0 =
      282494743207081412966683942749657501482763634320752773241669696952792780594617042642769378101197037652849239979488107312508963202078638469670922126591705533199899324512744457021005241166762607768350860638787053489204147444654043616143583330120881257159676290662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock X (sand (sand Y Y) X) 0 1 =
      -268431772930537379340492828070671803883819708816008847503719682540986516168511067244928859927177172293274049237126916972757995398905221835056870335900329561507067119983384464235493732499818562832622918448930449730071426897222036586618574317045499694618212606935040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock X (sand (sand Y Y) X) 0 2 =
      -449594950310600930284458891793117240340874214304469311250006850791580186580709890725711288718959469078064596098640722429188668577699622076459955267997641198681227094827155266958299618877838279022338723238414436375186860980935231450685092166713145819136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock X (sand (sand Y Y) X) 1 0 =
      -3585267548176279250409454972899646005199642685350017004989885768328084929161108976086345126318324774160144390750520828437960126764864158918696827287883210533776193110299489110269346593603054127155681940309203158922226916933817866698121502884293987122255001498419200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock X (sand (sand Y Y) X) 1 1 =
      44987386576822715824328251227061316796779023177457798819202020036570448286894127846236809717414884841633904130155378946326446401379238177514911373185117517013275922518247469661144151446566032143646071314694997216342727069706718127539894107668219315306879317442560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock X (sand (sand Y Y) X) 1 2 =
      56306218429644209143602809089491507994170714696112020159221295682809839774788235125885749345941283466952309595427907020963587055845321628021558311465355899788919972753659603854528895251055317367204415062322156781301029717797648401536387180112237297664000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock X (sand (sand Y Y) X) 2 0 =
      -471041911449609493976289513282983433335303902642581911146184253115883201472668452766796217336998544313197470538203628710435456171884756979918591023550409997606833164674459764558026619278634521881493562315322158949918453192124899571223197509413756167214115428761600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock X (sand (sand Y Y) X) 2 1 =
      4284847565854993415860786801180209978190045951082729430916144730473054574637488520097066654883906328343356104306694016011529488131866877912156741555882268467847350408191891408116091517104113445858771325127629767823844187274923584716711227907163004193569819852800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock X (sand (sand Y Y) X) 2 2 =
      32514268139137733463282353759615387650801242149380879239748279171743759686890303344136709024959504091021856072668681284673857395820626804810323203085650800423568155597627807231371038948149186084626694388908967329792000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_XX_YY : WExact (sand X X) (sand Y Y) := by
  have h00 : evalBlock (sand X X) (sand Y Y) 0 0 =
      252924701244569691017325638291647232121748956194676348667735929501362339384073093830606526906075663334462706147931710182131052899222883167944012867332327549615316165618598652897282989443685309284667238805108092426772017124823014462017812226161751179336482606284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand X X) (sand Y Y) 0 1 =
      11612394738822270512300360196419968730626800080633903507822901438987351354704077914747601026486878245997244279693379871296020153547222382629220262721725044209071892774991890525707262322561333559632851461941908564677647208272524167562602904424063095615806495396986880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand X X) (sand Y Y) 0 2 =
      166714689888555032196443250258409906230710627182303035779825427633175620714424657882959843634113051165735096165123432029641803233437674722370695414664333223563409729231837330817402308833561132519673660319610086367382621114909530029226705877740570389910650880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand X X) (sand Y Y) 1 0 =
      112848111522504320211264912032146907726564827340060914996012627395869607342872675358820161166850681700007527491752007026095339978783147654255659336761005004411909823961341415095041774163813137570822656065956141475720166083128883329168733957887884202959471881748480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand X X) (sand Y Y) 1 1 =
      38145413851423264726930815998978012075307194685158990210814139833019599461371419015570157116592153900258381367591229710524932285537313729883592626860736356442218751833275106136329537962797911890629197050601205157071235358037316317025030967692203300263894796206080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand X X) (sand Y Y) 1 2 =
      373447261776530903350587876512811718804814712996891650950125986156622844603032843492156269273418954317485174157736777973184825532351420316200521531112531079270752656163633253212859244997900520075178530668821463400090365819284412006348069555725428032798720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand X X) (sand Y Y) 2 0 =
      2848734113702938724347184075654621416786487737230321359939642332466942158310408114027370155206827815674495215293958132176761814571199487404804104848149971696276725381278666169257971416094839283598360204659579096143517130350998920941068513553650816011009523712000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand X X) (sand Y Y) 2 1 =
      622107377312135811274920065445881403731904124057985921260296026042179210358409450345897200855720644928672876470085787109878330924479018220977912786733387661745481794700191113887382793666614058905965485699400958255138289462206242339184077469899244427840323584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand X X) (sand Y Y) 2 2 =
      34372094990026575556430588363122526819697012508593539499890630966305749112299661700246600895585609232267019193381999506330679296997592070257018347030422388426658144855285451739684856232591145778003883863727954460672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkJ_XY_YX : JExact (sand X Y) (sand Y X) := by
  have h00 : evalDirectBlock (sand X Y) (sand Y X) 0 0 =
      35103057146514838252433870713462368402331023062039160208181107982920277305868999463745119661250212129500653238658276077948286047975635130983498351992161989717240766486964686039736442649244615045263014983220284077854959536752466003940307962136925091089434542080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand X Y) (sand Y X) 0 1 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand X Y) (sand Y X) 0 2 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand X Y) (sand Y X) 1 0 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand X Y) (sand Y X) 1 1 =
      27349297763531218280794195369330425583106544697476040143582894789195506507988146395752033416280503219424311742841295250208589375035482506769436294852897182461489942528931933019172480648602452757556993854141575318654206272922827578818076250590071879186251776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand X Y) (sand Y X) 1 2 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand X Y) (sand Y X) 2 0 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand X Y) (sand Y X) 2 1 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand X Y) (sand Y X) 2 2 =
      2220837524013632251799363762024681538507117291604475820788494521616930275543015821550232336217588124512913497578286621561988297630206920371240151907835735469655191354163713264322634417266943050187511246569634529280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_Y_X : WExact Y X := by
  have h00 : evalBlock Y X 0 0 =
      35754789137593563865312231263589962815616113323505177914702900280545751241044220317104269825939611151623162779244285284440190740572745192968469769208463360000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock Y X 0 1 =
      -826054549553175947451827059175967384942081087844304313607231693557149732227458896786179637045856790337175083444411627856644594050570817909483300149373435904000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock Y X 0 2 =
      -146182185585649835030139921804718719821451747013739477543000966366439561872763018285000138120652056692270548990546945068518761759432317337349661826788360192000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock Y X 1 0 =
      -5085094313339069175310701242389128961756817457619043935080973490981352893626679693575589379867698724167789180045135321238180869425324975289375469745733212569600000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock Y X 1 1 =
      956173995590236634368977926264506055165868284584386490797395697728341131764529635418444359797510544975799796614963841167979942290624856614592619749730313830400000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock Y X 1 2 =
      117721811860642010234288645503755857939282099718305922922007626076702541728756597635370340882077342688497654803238534721431595620139333516804555122273157120000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock Y X 2 0 =
      131135006425023130992949057921571007754682514412301953004406286836732027122520531069275782502395133450360096167304084859706477888363009129550230315566366720000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock Y X 2 1 =
      -17341847399810924199695793919278427110232816625992094116840892412790551577693038882795168815486925255277420262423558823144913946360329371014282240883425280000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock Y X 2 2 =
      -10260413077404174993234864924593482414724069246042072796693476811489099049360919438986014535317759218870970229771468800000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_Y_XXY : WExact Y (sand (sand X X) Y) := by
  have h00 : evalBlock Y (sand (sand X X) Y) 0 0 =
      83239756696208935718744795814814188248938169563960990813056724944427470177568121955839411860479501262143051554042001157592088110046224316357070264096944388054652976077152615966340862267622849398234818966156573507260555124523287827334325450063329722419851663769600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock Y (sand (sand X X) Y) 0 1 =
      -3887486964936303774164993167470339277053166544238300552797147994406759742695511046795156696277146008569583898766909750659712725148221654744709096185501846991788459397488141465457821858721811005683662707382993467045449935960110371898612287049223146563306352803840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock Y (sand (sand X X) Y) 0 2 =
      191311402689995877374522161892870806087152436805487858682056470345483873756681919019538677373582674631917015973506886064572590035627533467564108525431407895549039586488851279779988372219730006259256937061039929093632734765246828366835497899880159861800960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock Y (sand (sand X X) Y) 1 0 =
      -7446146017933234753391931583042645160903720938039150928775492577148380543970694964186324053725481140107920783869642708380422885996447440123907405762366537978433929025358115696156464407927735346229352843147697357605735630888158239975513221733058085038137773979074560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock Y (sand (sand X X) Y) 1 1 =
      9436376710432074875216242998502447018800571468573815097188062871580981113892899397098127543075917119464220697566246412565724029341894693953373937547571401296951689248767066552814692616240841975670319558408536329517821076261079485213672344030812719341731598827520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock Y (sand (sand X X) Y) 1 2 =
      -196683456954180804847843283267606029930561963574836205646606501913680398752004481348967365139366942437064108995406297454289477050238170341437554052687616983663399156845933856744576490772474518725294613826807131128749184821181358006913687524208400767385600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock Y (sand (sand X X) Y) 2 0 =
      -8955443783122220192200253945714522191352144683441330087075479744834816300445598087602384202879472844109340394588916501988404445480481802491041856621426828190347873504191719596933566091825893627291347259565523079893573193421933089023428051938440806156109611008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock Y (sand (sand X X) Y) 2 1 =
      -1634231811433140387534869848297589882872110724557820565125675738842666285898638254696906894680929628576866392504774765349512191065783086795072453572376268091072015592684756457266742396142500744464673203205800018406680086253504789253147392690819074237661184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock Y (sand (sand X X) Y) 2 2 =
      25247463908673432846229278551941427294708227462758762870339920311498256521605227604744967227743993977256878259332284867662325606551960817697551416466645552059306517365740894730636349479858582327367844875344749264896000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_YY_XX : WExact (sand Y Y) (sand X X) := by
  have h00 : evalBlock (sand Y Y) (sand X X) 0 0 =
      252924701244569691017325638291647232121748956194676348667735929501362339384073093830606526906075663334462706147931710182131052899222883167944012867332327549615316165618598652897282989443685309284667238805108092426772017124823014462017812226161751179336482606284800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand Y Y) (sand X X) 0 1 =
      112848111522504320211264912032146907726564827340060914996012627395869607342872675358820161166850681700007527491752007026095339978783147654255659336761005004411909823961341415095041774163813137570822656065956141475720166083128883329168733957887884202959471881748480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand Y Y) (sand X X) 0 2 =
      2848734113702938724347184075654621416786487737230321359939642332466942158310408114027370155206827815674495215293958132176761814571199487404804104848149971696276725381278666169257971416094839283598360204659579096143517130350998920941068513553650816011009523712000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand Y Y) (sand X X) 1 0 =
      11612394738822270512300360196419968730626800080633903507822901438987351354704077914747601026486878245997244279693379871296020153547222382629220262721725044209071892774991890525707262322561333559632851461941908564677647208272524167562602904424063095615806495396986880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand Y Y) (sand X X) 1 1 =
      38145413851423264726930815998978012075307194685158990210814139833019599461371419015570157116592153900258381367591229710524932285537313729883592626860736356442218751833275106136329537962797911890629197050601205157071235358037316317025030967692203300263894796206080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand Y Y) (sand X X) 1 2 =
      622107377312135811274920065445881403731904124057985921260296026042179210358409450345897200855720644928672876470085787109878330924479018220977912786733387661745481794700191113887382793666614058905965485699400958255138289462206242339184077469899244427840323584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand Y Y) (sand X X) 2 0 =
      166714689888555032196443250258409906230710627182303035779825427633175620714424657882959843634113051165735096165123432029641803233437674722370695414664333223563409729231837330817402308833561132519673660319610086367382621114909530029226705877740570389910650880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand Y Y) (sand X X) 2 1 =
      373447261776530903350587876512811718804814712996891650950125986156622844603032843492156269273418954317485174157736777973184825532351420316200521531112531079270752656163633253212859244997900520075178530668821463400090365819284412006348069555725428032798720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand Y Y) (sand X X) 2 2 =
      34372094990026575556430588363122526819697012508593539499890630966305749112299661700246600895585609232267019193381999506330679296997592070257018347030422388426658144855285451739684856232591145778003883863727954460672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkJ_YX_XY : JExact (sand Y X) (sand X Y) := by
  have h00 : evalDirectBlock (sand Y X) (sand X Y) 0 0 =
      35103057146514838252433870713462368402331023062039160208181107982920277305868999463745119661250212129500653238658276077948286047975635130983498351992161989717240766486964686039736442649244615045263014983220284077854959536752466003940307962136925091089434542080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand Y X) (sand X Y) 0 1 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand Y X) (sand X Y) 0 2 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand Y X) (sand X Y) 1 0 =
      974148559599522506404016435481743803669137129952552567519025694492894810980803200636577969596939127317826580686779625609379081492859225990013396827744120224213560646726796739064380868694351647390118219831732888270080659329577703611443730894867605080427196317696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand Y X) (sand X Y) 1 1 =
      27349297763531218280794195369330425583106544697476040143582894789195506507988146395752033416280503219424311742841295250208589375035482506769436294852897182461489942528931933019172480648602452757556993854141575318654206272922827578818076250590071879186251776000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand Y X) (sand X Y) 1 2 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand Y X) (sand X Y) 2 0 =
      -8510855565104142715999246512847137916999253717466107570059959270480928919894550867835954856700588260293927585262180658463565003189381792919792776010397414177387339899985791740797175657702217581170798709525804949842384338722234920959618556018166169969518182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand Y X) (sand X Y) 2 1 =
      -234945301813845063818080855931520147064333046502098213436216667012529847187708805807512978317251871436890807831870954822927923839696985998375918788384893782229497835182775697882774060693604816397575160453481765855018252715768028120349761221695320044339200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand Y X) (sand X Y) 2 2 =
      2220837524013632251799363762024681538507117291604475820788494521616930275543015821550232336217588124512913497578286621561988297630206920371240151907835735469655191354163713264322634417266943050187511246569634529280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_Y_Y : WExact Y Y := by
  have h00 : evalBlock Y Y 0 0 =
      1038733492606143509273059511337943790693500282931988659205628184666270921985699065404270963544250868226685295216202967735243716591978407547361763543700471808000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock Y Y 0 1 =
      -140348372953557558788149038880835637213006983301032855845937811907660246924755113721847804869129729372898279991884355847446382743954260511352289570379445515059200000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock Y Y 0 2 =
      -131308226135826743750346496227699559547702154711811873302912057232961209871344074857999659714887658332386259432133740332161106950027772694638282062493122560000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock Y Y 1 0 =
      -140348372953557558788149038880835637213006983301032855845937811907660246924755113721847804869129729372898279991884355847446382743954260511352289570379445515059200000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock Y Y 1 1 =
      166842808735464977079808174544804714625829633506403215651034264685610255776504387977492845284611040345158222440224805976905621592903380240677954856915749044224000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock Y Y 1 2 =
      98495255575116879861613813125667661671092721338132766017781900744753340382279762295517066686435955507166282107453474375624540640826127534253504684726681600000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock Y Y 2 0 =
      -131308226135826743750346496227699559547702154711811873302912057232961209871344074857999659714887658332386259432133740332161106950027772694638282062493122560000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock Y Y 2 1 =
      98495255575116879861613813125667661671092721338132766017781900744753340382279762295517066686435955507166282107453474375624540640826127534253504684726681600000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock Y Y 2 2 =
      4115555409839416529525928824937941139609241109755260375318407959489891675789646773303262768627162713444431149452492800000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_Y_YXX : WExact Y (sand (sand Y X) X) := by
  have h00 : evalBlock Y (sand (sand Y X) X) 0 0 =
      83239756696208935718744795814814188248938169563960990813056724944427470177568121955839411860479501262143051554042001157592088110046224316357070264096944388054652976077152615966340862267622849398234818966156573507260555124523287827334325450063329722419851663769600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock Y (sand (sand Y X) X) 0 1 =
      -3887486964936303774164993167470339277053166544238300552797147994406759742695511046795156696277146008569583898766909750659712725148221654744709096185501846991788459397488141465457821858721811005683662707382993467045449935960110371898612287049223146563306352803840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock Y (sand (sand Y X) X) 0 2 =
      191311402689995877374522161892870806087152436805487858682056470345483873756681919019538677373582674631917015973506886064572590035627533467564108525431407895549039586488851279779988372219730006259256937061039929093632734765246828366835497899880159861800960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock Y (sand (sand Y X) X) 1 0 =
      -7446146017933234753391931583042645160903720938039150928775492577148380543970694964186324053725481140107920783869642708380422885996447440123907405762366537978433929025358115696156464407927735346229352843147697357605735630888158239975513221733058085038137773979074560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock Y (sand (sand Y X) X) 1 1 =
      9436376710432074875216242998502447018800571468573815097188062871580981113892899397098127543075917119464220697566246412565724029341894693953373937547571401296951689248767066552814692616240841975670319558408536329517821076261079485213672344030812719341731598827520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock Y (sand (sand Y X) X) 1 2 =
      -196683456954180804847843283267606029930561963574836205646606501913680398752004481348967365139366942437064108995406297454289477050238170341437554052687616983663399156845933856744576490772474518725294613826807131128749184821181358006913687524208400767385600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock Y (sand (sand Y X) X) 2 0 =
      -8955443783122220192200253945714522191352144683441330087075479744834816300445598087602384202879472844109340394588916501988404445480481802491041856621426828190347873504191719596933566091825893627291347259565523079893573193421933089023428051938440806156109611008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock Y (sand (sand Y X) X) 2 1 =
      -1634231811433140387534869848297589882872110724557820565125675738842666285898638254696906894680929628576866392504774765349512191065783086795072453572376268091072015592684756457266742396142500744464673203205800018406680086253504789253147392690819074237661184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock Y (sand (sand Y X) X) 2 2 =
      25247463908673432846229278551941427294708227462758762870339920311498256521605227604744967227743993977256878259332284867662325606551960817697551416466645552059306517365740894730636349479858582327367844875344749264896000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkW_YX_YX : WExact (sand Y X) (sand Y X) := by
  have h00 : evalBlock (sand Y X) (sand Y X) 0 0 =
      83264472175178813871924795475020126526585712741028892039779713629352188636753356544233460602861351182353594263578144930251302568772480023134112910076583450221596337409870374832536441418681284729139888230657441873298022447112171848513914964052608074583861152972800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalBlock (sand Y X) (sand Y X) 0 1 =
      83654085985146576777657775628594262402692917971071881795936036151744570460083665256444664846398288536021933788986991668090570649826426967445691167905791055660032615891212540979630115809358422757296680696080725936251947988110812147412439801984079071464459190927360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalBlock (sand Y X) (sand Y X) 0 2 =
      -33710141298770698312083933848885709624496727902641336886682712981966423586212808392155248659764239397886793334102679853987502227634365631820648391228331078419540994308384836356068095640217588455319016737054063331208761975698219007381447300617319207439171584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalBlock (sand Y X) (sand Y X) 1 0 =
      83654085985146576777657775628594262402692917971071881795936036151744570460083665256444664846398288536021933788986991668090570649826426967445691167905791055660032615891212540979630115809358422757296680696080725936251947988110812147412439801984079071464459190927360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalBlock (sand Y X) (sand Y X) 1 1 =
      9237361912371104718426800070680958874046628564437652722292742013960104102612584972872866018902174047893437635467791091324177534165098473965640127992175451390069823753583994729410448341702379862872665843023832901170352994386912206659349097120580909182966824960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalBlock (sand Y X) (sand Y X) 1 2 =
      -1129913239507316681109873807787482710432485393817711155910659075810706452008736176222135066598348049271156422883606340459008253702364706941840683625620523608670596587255266899241151967573521690986370697947259429810936657915391109053310184772772562993152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalBlock (sand Y X) (sand Y X) 2 0 =
      -33710141298770698312083933848885709624496727902641336886682712981966423586212808392155248659764239397886793334102679853987502227634365631820648391228331078419540994308384836356068095640217588455319016737054063331208761975698219007381447300617319207439171584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalBlock (sand Y X) (sand Y X) 2 1 =
      -1129913239507316681109873807787482710432485393817711155910659075810706452008736176222135066598348049271156422883606340459008253702364706941840683625620523608670596587255266899241151967573521690986370697947259429810936657915391109053310184772772562993152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalBlock (sand Y X) (sand Y X) 2 2 =
      26363100016279340805437888590509287685399436578313981378436637220913060654070926885061058292573024315207250962320146396237734843279311773868527532723901572394869726148739619085486159810420982686550754114425575178240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [WExact, evalW_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem checkJ_YY_XX : JExact (sand Y Y) (sand X X) := by
  have h00 : evalDirectBlock (sand Y Y) (sand X X) 0 0 =
      359097271887263002155995499965802180434897682517635030984504099169886371125962084979122836996121969600302831995531541294349706739788345484917446180694212725075802844664115760560515844276355907199228807278802424352596565087976755671251628507052185647348333181665280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h01 : evalDirectBlock (sand Y Y) (sand X X) 0 1 =
      640361916237774584898888971046742944460731948976070763588573595720575041056673954259560089523335301341572514304205752787182856480530339659740248747876713262832865668976036597558642275842701482801320072828822920829104521926671286043436207405294225223124624372400128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h02 : evalDirectBlock (sand Y Y) (sand X X) 0 2 =
      33718145340094448469669577787437849517365809554342736386098942321930345635144844507042696910993238948427296447216767346280507440503374748439542811824758291776408014019571460099460162442654085142492772897159811697912451572362625775214985263133501498426196702003200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h10 : evalDirectBlock (sand Y Y) (sand X X) 1 0 =
      44755644421910753950302814663232932126090900497537240879811139605847735458426027996338508089772549083696030964728866505632589730979403883441085455087960747778229642744155211680839779972128359422570784283481652370758821316171208759242453295644586604522454741961146368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h11 : evalDirectBlock (sand Y Y) (sand X X) 1 1 =
      79798827120336932815297661935464256504641608931686626993739059107316933530489379394143439202513831758732875276947599334492529525388111490457234444804931695379208276076429112027936059018292664846216610196587240851115949587505605082929726914175294155390342962085888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h12 : evalDirectBlock (sand Y Y) (sand X X) 1 2 =
      4201528703446317837739020087715852272626235117554549860670047516426673618530953884937146109600054502609901956050960667392866268390435934188548648501163582901516765462084638890220756836618411358523486252121302718184471500706520163483670985537772859689032640102400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h20 : evalDirectBlock (sand Y Y) (sand X X) 2 0 =
      822695683761787770524914960242338120406405467412063102145103546409100282008400139946963233058471564286169345408658102136741493216334325695331832833940019606768672058340877177879771720646675111565599787162054362526922204182391531532442535158783431960342560768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h21 : evalDirectBlock (sand Y Y) (sand X X) 2 1 =
      1464430723972682649896517424862659869256224388885813502322431098660000585218611762388221655866991786081148473476355830026618248121332002773367722946685951183322097660519984054885000821169741701983347213080947993256718531664111009232116480349033701826363392000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  have h22 : evalDirectBlock (sand Y Y) (sand X X) 2 2 =
      77029601121804805653355381725695195630840373126346189862670775304414685556461781594498579728353270796199082965850379755263848942517518039851929529861010203997181025485436562871694401713370445592967209326954120478720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [JExact, evalJ_blocks]
  simp only [Fin.sum_univ_three, h00,h01,h02,h10,h11,h12,h20,h21,h22]
  decide +kernel

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem pieceChecks :
    PieceChecks X Y X Y ∧ PieceChecks X Y Y X ∧ PieceChecks Y X X Y ∧ PieceChecks Y X Y X := by
  refine ⟨⟨checkW_X_X,checkW_X_XYY,checkW_XY_XY,checkJ_XX_YY,?_,?_,?_⟩,
    ⟨checkW_X_Y,checkW_X_YYX,checkW_XX_YY,checkJ_XY_YX,?_,?_,?_⟩,
    ⟨checkW_Y_X,checkW_Y_XXY,checkW_YY_XX,checkJ_YX_XY,?_,?_,?_⟩,
    ⟨checkW_Y_Y,checkW_Y_YXX,checkW_YX_YX,checkJ_YY_XX,?_,?_,?_⟩⟩ <;>
    first | (unfold Merge; decide +kernel) | decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 16000 in
private theorem energyChecks :
    EnergyChecks X Y X Y ∧ EnergyChecks X Y Y X ∧ EnergyChecks Y X X Y ∧ EnergyChecks Y X Y X := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold EnergyChecks MergeH Merge <;> decide +kernel

theorem li_anion_energy :
    formEnergy 3 liAnion = 12 * (4 * Real.pi)^4 * (numerator : ℝ) / (D : ℝ)^4 := by
  rw [liAnion, trial_energy_reduction]
  change 12 * sectorBilinear 3 (unexchanged X Y) liAnion spins = _
  rw [numerator_of_checks pieceChecks energyChecks]
  ring

theorem li_anion_trial_mass_energy_eq :
    ∃ ψ : OAI.CoulombAtom.FormVector 4,
      OAI.CoulombAtom.SobolevFermion ψ ∧
      OAI.CoulombAtom.formMass ψ =
        12 * (4 * Real.pi)^4 * (RealLiAnionCert.mass : ℝ) / (RealLiAnionCert.D : ℝ)^4 ∧
      OAI.CoulombAtom.formEnergy 3 ψ =
        12 * (4 * Real.pi)^4 * (RealLiAnionCert.numerator : ℝ) / (RealLiAnionCert.D : ℝ)^4 :=
  ⟨liAnion,liAnion_sobolev,li_anion_mass,li_anion_energy⟩

end RealLiAnionIntegrals

export RealLiAnionIntegrals (sto_poly_radial_sobolev radial_kernel_eq_cert li_anion_mass
  li_anion_trial_mass_energy_eq)

end
end W4Ionization.Unconditional
