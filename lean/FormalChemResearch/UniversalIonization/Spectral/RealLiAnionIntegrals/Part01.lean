module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionCert
public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere
public import FormalChemResearch.UniversalIonization.Spectral.RealHydrogenAngular
public import FormalChemResearch.UniversalIonization.Spectral.RealSlaterCondon

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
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

theorem exp_dvd (u : ℕ) (hu : u < 33) : exp2 u ∣ common := by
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
    rw [RealLiAnionCert.moment]
    obtain ⟨h,e⟩ := clear_div hx (dvd_mul_of_dvd_left (scale_dvd (by omega : t+1 ≤ 37)) 2)
    refine ⟨h, e.trans ?_⟩
    simp only [SecondPeriod.SlaterTrials.moment, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, zero_add, pow_one]
    ring
  | succ n ih =>
    rw [RealLiAnionCert.moment]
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

abbrev dr : Measure ℝ := volume.restrict (Ioi 0)
def wedgeTerm (i j : ℕ) (a b : ℚ) (p : ℝ × ℝ) :=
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

def area : Measure Space := surface.map Subtype.val

instance : IsFiniteMeasure area := by unfold area; infer_instance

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
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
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

def coord (i : Fin 3) (x : Space) : ℝ := x i
def quad (i j : Fin 3) (x : Space) : ℝ := x i * x j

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

def seed (C E : Blocks) : FormVector 4 where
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

def upSwap : Perm := Equiv.swap 0 2
def downSwap : Perm := Equiv.swap 1 3
def stabilizer : Finset Perm := {1,upSwap,downSwap,upSwap * downSwap}

end RealLiAnionIntegrals
end
end AtomicIonization.Unconditional
