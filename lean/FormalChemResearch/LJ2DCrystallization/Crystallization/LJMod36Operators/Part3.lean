module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36Operators.Part2

@[expose] public section




/-!
The block system uses coefficients of the raw cardinals. In particular the
origin column is A₀, whose jet is (Q₀, Q₀ D₀). The unit jet coordinates used
by LJMod36Spectral.pairReal have a different origin column.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter Set MeasureTheory LJBochnerKernel LJMod36AtomicCert
  LJ2DAnalyticBridgeAndUniqueness LJMod36Spectral
open scoped Topology FourierTransform ComplexConjugate

namespace LJMod36Operators

set_option synthInstance.maxHeartbeats 60000


theorem weightedMoment_pos (n : ℤ) (s : ℝ) : 0 ≤ weightedMoment hDamp n s := by
  refine mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi ?_)
  intro t ht
  have := zero_lt_one.trans (mem_Ioi.mp ht)
  positivity

theorem physicalCap_pos (p q s : ℝ) : 0 ≤ physicalCap p q s :=
  mul_nonneg (by positivity) (weightedMoment_pos _ _)

theorem weightedMoment_bound {n : ℤ} (hn : n ≤ 7) {s : ℝ} (hs : 0 < s) :
    weightedMoment hDamp n s ≤ weightedMoment hDamp 7 s := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hp := mul_pos cScale_pos hs
  refine setIntegral_mono_on (moment_integrable n hp) (moment_integrable 7 hp)
    measurableSet_Ioi (fun t ht => ?_)
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (mem_Ioi.mp ht).le hn)
    (Real.exp_pos _).le

theorem target_bound (p q : ℝ) {i j : ℤ} (hi : i ≤ 7) (hj : j ≤ 7)
    {s : ℝ} (hs : 0 < s) : |target p q i j hDamp s| ≤ physicalCap p q s := by
  unfold target physicalCap
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (weightedMoment_pos _ _),
    abs_of_nonneg (weightedMoment_pos _ _), add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (weightedMoment_bound hi hs) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (weightedMoment_bound hj hs) (abs_nonneg _))

theorem physicalCap_decay (p q : ℝ) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    physicalCap p q (s+u) ≤ physicalCap p q s * Real.exp (-decay*u) := by
  unfold physicalCap weightedMoment
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
  refine setIntegral_mono_on ((moment_integrable 7
    (mul_pos cScale_pos (show 0 < s+u by linarith))).const_mul _)
    (((moment_integrable 7 (mul_pos cScale_pos hs)).const_mul _).mul_const _)
    measurableSet_Ioi (fun t ht => ?_)
  have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
  unfold weight decay
  rw [mul_left_comm, mul_left_comm (Real.exp _), mul_assoc (t^(7:ℤ)), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg cScale_pos.le hu) (sub_nonneg.mpr (mem_Ioi.mp ht).le)]

def physCurvature (p q s : ℝ) :=
  (Real.pi*hDamp + cScale)^2 * physicalCap p q s / 2

theorem target_curvature (p q : ℝ) {i j : ℤ} (hi : i ≤ 5) (hj : j ≤ 5)
    {s : ℝ} (hs : 0 < s) :
    CurvatureBound (target p q i j hDamp) (Ici s) (physCurvature p q s) := by
  refine ⟨fun t ht => target_smooth _ _ _ _ _ (hs.trans_le ht), ?_⟩
  intro t ht
  have ht' : s ≤ t := ht
  have h0 := hs.trans_le ht'
  have hm : physicalCap p q t ≤ physicalCap p q s := by
    have h := physicalCap_decay p q hs (sub_nonneg.mpr ht')
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_of_le_one_right (physicalCap_pos _ _ _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decay_pos.le)
        (sub_nonneg.mpr ht'))))
  rw [(target_deriv2 _ _ _ _ _ h0).deriv]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  have hc := cScale_pos
  have hh := hDamp_pos
  rw [abs_mul ((Real.pi*hDamp)^2), abs_mul (2*(Real.pi*hDamp)*cScale), abs_mul (cScale^2),
    abs_of_nonneg (sq_nonneg (Real.pi*hDamp)), abs_of_nonneg (sq_nonneg cScale),
    abs_of_pos (by positivity : 0 < 2*(Real.pi*hDamp)*cScale)]
  have h₀ := (target_bound p q (i := i) (j := j) (by omega) (by omega) h0).trans hm
  have h₁ := (target_bound p q (i := i+1) (j := j+1) (by omega) (by omega) h0).trans hm
  have h₂ := (target_bound p q (i := i+2) (j := j+2) (by omega) (by omega) h0).trans hm
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (mul_le_mul_of_nonneg_left h₂
      (sq_nonneg _))).trans_eq (by unfold physCurvature; ring)

def physRowCap (p q : ℝ) (a : Residue) (d : Fin 2) :=
  ((if d = 0 then 1 else Real.pi*hDamp + cScale + |D a.val|) / Q a.val) *
    physicalCap p q (first a)

def Y_cap (p q : ℝ) := seriesCap (physRowCap p q) (Real.exp (-decay*36))

theorem physRow_bound (p q : ℝ) {i j : ℤ} (hi : i ≤ 5) (hj : j ≤ 5) (n : Node) (d : Fin 2) :
    |jet n d (target p q i j hDamp)| ≤
      ((if d = 0 then 1 else Real.pi*hDamp + cScale + |drift n|) / theta n) *
        physicalCap p q (radius n) := by
  have hs := radius_pos n
  have hh := hDamp_pos
  have hc := cScale_pos
  have h₀ := target_bound p q (i := i) (j := j) (by omega) (by omega) hs
  have h₁ := target_bound p q (i := i+1) (j := j+1) (by omega) (by omega) hs
  rw [jet, hermite, abs_div, abs_of_pos (theta_pos n), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (theta_pos n).le
  split
  · rwa [one_mul]
  rw [(target_hasDerivAt _ _ _ _ _ hs).deriv, add_mul, add_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hh)]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  · rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left h₁ hc.le
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)

set_option maxHeartbeats 550000 in
theorem Y_bound (p q : ℝ) {i j : ℤ} (hi : i ≤ 5) (hj : j ≤ 5) (s : Finset TailCoord) :
    ∑ m ∈ s, |jet m.1.val m.2 (target p q i j hDamp)| ≤ Y_cap p q := by
  have h₁ := hDamp_pos
  have hc := cScale_pos
  have h (a : Residue) (d : Fin 2) :
      0 ≤ (if d = 0 then 1 else Real.pi*hDamp + cScale + |D a.val|) / Q a.val :=
    div_nonneg (by split <;> positivity) (Q_pos a.property).le
  refine period_sum_le (physRowCap p q) (fun a d => mul_nonneg (h a d) (physicalCap_pos _ _ _))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [decay_pos])) _ ?_ s
  intro m
  have hf : 0 < (first (tailAddress m).1.1 : ℝ) := by
    have hb := (residue_bounds (tailAddress m).1.1.property).1
    exact_mod_cast (show 0 < first (tailAddress m).1.1 by unfold first; split <;> omega)
  have he : radius m.1.val =
      (first (tailAddress m).1.1 : ℝ) + 36 * ((tailAddress m).2:ℝ) := by
    unfold radius
    exact_mod_cast tailAddress_eq m
  refine (physRow_bound p q hi hj _ _).trans ?_
  rw [he, physRowCap, mul_assoc, ← Real.exp_nat_mul, show ((tailAddress m).2:ℝ) *
    (-decay * 36) = -decay * (36 * ((tailAddress m).2:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left (physicalCap_decay p q hf (by positivity)) (h (tailAddress m).1.1 m.2)

def Y1 (p q : ℝ) := asTail (fun m => jet m.1.val m.2 (target p q 5 2 hDamp))
  (Y_bound p q (by decide) (by decide))

def Y2 (p q : ℝ) := asTail (fun m => jet m.1.val m.2 (target p q (-6) (-3) hDamp))
  (Y_bound p q (by decide) (by decide))

def s1 (p q : ℝ) := Y1 p q + C_abs • K_TV
def s2 (p q : ℝ) := -Y2 p q - C_abs • K_TV

def finiteTarget (f : ℝ → ℝ) : FiniteSpace := WithLp.toLp 1 fun j =>
  if j = 0 then 0 else jet (fNode (fSlot j)) (fKind j) f

def r1 (p q : ℝ) := origin C0Val + R0 C_abs + finiteTarget (target p q 5 2 HDamp)
def r2 (p q : ℝ) := origin C0Val + R0 (-C_abs) - finiteTarget (target p q (-6) (-3) HDamp)

theorem targets_norm (p q : ℝ) (hy : 2*Y_cap p q ≤ YT_sum) (hk : K_cap ≤ KTV) :
    ‖s1 p q + s2 p q‖ ≤ YT_sum ∧
    ‖s1 p q - s2 p q‖ ≤ YT_sum + 2*C_abs*KTV := by
  have h₁ : ‖Y1 p q‖ ≤ Y_cap p q := asTail_norm _ _
  have h₂ : ‖Y2 p q‖ ≤ Y_cap p q := asTail_norm _ _
  have hK : ‖C_abs • K_TV‖ ≤ C_abs*KTV := by
    have hc : 0 ≤ C_abs := by norm_num [C_abs]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (K_TV_norm.trans hk) hc
  constructor
  · rw [show s1 p q + s2 p q = Y1 p q - Y2 p q by unfold s1 s2; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [show s1 p q - s2 p q = (Y1 p q + Y2 p q) + (C_abs • K_TV + C_abs • K_TV)
      by unfold s1 s2; abel]
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
      (by linarith))


/-! ## Analytic profiles of the coupled system -/
def scaledDirect (S : SpectralMap) (k v s : ℝ) :=
  weight (v-k) s * direct S s

def bare (a b : InputCoeff) (v s : ℝ) :=
  scaledDirect (fSpec a.1) HDamp v s + scaledDirect (tSpec a.2) hDamp v s +
  dual (fSpec b.1) HDamp v HDamp_pos s + dual (tSpec b.2) hDamp v hDamp_pos s

def side (a b : InputCoeff) (c v s : ℝ) :=
  bare a b v s + c * (dual spectralPCLM hDamp v hDamp_pos s - scaledDirect spectralPCLM hDamp v s)

def difference (a b : InputCoeff) (c : ℝ) (F : ℝ → ℝ → ℝ) (v s : ℝ) :=
  F v s - side a b c v s

def primal (p q : ℝ) := target p q 5 2
def dualTarget (p q v s : ℝ) := -target p q (-6) (-3) v s

def JR_exact (p q : ℝ) (z : Blocks) := difference (left z) (right z) C_abs (primal p q) hDamp
def JH_exact (p q : ℝ) (z : Blocks) (s : ℝ) :=
  -difference (right z) (left z) (-C_abs) (dualTarget p q) hDamp s

theorem weight_shift (v k s : ℝ) : weight (v-k) s = weight v s * damp k s := by
  unfold weight damp
  rw [← Real.exp_add]
  congr 1
  ring

theorem weight_cancel (v s : ℝ) : weight v s * damp v s = 1 := by
  rw [← weight_shift, sub_self]
  simp [weight]

theorem dual_shift (S : SpectralMap) (k v : ℝ) (hk : 0 < k) (s : ℝ) :
    dual S k v hk s = weight (v-hDamp) s * dual S k hDamp hk s := by
  have he : transformedFunction k v hk s =
      (weight (v-hDamp) s : ℂ) • transformedFunction k hDamp hk s := by
    apply ContinuousMap.ext
    intro t
    ·
      simp only [transformedFunction_apply, ContinuousMap.smul_apply, smul_eq_mul,
        transformedWave, weight, ofReal_exp]
      rw [mul_left_comm, ← Complex.exp_add]
      unfold zeta
      push_cast
      ring_nf
      simp only [I_sq]
      congr 2
      ring
  rw [dual, he, map_smul, smul_eq_mul, re_ofReal_mul]
  rfl


/-! ## Unscaled radial interface -/
def atomProfile (S T : SpectralMap) (k : ℝ) (hk : 0 < k) (s : ℝ) :=
  (exp (-(Real.pi:ℂ)*k*s) * S (phaseFunction s)).re +
  (exp (-(Real.pi:ℂ)*hDamp*s) * T (transformedFunction k hDamp hk s)).re

def rawPairProfile (a b : InputCoeff) (c d s : ℝ) :=
  atomProfile (fSpec a.1) (fSpec b.1) HDamp HDamp_pos s +
  atomProfile (tSpec a.2 + (c:ℂ) • spectralPCLM) (tSpec b.2 + (d:ℂ) • spectralPCLM)
    hDamp hDamp_pos s

theorem rawPair_eq_profile (a b : InputCoeff) (c d : ℝ) (x : Point2) :
    rawPair a b c d x = rawPairProfile a b c d (shellParameter x) := rfl

theorem rawPair_radial (a b : InputCoeff) (c d : ℝ) (x y : Point2) (h : ‖x‖ = ‖y‖) :
    rawPair a b c d x = rawPair a b c d y := by
  rw [rawPair_eq_profile, rawPair_eq_profile, show shellParameter x = shellParameter y by
    simp [shellParameter,h]]

theorem atomProfile_smooth (S T : SpectralMap) (k : ℝ) (hk : 0 < k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (atomProfile S T k hk) := by
  have he : atomProfile S T k hk =
      fun s => damp k s * direct S s + damp hDamp s * dual T k hDamp hk s := by
    funext s
    simp only [atomProfile, direct, dual, damp, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp,
      re_ofReal_mul]
  rw [he]
  have hd (l : ℝ) : ContDiff ℝ n (damp l) := by unfold damp; fun_prop
  exact ((hd k).mul (direct_smooth _)).add ((hd _).mul (dual_smooth _ _ _))

theorem rawPairProfile_smooth (a b : InputCoeff) (c d : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rawPairProfile a b c d) :=
  (atomProfile_smooth _ _ _ _).add (atomProfile_smooth _ _ _ _)

theorem rawPairProfile_side (a b : InputCoeff) (c s : ℝ) :
    weight hDamp s * rawPairProfile a b (-c) c s = side a b c hDamp s := by
  simp only [side, bare, scaledDirect, weight_shift, direct, dual, rawPairProfile, atomProfile,
    add_apply, smul_apply, smul_eq_mul, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp,
    re_ofReal_mul, add_re, damp]
  have h := weight_cancel hDamp s
  unfold damp at h
  linear_combination ((fSpec b.1 (transformedFunction HDamp hDamp HDamp_pos s)).re +
    (tSpec b.2 (transformedFunction hDamp hDamp hDamp_pos s)).re +
    c*(spectralPCLM (transformedFunction hDamp hDamp hDamp_pos s)).re) * h

theorem rawPair_side (a b : InputCoeff) (c : ℝ) (x : Point2) :
    weight hDamp (shellParameter x) * rawPair a b (-c) c x =
      side a b c hDamp (shellParameter x) :=
  rawPairProfile_side a b c (shellParameter x)

theorem primal_slack {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Blocks) {x : Point2} (hx : x ≠ 0) :
    let p := Real.pi^6/(120*ℓ^12)
    let q := Real.pi^3/ℓ^6
    JR_exact p q z (shellParameter x) =
      shellWeight (shellParameter x) * (ljPotential (ℓ*‖x‖) - f_LJ p q z x) := by
  have h : 0 < shellParameter x := mul_pos bGeom_pos (pow_pos (norm_pos_iff.mpr hx) _)
  dsimp only
  rw [JR_exact, difference, primal, target_eq, ← V_short_moments _ _ h,
    ← V_short_eq_profile hℓ x hx, ← rawPair_side, f_LJ, ← mul_sub, sub_sub]
  rfl

theorem dual_slack (p q : ℝ) (z : Blocks) (x : Point2) :
    JH_exact p q z (shellParameter x) = shellWeight (shellParameter x) * fhat_LJ p q z x := by
  rw [JH_exact, difference, dualTarget, target_eq, ← W_short_moments _ _ (shellParameter_nonneg x),
    ← W_short_eq_profile, ← rawPair_side, neg_neg, fhat_LJ]
  change _ = weight hDamp _ * _
  ring

theorem scaledDirect_smooth (S : SpectralMap) (k v : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scaledDirect S k v) :=
  (show ContDiff ℝ n (weight (v-k)) by unfold weight; fun_prop).mul (direct_smooth S)

theorem bare_smooth (a b : InputCoeff) (v : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (bare a b v) :=
  (((scaledDirect_smooth _ _ _).add (scaledDirect_smooth _ _ _)).add
    (dual_smooth _ _ _)).add (dual_smooth _ _ _)

theorem side_smooth (a b : InputCoeff) (c v : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (side a b c v) :=
  (bare_smooth _ _ _).add (contDiff_const.mul ((dual_smooth _ _ _).sub
    (scaledDirect_smooth _ _ _)))

theorem direct_jet (S : SpectralMap) (n : Node) (y : Fin 2 → ℝ) (hm : Matches S n y)
    (d : Fin 2) (k v : ℝ) :
    jet n d (scaledDirect S k v) = weight (v-k) (radius n) *
      (y d + if d = 0 then 0 else Real.pi*(v-k)*y 0) := by
  have ha : direct S (radius n) = theta n * y 0 := by
    unfold direct radius
    rw [ofReal_intCast]
    exact congrArg Complex.re hm.1
  have hd : HasDerivAt (direct S) (theta n * (y 1 + drift n * y 0)) (radius n) := by
    have h := scalarJet_eq S n
    rw [hm.2, ← Complex.ofReal_intCast] at h
    exact h.real_of_complex
  have hw := (((hasDerivAt_id' (radius n)).const_mul (Real.pi*(v-k))).exp).mul hd
  have hw' : HasDerivAt (scaledDirect S k v) _ (radius n) := hw
  rw [jet, hw'.deriv, scaledDirect, ha]
  unfold hermite weight
  have ht := theta_pos n
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> norm_num <;> field_simp
  ring

theorem P_matches (n : Node) : Matches spectralPCLM n (fun _ => 0) := by
  constructor
  · change spectralPCLM (phaseFunction n.val) = _
    simp [spectralPCLM_apply, spectralP_phase, P_node]
  · have h := scalarJet_eq spectralPCLM n
    simp only [spectralPCLM_apply, spectralP_phase] at h
    simpa using h.unique (double_zero n.property.2).2

theorem direct_P (s : ℝ) : direct spectralPCLM s = sineProduct s := by
  simp [direct, spectralPCLM_apply, spectralP_phase, P_complex_ofReal]

theorem jet_add (n : Node) (d : Fin 2) {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (radius n)) (hg : DifferentiableAt ℝ g (radius n)) :
    jet n d (fun s => f s + g s) = jet n d f + jet n d g := by
  simp only [jet, deriv_fun_add hf hg, hermite]
  split <;> ring

theorem jet_sub (n : Node) (d : Fin 2) {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (radius n)) (hg : DifferentiableAt ℝ g (radius n)) :
    jet n d (fun s => f s - g s) = jet n d f - jet n d g := by
  simp only [jet, deriv_fun_sub hf hg, hermite]
  split <;> ring

theorem jet_const_mul (n : Node) (d : Fin 2) (c : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (radius n)) :
    jet n d (fun s => c * f s) = c * jet n d f := by
  simp only [jet, (hf.hasDerivAt.const_mul c).deriv, hermite]
  split <;> ring

theorem jet_neg (n : Node) (d : Fin 2) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (radius n)) :
    jet n d (fun s => -f s) = -jet n d f := by
  have hn : HasDerivAt (fun s => -f s) _ (radius n) := hf.hasDerivAt.neg
  simp only [jet, hn.deriv, hermite]
  split <;> ring

theorem side_jet (n : Node) (d : Fin 2) (a b : InputCoeff) (c v : ℝ) :
    jet n d (side a b c v) =
      jet n d (scaledDirect (fSpec a.1) HDamp v) + jet n d (scaledDirect (tSpec a.2) hDamp v) -
      transfer (fSpec b.1) HDamp v HDamp_pos n d - transfer (tSpec b.2) hDamp v hDamp_pos n d -
      c * transfer spectralPCLM hDamp v hDamp_pos n d := by
  have h₁ := (scaledDirect_smooth (fSpec a.1) HDamp v (n := 1)).differentiable (by decide) (radius n)
  have h₂ := (scaledDirect_smooth (tSpec a.2) hDamp v (n := 1)).differentiable (by decide) (radius n)
  have h₃ := (dual_deriv (fSpec b.1) HDamp v HDamp_pos (radius n)).differentiableAt
  have h₄ := (dual_deriv (tSpec b.2) hDamp v hDamp_pos (radius n)).differentiableAt
  have h₅ := (dual_deriv spectralPCLM hDamp v hDamp_pos (radius n)).differentiableAt
  have h₆ := (scaledDirect_smooth spectralPCLM hDamp v (n := 1)).differentiable (by decide) (radius n)
  have h₇ := (bare_smooth a b v (n := 1)).differentiable (by decide) (radius n)
  unfold side
  rw [jet_add _ _ h₇ ((h₅.fun_sub h₆).const_mul c), jet_const_mul _ _ _ (h₅.fun_sub h₆),
    jet_sub _ _ h₅ h₆, direct_jet _ _ _ (P_matches n)]
  unfold bare
  rw [jet_add _ _ (((h₁.fun_add h₂).fun_add h₃)) h₄, jet_add _ _ (h₁.fun_add h₂) h₃, jet_add _ _ h₁ h₂]
  simp only [transfer, mul_zero, ite_self, add_zero]
  ring

theorem jet_zero (n : Node) {f : ℝ → ℝ}
    (h : ∀ d, jet n d f = 0) : f (radius n) = 0 ∧ deriv f (radius n) = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  simp [jet,hermite,div_eq_zero_iff,(theta_pos n).ne'] at h₀
  simp [jet,hermite,div_eq_zero_iff,(theta_pos n).ne',h₀] at h₁
  exact ⟨h₀,h₁⟩

theorem side_shift (a b : InputCoeff) (c v s : ℝ) :
    side a b c v s = weight (v-hDamp) s * side a b c hDamp s := by
  have he (k : ℝ) : weight (v-k) s = weight (v-hDamp) s * weight (hDamp-k) s := by
    unfold weight
    rw [← Real.exp_add]
    congr 1
    ring
  unfold side bare scaledDirect
  rw [dual_shift _ HDamp v, dual_shift _ hDamp v, dual_shift spectralPCLM hDamp v,
    he HDamp, sub_self, show weight 0 s = 1 by simp [weight]]
  ring

theorem zero_of_weighted {g f : ℝ → ℝ} {v s : ℝ} (hf : DifferentiableAt ℝ f s)
    (he : ∀ t, g t = weight v t * f t)
    (h : g s = 0 ∧ deriv g s = 0) : f s = 0 ∧ deriv f s = 0 := by
  have hn : weight v s ≠ 0 := (Real.exp_pos _).ne'
  have hz := (mul_eq_zero.mp ((he s).symm.trans h.1)).resolve_left hn
  have hd : HasDerivAt (weight v) _ s :=
    ((hasDerivAt_id' s).const_mul (Real.pi*v)).exp
  have he' := h.2
  rw [funext he, deriv_fun_mul hd.differentiableAt hf, hz, mul_zero, zero_add] at he'
  exact ⟨hz, (mul_eq_zero.mp he').resolve_left hn⟩

def finiteRhs (c : ℝ) (F : ℝ → ℝ → ℝ) :=
  origin C0Val + R0 c + finiteTarget (F HDamp)

def FiniteEquation (a b : InputCoeff) (c : ℝ) (F : ℝ → ℝ → ℝ) :=
  a.1 = R_op b.1 + B_op b.2 + finiteRhs c F

def TailEquation (a b : InputCoeff) (c : ℝ) (F : ℝ → ℝ → ℝ) :=
  ∀ m : TailCoord, a.2 m = C_op b.1 m + D_op b.2 m - A_op a.1 m +
    (jet m.1.val m.2 (F hDamp) + c * K_TV m)

def RegularTarget (F : ℝ → ℝ → ℝ) :=
  (∀ v s, 0 < s → DifferentiableAt ℝ (F v) s) ∧
  ∀ v s, F v s = weight (v-hDamp) s * F hDamp s

theorem primal_regular (p q : ℝ) : RegularTarget (primal p q) := by
  refine ⟨fun _ _ hs => (target_hasDerivAt _ _ _ _ _ hs).differentiableAt, ?_⟩
  intro v s
  rw [primal, target_eq, target_eq, weight_shift]
  linear_combination -(weight v s * physical p q 5 2 s) * weight_cancel hDamp s

theorem dual_regular (p q : ℝ) : RegularTarget (dualTarget p q) := by
  refine ⟨fun _ _ hs => (target_hasDerivAt _ _ _ _ _ hs).differentiableAt.neg, ?_⟩
  intro v s
  simp only [dualTarget, target_eq, weight_shift]
  linear_combination (weight v s * physical p q (-6) (-3) s) * weight_cancel hDamp s

theorem finiteOrigin {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (h : FiniteEquation a b c F) : a.1 0 = C0Val := by
  unfold FiniteEquation at h
  rw [h]
  simp [finiteRhs, R0, finiteTarget, origin, R_op_zero, B_op_zero, finiteMap_zero]

theorem finiteHermite {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : RegularTarget F) (h : FiniteEquation a b c F) (hb : b.1 0 = C0Val)
    (i : Fin 10) :
    difference a b c F hDamp (radius (fNode i)) = 0 ∧
      deriv (difference a b c F hDamp) (radius (fNode i)) = 0 := by
  let n := fNode i
  have hdiff (v : ℝ) := (hF.1 v _ (radius_pos n)).fun_sub
    ((side_smooth a b c v (n := 1)).differentiable (by decide) (radius n))
  apply zero_of_weighted (v := HDamp-hDamp) (g := difference a b c F HDamp) (hdiff _)
  · intro t
    rw [difference, hF.2, side_shift, mul_sub]
  apply jet_zero
  intro d
  have he : a.1 = finiteMap HDamp HDamp_pos (fSpec b.1) + B_op b.2 +
      (origin C0Val + c • finiteMap hDamp hDamp_pos spectralPCLM + finiteTarget (F HDamp)) := by
    unfold FiniteEquation at h
    rw [h, R_op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      removeOrigin_apply, hb, map_sub, map_sub, finiteRhs, R0]
    abel
  have he' := congrArg (fun u : FiniteSpace => u (fIndex i d)) he
  have h₀ := (index_data i d).1
  have ho : origin C0Val (fIndex i d) = 0 := by simp [origin, h₀]
  have ht : finiteTarget (F HDamp) (fIndex i d) = jet (fNode i) d (F HDamp) := by
    simp [finiteTarget, h₀, (index_data i d).2.1, (index_data i d).2.2.1]
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ho, ht, B_op, ContinuousLinearMap.comp_apply, finiteMap_row, zero_add] at he'
  have hn : ¬(fNode i).val ≥ 25 := (show ∀ i, ¬(fNode i).val ≥ 25 by decide) i
  unfold difference
  rw [jet_sub _ _ (hF.1 _ _ (radius_pos _))
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _),
    side_jet, direct_jet _ _ _ (fSpec_matches _ _), direct_jet _ _ _ (tSpec_matches _ _)]
  simp only [n, atTail, dite_eq_right hn, repeated_finite, sub_self, mul_zero, zero_mul, ite_self,
    add_zero, show weight 0 (radius (fNode i)) = 1 by simp [weight], one_mul]
  linear_combination -he'

theorem tailHermite {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : RegularTarget F) (h : TailEquation a b c F) (n : TailNode) :
    difference a b c F hDamp (radius n.val) = 0 ∧
      deriv (difference a b c F hDamp) (radius n.val) = 0 := by
  apply jet_zero
  intro d
  have he := h (n,d)
  rw [A_op_apply, C_op_apply, D_op_apply, K_TV_apply] at he
  dsimp only at he
  unfold difference
  rw [jet_sub _ _ (hF.1 _ _ (radius_pos _))
    ((side_smooth _ _ _ _ (n := 1)).differentiable (by decide) _),
    side_jet, direct_jet _ _ _ (fSpec_matches _ _), direct_jet _ _ _ (tSpec_matches _ _)]
  have he' : Real.pi * (hDamp - HDamp) = -eta := by unfold eta; ring
  simp only [atTail, dite_eq_left n.property, sub_self, zero_mul, mul_zero, ite_self, add_zero,
    Real.exp_zero, one_mul, weight, he']
  split_ifs at * <;> linear_combination -he

theorem allHermite {a b : InputCoeff} {c : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : RegularTarget F) (h : FiniteEquation a b c F) (hb : b.1 0 = C0Val)
    (ht : TailEquation a b c F) (n : Node) :
    difference a b c F hDamp (radius n) = 0 ∧
      deriv (difference a b c F hDamp) (radius n) = 0 := by
  by_cases hn : n.val ≥ 25
  · exact tailHermite hF ht ⟨n,hn⟩
  · obtain ⟨i,hi⟩ := not_not.mp (mt (tail_iff_not_finite n).mpr hn)
    rw [show n = fNode i from Subtype.ext hi.symm]
    exact finiteHermite hF h hb i

def Solves (p q : ℝ) (z : Blocks) :=
  CoupledSystem R_op B_op C_op A_op D_op (r1 p q) (r2 p q) (s1 p q) (s2 p q) z

theorem r2_eq (p q : ℝ) : r2 p q = finiteRhs (-C_abs) (dualTarget p q) := by
  have h : finiteTarget (dualTarget p q HDamp) = -finiteTarget (target p q (-6) (-3) HDamp) := by
    ext j
    simp only [finiteTarget, WithLp.ofLp_toLp, WithLp.ofLp_neg, Pi.neg_apply]
    split
    · simp
    · exact jet_neg _ _ (target_hasDerivAt _ _ _ _ _ (radius_pos _)).differentiableAt
  rw [r2, finiteRhs, h, sub_eq_add_neg]

theorem Solves.finite {p q : ℝ} {z : Blocks} (h : Solves p q z) :
    FiniteEquation (left z) (right z) C_abs (primal p q) ∧
    FiniteEquation (right z) (left z) (-C_abs) (dualTarget p q) := by
  refine ⟨h.1, ?_⟩
  have ht := h.2.1
  rw [r2_eq] at ht
  exact ht

theorem Solves.origin {p q : ℝ} {z : Blocks} (h : Solves p q z) :
    z.u1 0 = C0Val ∧ z.u2 0 = C0Val :=
  ⟨finiteOrigin h.finite.1,finiteOrigin h.finite.2⟩

theorem exact_primal_hermite_nodes {p q : ℝ} {z : Blocks} (h : Solves p q z) (m : Node) :
    JR_exact p q z m.val = 0 ∧ deriv (JR_exact p q z) m.val = 0 := by
  refine allHermite (primal_regular p q) h.finite.1 h.origin.2 ?_ m
  intro i
  have hh := congrArg (fun w : TailSpace => w i) h.2.2.1
  exact hh

theorem exact_dual_hermite_nodes {p q : ℝ} {z : Blocks} (h : Solves p q z) (m : Node) :
    JH_exact p q z m.val = 0 ∧ deriv (JH_exact p q z) m.val = 0 := by
  have ht : TailEquation (right z) (left z) (-C_abs) (dualTarget p q) := by
    intro i
    have hh := congrArg (fun w : TailSpace => w i) h.2.2.2
    refine hh.trans (congrArg (C_op z.u1 i + D_op z.w1 i - A_op z.u2 i + ·) ?_)
    change (-jet i.1.val i.2 (target p q (-6) (-3) hDamp) - C_abs*K_TV i) =
      (jet _ _ (fun s => -target p q (-6) (-3) hDamp s) + _)
    rw [jet_neg _ _ (target_hasDerivAt _ _ _ _ _ (radius_pos _)).differentiableAt, neg_mul,
      ← sub_eq_add_neg]
  obtain ⟨hv,hd⟩ := allHermite (dual_regular p q) h.finite.2 h.origin.1 ht m
  change (-difference _ _ _ _ _ (radius m)) = 0 ∧ deriv (-difference _ _ _ _ _) (radius m) = 0
  rw [deriv.neg, hv, hd, neg_zero]
  exact ⟨rfl,rfl⟩


/-! ## Second derivatives of the spectral columns -/
def phaseRate (k : ℝ) : Waves :=
  ⟨fun t => (Real.pi*(hDamp-k):ℝ) + I * Real.pi * t.val, by fun_prop⟩

def phaseWave (k : ℝ) (s : ℂ) := NormedSpace.exp (s • phaseRate k)

theorem phaseWave_apply (k : ℝ) (s : ℂ) (t : Spectrum) :
    phaseWave k s t = exp (s * phaseRate k t) :=
  exponential_apply (s • phaseRate k) t

theorem scaledDirect_eq (S : SpectralMap) (k : ℝ) :
    scaledDirect S k hDamp = fun s : ℝ => (S (phaseWave k s)).re := by
  funext s
  have he : phaseWave k s = (weight (hDamp-k) s:ℂ) • phaseFunction s := by
    apply ContinuousMap.ext
    intro t
    rw [phaseWave_apply]
    change exp _ = (weight _ _:ℂ) * exp _
    rw [weight, ofReal_exp, ← Complex.exp_add]
    congr 1
    change (s:ℂ) * (((Real.pi*(hDamp-k):ℝ):ℂ) + I * Real.pi * t.val) = _
    push_cast
    ring
  rw [he, map_smul, smul_eq_mul, re_ofReal_mul]
  rfl

theorem spectral_deriv2 (S : SpectralMap) (F : ℂ → Waves) (G : Waves)
    (h : ∀ z, HasDerivAt F (F z * G) z) (s : ℝ) :
    deriv (deriv (fun t : ℝ => (S (F t)).re)) s = (S (F s * G ^ 2)).re := by
  have he : deriv (fun t : ℝ => (S (F t)).re) = fun t : ℝ => (S (F t * G)).re :=
    funext fun t => (S.hasFDerivAt.comp_hasDerivAt _ (h t)).real_of_complex.deriv
  rw [he, sq, ← mul_assoc]
  exact (S.hasFDerivAt.comp_hasDerivAt _ ((h s).mul_const G)).real_of_complex.deriv

theorem direct_deriv2 (S : SpectralMap) (k s : ℝ) :
    deriv (deriv (scaledDirect S k hDamp)) s =
      (S (phaseWave k s * phaseRate k ^ 2)).re := by
  rw [scaledDirect_eq]
  exact spectral_deriv2 S _ _ (hasDerivAt_exp_smul_const _) s

theorem dual_deriv2 (S : SpectralMap) {k : ℝ} (hk : 0 < k) (s : ℝ) :
    deriv (deriv (dual S k hDamp hk)) s =
      (S (transformedFunction k hDamp hk s * zetaFunction k hDamp hk ^ 2)).re :=
  spectral_deriv2 S _ _ (transformedFunction_hasDerivAt k hDamp hk) s

def phaseHat (k s t : ℝ) :=
  ((Real.pi*(hDamp-k))^2 + (Real.pi*t)^2) * weight (hDamp-k) s

def waveHat (k s X : ℝ) :=
  Real.pi^2 * shift k hDamp X * √X * Real.exp (-rate k hDamp X*s)

def dualHat (k s t : ℝ) := waveHat k s (Xwave k t)

theorem phaseHat_eq (k s : ℝ) (t : Spectrum) :
    ‖(phaseWave k s * phaseRate k ^ 2) t‖ = phaseHat k s t.val := by
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, norm_pow,
    Complex.sq_norm, phaseWave_apply, Complex.norm_exp]
  simp [phaseRate, phaseHat, Complex.normSq_apply, weight, mul_comm, sq]

theorem dualHat_eq {k : ℝ} (hk : 0 < k) (hk' : k = HDamp ∨ k = hDamp)
    (s : ℝ) (t : Spectrum) :
    ‖(transformedFunction k hDamp hk s * zetaFunction k hDamp hk ^ 2) t‖ =
      dualHat k s t.val := by
  rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul, norm_pow,
    transformedFunction_apply, transformed_norm hk]
  change _ * ‖I * Real.pi * zeta k hDamp t.val‖^2 = _
  have hc : 0 ≤ 4/3 - 2*k*hDamp := by rcases hk' with rfl|rfl <;> norm_num [hDamp,HDamp]
  have ht := Xwave_pos hk t.val
  have h0 : 0 ≤ shift k hDamp (Xwave k t.val) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc ht.le)
  rw [zeta_norm hk, speed, mul_pow, Real.sq_sqrt h0, dualHat, waveHat]
  ring

theorem waveHat_antitone {s : ℝ} (hs : 1 ≤ s) :
    AntitoneOn (waveHat hDamp s) (Ici Xmin) := by
  intro x hx y _ hy
  have hx0 := (Xwave_pos hDamp_pos (5/6)).trans_le (mem_Ici.mp hx)
  have hc : 0 ≤ 4/3 - 2*hDamp*hDamp := by norm_num [hDamp]
  let u := (y-x)/x
  have he : √y ≤ √x * Real.exp (u/2) := by
    simpa [u] using sqrt_affine_exp hx0 hy (le_refl (0:ℝ)) (zero_le_one : (0:ℝ) ≤ 1)
  have hd : shift hDamp hDamp y ≤ shift hDamp hDamp x * Real.exp u :=
    affine_exp hx0 hy (sq_nonneg _) hc
  have hx1 : 3/2 ≤ Real.pi*hDamp*s*x := by
    have hp : 0 < Real.pi*hDamp := mul_pos Real.pi_pos hDamp_pos
    calc
      _ ≤ Real.pi*hDamp*Xmin := Xmin_bound.le
      _ ≤ Real.pi*hDamp*x := mul_le_mul_of_nonneg_left hx hp.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le hs) hx0.le]
  have hf : u + u/2 + -rate hDamp hDamp y*s ≤ -rate hDamp hDamp x*s := by
    have hm : (3/2)*(y-x)/x ≤ Real.pi*hDamp*s*(y-x) := by
      rw [div_le_iff₀ hx0]
      nlinarith [mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hy)]
    unfold u rate
    rw [mul_div_assoc] at hm
    linarith
  have hpos : 0 ≤ shift hDamp hDamp x := add_nonneg (sq_nonneg _) (mul_nonneg hc hx0.le)
  unfold waveHat
  calc
    _ ≤ Real.pi^2 * (shift hDamp hDamp x * Real.exp u) * (√x*Real.exp (u/2)) *
        Real.exp (-rate hDamp hDamp y*s) := by gcongr
    _ = Real.pi^2 * shift hDamp hDamp x * √x *
        Real.exp (u + u/2 + -rate hDamp hDamp y*s) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

def peak (s : ℝ) := dualHat hDamp s (if s = 0 then 0 else 5/6)

theorem peak_bound (s : ℝ) (hs : s = 0 ∨ 1 ≤ s) (t : Spectrum) :
    dualHat hDamp s t.val ≤ peak s := by
  rcases hs with rfl|hs
  · have ht : Xwave hDamp t.val ≤ Xwave hDamp 0 := by
      apply div_le_div_of_nonneg_left (by norm_num) (waveDen_pos hDamp_pos _)
      unfold waveDen
      nlinarith
    have hc : 0 ≤ 4/3 - 2*hDamp*hDamp := by norm_num [hDamp]
    have h0 := Xwave_pos hDamp_pos 0
    simp only [peak, dualHat, waveHat, mul_zero, Real.exp_zero, mul_one, ↓reduceIte, shift]
    gcongr
  · have he : Xmin ≤ Xwave hDamp t.val := Xwave_anti hDamp_pos (abs_le.mpr t.property)
    rw [peak, ite_eq_right (by linarith : s ≠ 0)]
    exact waveHat_antitone hs (mem_Ici.mpr le_rfl) he he

theorem phaseHat_bound {k : ℝ} (hk : hDamp ≤ k) {s t : ℝ} (hs : s ≤ t) (x : Spectrum) :
    ‖(phaseWave k t * phaseRate k ^ 2) x‖ ≤ phaseHat k s |x.val| := by
  rw [phaseHat_eq, phaseHat, phaseHat, mul_pow Real.pi |x.val|, sq_abs, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (mul_nonpos_of_nonneg_of_nonpos
    Real.pi_pos.le (sub_nonpos.mpr hk)))

theorem dualHat_bound {k : ℝ} (hk : 0 < k) (hk' : k = HDamp ∨ k = hDamp)
    {s t : ℝ} (hs : s ≤ t) (x : Spectrum) :
    ‖(transformedFunction k hDamp hk t * zetaFunction k hDamp hk ^ 2) x‖ ≤ dualHat k s |x.val| := by
  rw [dualHat_eq hk hk', dualHat, dualHat, waveHat, waveHat,
    show Xwave k |x.val| = Xwave k x.val by simp [Xwave,waveDen]]
  have hc : 0 ≤ 4/3 - 2*k*hDamp := by rcases hk' with rfl|rfl <;> norm_num [hDamp,HDamp]
  have ht := Xwave_pos hk x.val
  have h0 : 0 ≤ shift k hDamp (Xwave k x.val) :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc ht.le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs
    (neg_nonpos.mpr (rate_pos hk' (abs_le.mpr x.property)).le))

def L_direct (s : ℝ) := finiteCap (phaseHat HDamp s)
def L_dual (s : ℝ) := finiteCap (dualHat HDamp s)
def T_direct := tailCap (fun _ => (Real.pi * (5/6))^2)
def T_dual (s : ℝ) := tailCap (fun _ => peak s)
def Vhat (s : ℝ) := atomCap fourierCoeff (dualHat hDamp s) / 2
def L (s : ℝ) := (L_direct s + L_dual s) / 2
def T (s : ℝ) := (T_direct + T_dual s) / 2

lemma curv_sum {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : CurvatureBound f s a) (hg : CurvatureBound g s b) :
    CurvatureBound (fun t => f t + g t) s (a+b) := by
  refine ⟨fun t ht => (hf.smooth t ht).add (hg.smooth t ht), ?_⟩
  intro t ht
  have hd (u : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u t) : DifferentiableAt ℝ (deriv u) t :=
    (hu.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have he : deriv (fun x => f x + g x) =ᶠ[𝓝 t] (fun x => deriv f x + deriv g x) := by
    filter_upwards [(hf.smooth t ht).eventually (by decide),
      (hg.smooth t ht).eventually (by decide)] with x h₁ h₂
    exact deriv_fun_add (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))
  rw [he.deriv_eq, deriv_fun_add (hd f (hf.smooth t ht)) (hd g (hg.smooth t ht)), mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound t ht) (hg.bound t ht))

lemma curv_mul {f : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (c : ℝ)
    (hf : CurvatureBound f s a) : CurvatureBound (fun t => c * f t) s (|c| * a) := by
  refine ⟨fun t ht => contDiffAt_const.mul (hf.smooth t ht), ?_⟩
  intro t ht
  have he : deriv (fun x => c * f x) =ᶠ[𝓝 t] (fun x => c * deriv f x) := by
    filter_upwards [(hf.smooth t ht).eventually (by decide)] with x h
    exact ((h.differentiableAt (by decide)).hasDerivAt.const_mul c).deriv
  have hd := (((hf.smooth t ht).derivWithin (m := 1) (by decide)).differentiableAt
    (by decide)).hasDerivAt
  rw [he.deriv_eq, (hd.const_mul c).deriv, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf.bound t ht) (abs_nonneg _)

lemma curv_neg {f : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (hf : CurvatureBound f s a) :
    CurvatureBound (fun t => -f t) s a := by
  simpa using curv_mul (-1) hf

lemma curv_sub {f g : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : CurvatureBound f s a) (hg : CurvatureBound g s b) :
    CurvatureBound (fun t => f t - g t) s (a+b) := by
  simpa only [sub_eq_add_neg] using curv_sum hf (curv_neg hg)

end LJMod36Operators
end
