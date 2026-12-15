import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Conjectures.LJCrystallization.Lean.LJBochnerKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter LJBochnerKernel
open scoped Topology

noncomputable section

namespace LJMod36AtomicCert

def laplaceWeight (ℓ α : ℝ) : ℝ :=
  (Real.pi ^ 6 / (120 * ℓ ^ 12)) * α ^ 5 - (Real.pi ^ 3 / ℓ ^ 6) * α ^ 2

def Vlong (ℓ r : ℝ) : ℝ :=
  ∫ α in Ioc (0 : ℝ) 1, laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)

def Vshort (ℓ r : ℝ) : ℝ :=
  ∫ α in Ioi (1 : ℝ), laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)

def Wshort (ℓ k : ℝ) : ℝ :=
  ∫ β in Ioi (1 : ℝ), (laplaceWeight ℓ β⁻¹ / β) * Real.exp (-Real.pi * β * k ^ 2)

private def moment (n : ℕ) (c x : ℝ) := x ^ n * Real.exp (-c * x)

private theorem moment_integrable (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (moment n c) (Ioi 0) := by
  change IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-c * x)) (Ioi 0)
  simpa only [Real.rpow_natCast, Real.rpow_one] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ))
      zero_lt_one hc)

private theorem moment_integral (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), moment n c x = (n.factorial : ℝ) / c ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ)) hc
  simp only [div_one, mul_one] at h
  rw [Real.rpow_neg hc.le, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_succ, Real.rpow_natCast] at h
  simp only [Real.rpow_natCast, Real.rpow_one] at h
  exact h.trans (by rw [div_eq_mul_inv, mul_comm])

private theorem weighted_moments (ℓ r : ℝ) :
    (fun α => laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)) =
    (fun α => Real.pi ^ 6 / (120 * ℓ ^ 12) * moment 5 (Real.pi * r ^ 2) α -
      Real.pi ^ 3 / ℓ ^ 6 * moment 2 (Real.pi * r ^ 2) α) := by
  funext α
  simp only [moment, laplaceWeight, show -Real.pi * α * r ^ 2 = -(Real.pi * r ^ 2) * α by ring]
  ring

theorem lj_laplace_integral_exact {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    ∫ α in Ioi (0 : ℝ), laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2) =
      ljPotential (ℓ * r) := by
  have hc : 0 < Real.pi * r ^ 2 := by positivity
  rw [weighted_moments, integral_sub ((moment_integrable 5 hc).const_mul _)
    ((moment_integrable 2 hc).const_mul _), integral_const_mul, integral_const_mul,
    moment_integral 5 hc, moment_integral 2 hc]
  norm_num [ljPotential, Nat.factorial]
  field_simp [Real.pi_ne_zero, hℓ.ne', hr.ne']

theorem lj_laplace_split {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    Vlong ℓ r + Vshort ℓ r = ljPotential (ℓ * r) := by
  have hc : 0 < Real.pi * r ^ 2 := by positivity
  have hi : IntegrableOn (fun α => laplaceWeight ℓ α * Real.exp (-Real.pi * α * r ^ 2)) (Ioi 0) := by
    rw [weighted_moments]
    exact ((moment_integrable 5 hc).const_mul _).sub ((moment_integrable 2 hc).const_mul _)
  rw [Vlong, Vshort, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    Ioc_union_Ioi_eq_Ioi zero_le_one, lj_laplace_integral_exact hℓ hr]

def envelopeKernel (b h : ℝ) (w : ℝ → ℝ) (s α : ℝ) : ℝ :=
  w α * (Real.pi * (α / b - h)) ^ 2 * Real.exp (-Real.pi * (α / b - h) * s)

theorem vshort_and_wshort_second_deriv_envelope_antitone (w : ℝ → ℝ)
    (hw : ∀ α ∈ Ioi (1 : ℝ), 0 ≤ w α)
    (hi : ∀ s ∈ Ioi (0 : ℝ), IntegrableOn (envelopeKernel (√3 / 2) (17/50) w s) (Ioi 1)) :
    AntitoneOn (fun s => ∫ α in Ioi (1 : ℝ), envelopeKernel (√3 / 2) (17/50) w s α) (Ioi 0) := by
  intro s hs t ht hst
  apply setIntegral_mono_on (hi t ht) (hi s hs) measurableSet_Ioi
  intro α hα
  have hb : 0 < √3 / 2 := by positivity
  have hα' : 1 < α := hα
  have hrate : 0 ≤ α / (√3 / 2) - 17 / 50 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hb).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_nonneg (√3 - 2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw α hα) (sq_nonneg _))
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hst (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hrate)

section Banach

variable {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

theorem neumann_series_invertible (K : T →L[ℝ] T) (hK : ‖K‖ < 1) (y : T) :
    ∃ x : T, x - K x = y ∧ (∀ z, z - K z = y → z = x) ∧ ‖x‖ ≤ ‖y‖ / (1 - ‖K‖) := by
  have hbij := ((1 - K).isUnit_iff_bijective).mp (isUnit_one_sub_of_norm_lt_one hK)
  obtain ⟨x, hx⟩ := hbij.2 y
  change x - K x = y at hx
  refine ⟨x, hx, fun z hz => hbij.1 (hz.trans hx.symm : z - K z = x - K x), ?_⟩
  have he : x = y + K x := sub_eq_iff_eq_add.mp hx
  have hn : ‖x‖ ≤ ‖y‖ + ‖K‖ * ‖x‖ :=
    calc ‖x‖ = ‖y + K x‖ := congrArg norm he
         _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (K.le_opNorm x) _)
  apply (le_div_iff₀ (sub_pos.mpr hK)).mpr
  linarith

end Banach

/-- Local smoothness and a pointwise bound on half the second derivative. -/
structure CurvatureBound (f : ℝ → ℝ) (S : Set ℝ) (M : ℝ) : Prop where
  smooth : ∀ t ∈ S, ContDiffAt ℝ 2 f t
  bound : ∀ t ∈ S, |deriv (deriv f) t| ≤ 2 * M

private theorem CurvatureBound.restrict {f : ℝ → ℝ} {S U : Set ℝ} {M : ℝ}
    (h : CurvatureBound f S M) (hU : U ⊆ S) : CurvatureBound f U M :=
  ⟨fun t ht => h.smooth t (hU ht), fun t ht => h.bound t (hU ht)⟩

theorem deleted_jet_abs_le {φ : ℝ → ℝ} {m v M : ℝ}
    (hf : CurvatureBound φ (uIcc m (m + v)) M) (h0 : φ m = 0) (h1 : deriv φ m = 0) :
    |φ (m + v)| ≤ M * v ^ 2 := by
  by_cases he : m = m + v
  · have : v = 0 := by linarith
    simp [this, h0]
  have hc : ContDiffOn ℝ 2 φ (uIcc m (m + v)) :=
    fun x hx => (hf.smooth x hx).contDiffWithinAt
  obtain ⟨x, hx, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he hc
  have hd := ((hf.smooth _ left_mem_uIcc).differentiableAt (by decide)).hasDerivAt
  have hdw := hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc he _ left_mem_uIcc)
  simp only [h1] at hdw
  norm_num [taylorWithinEval_succ, iteratedDerivWithin_one, hdw, h0, iteratedDeriv_succ,
    Nat.factorial] at h
  rw [h, abs_div, abs_mul, abs_of_nonneg (sq_nonneg v)]
  have hb := hf.bound x (Ioo_subset_Icc_self hx)
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg v), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem deleted_jet_sign_transfer {J Jtilde ΔJ : ℝ → ℝ} {m v c M : ℝ}
    (hJ : J (m + v) = Jtilde (m + v) + ΔJ (m + v))
    (hf : CurvatureBound ΔJ (uIcc m (m + v)) M) (h0 : ΔJ m = 0) (h1 : deriv ΔJ m = 0)
    (ht : c * v ^ 2 ≤ Jtilde (m + v)) (hc : M ≤ c) : 0 ≤ J (m + v) := by
  have h := (abs_le.mp (deleted_jet_abs_le hf h0 h1)).1
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg v)]

private theorem slope_from_one {f : ℝ → ℝ} {M t : ℝ}
    (hf : CurvatureBound f (Icc 0 1) M) (h1 : deriv f 1 = 0) (ht : t ∈ Icc 0 1) :
    -(2 * M) * (1 - t) ≤ deriv f t := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) : DifferentiableAt ℝ (deriv f) x :=
    ((hf.smooth x hx).derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have h := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => (abs_le.mp (hf.bound x (interior_subset hx))).2) t ht 1
    (right_mem_Icc.mpr zero_le_one) ht.2
  linarith

theorem origin_slope_transfer_nonneg {J Jtilde ΔJ : ℝ → ℝ} {δ M0 c0 : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hJ : ∀ t ∈ Icc 0 δ, J t = Jtilde t + ΔJ t)
    (h0 : J 0 = 0) (h1 : deriv ΔJ 1 = 0) (hf : CurvatureBound ΔJ (Icc 0 1) M0)
    (ht : ∀ t ∈ Icc 0 δ, HasDerivAt Jtilde (deriv Jtilde t) t)
    (hslope : ∀ t ∈ Icc 0 δ, c0 ≤ deriv Jtilde t) (hc : 2 * M0 ≤ c0) :
    ∀ s ∈ Icc 0 δ, 0 ≤ J s := by
  have hM := (abs_nonneg _).trans (hf.bound 1 (right_mem_Icc.mpr zero_le_one))
  have hsub : Icc (0 : ℝ) δ ⊆ Icc 0 1 := Icc_subset_Icc_right hδ1
  have hd (t : ℝ) (ht' : t ∈ Icc 0 δ) := (ht t ht').add
    ((hf.smooth t (hsub ht')).differentiableAt (by decide)).hasDerivAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 δ)
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).hasDerivWithinAt) (by
      intro t ht'
      have h := interior_subset ht'
      have hlow := slope_from_one hf h1 (hsub h)
      nlinarith [hslope t h, mul_nonneg hM h.1])
  intro s hs
  have hz := left_mem_Icc.mpr hδ.le
  simpa only [Pi.add_apply, ← hJ 0 hz, ← hJ s hs, h0] using hm hz hs hs.1

theorem origin_interval_error_bounds {ΔJ : ℝ → ℝ} {M0 : ℝ}
    (hf : CurvatureBound ΔJ (Icc 0 1) M0) (hz : 0 ≤ ΔJ 0) (h0 : ΔJ 1 = 0)
    (h1 : deriv ΔJ 1 = 0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    -M0 * s * (2 - s) ≤ ΔJ s ∧ -M0 * (1 - s) ^ 2 ≤ ΔJ s := by
  let g (t : ℝ) := ΔJ t + M0 * t * (2 - t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt g
      (deriv ΔJ t + (M0 * (2 - t) - M0 * t)) t := by
    dsimp [g]
    convert ((hf.smooth t ht).differentiableAt (by decide)).hasDerivAt.add
      (((hasDerivAt_id t).const_mul M0).mul ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t))) using 1
    · rfl
    · simp [sub_eq_add_neg]
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h)).hasDerivWithinAt) (by
      intro t ht
      linarith [slope_from_one hf h1 (interior_subset ht)])
  have h := hm (left_mem_Icc.mpr zero_le_one) hs hs.1
  change ΔJ 0 + _ ≤ ΔJ s + _ at h
  have hseg : uIcc 1 (1 + (s - 1)) ⊆ Icc 0 1 := by
    rw [add_sub_cancel]; exact uIcc_subset_Icc (right_mem_Icc.mpr zero_le_one) hs
  have habs := (abs_le.mp (deleted_jet_abs_le (hf.restrict hseg) h0 h1)).1
  simp only [add_sub_cancel] at habs
  constructor <;> nlinarith

theorem sin_div_x_log_deriv_antitone {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    x⁻¹ ^ 2 - (Real.sin x)⁻¹ ^ 2 ≤ 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  exact sub_nonpos.mpr (pow_le_pow_left₀ (inv_nonneg.mpr hx.1.le)
    (inv_anti₀ hs (Real.sin_le hx.1.le)) _)

theorem sine_sq_factor_log_concave {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, 0 < g t) (hc : ConcaveOn ℝ (Icc a b) (Real.log ∘ g))
    {s : ℝ} (hs : s ∈ Icc a b) : min (g a) (g b) ≤ g s := by
  have hab := hs.1.trans hs.2
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hseg : s ∈ segment ℝ a b := by simpa [segment_eq_Icc hab] using hs
  have h := hc.min_le_of_mem_segment ha hb hseg
  change min (Real.log (g a)) (Real.log (g b)) ≤ Real.log (g s) at h
  rcases le_total (g a) (g b) with he | he
  · rwa [min_eq_left he, ← Real.log_le_log_iff (hg a ha) (hg s hs),
      ← min_eq_left (Real.log_le_log (hg a ha) he)]
  · rwa [min_eq_right he, ← Real.log_le_log_iff (hg b hb) (hg s hs),
      ← min_eq_right (Real.log_le_log (hg b hb) he)]

theorem unbounded_tail_nonneg_of_barrier {J J0 P : ℝ → ℝ} {C_abs bar K s m : ℝ}
    (hC : 0 ≤ C_abs) (hJ : J s = C_abs * P s + J0 s)
    (hf : CurvatureBound J0 (uIcc m s) K) (h0 : J0 m = 0) (h1 : deriv J0 m = 0)
    (hp : bar * (s - m) ^ 2 ≤ P s) (hbar : K ≤ C_abs * bar) : 0 ≤ J s := by
  have hseg : CurvatureBound J0 (uIcc m (m + (s - m))) K := by simpa using hf
  have h := (abs_le.mp (deleted_jet_abs_le hseg h0 h1)).1
  simp at h
  nlinarith [mul_le_mul_of_nonneg_left hp hC, mul_le_mul_of_nonneg_right hbar (sq_nonneg (s-m))]

theorem poisson_equilibrium_zero_gap (f fhat : Point2 → ℝ) (E_lat R_dual : ℝ → ℝ)
    {e : ℝ} (hE : HasDerivAt E_lat 0 1) (he : E_lat 1 = e)
    (hP : ∀ l > 0, f 0 + 2 * E_lat l = l⁻¹ ^ 2 * fhat 0 + R_dual l)
    (hz : R_dual 1 = 0) (hd : HasDerivAt R_dual 0 1) :
    fhat 0 = 0 ∧ -(1 / 2 : ℝ) * f 0 = e := by
  have hl := (hE.const_mul 2).const_add (f 0)
  have hr := ((((hasDerivAt_id (1 : ℝ)).inv (by norm_num)).pow 2).mul_const (fhat 0)).add hd
  have hnear : (fun x => f 0 + 2 * E_lat x) =ᶠ[𝓝 (1 : ℝ)]
      (fun x => x⁻¹ ^ 2 * fhat 0 + R_dual x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx using hP x hx
  have h := (hl.congr_of_eventuallyEq hnear.symm).unique hr
  norm_num at h
  have h0 := hP 1 zero_lt_one
  simp [hz, he] at h0
  constructor <;> linarith

section Schur

variable {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

private def Mode (R : F →L[ℝ] F) (B : T →L[ℝ] F) (Q : F →L[ℝ] T) (D : T →L[ℝ] T)
    (y : T) (p : F) (w : T) : Prop := p = R p + B w ∧ w = Q p + D w + y

private theorem solve_mode [CompleteSpace T]
    (R L : F →L[ℝ] F) (B : T →L[ℝ] F) (Q : F →L[ℝ] T) (D : T →L[ℝ] T)
    (hr : (1 - R).comp L = 1) (hl : L.comp (1 - R) = 1)
    {N b β δ d : ℝ} (hL : ‖L‖ ≤ N) (hB : ‖B‖ ≤ b) (hQ : ‖Q‖ ≤ β) (hD : ‖D‖ ≤ δ)
    (hρ : δ + b * β * N < 1) (y : T) (hy : ‖y‖ ≤ d) :
    ∃ p w, Mode R B Q D y p w ∧
      (∀ p' w', Mode R B Q D y p' w' → p' = p ∧ w' = w) ∧
      ‖w‖ ≤ d / (1 - (δ + b * β * N)) ∧ ‖p‖ ≤ N * b * (d / (1 - (δ + b * β * N))) := by
  have hN0 := (norm_nonneg L).trans hL
  have hb0 := (norm_nonneg B).trans hB
  have hβ0 := (norm_nonneg Q).trans hQ
  have hd0 := (norm_nonneg y).trans hy
  let K := D + Q.comp (L.comp B)
  have hK : ‖K‖ ≤ δ + b * β * N := by
    calc ‖K‖ ≤ ‖D‖ + ‖Q.comp (L.comp B)‖ := norm_add_le _ _
         _ ≤ ‖D‖ + ‖Q‖ * (‖L‖ * ‖B‖) := by
           gcongr
           exact (Q.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (L.opNorm_comp_le _) (norm_nonneg _))
         _ ≤ δ + β * (N * b) := by gcongr
         _ = _ := by ring
  obtain ⟨w, hw, hu, hnorm⟩ := neumann_series_invertible K (hK.trans_lt hρ) y
  have hbnd : ‖w‖ ≤ d / (1 - (δ + b * β * N)) := by
    refine hnorm.trans ?_
    gcongr
  refine ⟨L (B w), w, ⟨?_, ?_⟩, ?_, hbnd, ?_⟩
  · have h := DFunLike.congr_fun hr (B w)
    change L (B w) - R (L (B w)) = B w at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  · change w - (D w + Q (L (B w))) = y at hw
    linear_combination (norm := abel) hw
  · rintro p' w' ⟨hp', hw'⟩
    have h : (1 - R) p' = B w' := by
      change p' - R p' = B w'
      linear_combination (norm := abel) hp'
    have hp : L (B w') = p' := (congrArg L h).symm.trans (DFunLike.congr_fun hl p')
    have hwe : w' = w := hu w' (by
      change w' - (D w' + Q (L (B w'))) = y
      rw [hp]
      linear_combination (norm := abel) hw')
    exact ⟨hwe ▸ hp.symm, hwe⟩
  · calc ‖L (B w)‖ ≤ ‖L‖ * (‖B‖ * ‖w‖) :=
           (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
         _ ≤ N * (b * (d / (1 - (δ + b * β * N)))) := by gcongr
         _ = _ := by ring

structure BlockValues (F T : Type*) where
  u1 : F
  u2 : F
  w1 : T
  w2 : T

def CoupledSystem (R : F →L[ℝ] F) (B : T →L[ℝ] F) (C A : F →L[ℝ] T) (D : T →L[ℝ] T)
    (r1 r2 : F) (s1 s2 : T) (z : BlockValues F T) : Prop :=
  z.u1 = R z.u2 + B z.w2 + r1 ∧ z.u2 = R z.u1 + B z.w1 + r2 ∧
  z.w1 = C z.u2 + D z.w2 - A z.u1 + s1 ∧ z.w2 = C z.u1 + D z.w1 - A z.u2 + s2

private def reconstruct (a1 a2 p m : F) (v t : T) : BlockValues F T :=
  ⟨a1 + (1/2 : ℝ) • (p + m), a2 + (1/2 : ℝ) • (p - m),
    (1/2 : ℝ) • (v + t), (1/2 : ℝ) • (v - t)⟩

private theorem half_norms (x y : F) {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
    ‖(1/2 : ℝ) • (x + y)‖ ≤ 1/2 * (X + Y) ∧ ‖(1/2 : ℝ) • (x - y)‖ ≤ 1/2 * (X + Y) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  constructor <;> gcongr
  · exact (norm_add_le _ _).trans (add_le_add hx hy)
  · exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem schur_neumann_coupled_system [CompleteSpace T]
    (R : F →L[ℝ] F) (B : T →L[ℝ] F) (C A : F →L[ℝ] T) (D : T →L[ℝ] T)
    (Lplus Lminus : F →L[ℝ] F)
    (hpr : (1 - R).comp Lplus = 1) (hpl : Lplus.comp (1 - R) = 1)
    (hmr : (1 + R).comp Lminus = 1) (hml : Lminus.comp (1 + R) = 1)
    {Nplus Nminus bB beta delta dp dm : ℝ}
    (hLp : ‖Lplus‖ ≤ Nplus) (hLm : ‖Lminus‖ ≤ Nminus) (hB : ‖B‖ ≤ bB)
    (hCA : ‖C‖ + ‖A‖ ≤ beta) (hD : ‖D‖ ≤ delta)
    (hρp : delta + bB * beta * Nplus < 1) (hρm : delta + bB * beta * Nminus < 1)
    (r1 r2 : F) (s1 s2 : T) (a1 a2 : F)
    (ha1 : a1 = R a2 + r1) (ha2 : a2 = R a1 + r2)
    (hdp : ‖(C - A) (a1 + a2) + (s1 + s2)‖ ≤ dp)
    (hdm : ‖(-C - A) (a1 - a2) + (s1 - s2)‖ ≤ dm) :
    let ep := dp / (1 - (delta + bB * beta * Nplus))
    let em := dm / (1 - (delta + bB * beta * Nminus))
    ∃ z, CoupledSystem R B C A D r1 r2 s1 s2 z ∧
      (∀ z', CoupledSystem R B C A D r1 r2 s1 s2 z' → z' = z) ∧
      ‖z.w1‖ ≤ 1/2 * (ep + em) ∧ ‖z.w2‖ ≤ 1/2 * (ep + em) ∧
      ‖z.u1 - a1‖ ≤ 1/2 * (Nplus * bB * ep + Nminus * bB * em) ∧
      ‖z.u2 - a2‖ ≤ 1/2 * (Nplus * bB * ep + Nminus * bB * em) := by
  dsimp only
  obtain ⟨p, v, ⟨hp, hv⟩, hup, hvb, hpb⟩ := solve_mode R Lplus B (C - A) D hpr hpl hLp hB
    ((norm_sub_le _ _).trans hCA) hD hρp _ hdp
  obtain ⟨m, t, ⟨hm, ht⟩, hum, htb, hmb⟩ := solve_mode (-R) Lminus (-B) (-C - A) (-D)
    (by simpa using hmr) (by simpa using hml) hLm (by simpa using hB)
    ((norm_sub_le _ _).trans (by simpa using hCA)) (by simpa using hD) hρm _ hdm
  simp only [sub_apply, neg_apply, map_add, map_sub] at hv hm ht
  refine ⟨reconstruct a1 a2 p m v t, ?_, ?_, (half_norms v t hvb htb).1,
    (half_norms v t hvb htb).2, ?_, ?_⟩
  · unfold CoupledSystem reconstruct
    simp only [map_add, map_sub, map_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := module) ha1 + (1/2 : ℝ) • hp + (1/2 : ℝ) • hm
    · linear_combination (norm := module) ha2 + (1/2 : ℝ) • hp - (1/2 : ℝ) • hm
    · linear_combination (norm := module) (1/2 : ℝ) • hv + (1/2 : ℝ) • ht
    · linear_combination (norm := module) (1/2 : ℝ) • hv - (1/2 : ℝ) • ht
  · rintro z ⟨h1, h2, h3, h4⟩
    obtain ⟨hpa, hva⟩ := hup ((z.u1 - a1) + (z.u2 - a2)) (z.w1 + z.w2) (by
      unfold Mode
      simp only [sub_apply, map_add, map_sub]
      constructor
      · linear_combination (norm := abel) h1 + h2 - ha1 - ha2
      · linear_combination (norm := abel) h3 + h4)
    obtain ⟨hma, hta⟩ := hum ((z.u1 - a1) - (z.u2 - a2)) (z.w1 - z.w2) (by
      unfold Mode
      simp only [sub_apply, neg_apply, map_sub]
      constructor
      · linear_combination (norm := abel) h1 - h2 - ha1 + ha2
      · linear_combination (norm := abel) h3 - h4)
    rw [← hpa, ← hma, ← hva, ← hta]
    cases z
    unfold reconstruct
    congr 1 <;> module
  · simpa [reconstruct] using (half_norms p m hpb hmb).1
  · simpa [reconstruct] using (half_norms p m hpb hmb).2

end Schur

def Nplus : ℝ := 1616/100
def Nminus : ℝ := 389/100
def bB : ℝ := 335
def beta : ℝ := 25/10^11
def delta : ℝ := 23/10^9
def KTV : ℝ := 127/10^9
def C_abs : ℝ := 116604/10^6
def sumNormA : ℝ := 92
def YT_sum : ℝ := 1/10^25

def rhoPlus := delta + bB * beta * Nplus
def rhoMinus := delta + bB * beta * Nminus

def plusTail (β : ℝ) := (YT_sum + β * sumNormA) / (1 - rhoPlus)
def minusTail (β : ℝ) := (YT_sum + β * sumNormA + 2 * C_abs * KTV) / (1 - rhoMinus)
def finiteError (β : ℝ) := (Nplus * bB * plusTail β + Nminus * bB * minusTail β) / 2

/-- The separate upper bounds on C and A from the certificate allow a tighter residual. -/
def betaResidual : ℝ := 245/10^12
def a_tail_bound := (plusTail beta + minusTail beta) / 2
def delta_af_bound := finiteError betaResidual

theorem lj_mod36_contraction_certified :
    rhoPlus < 14/10^7 ∧ rhoMinus < 4/10^7 ∧ rhoPlus < 1 ∧ rhoMinus < 1 := by
  norm_num [rhoPlus, rhoMinus, delta, bB, beta, Nplus, Nminus]

theorem lj_mod36_tail_and_finite_error_certified :
    a_tail_bound < 38/10^9 ∧ delta_af_bound < 96/10^6 ∧
    (7/10^15 : ℝ) + 244473/10^15 ≤ betaResidual ∧ betaResidual ≤ beta ∧
    96/10^6 < finiteError beta := by
  norm_num [a_tail_bound, delta_af_bound, finiteError, plusTail, minusTail, rhoPlus, rhoMinus,
    delta, bB, beta, betaResidual, Nplus, Nminus, sumNormA, YT_sum, C_abs, KTV]

/-- The two-sided solution with the certificate's operator and residual bounds. -/
theorem lj_mod36_schur_error_bounds {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    (R : F →L[ℝ] F) (B : T →L[ℝ] F) (C A : F →L[ℝ] T) (D : T →L[ℝ] T)
    (Lp Lm : F →L[ℝ] F)
    (hpr : (1 - R).comp Lp = 1) (hpl : Lp.comp (1 - R) = 1)
    (hmr : (1 + R).comp Lm = 1) (hml : Lm.comp (1 + R) = 1)
    (hLp : ‖Lp‖ ≤ Nplus) (hLm : ‖Lm‖ ≤ Nminus) (hB : ‖B‖ ≤ bB) (hD : ‖D‖ ≤ delta)
    (hC : ‖C‖ ≤ 7/10^15) (hA : ‖A‖ ≤ 244473/10^15)
    (r1 r2 : F) (s1 s2 : T) (a1 a2 : F)
    (ha1 : a1 = R a2 + r1) (ha2 : a2 = R a1 + r2)
    (ha : ‖a1‖ + ‖a2‖ ≤ sumNormA) (hs : ‖s1 + s2‖ ≤ YT_sum)
    (hd : ‖s1 - s2‖ ≤ YT_sum + 2 * C_abs * KTV) :
    ∃ z, CoupledSystem R B C A D r1 r2 s1 s2 z ∧
      (∀ z', CoupledSystem R B C A D r1 r2 s1 s2 z' → z' = z) ∧
      ‖z.w1‖ ≤ a_tail_bound ∧ ‖z.w2‖ ≤ a_tail_bound ∧
      ‖z.u1 - a1‖ ≤ delta_af_bound ∧ ‖z.u2 - a2‖ ≤ delta_af_bound := by
  obtain ⟨_, _, htight, hcoarse, _⟩ := lj_mod36_tail_and_finite_error_certified
  have hCA := (add_le_add hC hA).trans htight
  have hq (Q : F →L[ℝ] T) (x : F) (hQ : ‖Q‖ ≤ betaResidual) (hx : ‖x‖ ≤ sumNormA) :
      ‖Q x‖ ≤ betaResidual * sumNormA :=
    (Q.le_opNorm x).trans (mul_le_mul hQ hx (norm_nonneg _) ((norm_nonneg _).trans hQ))
  have hp := hq (C - A) (a1 + a2) ((norm_sub_le _ _).trans hCA) ((norm_add_le _ _).trans ha)
  have hm := hq (-C - A) (a1 - a2) ((norm_sub_le _ _).trans (by simpa using hCA))
    ((norm_sub_le _ _).trans ha)
  have hdp : ‖(C - A) (a1 + a2) + (s1 + s2)‖ ≤ YT_sum + betaResidual * sumNormA :=
    (norm_add_le _ _).trans (by linarith)
  have hdm : ‖(-C - A) (a1 - a2) + (s1 - s2)‖ ≤
      YT_sum + betaResidual * sumNormA + 2 * C_abs * KTV := (norm_add_le _ _).trans (by linarith)
  obtain ⟨z, hz, hu, hw1, hw2, hf1, hf2⟩ := schur_neumann_coupled_system R B C A D Lp Lm
    hpr hpl hmr hml hLp hLm hB (hCA.trans hcoarse) hD lj_mod36_contraction_certified.2.2.1
    lj_mod36_contraction_certified.2.2.2 r1 r2 s1 s2 a1 a2 ha1 ha2 hdp hdm
  have htail : 1/2 * (plusTail betaResidual + minusTail betaResidual) ≤ a_tail_bound := by
    norm_num [a_tail_bound, plusTail, minusTail, YT_sum, sumNormA, betaResidual, beta, rhoPlus,
      rhoMinus, delta, bB, Nplus, Nminus, C_abs, KTV]
  have hfinite : 1/2 * (Nplus * bB * plusTail betaResidual + Nminus * bB * minusTail betaResidual) =
      delta_af_bound := by unfold delta_af_bound finiteError; ring
  exact ⟨z, hz, hu, hw1.trans htail, hw2.trans htail, hf1.trans_eq hfinite, hf2.trans_eq hfinite⟩

/-- Outward rational upper bounds on the two curvature columns of the certificate. -/
def finiteColumn (s : ℝ) : ℝ :=
  if 23 ≤ s then 22/10^6 else if 29/2 ≤ s then 46/10000 else if 12 ≤ s then 22/1000
  else if 2 ≤ s then 1373/100 else if 1 ≤ s then 4502/100 else 1498

def tailColumn (s : ℝ) : ℝ :=
  if 12 ≤ s then 408 else if 2 ≤ s then 773 else if 1 ≤ s then 1137 else 25971

def tail_curv_err (s : ℝ) := finiteColumn s * delta_af_bound + tailColumn s * a_tail_bound

theorem lj_mod36_curvature_envelopes_certified :
    tail_curv_err 0 < 145/1000 ∧ tail_curv_err 1 < 44/10000 ∧
    tail_curv_err 2 < 14/10000 ∧ tail_curv_err 12 < 18/10^6 ∧
    tail_curv_err (29/2) < 16/10^6 ∧ tail_curv_err 23 < 16/10^6 := by
  norm_num [tail_curv_err, finiteColumn, tailColumn, a_tail_bound, delta_af_bound, finiteError,
    plusTail, minusTail, rhoPlus, rhoMinus, delta, bB, beta, betaResidual, Nplus, Nminus,
    sumNormA, YT_sum, C_abs, KTV]

def firstTailRemainder : ℝ := 46/10000 * 51 + 13/10000 * C_abs + 408 * (38/10^9) + 1/10^14
def lastTailRemainder : ℝ := 22/10^6 * 51 + 4/10^6 * C_abs + 408 * (38/10^9) + 1/10^20

theorem lj_mod36_unbounded_tail_barriers_certified :
    firstTailRemainder < C_abs * (313/100) ∧ lastTailRemainder < C_abs * (54/1000) ∧
    (3/2) * firstTailRemainder < C_abs * (313/100) ∧
    (11/2) * lastTailRemainder < C_abs * (54/1000) := by
  norm_num [firstTailRemainder, lastTailRemainder, C_abs]

/-- Periodic barrier with double zeros in the represented residue classes. -/
def sineProduct (s : ℝ) : ℝ :=
  ∏ a ∈ mod36Residues, (2 * Real.sin (Real.pi / 36 * (s - (a : ℝ)))) ^ 2

def shellParameter (u : Point2) : ℝ := (√3 / 2) * ‖u‖ ^ 2

def shellWeight (s : ℝ) : ℝ := Real.exp (Real.pi * (17/50) * s)

/-- Inputs for one radial slack. The finite reference, correction, and tail remainder are
    functions on the squared-radius coordinate of the unit-covolume lattice. -/
structure AtomicBarriers (J : ℝ → ℝ) (start : ℝ) where
  finitePart : ℝ → ℝ
  correction : ℝ → ℝ
  remainder : ℝ → ℝ
  split : ∀ s > 0, J s = finitePart s + correction s
  finiteCells : ∀ s > start, s ≤ 29/2 → ∃ m : ℕ, (m : ℤ) % 36 ∈ mod36Residues ∧
    correction m = 0 ∧ deriv correction m = 0 ∧
    CurvatureBound correction (uIcc (m : ℝ) s) (tail_curv_err (min (m : ℝ) s)) ∧
    tail_curv_err (min (m : ℝ) s) * (s - m) ^ 2 ≤ finitePart s
  tailSplit : ∀ s ≥ 29/2, J s = C_abs * sineProduct s + remainder s
  tailCells : ∀ s ≥ 29/2, ∃ m : ℕ, (m : ℤ) % 36 ∈ mod36Residues ∧
    remainder m = 0 ∧ deriv remainder m = 0 ∧
    CurvatureBound remainder (uIcc (m : ℝ) s)
      (if s < 23 then firstTailRemainder else lastTailRemainder) ∧
    (if s < 23 then 313/100 else 54/1000) * (s - m) ^ 2 ≤ sineProduct s

private theorem AtomicBarriers.nonneg {J : ℝ → ℝ} {start s : ℝ} (H : AtomicBarriers J start)
    (hs : 0 < s) (hstart : start < s) : 0 ≤ J s := by
  by_cases h : s ≤ 29/2
  · obtain ⟨m, _, h0, h1, hM, hc⟩ := H.finiteCells s hstart h
    have he : (m : ℝ) + (s - m) = s := by ring
    exact he ▸ deleted_jet_sign_transfer (m := (m : ℝ)) (v := s - m)
      (by simpa only [he] using H.split s hs) (by simpa only [he] using hM) h0 h1
      (by simpa only [he] using hc) le_rfl
  · have hle := le_of_not_ge h
    obtain ⟨m, _, h0, h1, hM, hc⟩ := H.tailCells s hle
    apply unbounded_tail_nonneg_of_barrier (by norm_num [C_abs]) (H.tailSplit s hle) hM h0 h1 hc
    split_ifs
    · exact lj_mod36_unbounded_tail_barriers_certified.1.le
    · exact lj_mod36_unbounded_tail_barriers_certified.2.1.le

/-- Conditional certificate theorem. The primal and dual radial slacks are related to the
    Fourier pair at every positive radius. Equilibrium also determines the dual value at zero. -/
theorem lj2d_zero_gap_crystallization_master
    (Z6 Z12 ℓ : ℝ) (hℓ : 0 < ℓ) (f fhat : Point2 → ℝ) (hint : Integrable fhat)
    (hinv : ∀ u, f u = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ))
    (E_lat R_dual JR JH : ℝ → ℝ)
    (hE : HasDerivAt E_lat 0 1) (he : E_lat 1 = e_tri Z6 Z12)
    (hPoisson : ∀ l > 0, f 0 + 2 * E_lat l = l⁻¹ ^ 2 * fhat 0 + R_dual l)
    (hz : R_dual 1 = 0) (hd : HasDerivAt R_dual 0 1)
    (realSlack : ∀ u ≠ 0, JR (shellParameter u) =
      shellWeight (shellParameter u) * (ljPotential (ℓ * ‖u‖) - f u))
    (dualSlack : ∀ u, JH (shellParameter u) = shellWeight (shellParameter u) * fhat u)
    (Hreal : AtomicBarriers JR 0) (Hdual : AtomicBarriers JH (1/25))
    (originSplit : JH 0 = Hdual.finitePart 0 + Hdual.correction 0)
    (originCurv : CurvatureBound Hdual.correction (Icc 0 1) (tail_curv_err 0))
    (originJet : deriv Hdual.correction 1 = 0)
    (originSlope : ∀ s ∈ Icc 0 (1/25 : ℝ),
      HasDerivAt Hdual.finitePart (deriv Hdual.finitePart s) s ∧ 44 ≤ deriv Hdual.finitePart s)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hupper : ∀ N ≥ 1, ∃ X : Fin N → Point2, CollisionFree X ∧
      ljEnergy X / N ≤ e_tri Z6 Z12 + ε N) :
    (∀ N ≥ 1, ∀ X : Fin N → Point2, CollisionFree X → e_tri Z6 Z12 ≤ ljEnergy X / N) ∧
    Tendsto E_min atTop (𝓝 (e_tri Z6 Z12)) := by
  obtain ⟨hzero, hgap⟩ := poisson_equilibrium_zero_gap f fhat E_lat R_dual hE he hPoisson hz hd
  have hpos (u : Point2) (hu : u ≠ 0) : 0 < shellParameter u :=
    mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hu) _)
  have hw (s : ℝ) : 0 < shellWeight s := Real.exp_pos _
  have hminor (u : Point2) (hu : u ≠ 0) : f u ≤ ljPotential (ℓ * ‖u‖) := by
    have h := Hreal.nonneg (hpos u hu) (hpos u hu)
    rw [realSlack u hu] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (hw _))
  have hJh0 : JH 0 = 0 := by simpa [shellParameter, hzero] using dualSlack 0
  have horigin := origin_slope_transfer_nonneg (δ := (1/25 : ℝ)) (by norm_num) (by norm_num)
    (fun t ht => (eq_or_lt_of_le ht.1).elim (fun e => e ▸ originSplit) (Hdual.split t))
    hJh0 originJet originCurv (fun t ht => (originSlope t ht).1) (fun t ht => (originSlope t ht).2)
    (by linarith [lj_mod36_curvature_envelopes_certified.1])
  have hfourier (u : Point2) : 0 ≤ fhat u := by
    by_cases hu : u = 0
    · simp [hu, hzero]
    have hs := hpos u hu
    have h : 0 ≤ JH (shellParameter u) := by
      by_cases hh : shellParameter u ≤ 1/25
      · exact horigin _ ⟨hs.le, hh⟩
      · exact Hdual.nonneg hs (lt_of_not_ge hh)
    rw [dualSlack u] at h
    exact nonneg_of_mul_nonneg_right h (hw _)
  have lower (N : ℕ) (hN : 1 ≤ N) (X : Fin N → Point2) (hX : CollisionFree X) :=
    hgap ▸ bochner_lj_lower_bound_rescaled hN X hX ℓ hℓ f fhat hint hfourier hinv hminor
  exact ⟨lower, thermodynamic_limit_of_vanishing_upper_error _ lower ε hε hupper⟩

end LJMod36AtomicCert
