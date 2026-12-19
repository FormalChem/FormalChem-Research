import Stage8Universal.Analytic.Fourier
import Stage8Universal.Analytic.Transfer

noncomputable section
namespace Stage8Universal.Laguerre
open Real MeasureTheory Set PerdewSunSchurPSD
open scoped RealInnerProductSpace
set_option maxHeartbeats 260000

variable (α W : ℝ) (cs : List ℤ)

def rate (a : ℝ) := 1 / (6 * α * |a|)

def amp (a t : ℝ) := √(W/(8*π)) * rate α a * feature cs (rate α a * t)

def K (a b r : ℝ) := W/2 * ∫ t in Ioi (0:ℝ),
  window cs (rate α a*t) * window cs (rate α b*t) * sinc (t*r)

theorem K_symm (a b r : ℝ) : K α W cs a b r = K α W cs b a r := by
  unfold K
  simp_rw [mul_comm (window cs (rate α a*_)) (window cs (rate α b*_))]

theorem K_scale (a b r s : ℝ) (hs : 0 < s) :
    K α W cs (s*a) (s*b) (r/s) = s * K α W cs a b r := by
  let f (t : ℝ) := window cs (rate α a*t) * window cs (rate α b*t) * sinc (t*r)
  have h := integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hs)
  rw [mul_zero, inv_inv, smul_eq_mul] at h
  have e (x t : ℝ) : rate α (s*x)*t = rate α x*(s⁻¹*t) := by
    simp only [rate,abs_mul,abs_of_pos hs,div_eq_mul_inv,mul_inv_rev]; ring
  unfold K
  simp_rw [e, show ∀ t, t*(r/s) = s⁻¹*t*r from fun t => by ring]
  change W/2 * (∫ t in Ioi (0:ℝ), f (s⁻¹*t)) = s * (W/2 * ∫ t in Ioi (0:ℝ), f t)
  rw [h]
  ring

theorem amp_measurable :
    Measurable (fun z : ℝ × Space => amp α W cs z.1 ‖z.2‖) := by
  have hc (i : ℕ) : Continuous (series i cs) := by
    induction cs generalizing i with
    | nil => simp only [series]; fun_prop
    | cons c cs ih =>
      simp only [series, L]
      have := ih (i+1)
      fun_prop
  have := (hc 0).measurable
  unfold amp feature rate
  fun_prop

theorem amp_bounded (hα : 0 < α) (k : Space) : ∃ B : ℝ, ∀ a, ‖amp α W cs a ‖k‖‖ ≤ B := by
  obtain ⟨b,hb⟩ := (controlled_window cs).2
  by_cases hk : k = 0
  · exact ⟨0,fun a => by simp [hk,amp,feature]⟩
  have hk' := norm_pos_iff.mpr hk
  refine ⟨‖√(W/(8*π)) / ‖k‖‖ * b, fun a => ?_⟩
  rw [show amp α W cs a ‖k‖ = √(W/(8*π)) / ‖k‖ * window cs (rate α a * ‖k‖) by
    unfold amp window; field_simp, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (by unfold rate; positivity)) (norm_nonneg _)

theorem amp_int (hα : 0 < α) (a : ℝ) :
    Integrable (fun k : Space => amp α W cs a ‖k‖ ^ 2) := by
  apply (integrable_fun_norm_addHaar volume (f := fun t => amp α W cs a t ^ 2)).2
  simp only [Space, finrank_euclideanSpace_fin, smul_eq_mul]
  by_cases ha : a = 0
  · simp [ha,amp,rate]
  have hr : 0 < rate α a := by unfold rate; positivity
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t => window cs t ^ 2) 0 hr).mpr
    (by rw [mul_zero]; exact window_int cs)
  refine (h.const_mul (√(W/(8*π))^2)).congr (.of_forall fun t => ?_)
  simp only [window,amp]
  ring

theorem amp_cos (hα : 0 < α) (hW : 0 ≤ W) (a b : ℝ) (w : Space) :
    K α W cs a b ‖w‖ =
      ∫ k : Space, amp α W cs a ‖k‖ * amp α W cs b ‖k‖ * cos ⟪w,k⟫ := by
  have hi : Integrable (fun k : Space => amp α W cs a ‖k‖ * amp α W cs b ‖k‖ * cos ⟪w,k⟫) := by
    have hm (c : ℝ) : Measurable (fun k : Space => amp α W cs c ‖k‖) := by
      have aux := (amp_measurable α W cs).comp (show Measurable (fun k : Space => (c,k)) by fun_prop)
      simpa only [Function.comp_def] using aux
    apply ((amp_int α W cs hα a).add (amp_int α W cs hα b)).mono'
    · exact (((hm a).mul (hm b)).mul (by fun_prop)).aestronglyMeasurable
    · refine .of_forall fun k => ?_
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      nlinarith [sq_nonneg (|amp α W cs a ‖k‖| - |amp α W cs b ‖k‖|),
        sq_abs (amp α W cs a ‖k‖),sq_abs (amp α W cs b ‖k‖)]
  rw [polar_cos _ _ _ hi, K, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only [amp, window]
  have hp := Real.pi_pos
  have hh := Real.sq_sqrt (show 0 ≤ W/(8*π) by positivity)
  field_simp at hh
  linear_combination (-(t^2 * rate α a * rate α b * feature cs (rate α a*t) *
    feature cs (rate α b*t) * sinc (t*‖w‖))/2) * hh

def row (hα : 0 < α) (hW : 0 ≤ W) : FourierRow where
  amplitude a k := amp α W cs a ‖k‖
  kernel := K α W cs
  mass := K α W cs 1 1 0
  measurable := amp_measurable α W cs
  bounded := amp_bounded α W cs hα
  square := by
    intro a ha
    refine ⟨amp_int α W cs hα a, ?_⟩
    rcases ha.eq_or_lt with h|h
    · simp [← h,amp,rate]
    have e := amp_cos α W cs hα hW a a 0
    simp only [norm_zero, inner_zero_left, cos_zero, mul_one, ← pow_two] at e
    have e' := K_scale α W cs 1 1 0 a h
    rw [mul_one,zero_div] at e'
    exact e.symm.trans (e'.trans (mul_comm _ _))
  fourier := amp_cos α W cs hα hW

theorem K_slice (hα : 0 < α) {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) :
    K α W cs 1 θ u =
      W * rowG cs ((α*u)/(α*(θ*u)+α*u)) ((α*(θ*u))/(α*(θ*u)+α*u))
        (6*(α*(θ*u))*(α*u)/(α*(θ*u)+α*u)) / (2*u) := by
  let q := 6*α*θ/(1+θ)
  let a := (α*u)/(α*(θ*u)+α*u)
  let b := (α*(θ*u))/(α*(θ*u)+α*u)
  have hq : 0 < q := by unfold q; positivity
  have ha : rate α θ*q = a := by
    unfold rate a q; rw [abs_of_pos hθ]; field_simp; ring
  have hb : rate α 1*q = b := by
    unfold rate b q; rw [abs_one]; field_simp; ring
  have hw : 6*(α*(θ*u))*(α*u)/(α*(θ*u)+α*u) = q*u := by
    unfold q; field_simp; ring
  let f (t : ℝ) := window cs (rate α 1*t) * window cs (rate α θ*t) * sinc (t*u)
  have h := integral_comp_mul_left_Ioi f 0 hq
  rw [mul_zero, smul_eq_mul, ← div_eq_inv_mul, eq_div_iff hq.ne'] at h
  rw [K, hw]
  change W/2 * (∫ t in Ioi (0:ℝ), f t) = W * rowG cs a b (q*u) / (2*u)
  rw [← h, rowG, ← integral_mul_const, ← integral_const_mul, ← integral_const_mul,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  dsimp only [f,window]
  rw [← mul_assoc _ q t, hb, ← mul_assoc (rate α θ) q t, ha,
    Real.sinc_of_ne_zero (by positivity), show q*t*u = q*u*t by ring]
  field_simp

variable (wd : ℕ) (hα : 0 < α)

def rows (α : ℝ) (wd : ℕ) (hα : 0 < α) :
    (fs : List Core.Factor) → Fin fs.length → FourierRow
  | [], i => Fin.elim0 i
  | f::fs, i => Fin.cases
      (row α (f.weight / (wd:ℝ)) f.coeff hα (by positivity)) (rows α wd hα fs) i

theorem gram_cons (f : Core.Factor) (fs : List Core.Factor) (a b r : ℝ) :
    gram (rows α wd hα (f::fs)) a b r =
      K α (f.weight / (wd:ℝ)) f.coeff a b r + gram (rows α wd hα fs) a b r := by
  unfold gram
  change (∑ i : Fin (fs.length + 1), (rows α wd hα (f::fs) i).kernel a b r) = _
  rw [Fin.sum_univ_succ]
  simp [rows,row]

theorem gram_slice (fs : List Core.Factor) {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) :
    gram (rows α wd hα fs) 1 θ u = G wd fs (α*u) (α*(θ*u)) / (2*u) := by
  induction fs with
  | nil => simp [gram,G,kernelSum]
  | cons f fs ih =>
    rw [gram_cons, K_slice _ _ _ hα hθ hu, ih]
    unfold G
    rw [kernelSum,add_div]

def reduction (hα : 0 < α) (fs : List Core.Factor) (T : ℕ) (ps : List Core.Piece)
    (hd : 0 < wd)
    (hc : Profile.ChartsHold (G wd fs) (((Core.energyDen wd + Core.energy fs : ℕ) : ℝ) /
      Core.energyDen wd) ps T) :
    Reduction α (((Core.energyDen wd + Core.energy fs : ℕ) : ℝ) / Core.energyDen wd) T ps where
  rank := fs.length
  rows := rows α wd hα fs
  G := G wd fs
  symm a b r := by
    apply Finset.sum_congr rfl
    intro i _
    clear hc
    induction fs with
    | nil => exact Fin.elim0 i
    | cons f fs ih =>
      cases i using Fin.cases with
      | zero => simpa only [rows, Fin.cases_zero, row] using K_symm α (f.weight/(wd:ℝ)) f.coeff a b r
      | succ i => simpa only [rows, Fin.cases_succ] using ih i (Finset.mem_univ i)
  scale a b r s hs := by
    unfold gram
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    clear hc
    induction fs with
    | nil => exact Fin.elim0 i
    | cons f fs ih =>
      cases i using Fin.cases with
      | zero => simpa only [rows, Fin.cases_zero, row] using K_scale α (f.weight/(wd:ℝ)) f.coeff a b r s hs
      | succ i => simpa only [rows, Fin.cases_succ] using ih i (Finset.mem_univ i)
  slice _ _ h _ k := gram_slice α wd hα fs h k
  bound y x hx hxy := by
    have hd' : (Core.energyDen wd:ℝ) ≠ 0 := by unfold Core.energyDen; positivity
    rw [Nat.cast_add,add_div,div_self hd']
    exact add_le_add le_rfl ((le_abs_self _).trans (G_bound wd fs hx (hx.trans_le hxy)))
  charts := hc

end Stage8Universal.Laguerre
