import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.HeliumSharp.He3Weight
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealRadialIndex

namespace W4Ionization.Unconditional
open MeasureTheory Filter Set HeliumSharp
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 800000

namespace HeConstrained

private def D (s : ℝ) := 4*s^2 + 5*s + 4
private def w (s : ℝ) := 4*s / D s
private def L (s : ℝ) := 4*(s+1)/(s*D s)
private def q (s : ℝ) := -(s-1)*L s
private def p (a s : ℝ) := s * Real.exp (-a*s)
private def m (a s : ℝ) := p a s * D s ^ 2 / (32*(s+1))
private def integrand (a s : ℝ) := Real.exp (-a*s) * (s * radialMode s)
private def F (a s : ℝ) := -(∫ t in (0:ℝ)..s, integrand a t)

private lemma D_pos (s : ℝ) : 0 < D s := by
  unfold D
  nlinarith [sq_nonneg (8*s+5)]

private lemma w_pos {s : ℝ} (hs : 0 < s) : 0 < w s :=
  div_pos (by positivity) (D_pos _)

private lemma L_pos {s : ℝ} (hs : 0 < s) : 0 < L s :=
  div_pos (by positivity) (mul_pos hs (D_pos _))

private lemma integrand_cont (a : ℝ) : Continuous (integrand a) := by
  unfold integrand radialMode
  fun_prop (disch := intro x; exact (D_pos x).ne')

private lemma bound_int : IntegrableOn (p 2) (Ioi 0) := by
  unfold p
  simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
    (by norm_num) (by norm_num) (show (0:ℝ) < 2 by norm_num))

private lemma bound {a : ℝ} (ha : 2 ≤ a) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ‖integrand a s‖ ≤ p 2 s := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  change 0 < s at hs
  have hv : |radialMode s| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ (D_pos s)).2 (by unfold D; nlinarith [sq_nonneg s]),
      (div_le_iff₀ (D_pos s)).2 (by unfold D; nlinarith)⟩
  simp only [integrand, p, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs]
  rw [mul_comm s (Real.exp _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
    (by simpa using mul_le_mul_of_nonneg_left hv hs.le) (by positivity) (by positivity)

private lemma moment_root : ∃ a ∈ Icc (2:ℝ) (15/7), exponentialMoment a = 0 := by
  have hc : ContinuousOn exponentialMoment (Icc 2 (15/7)) :=
    continuousOn_of_dominated (F := integrand)
      (fun a _ => (integrand_cont a).aestronglyMeasurable) (fun _ ha => bound ha.1)
      bound_int (Eventually.of_forall fun s => by unfold integrand; fun_prop)
  exact intermediate_value_Icc' (by norm_num) hc
    ⟨exponential_moment_signs.2.le, exponential_moment_signs.1.le⟩

private lemma F_zero (a : ℝ) : F a 0 = 0 := by simp [F]

private lemma F_deriv (a s : ℝ) : HasDerivAt (F a) (-(s-1)*p a s*w s) s := by
  have hc := integrand_cont a
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg
  convert h using 1
  · rfl
  unfold integrand radialMode p w D
  ring

private lemma F_cont (a : ℝ) : Continuous (F a) :=
  continuous_iff_continuousAt.mpr fun s => (F_deriv a s).continuousAt

private lemma F_limit {a : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0) :
    Tendsto (F a) atTop (𝓝 0) := by
  have hi : IntegrableOn (integrand a) (Ioi 0) :=
    bound_int.mono' (integrand_cont a).aestronglyMeasurable (bound ha)
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).neg
  change Tendsto (F a) atTop (𝓝 (-exponentialMoment a)) at h
  rwa [hz, neg_zero] at h

private lemma F_increasing (a : ℝ) : StrictMonoOn (F a) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) (F_cont a).continuousOn ?_
  rw [interior_Icc]
  intro s hs
  rw [(F_deriv a s).deriv]
  exact mul_pos (mul_pos (neg_pos.mpr (sub_neg.mpr hs.2)) (mul_pos hs.1 (Real.exp_pos _)))
    (w_pos hs.1)

private lemma F_one (a : ℝ) : 0 < F a 1 := by
  simpa [F_zero] using F_increasing a (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one

private lemma F_nonneg {a s : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    (hs : 0 < s) : 0 ≤ F a s := by
  rcases le_total s 1 with h | h
  · simpa [F_zero] using (F_increasing a).monotoneOn
      (left_mem_Icc.mpr zero_le_one) ⟨hs.le,h⟩ hs.le
  have ht : AntitoneOn (F a) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (F_cont a).continuousOn
      (fun x _ => (F_deriv a x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [(F_deriv a x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hx.le))
        (mul_pos hx' (Real.exp_pos _)).le) (w_pos hx').le
  apply le_of_tendsto (F_limit ha hz)
  filter_upwards [eventually_ge_atTop s] with r hr using ht h (h.trans hr) hr

private lemma w_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt w (q s * w s) s := by
  have hd : HasDerivAt D (4*(2*s^1*1)+5*1) s :=
    ((((hasDerivAt_id' s).pow 2).const_mul 4).add
      ((hasDerivAt_id' s).const_mul 5)).add_const 4
  convert ((hasDerivAt_id' s).const_mul 4).div hd (D_pos _).ne' using 1
  · rfl
  unfold q L w D
  field_simp
  ring

private lemma p_eq {s : ℝ} (a : ℝ) (hs : 0 < s) :
    p a s = 2 * L s * (m a s * w s) := by
  have := D_pos s
  unfold m L w
  field_simp
  ring

private lemma F_deriv_mul {s : ℝ} (a : ℝ) (hs : 0 < s) :
    HasDerivAt (F a) (m a s * (2*w s*(q s*w s))) s := by
  convert F_deriv a s using 1
  rw [p_eq a hs]
  unfold q
  ring

private lemma log_deriv_mono : StrictMonoOn (deriv radialLog) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun s hs => ?_) ?_
  · exact (differentiableAt_of_deriv_ne_zero
      (radial_log_convex s hs).ne').continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun s hs => radial_log_convex s hs

private lemma m_deriv {s : ℝ} (a : ℝ) (hs : 0 < s) :
    HasDerivAt (m a) ((-a - deriv radialLog s) * m a s) s := by
  have hl : DifferentiableAt ℝ radialLog s := by
    change DifferentiableAt ℝ (fun x => Real.log (16*(x+1)/(x*(4*x^2+5*x+4)^2))) s
    fun_prop (disch := positivity)
  have he : m a =ᶠ[𝓝 s] fun x => Real.exp (-a*x - radialLog x) / 2 := by
    filter_upwards [lt_mem_nhds hs] with x hx
    change m a x = Real.exp (-a*x - Real.log (16*(x+1)/(x*D x^2))) / 2
    have := D_pos x
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    unfold m p
    field_simp
    norm_num
  have hd := ((((hasDerivAt_id' s).const_mul (-a)).sub hl.hasDerivAt).exp).div_const 2
  rw [he.eq_of_nhds]
  convert hd.congr_of_eventuallyEq he using 1
  simp only [Pi.sub_apply]
  ring

private def gap (a s : ℝ) := m a s * w s ^ 2 - F a s

private lemma gap_deriv {s : ℝ} (a : ℝ) (hs : 0 < s) :
    HasDerivAt (gap a) ((-a - deriv radialLog s) * m a s * w s^2) s := by
  convert (((m_deriv a hs).mul ((w_deriv hs).pow 2)).sub (F_deriv_mul a hs)) using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma m_pos (a : ℝ) {s : ℝ} (hs : 0 < s) : 0 < m a s := by
  have := D_pos s
  unfold m p
  positivity

-- The sign of m' at s selects the endpoint. On the decreasing side,
-- gap ≥ -F and F → 0 suffice, without a separate asymptotic estimate for m.
private lemma gap_nonneg {a s : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    (hs : 0 < s) : F a s ≤ m a s * w s^2 := by
  rw [← sub_nonneg]
  change 0 ≤ gap a s
  rcases le_total (deriv radialLog s) (-a) with h | h
  · have hc : ContinuousOn (gap a) (Icc 0 s) := by
      have := F_cont a
      unfold gap m w p D
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      fun_prop (disch := positivity)
    have hm : MonotoneOn (gap a) (Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ..) hc ?_ ?_ <;> rw [interior_Icc]
      · exact fun x hx => (gap_deriv a hx.1).differentiableAt.differentiableWithinAt
      intro x hx
      rw [(gap_deriv a hx.1).deriv]
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr
        ((log_deriv_mono hx.1 hs hx.2).le.trans h)) (m_pos a hx.1).le) (sq_nonneg _)
    simpa [gap,m,p,F_zero] using hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le
  · have hm : AntitoneOn (gap a) (Ici s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun x hx => (gap_deriv a (hs.trans_le hx)).continuousAt.continuousWithinAt) ?_ ?_ <;>
        rw [interior_Ici]
      · exact fun x hx => (gap_deriv a (hs.trans hx)).differentiableAt.differentiableWithinAt
      intro x hx
      have hx' := hs.trans hx
      rw [(gap_deriv a hx').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (h.trans (log_deriv_mono hs hx' hx).le)) (m_pos a hx').le) (sq_nonneg _)
    have ht := (F_limit ha hz).neg
    rw [neg_zero] at ht
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop s] with x hx
    refine le_trans ?_ (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
    change -F a x ≤ m a x * w x^2 - F a x
    linarith only [mul_nonneg (m_pos a (hs.trans_le hx)).le (sq_nonneg (w x))]

private def J (a s : ℝ) := F a s / w s ^ 2

private lemma J_bounds {a s : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    (hs : 0 < s) : 0 ≤ J a s ∧ J a s ≤ m a s :=
  ⟨div_nonneg (F_nonneg ha hz hs) (sq_nonneg _),
    (div_le_iff₀ (pow_pos (w_pos hs) 2)).mpr (gap_nonneg ha hz hs)⟩

-- z = w J, with the divided difference filling in the value at zero.
private def z (a s : ℝ) := dslope (F a) 0 s * D s / 4

private lemma z_eq (a : ℝ) {s : ℝ} (hs : 0 < s) : z a s = F a s / w s := by
  have := D_pos s
  simp only [z, dslope_of_ne _ hs.ne', slope_def_field, F_zero, sub_zero, w]
  field_simp

private lemma z_deriv (a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (z a) ((s-1)*(L s*z a s-p a s)) s := by
  have he : z a =ᶠ[𝓝 s] F a / w := by
    filter_upwards [lt_mem_nhds hs] with t ht using z_eq a ht
  convert ((F_deriv a s).div (w_deriv hs) (w_pos hs).ne').congr_of_eventuallyEq he using 1
  rw [z_eq a hs, q]
  field_simp [(w_pos hs).ne']
  ring

private lemma z_one (a : ℝ) : 0 < z a 1 := by
  rw [z_eq a zero_lt_one]
  exact div_pos (F_one _) (w_pos zero_lt_one)

private lemma z_bounds {a s : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    (hs : 0 < s) : 0 ≤ z a s ∧ L s * z a s ≤ p a s := by
  have he : z a s = J a s * w s := by
    rw [z_eq a hs, J]
    field_simp [(w_pos hs).ne']
  obtain ⟨hj,hu⟩ := J_bounds ha hz hs
  rw [he]
  have h := w_pos hs
  have hl := L_pos hs
  refine ⟨by positivity, ?_⟩
  rw [p_eq a hs]
  exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hu h.le) (by positivity)
    (by positivity)

private lemma remainder_eq (a : ℝ) {s : ℝ} (hs : 0 < s) (ht : s ≠ 1) :
    deriv (fun t => F a t ^ 2 / w t ^ 2) s / (s-1) = 2*z a s*(L s*z a s-p a s) := by
  have he : (fun t => F a t ^ 2 / w t ^ 2) =ᶠ[𝓝 s] z a ^ 2 := by
    filter_upwards [lt_mem_nhds hs] with t ht'
    rw [Pi.pow_apply, z_eq a ht', div_pow]
  rw [he.deriv_eq, ((z_deriv a hs).pow 2).deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [sub_ne_zero.mpr ht]

private lemma remainder_nonpos {a s : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    (hs : 0 < s) (ht : s ≠ 1) :
    deriv (fun t => F a t ^ 2 / w t ^ 2) s / (s-1) ≤ 0 := by
  obtain ⟨h,hl⟩ := z_bounds ha hz hs
  rw [remainder_eq a hs ht]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl)

private lemma q_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt q (-q s^2 - radialWeight 1 s + 2*L s) s := by
  have h := hasDerivAt_id' s
  have hd : HasDerivAt D (4*(2*s^1*1)+5*1) s :=
    (((h.pow 2).const_mul 4).add (h.const_mul 5)).add_const 4
  have hl := ((h.add_const 1).const_mul 4).div (h.mul hd) (mul_pos hs (D_pos s)).ne'
  convert (h.sub_const 1).neg.mul hl using 1
  · rfl
  simp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply, q, L, radialWeight, D]
  field_simp
  ring

private lemma slope_cont {u : ℝ → ℝ} {x : ℝ} (hc : Continuous u)
    (hd : DifferentiableAt ℝ u x) : Continuous (dslope u x) :=
  continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr ⟨hc.continuousOn, hd⟩)

private lemma z_cont (a : ℝ) : Continuous (z a) := by
  have h := slope_cont (F_cont a) (F_deriv a 0).differentiableAt
  unfold z D
  fun_prop

private lemma z_zero (a : ℝ) : z a 0 = 0 := by
  simp [z, dslope_same, (F_deriv a 0).deriv, p]

-- The boundary expression in the original dependent variable u = w k.
private def B (a d : ℝ) (u : ℝ → ℝ) (s : ℝ) :=
  q s * u s ^ 2 + (u s - d*z a s)^2/(s-1)

private lemma B_cont {u : ℝ → ℝ} {a d : ℝ} (hu : Differentiable ℝ u)
    (h0 : u 0 = 0) (h1 : u 1 - d*z a 1 = 0) : Continuous (B a d u) := by
  let v (x : ℝ) := u x - d*z a x
  have hv : Continuous v := hu.continuous.sub (continuous_const.mul (z_cont _))
  have hd : DifferentiableAt ℝ v 1 :=
    (hu 1).sub ((z_deriv a zero_lt_one).differentiableAt.const_mul d)
  have h := slope_cont hu.continuous (hu 0)
  have h' := slope_cont hv hd
  have he : B a d u = fun s => -(s-1) * (4*(s+1)/D s) * dslope u 0 s * u s +
      dslope v 1 s * v s := by
    funext s
    unfold B
    congr 1
    · by_cases hs : s = 0
      · simp [hs,h0]
      simp only [q,L,dslope_of_ne _ hs,slope_def_field,h0,sub_zero]
      ring
    · change (v s)^2/(s-1) = _
      by_cases hs : s = 1
      · simp [hs, show v 1 = 0 from h1]
      simp only [dslope_of_ne _ hs, slope_def_field, show v 1 = 0 from h1, sub_zero]
      ring
  rw [he]
  have hc := hu.continuous
  have hD : Continuous D := by unfold D; fun_prop
  fun_prop (disch := intro x; exact (D_pos x).ne')

-- The last term is d² (z²)' / (s-1), where z² = F² / w².
private lemma B_deriv {u : ℝ → ℝ} (a d : ℝ) {s : ℝ} (hs : 0 < s) (ht : s ≠ 1)
    (hu : DifferentiableAt ℝ u s) :
    HasDerivAt (B a d u)
      (deriv u s ^ 2 - radialWeight 1 s * u s ^ 2 + 2*d*p a s*u s -
        (deriv u s - q s*u s - (u s-d*z a s)/(s-1))^2 +
        d^2 * (deriv (fun t => F a t ^ 2 / w t ^ 2) s / (s-1))) s := by
  rw [remainder_eq a hs ht]
  have hd := hu.hasDerivAt
  have h := hd.sub ((z_deriv a hs).const_mul d)
  have hden : s-1 ≠ 0 := sub_ne_zero.mpr ht
  convert ((q_deriv hs).mul (hd.pow 2)).add
    ((h.pow 2).div ((hasDerivAt_id' s).sub_const 1) hden) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, q]
  field_simp
  ring

private lemma inc {P : ℝ → ℝ} (hc : Continuous P) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, ∃ y, HasDerivAt P y x ∧ 0 ≤ y) : P a ≤ P b := by
  have hm : MonotoneOn P (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) hc.continuousOn ?_ ?_ <;> rw [interior_Icc]
    · intro x hx
      obtain ⟨_,hd,_⟩ := h x hx
      exact hd.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨_,hd,hy⟩ := h x hx
    rwa [hd.deriv]
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma integrate {a d : ℝ} {u P : ℝ → ℝ}
    (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    (hu : Differentiable ℝ u) (h0 : u 0 = 0) (h1 : u 1 - d*z a 1 = 0)
    (hc : Continuous P) (hp : P 0 = 0)
    (hd : ∀ s : ℝ, 0 < s → ∃ y, HasDerivAt P y s ∧
      deriv u s ^ 2 - radialWeight 1 s * u s ^ 2 + 2*d*p a s*u s ≤ y)
    {R : ℝ} (hR : 1 < R) (hr : u R = 0) : 0 ≤ P R := by
  let H := P - B a d u
  have hH : Continuous H := hc.sub (B_cont hu h0 h1)
  have hdiff (s : ℝ) (hs : 0 < s) (ht : s ≠ 1) :
      ∃ y, HasDerivAt H y s ∧ 0 ≤ y := by
    obtain ⟨y,hy,hE⟩ := hd s hs
    refine ⟨_, hy.sub (B_deriv a d hs ht (hu s)), ?_⟩
    have hrem := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (remainder_nonpos ha hz hs ht)
    linarith only [hE,hrem,sq_nonneg (deriv u s - q s*u s - (u s-d*z a s)/(s-1))]
  have hleft : H 0 ≤ H 1 := inc hH zero_le_one fun s hs => hdiff s hs.1 hs.2.ne
  have hright : H 1 ≤ H R := inc hH hR.le fun s hs =>
    hdiff s (zero_lt_one.trans hs.1) hs.1.ne'
  have hstart : H 0 = 0 := by simp [H,hp,B,h0,z_zero]
  have hend : H R ≤ P R := by
    refine sub_le_self (P R) (show 0 ≤ B a d u R from ?_)
    simp only [B,hr,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hR.le)
  exact hstart.ge.trans (hleft.trans (hright.trans hend))

private lemma scaled_enclosure {s b : ℝ} (hs : 0 < s) (hb : 1 ≤ b) (hb' : b ≤ 15/14) :
    b^2 * (25/6 * HeliumSharp.radialPotential (b*s)) ≤ radialWeight 1 s := by
  have hpos : 0 < b := by linarith
  have he : b^2 * radialWeight b (b*s) = radialWeight 1 s := by
    unfold radialWeight
    field_simp
  rw [← he]
  exact mul_le_mul_of_nonneg_left
    (full_radius_weight_enclosure _ b (mul_pos hpos hs) hb hb').le (sq_nonneg _)

private lemma potential_cont (u : RadialTestReal) :
    Continuous (fun r => HeliumSharp.radialPotential r * u.val r ^ 2) := by
  obtain ⟨hu,_,h0⟩ := u.property
  have hc := hu.continuous
  have hs := slope_cont hc (hu.differentiable (by simp) 0)
  have he : (fun r => HeliumSharp.radialPotential r * u.val r ^ 2) =
      fun r => dslope u.val 0 r * u.val r - u.val r^2 / Real.sqrt (r^2+2) := by
    funext r
    by_cases hr : r = 0
    · simp [hr,h0]
    simp only [HeliumSharp.radialPotential,dslope_of_ne _ hr,slope_def_field,h0,sub_zero]
    ring
  rw [he]
  fun_prop (disch := intro x; positivity)

private lemma potential_int (u : RadialTestReal) :
    IntegrableOn (fun r => HeliumSharp.radialPotential r * u.val r ^ 2) (Ioi 0) := by
  apply Integrable.integrableOn
  apply (potential_cont u).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro u.property.2.1.isCompact fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

private lemma deriv_int (u : RadialTestReal) :
    IntegrableOn (fun r => deriv u.val r ^ 2) (Ioi 0) := by
  apply Integrable.integrableOn
  apply ((u.property.1.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro u.property.2.1.isCompact fun x hx => ?_
  simp [deriv_of_notMem_tsupport hx]

private lemma scaled_integral {a d : ℝ} (ha : 2 ≤ a) (hz : exponentialMoment a = 0)
    {v G : ℝ → ℝ} (hv : Differentiable ℝ v) (hk : HasCompactSupport v)
    (h0 : v 0 = 0) (h1 : v 1 - d*z a 1 = 0)
    (hc : Continuous G) (hi : IntegrableOn G (Ioi 0))
    (hE : ∀ s : ℝ, 0 < s →
      deriv v s ^ 2 - radialWeight 1 s * v s ^ 2 + 2*d*p a s*v s ≤ G s) :
    0 ≤ ∫ s in Ioi (0:ℝ), G s := by
  let P (s : ℝ) := ∫ t in (0:ℝ)..s, G t
  have hd (s) : HasDerivAt P (G s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp : Continuous P := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  apply ge_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
  obtain ⟨b,hb⟩ := hk.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop (1:ℝ)] with R hR hR'
  exact integrate ha hz hv h0 h1 hp (by simp [P]) (fun s hs => ⟨_,hd s,hE s hs⟩)
    hR' (image_eq_zero_of_notMem_tsupport fun h => hR.not_ge (hb h))

private lemma real_bound (u : RadialTestReal)
    (horth : (∫ r in Ioi (0:ℝ), p 2 r * u.val r) = 0) :
    (25/6:ℝ) * (∫ r in Ioi (0:ℝ), HeliumSharp.radialPotential r * u.val r ^ 2) ≤
      ∫ r in Ioi (0:ℝ), deriv u.val r ^ 2 := by
  obtain ⟨a,⟨ha,ha'⟩,hz⟩ := moment_root
  let b := a/2
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hb' : b ≤ 15/14 := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  let v (s : ℝ) := u.val (b*s)
  let d := v 1 / z a 1
  have h1 : v 1 - d*z a 1 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (z_one a).ne').symm
  have h0 : v 0 = 0 := by simpa [v] using u.property.2.2
  have hv (s : ℝ) : HasDerivAt v (deriv u.val (b*s) * b) s :=
    (u.property.1.differentiable (by simp) (b*s)).hasDerivAt.comp s (hasDerivAt_const_mul b)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun s => (hv s).continuousAt
  have hk : HasCompactSupport v :=
    u.property.2.1.comp_homeomorph (Homeomorph.mulLeft₀ b hb0.ne')
  have ho : (∫ s in Ioi (0:ℝ), p a s * v s) = 0 := by
    have h := integral_comp_mul_left_Ioi (fun r => p 2 r * u.val r) 0 hb0
    rw [mul_zero,horth,smul_zero] at h
    have he (s : ℝ) : p 2 (b*s) * u.val (b*s) = b * (p a s * v s) := by
      unfold p v
      rw [show -2*(b*s) = -a*s by unfold b; ring]
      ring
    simp_rw [he,integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hb0.ne'
  let g (r : ℝ) := deriv u.val r ^ 2 - 25/6 * (HeliumSharp.radialPotential r * u.val r^2)
  have hc : Continuous g :=
    ((u.property.1.continuous_deriv (by simp)).pow 2).sub (continuous_const.mul (potential_cont u))
  have hi : IntegrableOn g (Ioi 0) :=
    (deriv_int u).sub ((potential_int u).const_mul _)
  have hi' : IntegrableOn (fun s => g (b*s)) (Ioi 0) := by
    rwa [integrableOn_Ioi_comp_mul_left_iff g 0 hb0,mul_zero]
  have hp : Continuous (fun s => p a s * v s) := by unfold p; fun_prop
  have hpi : IntegrableOn (fun s => p a s * v s) (Ioi 0) := by
    apply Integrable.integrableOn
    apply hp.integrable_of_hasCompactSupport
    refine HasCompactSupport.intro hk.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  let G (s : ℝ) := b^2 * g (b*s) + 2*d*(p a s * v s)
  have hgc : Continuous G :=
    (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).add (continuous_const.mul hp)
  have hgi : IntegrableOn G (Ioi 0) := (hi'.const_mul _).add (hpi.const_mul _)
  have hE (s : ℝ) (hs : 0 < s) :
      deriv v s ^ 2 - radialWeight 1 s * v s ^ 2 + 2*d*p a s*v s ≤ G s := by
    rw [(hv s).deriv]
    have hh := mul_le_mul_of_nonneg_right (scaled_enclosure hs hb hb') (sq_nonneg (v s))
    dsimp [G,g,v] at *
    linarith only [hh]
  have h := scaled_integral ha hz (fun s => (hv s).differentiableAt) hk h0 h1 hgc hgi hE
  unfold G at h
  rw [integral_add (hi'.const_mul _) (hpi.const_mul _),integral_const_mul,integral_const_mul,
    ho,mul_zero,add_zero,integral_comp_mul_left_Ioi g 0 hb0,mul_zero,smul_eq_mul] at h
  have hpos := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (pow_pos hb0 2))
    (inv_pos.mpr hb0)
  unfold g at hpos
  rw [integral_sub (deriv_int u) ((potential_int u).const_mul _),integral_const_mul] at hpos
  exact sub_nonneg.mp hpos

private lemma component_orth (T : ℂ →L[ℝ] ℝ) (u : RadialTestComplex)
    (horth : (∫ r in Ioi (0:ℝ), (p 2 r : ℂ) * u.val r) = 0) :
    (∫ r in Ioi (0:ℝ), p 2 r * (radialPart T u).val r) = 0 := by
  have hc := u.property.1.continuous
  have hi : IntegrableOn (fun r => (p 2 r : ℂ) * u.val r) (Ioi 0) := by
    apply Integrable.integrableOn
    apply Continuous.integrable_of_hasCompactSupport (by unfold p; fun_prop)
    refine HasCompactSupport.intro u.property.2.1.isCompact fun x hx => ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have h := T.integral_comp_comm hi
  rw [horth, map_zero] at h
  simpa only [← Complex.real_smul, map_smul,smul_eq_mul,radialPart,Function.comp_apply] using h

end HeConstrained
open HeConstrained

theorem real_he3_constrained_radial_weight
    (u : RadialTestComplex)
    (horth : (∫ r in Ioi (0 : ℝ), ((r * Real.exp (-2 * r) : ℝ) : ℂ) * u.val r) = 0) :
    (25 / 6 : ℝ) * (∫ r in Ioi (0 : ℝ),
        HeliumSharp.radialPotential r * ‖u.val r‖ ^ 2) ≤
      ∫ r in Ioi (0 : ℝ), ‖deriv u.val r‖ ^ 2 := by
  have hr := real_bound (radialRe u) (component_orth Complex.reCLM u horth)
  have hi := real_bound (radialIm u) (component_orth Complex.imCLM u horth)
  have h := add_le_add hr hi
  rw [← mul_add, ← integral_add (potential_int _) (potential_int _),
    ← integral_add (deriv_int _) (deriv_int _)] at h
  have hd (T : ℂ →L[ℝ] ℝ) (r : ℝ) : deriv (radialPart T u).val r = T (deriv u.val r) :=
    (T.hasFDerivAt.comp_hasDerivAt r
      ((u.property.1.differentiable (by simp) r).hasDerivAt)).deriv
  simp only [radialRe, radialIm, hd] at h
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simpa only [radialPart, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    mul_add, sq] using h

end
end W4Ionization.Unconditional
