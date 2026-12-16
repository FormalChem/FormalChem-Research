import Stage7CClosure.PhaseMatrix

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def blend (p q u : ℝ) :=
  ∫ v in (0:ℝ)..1, Real.exp (-u * ((1-v)*p+v*q))

/-- No division by u is used, including at the zero Lobatto endpoint. -/
theorem secant (p q u : ℝ) :
    (q-p) * u * blend p q u = Real.exp (-(p*u)) - Real.exp (-(q*u)) := by
  let f := fun v : ℝ => Real.exp (-u * ((1-v)*p+v*q))
  have hd (v : ℝ) : HasDerivAt f (-((q-p)*u)*f v) v := by
    have h := (((((hasDerivAt_id' v).const_sub 1).mul_const p).add
      ((hasDerivAt_id' v).mul_const q)).const_mul (-u)).exp
    convert h using 1
    simp only [f,Pi.add_apply]
    ring
  have hf : Continuous fun v => -((q-p)*u)*f v := by unfold f; fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun v _ => hd v) (hf.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hh
  simp only [f,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add,neg_mul] at hh
  unfold blend
  rw [mul_comm p u, mul_comm q u]
  simp only [neg_mul]
  linarith only [hh]

theorem blend_has {p q u : ℝ} {P Q : Box} (hp : Has P (Real.exp (-(p*u))))
    (hq : Has Q (Real.exp (-(q*u)))) : Has (hull P Q) (blend p q u) := by
  let l := val (min P.lo Q.lo)
  let r := val (max P.hi Q.hi)
  let f := fun v : ℝ => Real.exp (-u * ((1-v)*p+v*q))
  have hf : Continuous f := by unfold f; fun_prop
  have hp' : l ≤ Real.exp (-(p*u)) ∧ Real.exp (-(p*u)) ≤ r :=
    ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left _ _)) upos.le) hp.1,
      hp.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) upos.le)⟩
  have hq' : l ≤ Real.exp (-(q*u)) ∧ Real.exp (-(q*u)) ≤ r :=
    ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) upos.le) hq.1,
      hq.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) upos.le)⟩
  have hw (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : l ≤ f v ∧ f v ≤ r := by
    unfold f
    rcases le_total (p*u) (q*u) with h|h
    · exact ⟨hq'.1.trans (Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hv.2)])),
        (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h hv.1])).trans hp'.2⟩
    · exact ⟨hp'.1.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h hv.1])),
        (Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hv.2)])).trans hq'.2⟩
  have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1) (by norm_num)
    (intervalIntegrable_const (c := l)) (hf.intervalIntegrable _ _) (fun v hv => (hw v hv).1)
  have h2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1) (by norm_num)
    (hf.intervalIntegrable _ _) (intervalIntegrable_const (c := r)) (fun v hv => (hw v hv).2)
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at h1 h2
  exact ⟨h1,h2⟩

def splitQuotient (D : Box) (d w : ℝ) := if confluent D then 0 else w/d

theorem quotient_has {D W : Box} {d w : ℝ} (h : Has D d) (g : Has W w) :
    Has (signedDiv W D) (splitQuotient D d w) := by
  simp only [splitQuotient,confluent,signedDiv,decide_eq_true_eq]
  split
  · rename_i hd
    rw [ite_eq_right (by omega)]
    exact g.div h hd
  · split
    · rename_i hd
      rw [ite_eq_right (by omega)]
      simpa only [neg_div_neg_eq] using g.neg.div h.neg
        (show 0 < D.neg.lo from neg_pos.mpr hd)
    · rw [ite_eq_left (by omega)]
      exact zero_has

theorem decomposed {D : Box} {p q : ℝ} (u w : ℝ) (h : Has D (q-p)) :
    splitQuotient D (q-p) w * Real.exp (-(p*u)) -
    splitQuotient D (q-p) w * Real.exp (-(q*u)) +
    (if confluent D then w*u*blend p q u else 0) = w*u*blend p q u := by
  by_cases hd : confluent D = true
  · simp [splitQuotient,hd]
  have hn : q-p ≠ 0 := by
    intro e
    rw [e] at h
    have hl := (div_le_iff₀ upos).mp h.1
    have hr := (le_div_iff₀ upos).mp h.2
    rw [zero_mul] at hl hr
    have hl : D.lo ≤ 0 := by exact_mod_cast hl
    have hr : 0 ≤ D.hi := by exact_mod_cast hr
    exact hd (by simp [confluent,hl,hr])
  simp only [splitQuotient,ite_eq_right hd,add_zero,← mul_sub,← secant]
  field_simp

end Stage7C.Phase
