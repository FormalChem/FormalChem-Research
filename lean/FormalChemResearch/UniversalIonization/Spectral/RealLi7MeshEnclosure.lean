module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7MeshEnclosure.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian Set
open scoped InnerProductSpace ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
open Li7.Interval
namespace Li7.Interval
open Sample
theorem reciprocal_moments {l r : Sample} (hl : 0 < l.val) (hr : l.val < r.val) (a : ℤ) :
    ((r/l).logRatio a).val = (∫ x in l.val..r.val, 1/x) ∧
    (1/l-1/r).val = (∫ x in l.val..r.val, 1/x^2) := by
  have hp := hl.trans hr
  have hi : ∀ x ∈ uIcc l.val r.val, x ≠ 0 := by
    rw [uIcc_of_le hr.le]
    exact fun x hx => (hl.trans_le hx.1).ne'
  constructor
  · rw [val_logRatio,val_div,Real.log_div hp.ne' hl.ne']
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun x hx => by simpa [one_div] using Real.hasDerivAt_log (hi x hx)
    exact (continuousOn_const.div continuousOn_id hi).intervalIntegrable
  rw [val_sub,val_div,val_div,val_num,Nat.cast_one,
    show 1/l.val - 1/r.val = -r.val⁻¹ - -l.val⁻¹ by rw [one_div,one_div];ring]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹) ?_ ?_
  · intro x hx
    convert ((hasDerivAt_id' x).inv (hi x hx)).neg using 1
    ring
  exact (continuousOn_const.div (continuousOn_id.pow 2) fun x hx =>
    pow_ne_zero _ (hi x hx)).intervalIntegrable

/-- The second-order estimate is uniform in the source radius, so the
same error survives integration against any normalized core density. -/
theorem shell_average {l r s : ℝ} (hl : 0 ≤ l) (hr : l < r) (hs : 0 < s) :
    let x := (l+r)/2
    (∫ u in l..r, LiScreen.shell u s) ≤
      (r-l)*(LiScreen.shell x s + if l = 0 then r-l else (r-l)^2/(12*l)) := by
  intro x
  have hp := hl.trans_lt hr
  have hx : 0 < x := by unfold x;linarith
  obtain ⟨a,ha⟩ := LiMesh.shell_tangent hx hs
  let f (u : ℝ) := LiScreen.shell x s + a*(u-x) + (u-x)^2/(2*x)
  let F (u : ℝ) := LiScreen.shell x s*u + a*(u-x)^2/2 + (u-x)^3/(6*x)
  have hd (u : ℝ) : HasDerivAt F (f u) u := by
    have d := hasDerivAt_id' u
    convert ((d.const_mul (LiScreen.shell x s)).add
      ((((d.sub_const x).pow 2).const_mul a).div_const 2)).add
      (((d.sub_const x).pow 3).div_const (6*x)) using 1
    unfold f
    norm_num
    field_simp
    ring
  have hi := (show Continuous f by unfold f;fun_prop).intervalIntegrable l r (μ := volume)
  have hshell : IntervalIntegrable (fun u => LiScreen.shell u s) volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    have he : LiMesh.dr.restrict (Ioc l r) = volume.restrict (Ioc l r) := by
      change (volume.restrict (Ioi (0:ℝ))).restrict (Ioc l r) = _
      rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left
        (show Ioc l r ⊆ Ioi 0 from fun _ h => hl.trans_lt h.1)]
    have hm := (LiMesh.shell_meas hs).restrict (s := Ioc l r)
    rw [he] at hm
    refine (integrableOn_const (C := (5:ℝ)) (s := Ioc l r) (μ := volume)
      measure_Ioc_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hu' := LiMesh.shell_range (hl.trans_lt hu.1) hs
    exact (Real.norm_of_nonneg hu'.1).trans_le hu'.2
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo hr.le hshell hi
    (fun u hu => by
      have ht := (abs_le.mp (ha u (hl.trans_lt hu.1))).2
      unfold f
      rw [show (u-x)^2/(2*x) = 1/x*((u-x)^2/2) by field_simp]
      linarith only [ht])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi] at hb
  refine hb.trans ?_
  have he : F r - F l = (r-l)*(LiScreen.shell x s + (r-l)^2/(24*x)) := by
    unfold F
    generalize LiScreen.shell x s = c
    field_simp
    unfold x
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr.le)
  apply add_le_add_right
  split
  · next h => rw [div_le_iff₀ (by positivity)];unfold x;subst l;nlinarith
  · next h =>
    have hl' := lt_of_le_of_ne hl (Ne.symm h)
    exact div_le_div₀ (sq_nonneg _) le_rfl (by positivity) (by unfold x;linarith)
open HeSpatial

/-- Transfer the shell quadrature to the physical, normalized core. -/
theorem screened_cell {u : H1} {φ : Wave} (h : CoreBound 3 u φ)
    (e : Space) (he : ‖e‖ = 1) (l r : Sample) (hl : 0 ≤ l.val) (hr : l.val < r.val)
    (first : Bool) (hf : first = true ↔ l.val = 0) :
    (∫ t in l.val..r.val, liA φ (t • e)) ≤ (r.val-l.val) * (meanBound first l r).val := by
  let c := (l.val+r.val)/2
  let μ := volume.restrict (Ioc l.val r.val)
  let w (q : P) := ‖waveFn φ q‖^2
  let F (z : ℝ × P) := LiScreen.shell z.1 ‖z.2.1‖ * w z.2
  let b := if l.val = 0 then r.val-l.val else (r.val-l.val)^2/(12*l.val)
  have hc : 0 < c := by unfold c;linarith
  have hm : Integrable w := (rep_mem h.2.2.2).norm.integrable_sq
  have hw : (∫ q, w q) = 1 := h.mass
  have ht : ∀ᵐ t ∂μ, 0 < t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => hl.trans_lt hx.1
  have hq : ∀ᵐ q : P, 0 < ‖q.1‖ :=
    (Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:Space))).mono
      fun _ hx => norm_pos_iff.mpr hx
  have hsh : ∀ t : ℝ, 0 < t → liA φ (t • e) = ∫ q, F (t,q) := by
    intro t hp
    have ht' : ‖t • e‖ = t := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg hp.le]
    rw [LiScreen.shell_average h (norm_pos_iff.mp (by rw [ht'];exact hp)),ht']
  have hi : Integrable F (μ.prod volume) := by
    have ha : AEStronglyMeasurable (fun z : ℝ × P => LiScreen.shell z.1 ‖z.2.1‖)
        (μ.prod volume) := by
      refine (show Measurable (fun z : ℝ × P =>
        (LiMesh.antideriv (z.1+‖z.2.1‖) - LiMesh.antideriv |z.1-‖z.2.1‖|)/(2*z.1*‖z.2.1‖)) by
          unfold LiMesh.antideriv;fun_prop).aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
        Measure.quasiMeasurePreserving_snd.ae hq] with z ht' hq'
      exact (LiMesh.shell_formula ht' hq').symm
    have hc5 : Integrable (fun _ : ℝ => (5:ℝ)) μ := integrableOn_const measure_Ioc_lt_top.ne
    refine (hc5.mul_prod hm).mono' (ha.mul
      (hm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae hq] with z ht' hq'
    have hh := LiMesh.shell_range ht' hq'
    have hn : 0 ≤ w z.2 := sq_nonneg _
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg hh.1 hn)]
    exact mul_le_mul_of_nonneg_right hh.2 hn
  have hj : Integrable (fun q => F (c,q)) := by
    have ha : AEStronglyMeasurable (fun q : P => LiScreen.shell c ‖q.1‖) volume := by
      refine (show Measurable (fun q : P =>
        (LiMesh.antideriv (c+‖q.1‖) - LiMesh.antideriv |c-‖q.1‖|)/(2*c*‖q.1‖)) by
          unfold LiMesh.antideriv;fun_prop).aestronglyMeasurable.congr ?_
      exact hq.mono fun _ hq' => (LiMesh.shell_formula hc hq').symm
    refine (hm.const_mul 5).mono' (ha.mul hm.aestronglyMeasurable) ?_
    filter_upwards [hq] with q hq'
    have hh := LiMesh.shell_range hc hq'
    have hn : 0 ≤ w q := sq_nonneg _
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg hh.1 hn)]
    exact mul_le_mul_of_nonneg_right hh.2 hn
  have hu := li_weight_upper h (x := c • e) (norm_pos_iff.mp (by rw [norm_smul,he,mul_one,Real.norm_of_nonneg hc.le]; exact hc))
  rw [norm_smul,he,Real.norm_of_nonneg hc.le,mul_one] at hu
  have ha : liA φ (c • e) + b ≤ (meanBound first l r).val := by
    simp only [meanBound,val_min,val_add,val_sub,val_div,val_mul,val_root,val_pow,val_num,
      Nat.cast_one,Nat.cast_ofNat,apply_ite Sample.val,hf]
    exact add_le_add hu le_rfl
  rw [intervalIntegral.integral_of_le hr.le,integral_congr_ae (ht.mono hsh),
    ← integral_prod F hi,integral_prod_symm F hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.le))
  rw [hsh c hc,show b = ∫ q, b*w q by rw [integral_const_mul,hw,mul_one],
      ← integral_add hj (hm.const_mul b),← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_right ((hj.add (hm.const_mul b)).const_mul _)
  filter_upwards [hq] with q hq'
  have hb := shell_average hl hr hq'
  rw [intervalIntegral.integral_of_le hr.le] at hb
  simp only [F,integral_mul_const,μ]
  exact (mul_le_mul_of_nonneg_right hb (show 0 ≤ w q from sq_nonneg _)).trans_eq
    (by dsimp [c,b];ring)

/-- The singular first cell uses a form estimate in place of a pointwise
supremum of 3/x. This is the source of the term 27/h in the denominator. -/
theorem origin_poincare (w : ℝ → ℝ) {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/6)
    (hw : ContDiff ℝ 1 w) (hl : w 0 = 0) (hr : w h = 0) :
    (9/(2*h^2)-27/h)*(∫ x in (0:ℝ)..h, w x^2) ≤
      (∫ x in (0:ℝ)..h, deriv w x^2)/2 - 3*(∫ x in (0:ℝ)..h, w x^2/x) := by
  let d (x : ℝ) := deriv w x
  let E := ∫ x in (0:ℝ)..h, d x^2
  have hd : Continuous d := hw.continuous_deriv le_rfl
  have hi (x : ℝ) : IntervalIntegrable (fun t => d t^2) volume 0 x :=
    (hd.pow 2).intervalIntegrable 0 x
  have he (x : ℝ) (hx : x ∈ Ioc 0 h) : w x^2/x ≤ E := by
    have hx' := hx.1
    have hv := hd.intervalIntegrable 0 x (μ := volume)
    have heq : (∫ t in (0:ℝ)..x, d t) = w x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hw.differentiable (by simp) t).hasDerivAt) hv,hl,sub_zero]
    have ha := intervalIntegral.integral_mono_on hx'.le
      ((hv.const_mul (2*x*w x)).sub (intervalIntegrable_const (c := w x^2)))
      ((hi x).const_mul (x^2)) (fun t _ => by
        change 2*x*w x*d t-w x^2 ≤ x^2*d t^2
        linarith only [sq_nonneg (x*d t-w x)])
    rw [intervalIntegral.integral_sub (hv.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,heq,sub_zero,
      smul_eq_mul,intervalIntegral.integral_const_mul] at ha
    refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hx'.le hx.2
      (ae_of_all _ fun _ => sq_nonneg _) (hi h))
    rw [div_le_iff₀ hx']
    apply le_of_mul_le_mul_left _ hx'
    linarith only [ha]
  have hb : (∫ x in (0:ℝ)..h, w x^2/x) ≤ h*E := by
    rw [intervalIntegral.integral_of_le hp.le]
    refine (integral_mono_of_nonneg ?_ (integrableOn_const (C := E) measure_Ioc_lt_top.ne)
      ((ae_restrict_mem measurableSet_Ioc).mono he)).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact div_nonneg (sq_nonneg _) hx.1.le
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hp.le,sub_zero,smul_eq_mul]
  have ha := li_cell_poincare w 0 h hp hw hl hr
  rw [sub_zero] at ha
  change _ ≤ E/2 - _
  have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1/2-3*h by linarith)
  field_simp
  unfold E d at *
  linarith only [hm,mul_le_mul_of_nonneg_left hb (sq_nonneg h)]

def positiveBox (x : Sample) := x.ok && decide (0 < x.lo)
def cellOK (radial : Bool) (i : ℕ) :=
  (i == 0 || positiveBox (point radial i)) &&
    positiveBox (point radial (i+1) - point radial i) && positiveBox (poincareDen radial i)

theorem box_pos {x : Sample} (h : positiveBox x = true) : 0 < x.val := by
  simp only [positiveBox,Bool.and_eq_true,decide_eq_true_eq] at h
  exact pos_of_mul_pos_right ((show 0 < (x.lo:ℝ) by exact_mod_cast h.2).trans_le
    (x.bound h.1).1) scale_pos.le

set_option maxHeartbeats 100000000 in
theorem cell_ok (radial : Bool) (i : ℕ) (hi : i < if radial then 152 else 54) :
    cellOK radial i = true := by
  cases radial <;> simp at hi <;> interval_cases i <;> as_aux_lemma => decide +kernel

theorem cell_enclosure (radial : Bool) (i : ℕ) (hi : i < if radial then 152 else 54) :
    (i = 0 ∨ 0 < (point radial i).val) ∧
    (point radial i).val < (point radial (i+1)).val ∧ 0 < (poincareDen radial i).val := by
  have h := cell_ok radial i hi
  simp only [cellOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  have hp := box_pos h.1.2
  rw [val_sub] at hp
  exact ⟨h.1.1.imp_right box_pos,sub_pos.mp hp,box_pos h.2⟩

end Li7.Interval
end
end AtomicIonization.Unconditional
