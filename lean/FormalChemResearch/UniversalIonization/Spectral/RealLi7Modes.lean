module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Modes.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian Set
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000
open HeSpatial
namespace LiModes
open Set Li7.Interval Li7.Interval.Sample
open LiMesh (dr)
theorem total_eq {r : Bool} {w : ℝ → ℝ} {u v : ℕ → ℝ} (ha : MemLp (step r w u) 2 dr) (hb : MemLp (step r w v) 2 dr) :
    (∫ x, G r x*(step r w u x+step r w v x) ∂dr) = total r w + overlap r u v := by
  let f x := G r x*(step r w u x+step r w v x)
  have hi : Integrable f dr := (G_mem r).integrable_mul (ha.add hb)
  have hm (i : ℕ) (h : i < count r) : IV (edge r i) (edge r (i+1)) f ((data r i).M.val*(u i+v i)) := by
    have hc : Continuous (G r) := by unfold G; fun_prop
    have hg : IV (edge r i) (edge r (i+1)) (G r) (∫ x in edge r i..edge r (i+1), G r x) := ⟨hc.intervalIntegrable _ _,rfl⟩
    refine (hg.scale ((u i+v i)/Real.sqrt (width r i))).congr (endpoints r i h).2.1 ?_ ?_
    · intro x hx
      unfold f; rw [step_cell r w u h hx,step_cell r w v h hx,add_div,mul_comm]
    rw [← G_cell]; ring
  have ht : IntegrableOn f (Ioi 20) := hi.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 20)) le_rfl)
  rw [(split_integral r f (fun i h => (hm i h).1) ht).2,add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i h => (hm i (Finset.mem_range.mp h)).2)
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    unfold f; rw [step_tail _ _ _ hx,step_tail _ _ _ hx]; ring
open LiMesh (Cell hat cell cutCore core K Xcost directionCost residualColumn)
def column (T : ℝ) (v : ℕ → ℝ) (i : ℕ) (r : Bool) := 2*((data r i).z.val*T)*v i - coreCharge r i*(v i)^2
theorem column_sum (T : ℝ) (v : ℕ → ℝ) : (∑ i ∈ Finset.range (count true), column T v i true) =
      2*T*(∑ i : Cell, v i*residualColumn i) - 7/10*∑ i : Cell, (v i)^2 := by
  have he : Finset.range 112 ⊆ Finset.range (count true) := Finset.range_mono (by decide)
  rw [← Finset.sum_subset he (f := fun i => column T v i true) (by
    intro i _ hi
    have hn := mt Finset.mem_range.mpr hi
    change 2*((columnEntry i).val*T)*v i - coreCharge true i*v i^2 = 0
    simp [columnEntry,coreCharge,hn])]
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 2*((columnEntry i).val*T)*v i - coreCharge true i*v i^2 = _
  simp only [columnEntry,dite_eq_left i.isLt,retarget,coreCharge,decide_eq_true i.isLt, Bool.and_self,↓reduceIte]; ring
theorem cut_step {w : ℝ → ℝ} {v : ℕ → ℝ} (hv : MemLp (step true w v) 2 dr) : cutCore (toRad hv) = ∑ i : Cell, (v i:ℂ) • hat i := by
  let z : Rad := ∑ i : Cell, (v i:ℂ) • hat i
  have hz : cutCore z = z := by simp only [z,map_sum,map_smul,LiMesh.cut_hat]
  have hm : LiMesh.stepFunction z := by
    rw [LiMesh.stepFunction,hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have he (i : Cell) : ∀ᵐ x ∂dr, x ∈ cell i → z x = (step true w v x:ℂ) := by
    rw [← ae_restrict_iff' (show MeasurableSet (cell i) from measurableSet_Ioc)]
    filter_upwards [LiMesh.step_value hm i,LiMesh.local_mem i] with x hx hy
    have hl : edge true i = LiMesh.left i := point_core i.isLt.le
    have hr : edge true (i.val+1) = LiMesh.right i := point_core i.isLt
    have hs : x ∈ Ioc (edge true i) (edge true (i.val+1)) := by rw [hl,hr];exact hy
    have hi : i.val < count true := i.isLt.trans_le (by decide)
    have h₁ : ⟪hat i,z⟫_ℂ = (v i:ℂ) := by simp only [z,inner_sum,inner_smul_right,LiMesh.hat_orthonormal]; simp
    rw [hx,LiMesh.value,h₁,step_cell true w v hi hs,width,hl,hr,LiMesh.width, Complex.ofReal_div,div_eq_mul_inv]
  change cutCore (toRad hv) = z; rw [← hz]
  apply Lp.ext
  filter_upwards [LiMesh.restrict_ae (toRad hv),LiMesh.restrict_ae z, toRad_ae hv,ae_all_iff.mpr he] with x hx hy hv' he'
  refine hx.trans (Eq.trans ?_ hy.symm)
  by_cases hc : x ∈ core
  · rw [indicator_of_mem hc,indicator_of_mem hc,hv']
    rw [← LiMesh.cells_union] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact (he' i hi).symm
  rw [indicator_of_notMem hc,indicator_of_notMem hc]

theorem exchange_step {w : ℝ → ℝ} {v : ℕ → ℝ} (hv : MemLp (step true w v) 2 dr) (T : ℝ) :
    Xcost (toRad hv) + (∑ i ∈ Finset.range (count true), column T v i true) - directionCost*T^2 ≤ 24/10000 * ∫ x, step true w v x^2 ∂dr := by
  let b := toRad hv
  have hb : LiMesh.stepFunction b := by
    rw [LiMesh.stepFunction,cut_step hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have hn : ‖cutCore b‖^2 = ∑ i : Cell, v i^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),cut_step hv]
    have he (i : Cell) : ⟪hat i,∑ j : Cell, (v j:ℂ) • hat j⟫_ℂ = (v i:ℂ) := by simp only [inner_sum,inner_smul_right,LiMesh.hat_orthonormal]; simp
    rw [sum_inner]
    simp only [inner_smul_left,he,Complex.conj_ofReal,show ∀ z : ℂ, RCLike.re z = z.re from
      fun _ => rfl,Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re,sq]
  let y := (7/10 : ℂ) • LiMesh.direction - K LiMesh.direction
  have hy : cutCore y = y := by simp only [y,map_sub,map_smul,LiMesh.cut_direction,LiMesh.K_cut]
  have hc : (⟪b,y⟫_ℂ).re = ∑ i : Cell, v i * residualColumn i := by
    rw [← hy,← LiMesh.cut_pair,cut_step hv,sum_inner]
    simp only [y,inner_smul_left,LiMesh.column_inner,Complex.conj_ofReal,Complex.re_sum, Complex.re_ofReal_mul,Complex.ofReal_re]
  have he : ‖b‖^2 = ∫ x, step true w v x^2 ∂dr := by
    rw [← LiMesh.rad_norm]
    exact integral_congr_ae ((toRad_ae hv).mono fun x hx => by
      change ‖toRad hv x‖^2 = _; rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs])
  have hx := li_exchange_enclosure b hb T
  rw [hn,hc,he] at hx; rw [column_sum]; unfold b at hx; linarith only [hx]
def actual (r : Bool) (A w a b : ℝ → ℝ) (x : ℝ) := deriv w x^2/2 - potential r x*w x^2 + 2*w x*(a x+b x) - A x*(a x^2+b x^2) - loss r x*b x^2
def withSource (r : Bool) (A w a b : ℝ → ℝ) (L x : ℝ) := scalar r A w L (a x) (b x) x

theorem cost_split (r : Bool) {w A : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (hc : HasCompactSupport w) (hA : Continuous A)
    (u v : ℕ → ℝ) (L T : ℝ) :
    let F := withSource r A w (step r w u) (step r w v) L
    Integrable F dr ∧ (∫ x, F x ∂dr) + (∑ i ∈ Finset.range (count r), column T v i r) = meshCost r A w L T u v + ∫ x in Ioi 20, F x := by
  intro F
  have hm (i : ℕ) (hi : i < count r) : IV (edge r i) (edge r (i+1)) F (∫ x in edge r i..edge r (i+1), scalar r A w L
        (u i/Real.sqrt (width r i)) (v i/Real.sqrt (width r i)) x) := by
    obtain ⟨hl,hr,_⟩ := endpoints r i hi
    refine IV.congr ⟨scalar_int hA hw h0 hl hr r L (u i/Real.sqrt (width r i)) (v i/Real.sqrt (width r i)),rfl⟩ hr ?_ rfl
    intro x hx; simp only [F,withSource,step_cell r w u hi hx,step_cell r w v hi hx]
  have ht : IntegrableOn F (Ioi 20) := by
    obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
    have hd := hw.continuous_deriv le_rfl
    have hf := hw.continuous
    have he : ContinuousOn (fun x => scalar r A w L (w x/5) (w x/5) x) (Icc 20 (max R 20)) := by
      have hn (x : ℝ) (hx : x ∈ Icc 20 (max R 20)) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      unfold scalar potential surcharge loss
      cases r <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop (disch := intros x hx; have := hn x hx; positivity)
    refine IntegrableOn.of_inter_support measurableSet_Ioi (((he.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
        (g := F) (fun x hx => ?_) measurableSet_Ioc |>.mono_set ?_)
    · simp only [F,withSource,step_tail _ _ _ hx.1]
    intro x hx
    refine ⟨hx.1,le_max_of_le_left (hR ?_)⟩
    by_contra h
    exact hx.2 (by simp [F,withSource,step_tail _ _ _ hx.1,scalar, image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h])
  obtain ⟨hi,he⟩ := split_integral r F (fun i h => (hm i h).1) ht
  refine ⟨hi,?_⟩
  rw [he,Finset.sum_congr rfl (fun i h => (hm i (Finset.mem_range.mp h)).2)]
  simp only [column,meshCost,Finset.sum_add_distrib,Finset.sum_sub_distrib]; ring
theorem integrated_tail (r : Bool) {w A : ℝ → ℝ} (hw : MemLp w 2 dr) (ha : ∀ x, A x ≤ 5) (u v : ℕ → ℝ) (L J : ℝ)
    (hi : Integrable (withSource r A w (step r w u) (step r w v) L) dr) : 4*J*total r w - slack*(L^2+4*J^2) ≤
      ∫ x in Ioi 20, withSource r A w (step r w u) (step r w v) L x := by
  have hle : volume.restrict (Ioi (20:ℝ)) ≤ dr := Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 20)) le_rfl
  have ht := (((G_mem r).integrable_mul hw).mono_measure hle).const_mul (2/5)
  have he := majorant_int.1.const_mul (L^2+4*J^2)
  have hm := integral_mono_ae (((ht.const_mul (4*J))).sub he) (hi.mono_measure hle) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.sub_apply,withSource,step_tail _ _ _ hx]; exact tail_lower r L J x hx (ha x))
  rw [integral_sub' (ht.const_mul _) he,integral_const_mul (4*J),integral_const_mul (L^2+4*J^2)] at hm; simp only [Pi.mul_apply] at hm; unfold total
  linarith only [hm,mul_le_mul_of_nonneg_left majorant_int.2 (by positivity : 0 ≤ L^2+4*J^2)]
def penaltyX (r : Bool) {b : ℝ → ℝ} (hb : MemLp b 2 dr) : ℝ := if r then Xcost (toRad hb) else 0
theorem exchange_all (r : Bool) {w : ℝ → ℝ} {v : ℕ → ℝ} (hv : MemLp (step r w v) 2 dr) (T : ℝ) :
    penaltyX r hv + (∑ i ∈ Finset.range (count r), column T v i r) -
    directionCost*T^2 ≤ (if r then 24/10000 else 0) * ∫ x, step r w v x^2 ∂dr := by
  cases r with
  | true => exact exchange_step hv T
  | false =>
    have he (i : ℕ) : column T v i false = 0 := by
      change 2*((0:Sample).val*T)*v i - coreCharge false i*v i^2 = 0
      simp [coreCharge]
    simp only [penaltyX,Bool.false_eq_true,↓reduceIte,he,Finset.sum_const_zero, add_zero,zero_mul,sub_nonpos]
    exact mul_nonneg (le_trans (by norm_num) LiMesh.cost_bounds.1.le) (sq_nonneg _)

theorem real_mode {ψ : H1} {φ : Wave} (h : CoreBound 3 ψ φ) (e : Space) (he : ‖e‖ = 1)
    (r : Bool) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (h0 : w 0 = 0) (hg : (∫ x, G r x*w x ∂dr) = 0) : ∃ (a b : ℝ → ℝ) (_ : MemLp a 2 dr) (hb : MemLp b 2 dr),
      Integrable (actual r (fun x => liA φ (x • e)) w a b) dr ∧ 0 ≤ (∫ x, actual r (fun x => liA φ (x • e)) w a b x ∂dr) -
        penaltyX r hb - 2*(∫ x, G r x*(a x+b x) ∂dr)^2 := by
  let A (x : ℝ) := liA φ (x • e)
  have hA : Continuous A := (screen_cont h).comp (continuous_id.smul continuous_const)
  have hmem := hw.continuous.memLp_of_hasCompactSupport (μ := dr) (p := 2) hc
  obtain ⟨L,T,u,v,_,hm⟩ := mesh_duals h e he r w hw h0 (total r w) (by rintro rfl; simp [total,G,scaleG])
  let a := step r w u
  let b := step r w v
  have ha : MemLp a 2 dr := step_mem _ hw.continuous hc _
  have hb : MemLp b 2 dr := step_mem _ hw.continuous hc _
  let J := total r w + overlap r u v
  have hj : (∫ x, G r x*(a x+b x) ∂dr) = J := total_eq ha hb
  obtain ⟨hi,hs⟩ := cost_split r hw h0 hc hA u v L T
  have ht := integrated_tail r hmem (fun _ => screen_le h _) u v L J hi
  have hx := exchange_all r hb T
  let d : ℝ := if r then 24/10000 else 0
  have hgw : Integrable (fun x => 2*L*(G r x*w x)) dr := ((G_mem r).integrable_mul hmem).const_mul (2*L)
  have ib : Integrable (fun x => b x^2) dr := hb.integrable_sq
  have hf : actual r A w a b = fun x => withSource r A w a b L x - 2*L*(G r x*w x) + d*b x^2 := by
    funext x; unfold actual withSource scalar G surcharge d; ring
  have hi' : Integrable (actual r A w a b) dr := by
    rw [hf]; exact (hi.sub hgw).add (ib.const_mul d)
  refine ⟨a,b,ha,hb,hi',?_⟩
  change 0 ≤ (∫ x, actual r A w a b x ∂dr) - penaltyX r hb - 2*(∫ x, G r x*(a x+b x) ∂dr)^2
  have hz : Integrable (withSource r A w a b L) dr := hi
  have hz' : Integrable (fun x => withSource r A w a b L x - 2*L*(G r x*w x)) dr := hi.sub hgw
  rw [hj,hf,integral_add hz' (ib.const_mul d),integral_sub hz hgw, integral_const_mul,integral_const_mul,hg,mul_zero,sub_zero]; unfold J at hj ht ⊢
  unfold a b d at ⊢; unfold A at hs ⊢; linarith only [ht,hx,hs,hm]
def combine {a b : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) : Rad := toRad ha + Complex.I • toRad hb
theorem combine_ae {a b : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) : ∀ᵐ x ∂dr, combine ha hb x = (a x:ℂ) + Complex.I * (b x:ℂ) := by
  filter_upwards [Lp.coeFn_add (toRad ha) (Complex.I • toRad hb),Lp.coeFn_smul Complex.I (toRad hb), toRad_ae ha,toRad_ae hb] with x h₁ h₂ h₃ h₄
  exact h₁.trans (by simp only [Pi.add_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul,h₄])
theorem exchange_combine {a b : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) : Xcost (combine ha hb) = Xcost (toRad ha) + Xcost (toRad hb) := by
  change (∫ z, LiMesh.integrand (combine ha hb) z ∂LiMesh.twoRad) = (∫ z, LiMesh.integrand (toRad ha) z ∂LiMesh.twoRad) +
    ∫ z, LiMesh.integrand (toRad hb) z ∂LiMesh.twoRad
  rw [← integral_add (LiMesh.integrand_int _) (LiMesh.integrand_int _)]
  apply integral_congr_ae
  have he := ((combine_ae ha hb).and (toRad_ae ha)).and (toRad_ae hb)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he, Measure.quasiMeasurePreserving_snd.ae he] with z h₁ h₂
  simp [LiMesh.integrand,LiMesh.pairing,h₁.1.1,h₁.1.2,h₁.2,h₂.1.1,h₂.1.2,h₂.2, Complex.mul_re,Complex.mul_im,mul_add]
theorem G_pair (r : Bool) {a b c d : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) (hc : MemLp c 2 dr) (hd : MemLp d 2 dr) :
    ‖∫ x, (G r x : ℂ)*(combine ha hb x + combine hc hd x) ∂dr‖^2 = (∫ x, G r x*(a x+c x) ∂dr)^2 + (∫ x, G r x*(b x+d x) ∂dr)^2 := by
  have h : Integrable (fun x => (G r x : ℂ)*(combine ha hb x + combine hc hd x)) dr :=
    (G_mem r).ofReal.integrable_mul ((Lp.memLp (combine ha hb)).add (Lp.memLp (combine hc hd)))
  rw [Complex.sq_norm,Complex.normSq_apply,← RCLike.re_eq_complex_re,← RCLike.im_eq_complex_im, ← integral_re h,← integral_im h,← sq,← sq]
  refine congrArg₂ (· + ·) (congrArg (· ^ 2) (integral_congr_ae ?_)) (congrArg (· ^ 2) (integral_congr_ae ?_)) <;>
    filter_upwards [combine_ae ha hb,combine_ae hc hd] with x hx hy <;>
    simp [hx,hy,Complex.mul_re,Complex.mul_im]
theorem G_parts (r : Bool) (w : RadialTestComplex) (hg : r = true → (∫ x, (ground x : ℂ) * w.val x ∂dr) = 0) :
    (∫ x, G r x*(radialRe w).val x ∂dr) = 0 ∧ (∫ x, G r x*(radialIm w).val x ∂dr) = 0 := by
  have ht : (∫ x, (G r x : ℂ) * w.val x ∂dr) = 0 := by
    cases r
    · simp [G,scaleG]
    exact hg rfl
  have h : Integrable (fun x => (G r x : ℂ) * w.val x) dr :=
    (G_mem r).ofReal.integrable_mul (w.property.1.continuous.memLp_of_hasCompactSupport (p := 2) w.property.2.1)
  have hr := integral_re h
  have hi := integral_im h
  rw [ht] at hr hi
  simpa [RCLike.re_eq_complex_re,RCLike.im_eq_complex_im,Complex.mul_re,Complex.mul_im, radialRe,radialIm,radialPart] using And.intro hr hi

theorem combine_integral (r : Bool) (A : ℝ → ℝ) (w : RadialTestComplex) {a b c d : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr)
    (hc : MemLp c 2 dr) (hd : MemLp d 2 dr)
    (hi : Integrable (actual r A (radialRe w).val a c) dr)
    (hj : Integrable (actual r A (radialIm w).val b d) dr) :
    let U := combine ha hb
    let V := combine hc hd
    (∫ x, ‖deriv w.val x‖^2 / 2 - potential r x * ‖w.val x‖^2 + 2 * (star (w.val x) * (U x + V x)).re - A x * (‖U x‖^2 + ‖V x‖^2) -
      loss r x * ‖V x‖^2 ∂dr) = (∫ x, actual r A (radialRe w).val a c x ∂dr) + ∫ x, actual r A (radialIm w).val b d x ∂dr := by
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards [combine_ae ha hb,combine_ae hc hd] with x hx hy
  have hD (p : ℂ →L[ℝ] ℝ) : deriv (radialPart p w).val x = p (deriv w.val x) :=
    (p.hasFDerivAt.comp_hasDerivAt x ((w.property.1.differentiable (by simp) x).hasDerivAt)).deriv
  simp only [hx,hy,actual,radialRe,radialIm,hD,Complex.sq_norm,Complex.normSq_apply]
  simp [radialPart,Complex.mul_re,Complex.mul_im]; ring
theorem combine_penalty (r : Bool) {a b c d : ℝ → ℝ} (ha : MemLp a 2 dr) (hb : MemLp b 2 dr) (hc : MemLp c 2 dr) (hd : MemLp d 2 dr) :
    (if r then Xcost (combine hc hd) + 2 * ‖∫ x, (ground x:ℂ)*(combine ha hb x + combine hc hd x) ∂dr‖^2 else 0) = penaltyX r hc + penaltyX r hd +
      2*((∫ x, G r x*(a x+c x) ∂dr)^2 + (∫ x, G r x*(b x+d x) ∂dr)^2) := by
  cases r with
  | false => simp [penaltyX,G,scaleG]
  | true =>
    simp only [penaltyX,↓reduceIte,exchange_combine,← G_pair true ha hb hc hd]; rfl

end LiModes

open LiModes in
theorem li_mode_duals {ψ : H1} {φ : Wave} (h : CoreBound 3 ψ φ) (e : Space) (he : ‖e‖ = 1) (r : Bool) (w : Profile) (hw : allowed r w) :
    ∃ a b : Rad, 0 ≤ mode (fun x => liA φ (x • e)) r w a b := by
  let W : RadialTestComplex := ⟨w,hw.1,hw.2.1,hw.2.2.1⟩
  obtain ⟨hr,hi⟩ := G_parts r W hw.2.2.2
  have solve (p : RadialTestReal) := real_mode h e he r p.val (p.property.1.of_le (by simp)) p.property.2.1 p.property.2.2
  obtain ⟨a,c,ha,hc,h₁,h₂⟩ := solve (radialRe W) hr
  obtain ⟨b,d,hb,hd,h₃,h₄⟩ := solve (radialIm W) hi
  refine ⟨combine ha hb,combine hc hd,?_⟩
  change 0 ≤ mode _ r W.val _ _; unfold mode; rw [combine_integral r _ W ha hb hc hd h₁ h₃,combine_penalty r ha hb hc hd]; linarith only [h₂,h₄]
end

end AtomicIonization.Unconditional
