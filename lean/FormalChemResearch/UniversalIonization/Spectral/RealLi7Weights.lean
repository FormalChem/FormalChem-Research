module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Density

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open HeSpatial Universal LiScreen

def liA (φ : Wave) (x : Space) :=
  ∫ q : P, db ‖x-q.1‖ * ‖waveFn φ q‖^2

namespace LiScreen

variable {u : H1} {φ : Wave}

theorem db_mass (h : CoreBound 3 u φ) (x : Space) :
    Integrable (fun q : P => db ‖x-q.1‖ * ‖waveFn φ q‖^2) := by
  have hi := (rep_mem h.2.2.2).norm.integrable_sq
  have hc := db_cont (show Continuous (fun q : P => ‖x-q.1‖) by fun_prop) (fun _ => norm_nonneg _)
  exact Integrable.mono_nonneg (hi.const_mul 5)
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun _ => mul_nonneg (db_nonneg (norm_nonneg _)) (sq_nonneg _))
    (Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (db_le (norm_nonneg _)) (sq_nonneg _))

theorem radial (h : CoreBound 3 u φ) {x y : Space} (he : ‖x‖ = ‖y‖) :
    liA φ y = liA φ x := by
  let U := (ℝ ∙ (x-y))ᗮ.reflection
  have hu : U x = y := Submodule.reflection_sub he
  unfold liA
  have hp : MeasurePreserving (Prod.map U U : P → P) := U.measurePreserving.prod U.measurePreserving
  rw [← hp.integral_comp (U.toHomeomorph.prodCongr U.toHomeomorph).measurableEmbedding
    (fun q : P => db ‖y-q.1‖ * ‖waveFn φ q‖^2)]
  apply integral_congr_ae
  filter_upwards [li_core_rotation u φ h U] with q hq
  change db ‖y-U q.1‖ * ‖φ (U q.1) (U q.2)‖^2 = _
  rw [← hu,← map_sub,U.norm_map,hq]

theorem tangent {v q : ℝ} (hv : 0 ≤ v) (hq : 0 < q) :
    db v ≤ db q + (v^2-q^2)/(2*q*(1+q/5)^2) := by
  have h : db v - db q ≤ (v-q)/(1+q/5)^2 := by
    have e : (v-q)/(1+q/5)^2 - (db v - db q) =
        (v-q)^2 / (5*(1+q/5)^2*(1+v/5)) := by
      unfold db
      field_simp
      ring
    rw [← sub_nonneg,e]
    positivity
  have hin : (v-q)/(1+q/5)^2 ≤ (v^2-q^2)/(2*q*(1+q/5)^2) := by
    field_simp
    nlinarith [sq_nonneg (v-q)]
  linarith only [h,hin]

theorem jensen (h : CoreBound 3 u φ) (x : Space) :
    liA φ x ≤ db (Real.sqrt (‖x‖^2+451/1000)) := by
  let r := Real.sqrt (‖x‖^2+451/1000)
  have hr : 0 < r := by unfold r;positivity
  have he : r^2 = ‖x‖^2+451/1000 := Real.sq_sqrt (by positivity)
  let a := (2*r*(1+r/5)^2)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : Integrable (fun q : P => ‖waveFn φ q‖^2) := (rep_mem h.2.2.2).norm.integrable_sq
  have hi := LiCore.radius_integrable h
  have H := integral_mono_ae ((db_mass h x).add (db_mass h (-x)))
    ((hm.const_mul (2*db r-2*a*(451/1000))).add (hi.const_mul (2*a))) (by
      filter_upwards with q
      have hx := tangent (norm_nonneg (x-q.1)) hr
      have hy := tangent (norm_nonneg (-x-q.1)) hr
      rw [norm_sub_sq_real,div_eq_mul_inv] at hx
      rw [norm_sub_sq_real,norm_neg,inner_neg_left,div_eq_mul_inv] at hy
      have hb : db ‖x-q.1‖ + db ‖-x-q.1‖ ≤
          2*db r-2*a*(451/1000) + 2*a*‖q.1‖^2 := by
        unfold a
        rw [he] at hx hy
        linarith only [hx,hy]
      simp only [Pi.add_apply,waveFn]
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖φ q.1 q.2‖)])
  rw [integral_add' (db_mass h x) (db_mass h (-x)),integral_add' (hm.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul] at H
  change liA φ x + liA φ (-x) ≤ (2*db r-2*a*(451/1000))*waveMass φ + 2*a*heOneElectronR2 φ at H
  rw [radial h (norm_neg x).symm,h.mass] at H
  change _ ≤ db r
  linarith only [H,mul_le_mul_of_nonneg_left (LiCore.bounds h).1 ha]

theorem shell_average (h : CoreBound 3 u φ) {x : Space} (hx : x ≠ 0) :
    liA φ x = ∫ q : P, shell ‖x‖ ‖q.1‖ * ‖waveFn φ q‖^2 := by
  let f (z : Space × P) := db ‖‖x‖ • z.1 - z.2.1‖ * ‖waveFn φ z.2‖^2
  have hm : Integrable (fun q : P => ‖waveFn φ q‖^2) := (rep_mem h.2.2.2).norm.integrable_sq
  have hc := db_cont (show Continuous (fun z : Space × P => ‖‖x‖ • z.1-z.2.1‖) by fun_prop)
    (fun _ => norm_nonneg _)
  have hi : Integrable f (sphereLaw.prod volume) := by
    have hu := (integrable_const (μ := sphereLaw) (5:ℝ)).mul_prod hm
    refine Integrable.mono_nonneg hu
      (hc.aestronglyMeasurable.mul (hm.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)) ?_ ?_
    · exact Eventually.of_forall fun _ => mul_nonneg (db_nonneg (norm_nonneg _)) (sq_nonneg _)
    exact Eventually.of_forall fun _ =>
      mul_le_mul_of_nonneg_right (db_le (norm_nonneg _)) (sq_nonneg _)
  have h1 : liA φ x = ∫ z, f z ∂(sphereLaw.prod volume) := by
    rw [integral_prod _ hi]
    refine Eq.trans (b := ∫ _ : Space, liA φ x ∂sphereLaw) (by simp) ?_
    apply integral_congr_ae
    filter_upwards [sphereLaw_unit] with y hy
    exact radial h (x := ‖x‖ • y) (by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hy,mul_one])
  rw [h1,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (Measure.ae_ne (volume : Measure Space) 0)] with q hq
  simp only [f,integral_mul_const,sphere_shell (norm_pos_iff.mpr hx) hq]

theorem taylor (h : CoreBound 3 u φ) {x : Space} (hx : x ≠ 0) :
    liA φ x ≤ db ‖x‖ + (451/1000)/(3*‖x‖*(1+‖x‖/5)^3) +
      (3/4)/(125*‖x‖*(1+‖x‖/5)^4) := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let b := (3*r*(1+r/5)^3)⁻¹
  let c := (125*r*(1+r/5)^4)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hm : Integrable (fun q : P => ‖waveFn φ q‖^2) := (rep_mem h.2.2.2).norm.integrable_sq
  have hi := LiCore.radius_integrable h
  have hj := LiCore.fourth_integrable h
  have ht := ((hm.const_mul (db r)).add (hi.const_mul b)).add (hj.const_mul c)
  rw [shell_average h hx]
  refine (integral_mono_of_nonneg ?_ ht ?_).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_ne (volume : Measure Space) 0)] with q hq
    apply mul_nonneg _ (sq_nonneg _)
    rw [← sphere_shell hr hq]
    exact integral_nonneg fun _ => db_nonneg (norm_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.ae_ne (volume : Measure Space) 0)] with q hq
    refine (mul_le_mul_of_nonneg_right (shell_le hr (norm_pos_iff.mpr hq)) (sq_nonneg _)).trans_eq ?_
    simp only [Pi.add_apply,waveFn,upper,b,c,div_eq_mul_inv]
    ring
  rw [integral_add' ((hm.const_mul _).add (hi.const_mul _)) (hj.const_mul _),
    integral_add' (hm.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul]
  change db r*waveMass φ + b*heOneElectronR2 φ + c*heOneElectronR4 φ ≤ _
  rw [h.mass,mul_one]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (LiCore.bounds h).1 hb))
    (mul_le_mul_of_nonneg_left (LiCore.bounds h).2 hc)).trans_eq ?_
  unfold b c r
  ring

end LiScreen

theorem li_weight_upper {u : H1} {φ : Wave} (h : CoreBound 3 u φ) {x : Space} (hx : x ≠ 0) :
    liA φ x ≤ min (db (Real.sqrt (‖x‖^2+451/1000)))
      (db ‖x‖ + (451/1000)/(3*‖x‖*(1+‖x‖/5)^3) + (3/4)/(125*‖x‖*(1+‖x‖/5)^4)) :=
  le_min (LiScreen.jensen h x) (LiScreen.taylor h hx)

open LiSTO

namespace LiSTO
open OAI.Coulomb (tensorPair_memLp integralInner_sq_le integrable_star_mul memLp_fiber_ae)

def factor (x y : Space) : ℂ := ((4/11-db ‖x-y‖ : ℝ) : ℂ)
def rank (a b : Orb) (x y : Space) : ℂ := factor x y * a x * star (b y)
def product (v : Orb) (q : P) := v q.1 * star (v q.2)

theorem factor_cont : Continuous (waveFn factor) :=
  Complex.continuous_ofReal.comp (continuous_const.sub
    (db_cont (show Continuous (fun q : P => ‖q.1-q.2‖) by fun_prop) (fun q => norm_nonneg (q.1-q.2))))

theorem factor_bound (x y : Space) : ‖factor x y‖ ≤ 5-4/11 := by
  rw [factor,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [db_le (norm_nonneg (x-y)),db_nonneg (norm_nonneg (x-y))]

theorem rank_mem (a b : Orb) : MemLp (waveFn (rank a b)) 2 := by
  have hm := tensorPair_memLp (Lp.memLp a) (Lp.memLp b).star
  have ha := factor_cont.aestronglyMeasurable (μ := (volume : Measure P))
  have he : waveFn (rank a b) = fun q => waveFn factor q * (a q.1 * star (b q.2)) := by
    funext q
    exact mul_assoc _ _ _
  rw [he]
  refine (hm.norm.const_mul (5-4/11)).mono' (ha.mul hm.aestronglyMeasurable) ?_
  filter_upwards with q
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (factor_bound q.1 q.2) (norm_nonneg _)

theorem exchange_mem {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    MemLp (waveFn (exchangeKernel φ)) 2 := by
  have h1 : QuasiMeasurePreserving (Prod.map Prod.fst id : P × Space → P)
      volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst (MeasurePreserving.id _).quasiMeasurePreserving
  have h2 : QuasiMeasurePreserving (Prod.map Prod.snd id : P × Space → P)
      volume volume :=
    MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd (MeasurePreserving.id _).quasiMeasurePreserving
  have hc : AEStronglyMeasurable (waveFn (covariance φ)) :=
    ((hm.aestronglyMeasurable.comp_quasiMeasurePreserving h1).mul
      (hm.aestronglyMeasurable.comp_quasiMeasurePreserving h2).star).integral_prod_right'
  refine (memLp_two_iff_integrable_sq_norm (factor_cont.aestronglyMeasurable.mul hc)).mpr ?_
  have hρ := (marginal_int hm).1
  have hf := memLp_fiber_ae hm
  refine Integrable.mono_nonneg ((hρ.mul_prod hρ).const_mul ((5-4/11:ℝ)^2))
    ((factor_cont.aestronglyMeasurable.mul hc).norm.pow 2)
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hf]
    with q hx hy
  change ‖factor q.1 q.2 * covariance φ q.1 q.2‖^2 ≤ _
  rw [norm_mul,mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (factor_bound _ _) 2) ?_
    (sq_nonneg _) (sq_nonneg _)
  rw [covariance]
  simp_rw [mul_comm (φ q.1 _)]
  rw [mul_comm (liMarginal φ q.1)]
  exact integralInner_sq_le hy hx

theorem covariance_split {φ : Wave} (hm : MemLp (waveFn φ) 2) :
    ∀ᵐ q : P, covariance φ q.1 q.2 =
      covariance (residual φ) q.1 q.2 + chi φ q.1 * star (chi φ q.2) := by
  have hf := memLp_fiber_ae hm
  have hfr := memLp_fiber_ae (residual_mem hm)
  have ha := chi_ae hm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hf,
    Measure.quasiMeasurePreserving_fst.ae hfr,Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with q hx hy hr he ht
  let x := q.1
  let y := q.2
  have h0 : (∫ z, residual φ x z * star (p z)) = 0 := by
    have hpp : (∫ z, star (p z) * p z) = 1 := by rw [← orb_inner,he_inner_one p_norm]
    simp only [residual,sub_mul,mul_assoc,mul_comm (φ x _) (star _),mul_comm (p _) (star _)]
    rw [integral_sub (integrable_star_mul (Lp.memLp p) hx)
      ((integrable_star_mul (Lp.memLp p) (Lp.memLp p)).const_mul _),integral_const_mul,hpp,mul_one,← he,sub_self]
  have h1 : (∫ z, star (φ y z) * p z) = star (chi φ y) := by
    rw [show chi φ y = _ from ht,Complex.star_def,← integral_conj]
    simp only [map_mul,starRingEnd_self_apply,mul_comm,y]
  have hi : Integrable (fun z => residual φ x z * star (p z)) :=
    hr.integrable_mul (Lp.memLp p).star
  have hj : Integrable (fun z => star (φ y z) * residual φ x z) := integrable_star_mul hy hr
  have hk := integrable_star_mul hy (Lp.memLp p)
  change covariance φ x y = covariance (residual φ) x y + _
  have e : covariance (residual φ) x y = ∫ z, star (φ y z) * residual φ x z := by
    rw [covariance]
    calc
      _ = ∫ z, star (φ y z) * residual φ x z -
          star (chi φ y) * (residual φ x z * star (p z)) := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [residual,star_sub,star_mul']
        ring
      _ = _ := by rw [integral_sub hj (hi.const_mul _),integral_const_mul,h0,mul_zero,sub_zero]
  rw [e,← h1,← integral_const_mul,← integral_add hj (hk.const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  unfold residual
  ring

theorem product_mem (v : Orb) : MemLp (product v) 2 :=
  tensorPair_memLp (Lp.memLp v) (Lp.memLp v).star

theorem form_int {k : Wave} (hk : MemLp (waveFn k) 2) (v : Orb) :
    Integrable (fun q : P => star (v q.1) * k q.1 q.2 * v q.2) :=
  ((integrable_star_mul (product_mem v) hk)).congr (Eventually.of_forall fun q => by
    simp only [product,waveFn,star_mul',star_star]
    ring)

theorem form_add {k g : Wave} (hk : MemLp (waveFn k) 2) (hg : MemLp (waveFn g) 2) (v : Orb) :
    form (k+g) v = form k v + form g v := by
  simp only [form,Pi.add_apply,mul_add,add_mul,integral_add (form_int hk v) (form_int hg v),Complex.add_re]

theorem form_scale (k : Wave) (a : ℝ) (v : Orb) :
    form ((a:ℂ) • k) v = a * form k v := by
  rw [form,form,← Complex.re_ofReal_mul,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem form_bound {k : Wave} (hk : MemLp (waveFn k) 2) (v : Orb) :
    |form k v| ≤ Real.sqrt (∫ q, ‖waveFn k q‖^2) * ‖v‖^2 := by
  have ht := integralInner_sq_le (product_mem v) hk
  have hn : (∫ q, ‖product v q‖^2) = ‖v‖^2 * ‖v‖^2 := by
    simp only [product,norm_mul,norm_star,mul_pow]
    rw [Measure.volume_eq_prod,integral_prod_mul (fun x => ‖v x‖^2) (fun x => ‖v x‖^2),
      ← lp_norm_sq]
  rw [hn] at ht
  have he : form k v = (∫ q, star (product v q) * waveFn k q).re := by
    unfold form
    congr 1
    apply integral_congr_ae
    filter_upwards with q
    simp only [product,waveFn,star_mul',star_star]
    ring
  rw [he]
  refine (Complex.abs_re_le_norm _).trans (le_of_sq_le_sq (ht.trans_eq ?_) (by positivity))
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  ring

theorem rank_bound (a b v : Orb) :
    |form (rank a b) v| ≤ (5-4/11)*‖a‖*‖b‖*‖v‖^2 := by
  refine (form_bound (rank_mem a b) v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have ha := (Lp.memLp a).norm.integrable_sq
  have hb := (Lp.memLp b).norm.integrable_sq
  have hi := integral_mono_of_nonneg
    (f := fun q : P => ‖waveFn (rank a b) q‖^2) (Eventually.of_forall fun _ => sq_nonneg _)
    ((ha.mul_prod hb).const_mul ((5-4/11:ℝ)^2)) (by
      filter_upwards with q
      simp only [waveFn,rank,norm_mul,mul_pow,norm_star]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (factor_bound _ _) 2) (by positivity))
  rw [integral_const_mul,integral_prod_mul (fun x => ‖a x‖^2) (fun x => ‖b x‖^2),
    ← lp_norm_sq,← lp_norm_sq] at hi
  exact hi.trans_eq (by ring)
end LiSTO

namespace LiSTO
open OAI.Coulomb (integrable_star_mul)

theorem rank_swap (a b v : Orb) : form (rank a b) v = form (rank b a) v := by
  have he : (∫ q : P, star (v q.1) * rank a b q.1 q.2 * v q.2) =
      conj (∫ q : P, star (v q.1) * rank b a q.1 q.2 * v q.2) := by
    rw [← integral_conj,Measure.volume_eq_prod,← integral_prod_swap]
    apply integral_congr_ae
    filter_upwards with q
    obtain ⟨x,y⟩ := q
    simp only [Prod.swap_prod_mk,rank,factor,Complex.star_def,map_mul,Complex.conj_ofReal,
      starRingEnd_self_apply,norm_sub_rev y x]
    ring
  rw [form,form,he,Complex.conj_re]

def A (v : Orb) := ∫ x, envelope x * ‖v x‖^2

theorem envelope_nonneg (x : Space) : 0 ≤ envelope x := by unfold envelope; positivity

theorem A_int (v : Orb) : Integrable (fun x => envelope x * ‖v x‖^2) :=
  Integrable.mono_nonneg ((Lp.memLp v).norm.integrable_sq.const_mul 180)
    ((show Continuous envelope by unfold envelope;fun_prop).aestronglyMeasurable.mul
      (Lp.memLp v).norm.integrable_sq.aestronglyMeasurable)
    (Eventually.of_forall fun _ => mul_nonneg (envelope_nonneg _) (sq_nonneg _))
    (Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))

theorem rank_weighted (e v : Orb) :
    |form (rank e p) v| ≤ ‖e‖ * (3/125*A v + 125/3*inverseMoment v)/2 := by
  let R (x : Space) := ∫ y, factor x y * star (p y) * v y
  let g x := v x * star (R x)
  have hi := form_int (rank_mem e p) v
  have he : form (rank e p) v = (∫ x, star (g x) * e x).re := by
    rw [form,Measure.volume_eq_prod,integral_prod _ hi]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [g,R,star_mul',star_star,← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    unfold rank
    ring
  have hB : 0 ≤ inverseMoment v := integral_nonneg fun _ => by positivity
  have ha : 0 ≤ A v := integral_nonneg fun _ => mul_nonneg (envelope_nonneg _) (sq_nonneg _)
  have hR (x : Space) : ‖g x‖^2 ≤ inverseMoment v * (envelope x * ‖v x‖^2) := by
    rw [show g x = v x * star (R x) from rfl,norm_mul,norm_star,mul_pow]
    exact (mul_le_mul_of_nonneg_left (weighted_cauchy x v) (sq_nonneg ‖v x‖)).trans_eq (by ring)
  have hc : AEStronglyMeasurable R := by
    have hf : AEStronglyMeasurable (fun q : P => factor q.1 q.2 * star (p q.2) * v q.2) :=
      (factor_cont.aestronglyMeasurable.mul
        ((Lp.memLp p).star.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul
        ((Lp.memLp v).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hf.integral_prod_right'
  have hg : MemLp g 2 := by
    have hm : AEStronglyMeasurable g := (Lp.memLp v).aestronglyMeasurable.mul hc.star
    exact (memLp_two_iff_integrable_sq_norm hm).mpr
      (Integrable.mono_nonneg ((A_int v).const_mul _) (hm.norm.pow 2)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hR))
  have ht := integral_mono hg.norm.integrable_sq ((A_int v).const_mul _) hR
  rw [integral_const_mul] at ht
  have hs : (∫ x, ‖g x‖^2) ≤ ((3/125*A v + 125/3*inverseMoment v)/2)^2 := by
    refine ht.trans ?_
    change inverseMoment v * A v ≤ _
    linarith only [sq_nonneg (3/125*A v - 125/3*inverseMoment v)]
  have hb := OAI.Coulomb.integralInner_sq_le hg (Lp.memLp e)
  rw [← lp_norm_sq] at hb
  rw [he]
  refine (Complex.abs_re_le_norm _).trans (le_of_sq_le_sq ?_ (by positivity))
  refine hb.trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq ?_)
  ring

theorem form_diff {φ : Wave} (hm : MemLp (waveFn φ) 2) (v : Orb) {z : ℂ} (hz : ‖z‖ = 1)
    (e : Orb) (he : e = z • chi φ - (alpha:ℂ) • p) :
    modelError φ v = form (exchangeKernel (residual φ)) v + form (rank e e) v +
      (alpha^2-9967237/10000000) * form (rank p p) v + 2*alpha*form (rank e p) v := by
  have hs : waveFn (exchangeKernel φ) =ᵐ[volume] waveFn
      (exchangeKernel (residual φ) + rank e e + (((alpha^2:ℝ):ℂ) • rank p p) +
        ((alpha:ℂ) • (rank e p + rank p e))) := by
    have ha : ∀ᵐ x, e x = z * chi φ x - (alpha:ℂ) * p x := by
      rw [he]
      filter_upwards [Lp.coeFn_sub (z • chi φ) ((alpha:ℂ) • p),Lp.coeFn_smul z (chi φ),
        Lp.coeFn_smul (alpha:ℂ) p] with x h1 h2 h3
      rw [h1,Pi.sub_apply,h2,h3]
      rfl
    filter_upwards [covariance_split hm,Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae ha] with q hq hx hy
    have hz' : z * conj z = 1 := by rw [Complex.mul_conj',hz];norm_num
    simp only [waveFn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,exchangeKernel,hq,rank,factor,
      hx,hy,Complex.star_def,map_mul,map_sub,Complex.conj_ofReal,Complex.ofReal_pow]
    linear_combination - (((4/11-db ‖q.1-q.2‖:ℝ):ℂ) * chi φ q.1 * conj (chi φ q.2)) * hz'
  have heq {k l : Wave} (h : waveFn k =ᵐ[volume] waveFn l) : form k v = form l v := by
    unfold form
    congr 1
    exact integral_congr_ae (h.mono fun q e' => congrArg (fun c : ℂ => star (v q.1)*c*v q.2) e')
  have h0 : modelKernel = ((9967237/10000000:ℝ):ℂ) • rank p p := by
    funext x y
    simp only [modelKernel,Pi.smul_apply,rank,factor,smul_eq_mul,Complex.ofReal_mul]
    ring
  have hr := exchange_mem (residual_mem hm)
  have hp := rank_mem p p
  have ha (k : Wave) (hk : MemLp (waveFn k) 2) (a : ℝ) : MemLp (waveFn ((a:ℂ) • k)) 2 :=
    hk.const_smul (a:ℂ)
  have hb {k l : Wave} (hk : MemLp (waveFn k) 2) (hl : MemLp (waveFn l) 2) :
      MemLp (waveFn (k+l)) 2 := hk.add hl
  have hj := rank_mem e e
  have hc := rank_mem e p
  have hd := rank_mem p e
  have hpp := ha _ hp (alpha^2)
  rw [modelError,heq hs,pExchange,h0,
    form_add (hb (hb hr hj) hpp) (ha _ (hb hc hd) _),form_add (hb hr hj) hpp,form_add hr hj,
    form_scale,form_scale,form_scale,form_add hc hd,rank_swap p e]
  ring

end LiSTO

def liWeight (v : Orb) := 51/10000 * ‖v‖^2 +
  53/25000 * (3/125*A v + 125/3*inverseMoment v)

theorem li_exchange_error_of_projection {u : H1} {φ : Wave} (h : CoreBound 3 u φ)
    (ha : |alpha^2-9967237/10000000| ≤ 1/1000000)
    (ht : ‖Rφ Li7.trialPhi p - (alpha:ℂ) • p‖ ≤ 48/1000000) (v : Orb) :
    |modelError φ v| ≤ 1/40 * ‖v‖^2 ∧ |modelError φ v| ≤ liWeight v := by
  obtain ⟨z,hz,hd⟩ := chi_error h ht
  let e := z • chi φ - (alpha:ℂ) • p
  have hm := rep_mem h.2.2.2
  have hp : ‖p‖ = 1 := by nlinarith [p_norm,norm_nonneg p]
  have hh := li_hs_error_of_projection h ha ht
  let D := LiSTO.form (exchangeKernel (residual φ)) v + LiSTO.form (rank e e) v +
    (alpha^2-9967237/10000000) * LiSTO.form (rank p p) v
  have hd' : ‖e‖ ≤ 53/25000 := hd
  have hD : |D| ≤ 51/10000 * ‖v‖^2 := by
    have h1 : |LiSTO.form (exchangeKernel (residual φ)) v| ≤ Real.sqrt (hsSq (residual φ)) * ‖v‖^2 :=
      form_bound (exchange_mem (residual_mem hm)) v
    have h2 := rank_bound e e v
    have h3 := rank_bound p p v
    rw [hp] at h3
    unfold D
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))).trans ?_
    unfold residualHS at hh
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd' 2) (sq_nonneg ‖v‖)]
  have he : |modelError φ v| ≤ 51/10000 * ‖v‖^2 + 2*|LiSTO.form (rank e p) v| := by
    rw [form_diff hm v hz e rfl]
    refine (abs_add_le _ _).trans (add_le_add hD ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ha' := abs_le.mp ha
    have hu : |alpha| ≤ 1 := by nlinarith only [ha'.2,sq_abs alpha,abs_nonneg alpha]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  constructor
  · have hx := rank_bound e p v
    rw [hp] at hx
    linarith only [he,hx,mul_le_mul_of_nonneg_right hd' (sq_nonneg ‖v‖),sq_nonneg ‖v‖]
  have hA : 0 ≤ A v := integral_nonneg fun x => mul_nonneg (envelope_nonneg _) (sq_nonneg _)
  have hB : 0 ≤ inverseMoment v := integral_nonneg fun _ => by positivity
  unfold liWeight
  linarith only [he,rank_weighted e v,mul_le_mul_of_nonneg_right hd'
    (by positivity : 0 ≤ 3/125*A v + 125/3*inverseMoment v)]


theorem li_exchange_error (u : H1) (φ : Wave) (h : CoreBound 3 u φ) (v : Orb) :
    |modelError φ v| ≤ 1/40 * ‖v‖^2 ∧ |modelError φ v| ≤ liWeight v :=
  li_exchange_error_of_projection h li_project_trial.2.1 li_project_trial.2.2 v

end
end AtomicIonization.Unconditional
