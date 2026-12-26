module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Projection.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000
open HeSpatial
namespace LiProjection
open Li7.Trial
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Set
open Universal
theorem shell_int {x : Space} (hx : x ≠ 0)
    (hi : Integrable (fun y => integrand ‖x‖ ‖y‖ ‖x-y‖)) :
    ‖x‖ * (∫ y, integrand ‖x‖ ‖y‖ ‖x-y‖) = 2*Real.pi * (radial projected ‖x‖ / S) := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let f (y : Space) := integrand r ‖y‖ ‖x-y‖
  let g (q : HeSpatial.P) := integrand r ‖q.2‖ ‖r • q.1-q.2‖
  have hc : Continuous g := (int_cont r).comp
    (f := fun q : HeSpatial.P => (‖q.2‖,‖r • q.1-q.2‖)) (by fun_prop)
  have hv (z : Space) (hz : ‖z‖ = 1) :
      Integrable (fun y => g (z,y)) ∧ (∫ y, g (z,y)) = ∫ y, f y ∧
        (∫ y, ‖g (z,y)‖) = ∫ y, ‖f y‖ := by
    let U := (ℝ ∙ (r • z - x))ᗮ.reflection
    have hu : U (r • z) = x := Submodule.reflection_sub
      (by rw [norm_smul,Real.norm_of_nonneg hr.le,hz,mul_one])
    have he (y : Space) : g (z,y) = f (U y) := by
      unfold g f
      rw [U.norm_map,← hu,← map_sub,U.norm_map]
    simp_rw [he]
    have hcomp := U.measurePreserving.integrable_comp_of_integrable (show Integrable f from hi)
    exact ⟨hcomp,
      U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding f,
      U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (fun y => ‖f y‖)⟩
  have hg : Integrable g (sphereLaw.prod volume) :=
    (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨sphereLaw_unit.mono fun z hz => (hv z hz).1,(integrable_const (∫ y, ‖f y‖)).congr
        (sphereLaw_unit.mono fun z hz => (hv z hz).2.2.symm)⟩
  have he : (∫ y, f y) = ∫ q, g q ∂sphereLaw.prod volume := by
    rw [integral_prod _ hg,integral_congr_ae
      (show (fun z => ∫ y, g (z,y)) =ᵐ[sphereLaw] fun _ => ∫ y, f y from
        sphereLaw_unit.mono fun z hz => (hv z hz).2.1)]
    simp
  change r * (∫ y, f y) = 2*Real.pi * (radial projected r / S)
  have ht : (fun y => ∫ z, g (z,y) ∂sphereLaw) =ᵐ[volume]
      fun y => column r ‖y‖ / (2*r*‖y‖^2) :=
    (Measure.ae_ne (volume : Measure Space) 0).mono fun _ hy => sphere_value hr hy
  rw [he,integral_prod_symm _ hg,integral_congr_ae ht,
    integral_radial (fun t => column r t / (2*r*t^2)),← column_value hr,dr]
  rw [show r*(4*Real.pi*∫ t in Ioi (0:ℝ), column r t / (2*r*t^2)*t^2) =
      2*Real.pi*((2*r)*∫ t in Ioi (0:ℝ), column r t / (2*r*t^2)*t^2) by ring]
  apply congrArg (fun x : ℝ => 2 * Real.pi * x)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht' : 0 < t) => ?_
  field_simp

def projectedScale := scale * LiSTO.scale * (2*Real.pi) / S

theorem projected_ae : ∀ᵐ x : Space, Rφ Li7.trialPhi LiSTO.p x =
    ↑(projectedScale * radial projected ‖x‖ / ‖x‖) := by
  filter_upwards [Rφ_ae Li7.trial_mem LiSTO.p,Measure.ae_ne (volume : Measure Space) 0,
    OAI.Coulomb.memLp_fiber_ae Li7.trial_mem] with x hx hn hi
  have hp := scale_sq.trans_ne (inv_ne_zero den_pos.ne')
  have hs : scale * LiSTO.scale ≠ 0 := mul_ne_zero (fun h => hp (by rw [h];norm_num))
    (by have := LiSTO.positive;unfold LiSTO.scale; positivity)
  have hf : Integrable (fun y => integrand ‖x‖ ‖y‖ ‖x-y‖) := by
    have hh : Integrable (fun y => Li7.trialPhi x y * LiSTO.orbital y) :=
      hi.integrable_mul LiSTO.mem
    apply (hh.re.div_const (scale*LiSTO.scale)).congr
    filter_upwards with y
    simp only [source_eq,Li7.trialPhi,LiSTO.orbital,← Complex.ofReal_mul,
      show ∀ s : ℝ, RCLike.re (s:ℂ) = s from fun _ => rfl]
    exact (div_eq_iff hs).mpr (by ring)
  rw [hx,kernelFn]
  have he : (fun y => star (Li7.trialPhi y x) * LiSTO.p y) =ᵐ[volume]
      fun y => ↑(scale*LiSTO.scale * integrand ‖x‖ ‖y‖ ‖x-y‖) := by
    filter_upwards [LiSTO.p_ae] with y hy
    rw [hy,Li7.trial_symm y x,source_eq,Li7.trialPhi,LiSTO.orbital,Complex.star_def,
      Complex.conj_ofReal,← Complex.ofReal_mul]
    congr 1;ring
  rw [integral_congr_ae he,integral_complex_ofReal,integral_const_mul]
  apply congrArg Complex.ofReal
  rw [eq_div_iff (norm_ne_zero_iff.mpr hn),mul_assoc,mul_comm _ ‖x‖,shell_int hn hf]
  unfold projectedScale
  ring

theorem sto_eval (r : ℝ) : radial sto r = r * LiSTO.raw LiSTO.data r := by
  rw [radial,sto,List.map_map,LiSTO.raw,← List.sum_map_mul_left]
  apply congrArg List.sum
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply,LiSTO.term,pow_one,ex]
  ring

theorem norm_eq : ‖Rφ Li7.trialPhi LiSTO.p‖^2 =
    4*Real.pi * projectedScale^2 * ((norm:ℝ)/D) := by
  rw [lp_norm_sq,integral_congr_ae (projected_ae.mono fun _ e => congrArg (fun z : ℂ => ‖z‖^2) e)]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [integral_radial (fun r => (projectedScale * radial projected r / r)^2),
    norm,← (gram_value _ _ valid_gram.1).2,dr,mul_assoc (4*Real.pi),← integral_const_mul (projectedScale^2)]
  apply congrArg (fun x : ℝ => 4 * Real.pi * x)
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  field_simp

theorem overlap_eq : ⟪Rφ Li7.trialPhi LiSTO.p,LiSTO.p⟫_ℂ =
    ↑(4*Real.pi * (projectedScale*LiSTO.scale) * ((mix:ℝ)/D)) := by
  let f (r : ℝ) := projectedScale * radial projected r / r * (LiSTO.scale * LiSTO.raw LiSTO.data r)
  have he : ⟪Rφ Li7.trialPhi LiSTO.p,LiSTO.p⟫_ℂ = ↑(∫ x : Space, f ‖x‖) := by
    rw [orb_inner,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [projected_ae,LiSTO.p_ae] with x hx hy
    rw [hx,hy,Complex.star_def,Complex.conj_ofReal,LiSTO.orbital,← Complex.ofReal_mul]
  rw [he,integral_radial f,mix,← (gram_value _ _ valid_gram.2).2,dr,
    mul_assoc (4*Real.pi),← integral_const_mul (projectedScale*LiSTO.scale)]
  apply congrArg Complex.ofReal
  apply congrArg (fun x : ℝ => 4 * Real.pi * x)
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  unfold f
  rw [sto_eval]
  field_simp

def scaleN : ℤ := 10000^2 * ↑angularScale * ↑common
def mass0 : ℤ := 156813024571946453899433265086751353
def den0 : ℤ := 1351355649106740076800
def cpNum : ℤ := 4 * scaleN * mix^2 * den0^2
def cpDen : ℤ := massSum.c * (S:ℤ)^2 * (D:ℤ)^2 * mass0^2
def sqNum : ℤ := 4 * scaleN * norm * den0 * D * mass0
def check : Bool := decide (0 < cpDen ∧
    10^7 * cpNum ≤ 9967247*cpDen ∧ 9967227*cpDen ≤ 10^7 * cpNum ∧
    10^12*(sqNum-cpNum) ≤ 48^2*cpDen)

attribute [local irreducible] mix norm D S projected LiSTO.moment
theorem calibration :
    LiSTO.alpha^2 = (cpNum:ℝ)/cpDen ∧
    ‖Rφ Li7.trialPhi LiSTO.p‖^2 = (sqNum:ℝ)/cpDen := by
  have hS : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by decide +kernel)
  have hD : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by decide +kernel)
  have ht : 0 < (scaleN:ℝ) := by exact_mod_cast (show 0 < scaleN by decide +kernel)
  have hm : 0 < (mass0:ℝ) := by norm_num [mass0]
  have hd : 0 < (den0:ℝ) := by norm_num [den0]
  have hM := mass_pos
  have h : (LiSTO.moment 0:ℝ) = (mass0:ℝ)/den0 := by
    exact_mod_cast (show LiSTO.moment 0 = (mass0:ℚ)/den0 by decide +kernel)
  have hp : LiSTO.scale^2 = (4*Real.pi*LiSTO.moment 0)⁻¹ := by
    have hh := LiSTO.positive
    rw [LiSTO.scale,inv_pow,Real.sq_sqrt (by positivity)]
  have he : den = Real.pi^2 / (scaleN:ℝ) * massSum.c := by
    unfold den normal scaleN
    norm_num
  rw [LiSTO.alpha,overlap_eq,Complex.ofReal_re,norm_eq]
  simp only [projectedScale,mul_pow,div_pow,hp,scale_sq,he,h,cpNum,cpDen,sqNum,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
  constructor <;> field_simp <;> ring

theorem projection_of_check (hc : check = true) :
    |LiSTO.alpha^2 - 9967237/10000000| ≤ 1/1000000 ∧
    ‖Rφ Li7.trialPhi LiSTO.p - (LiSTO.alpha:ℂ) • LiSTO.p‖ ≤ 48/1000000 := by
  simp only [check,decide_eq_true_eq] at hc
  have hd : 0 < (cpDen:ℝ) := by exact_mod_cast hc.1
  have hu : (10:ℝ)^7 * cpNum ≤ 9967247*(cpDen:ℝ) := by exact_mod_cast hc.2.1
  have hl : 9967227*(cpDen:ℝ) ≤ (10:ℝ)^7 * cpNum := by exact_mod_cast hc.2.2.1
  have he : (10:ℝ)^12 * ((sqNum:ℝ)-cpNum) ≤ 48^2*(cpDen:ℝ) := by exact_mod_cast hc.2.2.2
  constructor
  · rw [calibration.1,abs_le]
    constructor <;> field_simp <;> linarith only [hl,hu]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,mul_pow,LiSTO.p_norm,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hi : RCLike.re ((LiSTO.alpha:ℂ)*⟪Rφ Li7.trialPhi LiSTO.p,LiSTO.p⟫_ℂ) =
      LiSTO.alpha^2 := by
    change ((LiSTO.alpha:ℂ)*_).re = _
    rw [Complex.re_ofReal_mul,sq]
    rfl
  rw [hi,calibration.1,calibration.2]
  field_simp
  linarith only [he]

set_option maxHeartbeats 25000000 in
theorem projection_arithmetic : check = true := by decide +kernel

end LiProjection

theorem li_project_trial :
    ‖LiSTO.p‖^2 = 1 ∧ |LiSTO.alpha^2 - 9967237/10000000| ≤ 1/1000000 ∧
    ‖Rφ Li7.trialPhi LiSTO.p - (LiSTO.alpha:ℂ) • LiSTO.p‖ ≤ 48/1000000 :=
  ⟨LiSTO.p_norm,LiProjection.projection_of_check LiProjection.projection_arithmetic⟩

end
end AtomicIonization.Unconditional
