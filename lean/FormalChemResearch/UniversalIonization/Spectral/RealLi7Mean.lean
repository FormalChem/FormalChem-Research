module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7OneGap
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open Set Universal

namespace LiScreen

def db (d : ℝ) := d / (1+d/5)

theorem db_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ db d := by unfold db; positivity
theorem db_le {d : ℝ} (hd : 0 ≤ d) : db d ≤ 5 := by
  rw [db,div_le_iff₀ (by positivity)]
  linarith

theorem db_cont {A : Type*} [TopologicalSpace A] {f : A → ℝ}
    (hf : Continuous f) (hh : ∀ x, 0 ≤ f x) : Continuous (fun x => db (f x)) :=
  hf.div (continuous_const.add (hf.div_const 5)) (fun x => by have := hh x; positivity)

def shell (r s : ℝ) :=
  (∫ d in |r-s|..(r+s), d^2 / (1+d/5)) / (2*r*s)

def upper (r s : ℝ) :=
  db r + s^2/(3*r*(1+r/5)^3) + s^4/(125*r*(1+r/5)^4)

/-- A polynomial envelope that also controls the missing symmetric interval
when the shell encloses the observation point. -/
def major (r x : ℝ) :=
  (x*r^4 + x^2*(30*r^2+100*r+125) - x^3*(20*r+25) + 5*x^4) /
    (125*(1+r/5)^4)

def primitive (r x : ℝ) :=
  (x^2/2*r^4 + x^3/3*(30*r^2+100*r+125) - x^4/4*(20*r+25) + x^5) /
    (125*(1+r/5)^4)

theorem major_le {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    x^2 / (1+x/5) ≤ major r x := by
  have he : major r x - x^2 / (1+x/5) = x * (x-r)^4 / (25*(1+r/5)^4*(x+5)) := by
    unfold major
    field_simp
    ring
  rw [← sub_nonneg,he]
  positivity

theorem diff (r x : ℝ) : HasDerivAt (primitive r) (major r x) x := by
  have h := hasDerivAt_id' x
  have hd := ((((((h.pow 2).div_const 2).mul_const (r^4)).add
    (((h.pow 3).div_const 3).mul_const (30*r^2+100*r+125))).sub
    (((h.pow 4).div_const 4).mul_const (20*r+25))).add
    (h.pow 5)).div_const (125*(1+r/5)^4)
  convert hd using 1
  · rfl
  unfold major
  norm_num

theorem int_cont {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => x^2 / (1+x/5)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (continuousOn_id.pow 2).div (g := fun x : ℝ => 1+x/5) (continuousOn_const.add (continuousOn_id.div_const 5))
    (fun x hx => by have : 0 ≤ x := ha.trans hx.1; change 1+x/5 ≠ (0 : ℝ); positivity)

theorem shell_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : shell r s ≤ upper r s := by
  have hh : |r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have hi := (show Continuous (major r) by unfold major;fun_prop).intervalIntegrable
    |r-s| (r+s) (μ := volume)
  have he := intervalIntegral.integral_mono_on hh (int_cont (abs_nonneg _) hh) hi
    (fun x hx => major_le hr ((abs_nonneg _).trans hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => diff r x) hi] at he
  have hl : primitive r (r-s) ≤ primitive r |r-s| := by
    rcases le_total s r with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    generalize e : r-s = x
    have hx : 0 ≤ -x := by linarith
    have ha : primitive r (-x) - primitive r x =
        (2*(-x)^3/3*(30*r^2+100*r+125) + 2*(-x)^5) / (125*(1+r/5)^4) := by
      unfold primitive
      ring
    rw [← sub_nonneg,ha]
    positivity
  rw [shell,div_le_iff₀ (by positivity)]
  refine he.trans ((sub_le_sub_left hl _).trans_eq ?_)
  unfold primitive upper db
  field_simp
  ring

theorem shell_ge {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) : db r ≤ shell r s := by
  have hp := hs.trans_le hr
  let g (d : ℝ) := r^2/(1+r/5) + ((2*r+r^2/5)/(1+r/5)^2)*(d-r)
  have he (d : ℝ) (hd : 0 ≤ d) : g d ≤ d^2/(1+d/5) := by
    have h : d^2/(1+d/5) - g d = (d-r)^2 / ((1+d/5)*(1+r/5)^2) := by
      unfold g
      field_simp
      ring
    rw [← sub_nonneg,h]
    positivity
  have hh : r-s ≤ r+s := by linarith
  have hi := (show Continuous g by unfold g;fun_prop).intervalIntegrable (r-s) (r+s) (μ := volume)
  have h := intervalIntegral.integral_mono_on hh hi (int_cont (sub_nonneg.mpr hr) hh)
    (fun x hx => he x ((sub_nonneg.mpr hr).trans hx.1))
  let F (x : ℝ) := x*(r^2/(1+r/5)) + ((2*r+r^2/5)/(1+r/5)^2)*((x-r)^2/2)
  have hd (x : ℝ) : HasDerivAt F (g x) x := by
    have hx := hasDerivAt_id' x
    convert (hx.mul_const (r^2/(1+r/5))).add
      (((((hx.sub_const r).pow 2).div_const 2)).const_mul ((2*r+r^2/5)/(1+r/5)^2)) using 1
    unfold g
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi] at h
  rw [shell,abs_of_nonneg (sub_nonneg.mpr hr),le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  unfold F db
  ring

theorem sphere_shell {r : ℝ} (hr : 0 < r) {y : Space} (hy : y ≠ 0) :
    (∫ x, db ‖r • x-y‖ ∂sphereLaw) = shell r ‖y‖ := by
  let s := ‖y‖
  have hs : 0 < s := norm_pos_iff.mpr hy
  let e : Space := PiLp.single 2 2 1
  let v := hpsUnit y
  let U := (ℝ ∙ (e-v))ᗮ.reflection
  have he : ‖e‖ = ‖v‖ := by simp [e,v,hpsUnit_norm hy]
  have hu : U e = v := Submodule.reflection_sub he
  let f (t : ℝ) := db (Real.sqrt t)
  have cf : Continuous f := db_cont Real.continuous_sqrt (fun _ => Real.sqrt_nonneg _)
  have hc := db_cont (show Continuous (fun x : Space => ‖r • x-y‖) by fun_prop)
    (fun _ => norm_nonneg _)
  rw [← sphereLaw_isometry U,integral_map U.continuous.measurable.aemeasurable
    hc.aestronglyMeasurable]
  have heq : ∀ᵐ x ∂sphereLaw, db ‖r • U x-y‖ = f (r^2+s^2-2*r*s*x 2) := by
    filter_upwards [sphereLaw_unit] with x hx
    have h1 : ⟪U x,y⟫_ℝ = s * x 2 := by
      have h0 : s • v = y := smul_inv_smul₀ hs.ne' _
      conv_lhs => rw [← h0,← hu,real_inner_smul_right,U.inner_map_map]
      simp [e,EuclideanSpace.inner_single_right]
    have h2 : ‖r • U x-y‖^2 = r^2+s^2-2*r*s*x 2 := by
      rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hr.le,U.norm_map,hx,real_inner_smul_left,h1]
      unfold s
      ring
    rw [← h2]
    exact congrArg db (Real.sqrt_sq (norm_nonneg _)).symm
  rw [integral_congr_ae heq,sphereLaw_continuous (fun t => f (r^2+s^2-2*r*s*t))
    (cf.comp (by fun_prop : Continuous (fun t : ℝ => r^2+s^2-2*r*s*t))),
    intervalIntegral.integral_comp_sub_mul f (by positivity : 2*r*s ≠ 0) (r^2+s^2),
    smul_eq_mul,show r^2+s^2-2*r*s*1 = |r-s|^2 by rw [sq_abs];ring,
    show r^2+s^2-2*r*s*(-1) = (r+s)^2 by ring]
  have he' := intervalIntegral.integral_comp_mul_deriv (a := |r-s|) (b := r+s)
    (f := fun x : ℝ => x^2) (f' := fun x : ℝ => 2*x)
    (fun x _ => by simpa using! (hasDerivAt_id' x).pow 2) (by fun_prop) cf
  have hh : |r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have h : (∫ x in |r-s|..(r+s), (f ∘ fun y => y^2) x * (2*x)) =
      2 * ∫ x in |r-s|..(r+s), x^2 / (1+x/5) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    intro x hx
    simp only [Function.comp_apply,f,Real.sqrt_sq ((abs_nonneg _).trans hx.1),db]
    ring
  rw [← he',h]
  unfold shell s
  ring
end LiScreen

theorem li_screened_distance (r s : ℝ) (hs : 0 < s) (hr : s ≤ r) :
    let u := (∫ d in (r-s)..(r+s), d^2 / (1+d/5))/(2*r*s) - r/(1+r/5);
    0 ≤ u ∧ u ≤ s^2/(3*r*(1+r/5)^3) + s^4/(125*r*(1+r/5)^4) := by
  have h₁ := LiScreen.shell_ge hs hr
  have h₂ := LiScreen.shell_le (hs.trans_le hr) hs
  simp only [LiScreen.upper,LiScreen.db,LiScreen.shell,abs_of_nonneg (sub_nonneg.mpr hr)] at h₁ h₂
  dsimp only
  constructor <;> linarith

abbrev Rad := Lp ℂ 2 (volume.restrict (Ioi (0:ℝ)))

namespace LiAngular
open HydrogenAngular

def zeroMode : Label := ⟨0,0⟩

theorem below_one : below 1 = {zeroMode} := by
  have hi : zeroMode ∈ below 1 := (mem_below zeroMode 1).mpr (by decide)
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (below 1).card = 1 by rw [card_below];norm_num)
  rw [ha] at hi ⊢
  rw [Finset.mem_singleton.mp hi]

theorem wave_zero (x : Space) : wave zeroMode x = wave zeroMode 0 := by
  have h : (solid zeroMode).IsHomogeneous 0 := (solid_spec zeroMode).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  unfold HydrogenAngular.wave
  rw [h]
  simp [HydrogenAngular.value]

def radialTests : Set Orb :=
  {v | ∃ g : ℝ → ℂ, (v : Space → ℂ) =ᵐ[volume] orbital zeroMode g}

def radialSpace : Submodule ℂ Orb := (Submodule.span ℂ radialTests).topologicalClosure

instance radialComplete : CompleteSpace radialSpace := by unfold radialSpace; infer_instance

theorem radial_of_test {v : Orb} (h : v ∈ radialTests) : v ∈ radialSpace :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span h)

end LiAngular

open LiAngular
def radialOrb (v : Orb) : Prop := v ∈ radialSpace
def lowPart : Orb →L[ℂ] Orb := radialSpace.starProjection
def highPart : Orb →L[ℂ] Orb := ContinuousLinearMap.id ℂ Orb - lowPart

theorem li_spherical_split (v : Orb) :
    ‖highPart v‖^2 + ‖lowPart v‖^2 = ‖v‖^2 ∧ radialOrb (lowPart v) ∧
    highPart v ∈ radialSpaceᗮ := by
  refine ⟨?_,radialSpace.starProjection_apply_mem _,Submodule.sub_starProjection_mem_orthogonal _⟩
  rw [add_comm,Submodule.norm_sq_eq_add_norm_sq_starProjection v radialSpace,
    Submodule.starProjection_orthogonal_val]
  rfl

theorem radialOrb.invariant {v : Orb} (h : radialOrb v) (O : Space ≃ₗᵢ[ℝ] Space) :
    ∀ᵐ x, v (O x) = v x := by
  let T : Orb →ₗᵢ[ℂ] Orb := Lp.compMeasurePreservingₗᵢ ℂ O O.measurePreserving
  let D : Orb →L[ℂ] Orb := T.toContinuousLinearMap - ContinuousLinearMap.id ℂ Orb
  have hs : radialSpace ≤ D.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) D.isClosed_ker
    rintro w ⟨g,hg⟩
    change T w - w = 0
    apply sub_eq_zero.mpr
    apply Lp.ext
    filter_upwards [hg,O.measurePreserving.quasiMeasurePreserving.ae hg,
      Lp.coeFn_compMeasurePreserving w O.measurePreserving] with x hx hy hz
    refine hz.trans (hy.trans (Eq.trans ?_ hx.symm))
    simp only [HydrogenAngular.orbital,O.norm_map,wave_zero]
  have ht : T v = v := sub_eq_zero.mp (show T v - v = 0 from hs h)
  have he : (T v : Space → ℂ) =ᵐ[volume] (v : Space → ℂ) ∘ O :=
    Lp.coeFn_compMeasurePreserving v O.measurePreserving
  rw [ht] at he
  exact he.symm

end
end AtomicIonization.Unconditional
