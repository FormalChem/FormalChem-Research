module

public import FormalChemResearch.PhaseEqNRTL.BinarySupport

@[expose] public section
noncomputable section
namespace PhaseEqThermo
open Chemlib.Thermodynamics.ActivityCoefficients Chemlib.Thermodynamics.IdealSolutionMixing
open Set Filter
open scoped Topology
variable {n : ℕ} {x v : Amounts n} {τ G : Matrix (Fin n) (Fin n) ℝ}

open Chemlib.Thermodynamics.LegendreStability

def regularTK (u : ℝ) :=
  Real.log (volume u) - (1-u)*Real.log 8 - u*Real.log (leftSum u) -
    (1-u)*Real.log (rightSum u)

theorem tk_split {u : ℝ} (hu : u ∈ Icc 0 1) :
    tkProfile u = u*Real.log u + (1-u)*Real.log (1-u) + regularTK u := by
  obtain ⟨l,r,v⟩ := sums_pos hu
  rw [tk_formula,Real.log_div v.ne' (by norm_num : (8:ℝ) ≠ 0)]
  have e (a b : ℝ) (hb : 0 < b) :
      a*Real.log (a/b) = a*(Real.log a - Real.log b) := by
    by_cases h : a = 0
    · simp [h]
    rw [Real.log_div h hb.ne']
  rw [e _ _ l,e _ _ r]
  unfold regularTK
  ring

theorem regularTK_diff {u : ℝ} (hu : u ∈ Icc 0 1) : DifferentiableAt ℝ regularTK u := by
  obtain ⟨l,r,v⟩ := sums_pos hu
  unfold regularTK leftSum rightSum volume
  unfold leftSum at l; unfold rightSum at r; unfold volume at v
  fun_prop (disch := positivity)

theorem tk_cont : ContinuousOn tkProfile (Icc 0 1) := by
  apply ContinuousOn.congr _ (fun _ h => tk_split h)
  exact (Real.continuous_mul_log.add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).continuousOn.add
      (fun _ h => (regularTK_diff h).continuousAt.continuousWithinAt)

theorem tk_interior {s a : ℝ} (ha : a ∈ Icc 0 1)
    (hm : IsMinOn (fun u => tkProfile u - s*u) (Icc 0 1) a) : a ∈ Ioo 0 1 := by
  have l : ∀ t ∈ Icc (0:ℝ) 1, tkProfile a - s*a ≤ tkProfile t - s*t := fun _ ht => hm ht
  constructor
  · apply lt_of_le_of_ne ha.1
    intro e; subst a
    have hd : DifferentiableAt ℝ (fun t => (1-t)*Real.log (1-t)+regularTK t-s*t) 0 := by
      have h := regularTK_diff ha
      fun_prop (disch := norm_num)
    obtain ⟨t,ht,h⟩ := entropy_descent hd one_pos
    have le := l t (Ioo_subset_Icc_self ht)
    rw [tk_split ha,tk_split (Ioo_subset_Icc_self ht)] at le
    norm_num at le h
    linarith
  · apply lt_of_le_of_ne ha.2
    intro e; subst a
    have hd : DifferentiableAt ℝ (fun t => (1-t)*Real.log (1-t)+regularTK (1-t)-s*(1-t)) 0 := by
      have h : DifferentiableAt ℝ regularTK (1-0) := by simpa using regularTK_diff ha
      fun_prop (disch := norm_num)
    obtain ⟨t,ht,h⟩ := entropy_descent hd one_pos
    have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have le := l (1-t) ht'
    rw [tk_split ha,tk_split ht'] at le
    norm_num at le h
    linarith

theorem tk_binary_eval (u : ℝ) :
    tkMu (binaryComposition u) 0 = Real.log (u/leftSum u) + Real.log (volume u) +
      1/volume u - u/leftSum u - (1-u)/rightSum u/64 ∧
    tkMu (binaryComposition u) 1 = Real.log ((1-u)/rightSum u) + Real.log (volume u/8) +
      8/volume u - u/leftSum u/64 - (1-u)/rightSum u := by
  simp [tkMu,tkWilsonChemPot,wilsonChemPot,meanVolume,moleFraction,tkBinaryVolumes,
    tkBinaryLambda,symmetricTable,columnMoment,fraction,wilsonDenom,binaryComposition,
    Fin.sum_univ_two,leftSum,rightSum,volume,show u+(1-u) = 1 by ring]
  constructor <;> ring_nf

theorem tk_binary_euler {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ∑ i, binaryComposition u i * tkMu (binaryComposition u) i = tkProfile u := by
  obtain ⟨l,r,v⟩ := sums_pos (Ioo_subset_Icc_self hu)
  rw [Fin.sum_univ_two,(tk_binary_eval u).1,(tk_binary_eval u).2,tk_formula]
  simp only [binaryComposition,ite_true, one_ne_zero,ite_false]
  have c := div_mul_cancel₀ u l.ne'
  have d := div_mul_cancel₀ (1-u) r.ne'
  have e := div_mul_cancel₀ 1 v.ne'
  have rel : 8 / volume u = 8 * (1 / volume u) := by ring
  rw [rel]
  generalize u / leftSum u = L at *
  generalize (1-u) / rightSum u = R at *
  generalize 1 / volume u = V at *
  unfold leftSum at c; unfold rightSum at d; unfold volume at e
  linarith only [c,d,e]

theorem tk_derivative {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt tkProfile (tkMu (binaryComposition u) 0 - tkMu (binaryComposition u) 1) u := by
  obtain ⟨l,r,v⟩ := sums_pos (Ioo_subset_Icc_self hu)
  have a := hasDerivAt_id' u
  have b := a.const_sub 1
  have dl := ((a.const_mul 63).const_add 1).div_const 64
  have dr := ((a.const_mul 63).const_sub 64).div_const 64
  have dv := (a.const_mul 7).const_sub 8
  have h := ((Real.hasDerivAt_mul_log hu.1.ne').add
    ((Real.hasDerivAt_mul_log (sub_pos.mpr hu.2).ne').comp u b)).add
      ((((dv.log v.ne').sub (b.mul_const (Real.log 8))).sub (a.mul (dl.log l.ne'))).sub
        (b.mul (dr.log r.ne')))
  have eq : tkProfile =ᶠ[𝓝 u] (fun t =>
      t*Real.log t + (1-t)*Real.log (1-t) + regularTK t) :=
    by filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht using tk_split (Ioo_subset_Icc_self ht)
  rw [(tk_binary_eval u).1,(tk_binary_eval u).2,Real.log_div hu.1.ne' l.ne',
    Real.log_div (sub_pos.mpr hu.2).ne' r.ne',Real.log_div v.ne' (by norm_num)]
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert h using 1
  · rfl
  · unfold leftSum rightSum volume at *
    have p : 0 < 1+63*u := by linarith
    have q : 0 < 64-63*u := by linarith
    field_simp [hu.1.ne',(sub_pos.mpr hu.2).ne']
    ring

theorem tkWilson_binary_common_tangent :
    ∃ x y, IsCommonTangentEquilibrium tkMu x y := by
  let F (t : ℝ) := tkProfile (projIcc 0 1 zero_le_one t)
  have fc : Continuous F := tk_cont.domRestrict.comp continuous_projIcc
  have e {t : ℝ} (ht : t ∈ Icc 0 1) : F t = tkProfile t := by simp [F,projIcc_of_mem _ ht]
  have gap : F (1/4) + F (3/4) < 2*F (1/2) := by
    rw [e (by constructor <;> norm_num),e (by constructor <;> norm_num),
      e (by constructor <;> norm_num)]
    exact tkWilson_binary_midpoint_violation
  obtain ⟨s,a,b,ha,hb,lt,ma,mb⟩ := binary_support fc gap
  have pull (t : ℝ) (ht : t ∈ Icc 0 1) (m : IsMinOn (fun y => F y-s*y) (Icc 0 1) t) :
      IsMinOn (fun y => tkProfile y-s*y) (Icc 0 1) t := by
    intro y hy
    change tkProfile t-s*t ≤ tkProfile y-s*y
    rw [← e ht,← e hy]
    exact m hy
  have ma' := pull a ha ma
  have mb' := pull b hb mb
  have oa := tk_interior ha ma'
  have ob := tk_interior hb mb'
  let d := -legendreStar tkProfile (Icc 0 1) s
  have contact (u : ℝ) (hu : u ∈ Ioo 0 1)
      (m : IsMinOn (fun y => tkProfile y-s*y) (Icc 0 1) u) :
      tkMu (binaryComposition u) 0 = d+s ∧ tkMu (binaryComposition u) 1 = d := by
    have loc := m.isLocalMin (Icc_mem_nhds hu.1 hu.2)
    have diff := loc.hasDerivAt_eq_zero ((tk_derivative hu).sub ((hasDerivAt_id' u).const_mul s))
    have E := tk_binary_euler hu
    rw [Fin.sum_univ_two] at E
    change u*_ + (1-u)*_ = _ at E
    have dual : tkProfile u-s*u = d := tilted_minimum_dual (Ioo_subset_Icc_self hu) m
    constructor <;> nlinarith [congrArg (fun r => u*r) diff]
  obtain ⟨a₀,a₁⟩ := contact a oa ma'
  obtain ⟨b₀,b₁⟩ := contact b ob mb'
  refine ⟨_,_,binary_mem oa,binary_mem ob,?_,?_,?_⟩
  · intro h; exact lt.ne (congrFun h 0)
  · intro i; fin_cases i
    · exact a₀.trans b₀.symm
    · exact a₁.trans b₁.symm
  · intro z hz
    have norm : z 0 + z 1 = 1 := by simpa [Fin.sum_univ_two] using
      (show ∑ i, z i = 1 from hz.2)
    have h : z 0 ∈ Ioo 0 1 := ⟨hz.1 0,by linarith [hz.1 1]⟩
    have repr : z = binaryComposition (z 0) := by
      ext i; fin_cases i <;> simp [binaryComposition]; linarith
    rw [tpdFromChemPot,repr]
    simp only [mul_sub,Finset.sum_sub_distrib,tk_binary_euler h]
    rw [Fin.sum_univ_two,a₀,a₁]
    change 0 ≤ tkProfile (z 0) - (z 0*(d+s)+(1-z 0)*d)
    have le : tkProfile a-s*a ≤ tkProfile (z 0)-s*z 0 := ma' (Ioo_subset_Icc_self h)
    have dual : tkProfile a-s*a = d := tilted_minimum_dual ha ma'
    linarith

theorem tkWilson_binary_negative_tpd :
    tpdFromChemPot tkMu (binaryComposition (3/4)) (binaryComposition (1/2)) < 0 := by
  have h : (3/4:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have gap : Real.log (productAt (3/4) 3 1) - Real.log (productAt (1/2) 3 1) < -(14/9:ℝ) := by
    unfold productAt leftSum rightSum volume
    rw [← Real.log_div (by norm_num) (by norm_num)]
    apply lt_trans (b := Real.log ((4/5 : ℝ)^8))
    · apply Real.log_lt_log <;> norm_num
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/5)]
  rw [← tk_product h 3 1 (by norm_num) (by norm_num)] at gap
  have mid : 3 * tkMu (binaryComposition (1/2)) 0 + tkMu (binaryComposition (1/2)) 1 =
      Real.log (productAt (1/2) 3 1) - 14/9 := by
    rw [(tk_binary_eval _).1,(tk_binary_eval _).2,productAt,pow_one]
    unfold leftSum rightSum volume
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    ring
  simp only [tpdFromChemPot,mul_sub,Finset.sum_sub_distrib,tk_binary_euler h]
  rw [Fin.sum_univ_two]
  change tkProfile (3/4) - (3/4 * _ + (1-3/4)*_) < 0
  linarith
