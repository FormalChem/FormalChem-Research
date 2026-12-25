module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7CellEnclosure

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian Set
open scoped InnerProductSpace ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1200000

namespace LiMesh
open LiScreen

theorem step_expansion {v : Rad} (hv : stepFunction v) :
    cutCore v = ∑ i : Cell, ⟪hat i,v⟫_ℂ • hat i := by
  have h : ∀ w ∈ Submodule.span ℂ (Set.range hat),
      w = ∑ i : Cell, ⟪hat i,w⟫_ℂ • hat i := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      simp [hat_orthonormal,ite_smul]
    | zero => simp
    | add u w _ _ hu hw =>
      simp only [inner_add_right,add_smul,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hu hw
    | smul a w _ hw =>
      simp only [inner_smul_right, mul_smul, ← Finset.smul_sum]
      exact congrArg (a • ·) hw
  have e (i : Cell) : ⟪hat i, cutCore v⟫_ℂ = ⟪hat i,v⟫_ℂ := by rw [← cut_pair, cut_hat]
  simpa only [e] using h _ hv

def value (v : Rad) (i : Cell) := ⟪hat i,v⟫_ℂ * (Real.sqrt (width i) : ℂ)⁻¹

theorem step_value {v : Rad} (hv : stepFunction v) (i : Cell) :
    ∀ᵐ r ∂localMeasure i, v r = value v i := by
  have h : ∀ w ∈ Submodule.span ℂ (Set.range hat),
      ∀ᵐ r ∂localMeasure i, w r = value w i := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      have hj : (hat j : ℝ → ℂ) =ᵐ[dr] (cell j).indicator (fun _ => (Real.sqrt (width j):ℂ)⁻¹) :=
        indicatorConstLp_coeFn
      filter_upwards [ae_restrict_of_ae hj, local_mem i] with r hr hr'
      rw [hr,value,hat_orthonormal]
      by_cases he : i = j
      · subst j; simp [hr']
      have hn : r ∉ cell j := fun h' => by
        have hm : r ∈ cell i ∩ cell j := ⟨hr',h'⟩
        rw [cell_inter_empty he] at hm
        exact hm
      simp [he,hn]
    | zero =>
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 dr)] with r hr
      exact hr.trans (by simp [value])
    | add u w _ _ hu hw =>
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u w),hu,hw] with r hr hu' hw'
      simp only [hr,Pi.add_apply,hu',hw',value,inner_add_right,add_mul]
    | smul a w _ hw =>
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a w),hw] with r hr hw'
      simp only [hr,Pi.smul_apply,hw',value,inner_smul_right,smul_eq_mul,mul_assoc]
  filter_upwards [h _ hv,ae_restrict_of_ae (restrict_ae v),local_mem i] with r he hr hr'
  change restrictCore v r = _ at he
  rw [hr,indicator_of_mem (cell_subset i hr'),value,← cut_pair,cut_hat] at he
  exact he

theorem cells_union : (⋃ i : Cell, cell i) = core := by
  refine Subset.antisymm (iUnion_subset cell_subset) ?_
  intro r hr
  have h : ∃ k : ℕ, r ≤ grid (k+1) := ⟨111,by norm_num [grid]; exact hr.2⟩
  let k := Nat.find h
  have hk : k ≤ 111 := Nat.find_min' h (by norm_num [grid]; exact hr.2)
  refine mem_iUnion.mpr ⟨⟨k,by omega⟩,?_,Nat.find_spec h⟩
  change grid k < r
  cases he : k with
  | zero => simpa [grid] using (show 0 < r from hr.1)
  | succ n => exact lt_of_not_ge (Nat.find_min h (show n < k by omega))

theorem cells_disjoint : Pairwise (Function.onFun Disjoint cell) :=
  fun _ _ h => disjoint_iff_inter_eq_empty.mpr (cell_inter_empty h)

theorem sum_cells {f : ℝ → ℝ} (hf : Integrable f dr) :
    ∑ i : Cell, (∫ r, f r ∂localMeasure i) = ∫ r in core, f r ∂dr := by
  rw [← cells_union, integral_iUnion_fintype (s := cell) (fun _ => measurableSet_Ioc) cells_disjoint
    (fun _ => hf.integrableOn)]

theorem sum_rectangles {f : ℝ × ℝ → ℝ} (hf : Integrable f (dr.prod dr)) :
    ∑ i : Cell, ∑ j : Cell, (∫ z, f z ∂(localMeasure i).prod (localMeasure j)) =
      ∫ z in core ×ˢ core, f z ∂dr.prod dr := by
  let B (k : Cell × Cell) := cell k.1 ×ˢ cell k.2
  have hu : (⋃ k, B k) = core ×ˢ core := by
    ext z
    simp only [← cells_union, B,mem_iUnion,mem_prod,Prod.exists]
    aesop
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    apply hij
    apply Prod.ext
    · exact by_contradiction fun h => disjoint_left.mp (cells_disjoint h) hi.1 hj.1
    · exact by_contradiction fun h => disjoint_left.mp (cells_disjoint h) hi.2 hj.2
  rw [← hu,integral_iUnion_fintype (s := B)
    (fun _ => measurableSet_Ioc.prod measurableSet_Ioc) hd (fun _ => hf.integrableOn),
    Fintype.sum_prod_type]
  simp only [B,localMeasure,Measure.prod_restrict]

theorem rad_norm (v : Rad) : (∫ r, ‖v r‖^2 ∂dr) = ‖v‖^2 := by
  simpa using (OAI.Coulomb.norm_toLp_sq_complex (Lp.memLp v)).symm

private theorem schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, g x^2 ∂μ) := by
  have e (a b : α → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      (∫ x, a x * b x ∂μ) = ⟪ha.toLp a,hb.toLp b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy
    simp [hx,hy,mul_comm]
  simp only [sq,e f g hf hg,e f f hf hf,e g g hg hg,real_inner_self_eq_norm_sq]
  rw [← sq, ← sq, ← sq, ← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

abbrev twoRad := dr.prod dr

def coeffKernel (z : ℝ × ℝ) := exactKernel z.1 z.2

def pairing (v : Rad) (z : ℝ × ℝ) := (star (v z.1) * v z.2).re

def integrand (v : Rad) (z : ℝ × ℝ) := coeffKernel z * pairing v z

def weightedNorm (v : Rad) (x : ℝ) := profile x * ‖v x‖

theorem weighted_int (v : Rad) : Integrable (weightedNorm v) dr :=
  ((memLp_two_iff_integrable_sq profile_cont.aestronglyMeasurable).mpr profile_sq_int).integrable_mul
    (Lp.memLp v).norm

theorem weighted_nonneg (v : Rad) : 0 ≤ᵐ[dr] weightedNorm v := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  exact mul_nonneg (profile_pos hx).le (norm_nonneg _)

theorem weighted_bound (v : Rad) : (∫ x, weightedNorm v x ∂dr) ≤ ‖v‖ := by
  have h := schwarz ((memLp_two_iff_integrable_sq profile_cont.aestronglyMeasurable).mpr
    profile_sq_int) (Lp.memLp v).norm
  rw [profile_mass,one_mul,rad_norm] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem weighted_tail (v : Rad) : (∫ x in Ioi (6:ℝ), weightedNorm v x ∂dr) ≤ ‖v‖/40000 := by
  have he : dr.restrict (Ioi 6) = volume.restrict (Ioi 6) := by
    change (volume.restrict (Ioi (0:ℝ))).restrict (Ioi 6) = _
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_self_of_subset_left
      (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 6))]
  have h := schwarz (((memLp_two_iff_integrable_sq profile_cont.aestronglyMeasurable).mpr
    profile_sq_int).restrict (s := Ioi 6)) ((Lp.memLp v).norm.restrict (s := Ioi 6))
  have hm := setIntegral_le_integral (s := Ioi (6:ℝ)) (Lp.memLp v).norm.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)
  rw [rad_norm] at hm
  have ht : (∫ x in Ioi 6, profile x^2 ∂dr) ≤ (1/40000:ℝ)^2 := by rw [he]; exact tail_mass
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans ((mul_le_mul ht hm (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans_eq
    (by ring))

theorem pair_abs (a b : ℂ) : |(star a*b).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_star])

theorem pairing_mem (v : Rad) : MemLp (pairing v) 2 twoRad ∧
    (∫ z, pairing v z ^ 2 ∂twoRad) ≤ ‖v‖^2 * ‖v‖^2 := by
  have hi := (Lp.memLp v).norm.integrable_sq
  have hg := hi.mul_prod hi
  have hh (z : ℝ × ℝ) : pairing v z^2 ≤ ‖v z.1‖^2 * ‖v z.2‖^2 := by
    rw [← mul_pow]
    exact sq_le_sq.mpr ((pair_abs _ _).trans (le_abs_self _))
  have ha : AEStronglyMeasurable (pairing v) twoRad := by
    apply Measurable.aestronglyMeasurable
    have := (Lp.stronglyMeasurable v).measurable
    unfold pairing
    fun_prop
  refine ⟨(memLp_two_iff_integrable_sq ha).mpr (hg.mono_nonneg (ha.pow 2)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hh)),?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hg (ae_of_all _ hh)).trans_eq ?_
  rw [integral_prod_mul (fun r => ‖v r‖^2) (fun r => ‖v r‖^2)]
  exact congrArg₂ (· * ·) (rad_norm v) (rad_norm v)

theorem kernel_hs : MemLp coeffKernel 2 twoRad ∧
    (∫ z, coeffKernel z^2 ∂twoRad) ≤ (66/100:ℝ)^2 := by
  let p (r : ℝ) := profile r^2
  let q (r : ℝ) := r^2 * profile r^2
  have hp : Integrable p dr := profile_sq_int
  have hq : Integrable q dr := profile_sq_moment.1
  have h₁ := (hp.mul_prod hp).const_mul ((4/11:ℝ)^2)
  have h₂ := ((hq.mul_prod hp).add (hp.mul_prod hq)).div_const 3
  have h := h₁.add h₂
  have ha : AEStronglyMeasurable coeffKernel twoRad :=
    ((aestronglyMeasurable_const.mul (aestronglyMeasurable_const.sub shell_ae)).mul
      (profile_cont.comp continuous_fst).aestronglyMeasurable).mul
        (profile_cont.comp continuous_snd).aestronglyMeasurable
  have hm : ∀ᵐ z ∂twoRad, coeffKernel z ^ 2 ≤ (4/11:ℝ)^2 * (p z.1*p z.2) +
      (q z.1*p z.2+p z.1*q z.2)/3 := by
    have hpos : ∀ᵐ x ∂dr, 0 < x := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos,
      Measure.quasiMeasurePreserving_snd.ae hpos] with z hx hy
    have he := mul_le_mul_of_nonneg_right (shell_square hx hy)
      (mul_nonneg (sq_nonneg (profile z.1)) (sq_nonneg (profile z.2)))
    unfold coeffKernel exactKernel p q
    rw [mul_pow,mul_pow,mul_pow]
    linarith only [he,mul_nonneg (sq_nonneg (4/11-shell z.1 z.2))
      (mul_nonneg (sq_nonneg (profile z.1)) (sq_nonneg (profile z.2)))]
  have hh : Integrable (fun z => coeffKernel z ^ 2) twoRad :=
    h.mono_nonneg (ha.pow 2) (ae_of_all _ fun _ => sq_nonneg _) hm
  refine ⟨(memLp_two_iff_integrable_sq ha).mpr hh, (integral_mono_ae hh h hm).trans ?_⟩
  rw [integral_add' h₁ h₂, integral_const_mul,integral_div,
    integral_add' (hq.mul_prod hp) (hp.mul_prod hq)]
  rw [integral_prod_mul p p, integral_prod_mul q p,integral_prod_mul p q]
  simp only [p,q,profile_mass]
  linarith only [profile_sq_moment.2]

theorem integrand_int (v : Rad) : Integrable (integrand v) twoRad :=
  kernel_hs.1.integrable_mul (pairing_mem v).1

theorem Xcost_bound (v : Rad) : |Xcost v| ≤ 66/100 * ‖v‖^2 := by
  have h := schwarz kernel_hs.1 (pairing_mem v).1
  have he := h.trans (mul_le_mul kernel_hs.2 (pairing_mem v).2
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  rw [← sq (‖v‖^2),← mul_pow] at he
  exact (sq_le_sq.mp he).trans_eq (abs_of_nonneg (by positivity))

theorem cut_integral (v : Rad) : Xcost (cutCore v) =
    ∫ z in core ×ˢ core, integrand v z ∂twoRad := by
  rw [← integral_indicator (show MeasurableSet (core ×ˢ core) from
    measurableSet_Ioc.prod measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (restrict_ae v),
    Measure.quasiMeasurePreserving_snd.ae (restrict_ae v)] with z h₁ h₂
  change integrand (restrictCore v) z = _
  by_cases hx : z.1 ∈ core <;> by_cases hy : z.2 ∈ core <;>
    simp [integrand,pairing,h₁,h₂,hx,hy]

theorem cut_bound (v : Rad) : ‖cutCore v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [restrict_ae v] with x hx
  change ‖restrictCore v x‖ ≤ _
  rw [hx]
  by_cases h : x ∈ core <;> simp [h]

theorem tail_error (v : Rad) :
    |Xcost v - Xcost (cutCore v)| ≤ 1/4000 * ‖v‖^2 := by
  let p := weightedNorm v
  let q := (Ioi (6:ℝ)).indicator p
  have hp : Integrable p dr := weighted_int v
  have hq : Integrable q dr := hp.indicator measurableSet_Ioi
  have e : (∫ x, q x ∂dr) ≤ ‖v‖/40000 := by
    unfold q
    rw [integral_indicator measurableSet_Ioi]
    exact weighted_tail v
  have hb : 0 ≤ ∫ x, p x ∂dr := integral_nonneg_of_ae (weighted_nonneg v)
  have hi := ((hq.mul_prod hp).add (hp.mul_prod hq)).const_mul 5
  change |(∫ z, integrand v z ∂twoRad) - ∫ z, integrand (cutCore v) z ∂twoRad| ≤ _
  rw [← integral_sub (integrand_int v) (integrand_int (cutCore v))]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_).trans
  · rw [integral_const_mul,integral_add' (hq.mul_prod hp) (hp.mul_prod hq),
      integral_prod_mul q p,integral_prod_mul p q]
    have hm := mul_le_mul e (weighted_bound v) hb (by positivity)
    unfold p at *
    linarith only [hm]
  have hpos : ∀ᵐ x ∂dr, 0 < x := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (restrict_ae v),
    Measure.quasiMeasurePreserving_snd.ae (restrict_ae v),
    Measure.quasiMeasurePreserving_fst.ae hpos,Measure.quasiMeasurePreserving_snd.ae hpos] with z h₁ h₂ hx hy
  have hx' := (profile_pos hx).le
  have hy' := (profile_pos hy).le
  have hh := shell_range hx hy
  have hk : |integrand v z| ≤ 5 * (p z.1*p z.2) := by
    have hα : |9967237/10000000 * (4/11 - shell z.1 z.2)| ≤ 5 := by
      rw [abs_le];constructor <;> linarith [hh.1,hh.2]
    unfold integrand coeffKernel exactKernel
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hx',abs_of_nonneg hy']
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα hx') hy')
      (pair_abs _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold p weightedNorm
    ring
  have hn : 0 ≤ p z.1 * p z.2 := mul_nonneg (mul_nonneg hx' (norm_nonneg _))
    (mul_nonneg hy' (norm_nonneg _))
  have ha : (z.1 ∈ core) ↔ z.1 ≤ 6 := and_iff_right hx
  have hb' : (z.2 ∈ core) ↔ z.2 ≤ 6 := and_iff_right hy
  change |integrand v z - integrand (restrictCore v) z| ≤ _
  simp [integrand,pairing] at hk
  by_cases h : z.1 ≤ 6 <;> by_cases h' : z.2 ≤ 6 <;>
    simp only [integrand,pairing] <;>
    simp [q,h₁,h₂,ha,hb',h,h',← not_le] <;>
    linarith only [hk,hn]

def columnTerm (v : Rad) (i j : Cell) :=
  9967237/10000000 * (4/11 - approx (center i) (center j)) * (mass i * mass j) *
    (star (value v i) * value v j).re

theorem column_sum (v : Rad) :
    (⟪v,K v⟫_ℂ).re = ∑ i : Cell, ∑ j : Cell, columnTerm v i j := by
  rw [K_apply]
  simp only [inner_sum,inner_smul_right,Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have e : ⟪v,hat i⟫_ℂ = conj ⟪hat i,v⟫_ℂ := (inner_conj_symm _ _).symm
  rw [e,columnTerm,← Complex.re_ofReal_mul]
  congr 1
  simp only [value,entry,weight,star_mul',Complex.star_def,Complex.conj_inv,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_ofNat]
  ring

theorem local_kernel_exact (i j : Cell) :
    (∫ z, coeffKernel z ∂(localMeasure i).prod (localMeasure j)) =
      9967237/10000000 * (4/11 * (mass i * mass j) -
      ∫ z : ℝ × ℝ, profile z.1*profile z.2*shell z.1 z.2 ∂(localMeasure i).prod (localMeasure j)) := by
  have h := ((local_int i).mul_prod (local_int j)).const_mul (4/11)
  rw [show mass i * mass j = ∫ z : ℝ × ℝ, profile z.1 * profile z.2
        ∂(localMeasure i).prod (localMeasure j) by rw [integral_prod_mul profile profile,local_mass,local_mass],
    ← integral_const_mul,← integral_sub h (cell_pair_int i j),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by unfold coeffKernel exactKernel;ring)

theorem rectangle_error {v : Rad} (hv : stepFunction v) (i j : Cell) :
    |(∫ z, integrand v z ∂(localMeasure i).prod (localMeasure j)) - columnTerm v i j| ≤
      19/10000 * ((mass i * ‖value v i‖)*(mass j * ‖value v j‖)) := by
  let b := (star (value v i)*value v j).re
  have e : (∫ z, integrand v z ∂(localMeasure i).prod (localMeasure j)) =
      (∫ z, coeffKernel z ∂(localMeasure i).prod (localMeasure j)) * b := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (step_value hv i),
      Measure.quasiMeasurePreserving_snd.ae (step_value hv j)] with z hi hj
    simp only [integrand,pairing,hi,hj,b]
  rw [e,local_kernel_exact,columnTerm]
  let a := ∫ z : ℝ × ℝ, profile z.1*profile z.2*shell z.1 z.2 ∂(localMeasure i).prod (localMeasure j)
  let u := approx (center i) (center j)
  have hm := mul_pos (mass_pos i) (mass_pos j)
  change |9967237/10000000*(4/11*(mass i*mass j)-a)*b -
    9967237/10000000*(4/11-u)*(mass i*mass j)*b| ≤ _
  rw [show 9967237/10000000*(4/11*(mass i*mass j)-a)*b -
      9967237/10000000*(4/11-u)*(mass i*mass j)*b =
      -(9967237/10000000)*(a-mass i*mass j*u)*b by ring,abs_mul,abs_mul]
  have hc : |-(9967237/10000000:ℝ)| ≤ 1 := by norm_num
  refine (mul_le_mul (mul_le_mul hc (cell_pair_error i j) (abs_nonneg _) zero_le_one)
    (pair_abs _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem weighted_sum {v : Rad} (hv : stepFunction v) :
    ∑ i : Cell, mass i * ‖value v i‖ ≤ ‖v‖ := by
  refine le_trans ?_ (weighted_bound v)
  refine le_trans ?_ (setIntegral_le_integral (s := core) (weighted_int v) (weighted_nonneg v))
  rw [← sum_cells (weighted_int v)]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← local_mass, ← integral_mul_const]
  exact integral_congr_ae ((step_value hv i).mono fun x hx => by rw [weightedNorm,hx])

theorem core_error {v : Rad} (hv : stepFunction v) :
    |Xcost (cutCore v) - (⟪v,K v⟫_ℂ).re| ≤ 19/10000 * ‖v‖^2 := by
  rw [cut_integral,← sum_rectangles (integrand_int v),column_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := weighted_sum hv
  have hn : 0 ≤ ∑ i : Cell, mass i * ‖value v i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mass_pos i).le (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h 2) (by norm_num : (0:ℝ) ≤ 19/10000))
  rw [sq,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => rectangle_error hv i j)

theorem cut_idempotent (v : Rad) : cutCore (cutCore v) = cutCore v := by
  apply Lp.ext
  filter_upwards [restrict_ae v,restrict_ae (cutCore v)] with x hx hy
  refine hy.trans ?_
  by_cases h : x ∈ core
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  exact (hx.trans (indicator_of_notMem h _)).symm

theorem cut_pairing (v : Rad) : ⟪cutCore v,K (cutCore v)⟫_ℂ = ⟪v,K v⟫_ℂ := by
  rw [cut_pair,K_cut,K_inner,← cut_pair,K_cut,K_inner]

theorem operator_bound {v : Rad} (hv : stepFunction v) :
    |(⟪v,K v⟫_ℂ).re| ≤ 67/100 * ‖cutCore v‖^2 := by
  have hv' : stepFunction (cutCore v) := by rw [stepFunction,cut_idempotent];exact hv
  have h := core_error hv'
  rw [cut_idempotent,cut_pairing] at h
  rw [abs_le] at h ⊢
  have hb := abs_le.mp (Xcost_bound (cutCore v))
  constructor <;> linarith only [h.1,h.2,hb.1,hb.2,sq_nonneg ‖cutCore v‖]

theorem step_bound (v : Rad) (hv : stepFunction v) :
    (⟪v,K v⟫_ℂ).re ≤ 7/10 * ‖cutCore v‖^2 :=
  (le_abs_self _).trans ((operator_bound hv).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))

theorem exchange_error {v : Rad} (hv : stepFunction v) :
    |Xcost v - (⟪v,K v⟫_ℂ).re| ≤ 24/10000 * ‖v‖^2 := by
  have ht := abs_le.mp (tail_error v)
  have hc := abs_le.mp (core_error hv)
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,hc.1,hc.2,sq_nonneg ‖v‖]

theorem direction_inner (i : Cell) : ⟪hat i,direction⟫_ℂ = (coefficient i : ℂ) := by
  simp only [direction,inner_sum,inner_smul_right,hat_orthonormal]
  simp

set_option maxRecDepth 8000 in
theorem direction_norm : ‖direction‖^2 = 30020837655593/100000000000000 := by
  let f (i : Cell) := Li7.Band.column.get ⟨i.val,by rw [column_length]; exact i.isLt⟩
  have h : (List.ofFn fun i : Cell => f i ^ 2).sum = 30020837655593 := by
    unfold f
    decide +kernel
  rw [List.sum_ofFn] at h
  have hh : (∑ i : Cell, (f i : ℝ)^2) = 30020837655593 := by exact_mod_cast h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  nth_rw 1 [direction]
  simp only [sum_inner,inner_smul_left,Complex.conj_ofReal,direction_inner,
    show ∀ z : ℂ, RCLike.re z = z.re from fun _ => rfl,
    Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re]
  change (∑ i : Cell, (f i:ℝ)/10^7*((f i:ℝ)/10^7)) = _
  simp_rw [← sq,div_pow,← Finset.sum_div,hh]
  norm_num

def residualColumn (i : Cell) := 7/10 * coefficient i - ∑ j, entry i j * coefficient j
def directionCost := (⟪direction,(7/10 : ℂ) • direction - K direction⟫_ℂ).re

theorem column_inner (i : Cell) :
    ⟪hat i,(7/10 : ℂ) • direction - K direction⟫_ℂ = (residualColumn i : ℂ) := by
  simp only [inner_sub_right,inner_smul_right,direction_inner,K_apply,inner_sum,
    hat_orthonormal,residualColumn,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_sum]
  simp [mul_comm,Finset.sum_ite_irrel]

theorem cost_sum : directionCost = ∑ i, coefficient i * residualColumn i := by
  unfold directionCost
  nth_rw 1 [direction]
  simp only [sum_inner,inner_smul_left,Complex.conj_ofReal,column_inner,
    Complex.re_sum,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem cost_bounds : 9/1000 < directionCost ∧ directionCost < 412/1000 := by
  have h := operator_bound step_direction
  rw [cut_direction,direction_norm,abs_le] at h
  have he : (⟪direction,direction⟫_ℂ).re = ‖direction‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  unfold directionCost
  rw [inner_sub_right,inner_smul_right,show (7/10:ℂ) = ((7/10:ℝ):ℂ) by norm_num,
    Complex.sub_re,Complex.re_ofReal_mul,he,direction_norm]
  constructor <;> linarith only [h.1,h.2]

end LiMesh

open LiMesh in
theorem li_exchange_enclosure (v : Rad) (hv : stepFunction v) (θ : ℝ) :
    Xcost v ≤ 7/10 * ‖cutCore v‖^2 + 24/10000 * ‖v‖^2 -
      2*θ*(⟪v,(7/10 : ℂ) • LiMesh.direction - K LiMesh.direction⟫_ℂ).re + θ^2 * directionCost :=
  li_exchange_column v hv step_bound ((sub_le_iff_le_add'.mp (abs_le.mp (exchange_error hv)).2)) θ

end
end AtomicIonization.Unconditional
namespace AtomicIonization.Unconditional.Li7.Interval

open MeasureTheory LiMesh Sample
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def seed (i : ℕ) : Sample := integer (Band.column[i]?.getD 0) / 10000000

def orbitalNorm : Sample := (integer LiProjection.mass0 / integer LiProjection.den0).root

def orbitalIntegral (ts : List LiSTO.Term) (k i : ℕ) : Sample :=
  match ts with
  | [] => 0
  | t::us => integer t.2 * moment (k+1) t.1 (point true i) (point true (i+1)) +
    orbitalIntegral us k i

def midpoint (i : ℕ) : Sample :=
  orbitalIntegral LiSTO.data 1 i / orbitalIntegral LiSTO.data 0 i

def amp (i : ℕ) : Sample :=
  orbitalIntegral LiSTO.data 0 i / orbitalNorm / (point true (i+1) - point true i).root

def upperFactor (j i : ℕ) : Sample :=
  let x := midpoint i
  let u := 1+x/5
  if j = 0 then amp i * (4/11-x/u)
  else -amp i * (1/5)^(2*j-2) / (x*u^(2*j+1)*integer (2*j+1 : ℕ))

def lowerFactor (j i : ℕ) : Sample := amp i * midpoint i ^ (2*j)

def lowerSum (j i : ℕ) := sumTo (fun k => lowerFactor j k * seed k) (i+1)
def suffix (j i : ℕ) := sumTo (fun k => upperFactor j (111-k) * seed (111-k)) (111-i)

def col (i : ℕ) : Sample := 7/10 * seed i - 9967237/10000000 * sumTo
  (fun j => upperFactor j i * lowerSum j i + lowerFactor j i * suffix j i) 7

theorem seed_eq (i : Cell) : (seed i).val = coefficient i := by
  have hi : i.val < Band.column.length := by rw [column_length];exact i.isLt
  simp [seed, coefficient,List.getElem?_eq_getElem hi]
  norm_num

theorem orbitalNorm_eq : orbitalNorm.val = Real.sqrt (LiSTO.moment 0) := by
  have h : (LiSTO.moment 0:ℝ) = (LiProjection.mass0:ℝ)/LiProjection.den0 := by
    exact_mod_cast (show LiSTO.moment 0 = (LiProjection.mass0:ℚ)/LiProjection.den0 by decide +kernel)
  rw [orbitalNorm,val_root,val_div,val_integer,val_integer,h]

theorem orbitalIntegral_eq (ts : List LiSTO.Term) (ht : ts ⊆ LiSTO.data)
    (i : Cell) (k : ℕ) (hk : k ≤ 1) :
    (orbitalIntegral ts k i).val = ∫ x in left i..right i, x^(k+1) * LiSTO.raw ts x := by
  induction ts with
  | nil => simp [orbitalIntegral,LiSTO.raw]
  | cons t us ih =>
    have ht' := LiSTO.exponent (ht (List.mem_cons_self ..))
    have hI := (show Continuous (fun x => (t.2:ℝ) * (x^(k+1) * Real.exp (-(t.1:ℝ)/2*x)))
      by fun_prop).intervalIntegrable (left i) (right i) (μ := volume)
    have hJ := (show Continuous (fun x => x^(k+1) * LiSTO.raw us x)
      from (continuous_id.pow _).mul (LiSTO.continuous_raw _)).intervalIntegrable
        (left i) (right i) (μ := volume)
    have he (x : ℝ) : x^(k+1) * LiSTO.raw (t::us) x =
        t.2 * (x^(k+1) * Real.exp (-(t.1:ℝ)/2*x)) + x^(k+1) * LiSTO.raw us x := by
      simp only [LiSTO.raw,List.map_cons,List.sum_cons,LiSTO.term];ring
    simp_rw [he]
    rw [intervalIntegral.integral_add hI hJ,intervalIntegral.integral_const_mul,
      orbitalIntegral,val_add,val_mul,val_integer,moment_integral _ _ _ _ (by omega) ht',
      point_core i.isLt.le,point_core i.isLt,ih (fun _ h => ht (List.mem_cons_of_mem _ h))]
    rfl

theorem mass_eq (i : Cell) :
    (orbitalIntegral LiSTO.data 0 i).val / orbitalNorm.val = mass i := by
  rw [orbitalIntegral_eq _ (by rfl) _ _ (by decide),orbitalNorm_eq,mass]
  simp only [zero_add,pow_one,profile,intervalIntegral.integral_div]

theorem amp_eq (i : Cell) : (amp i).val = weight i := by
  rw [amp,val_div,val_div,mass_eq,val_root,val_sub,point_core i.isLt,point_core i.isLt.le]
  rfl

theorem midpoint_eq (i : Cell) : (midpoint i).val = center i := by
  have hp : orbitalNorm.val ≠ 0 := by rw [orbitalNorm_eq];exact (Real.sqrt_pos.mpr LiSTO.positive).ne'
  rw [midpoint,val_div,← div_div_div_cancel_right₀ hp,mass_eq,center,
    orbitalIntegral_eq _ (by rfl) _ _ (by decide),orbitalNorm_eq,← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  unfold profile
  ring

theorem center_order {i k : Cell} (h : k ≤ i) : center k ≤ center i := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact (center_bounds k).2.trans ((grid_mono (Nat.succ_le_of_lt e)).trans (center_bounds i).1.le)

def factor (i k j : ℕ) :=
  if k ≤ i then upperFactor j i * lowerFactor j k else lowerFactor j i * upperFactor j k

private theorem factor_sum_le (i k : Cell) (hik : k ≤ i) :
    9967237/10000000 * ∑ j ∈ Finset.range 7,
      (upperFactor j i).val * (lowerFactor j k).val = entry i k := by
  let f (j : ℕ) := (center k)^(2*j) * (1/5:ℝ)^(2*j-2) /
      (center i*(1+center i/5)^(2*j+1)*(2*j+1:ℕ))
  have h (j : ℕ) (hj : j ∈ Finset.Icc 1 6) :
      (upperFactor j i).val * (lowerFactor j k).val = f j * (-(weight i * weight k)) := by
    have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1;omega
    simp only [upperFactor,lowerFactor,ite_eq_right hn,val_mul,val_div,val_add,val_integer,val_pow,
      val_neg,amp_eq,midpoint_eq,val_num,f]
    push_cast
    ring
  rw [show Finset.range 7 = insert 0 (Finset.Icc 1 6) by decide,
    Finset.sum_insert (by decide : (0:ℕ) ∉ Finset.Icc 1 6), Finset.sum_congr rfl h,
    ← Finset.sum_mul,entry,approx,max_eq_left (center_order hik),min_eq_right (center_order hik)]
  simp only [upperFactor, lowerFactor, ↓reduceIte,val_mul,val_sub,val_div,val_add,val_num,
    val_pow,amp_eq,midpoint_eq,LiScreen.db,f]
  push_cast
  ring

theorem factor_sum (i k : Cell) : 9967237/10000000 *
    ∑ j ∈ Finset.range 7, (factor i k j).val = entry i k := by
  by_cases h : k ≤ i
  · simp only [factor,ite_eq_left (show k.val ≤ i.val from h),val_mul]
    exact factor_sum_le i k h
  rw [LiMesh.symm,← factor_sum_le k i (le_of_not_ge h)]
  simp only [factor,ite_eq_right (show ¬k.val ≤ i.val from h),val_mul,mul_comm]

private theorem split_sum (i : Cell) (j : ℕ) :
    (upperFactor j i * lowerSum j i + lowerFactor j i * suffix j i).val =
      ∑ k : Cell, (factor i k j).val * coefficient k := by
  let f (k : ℕ) := (factor i k j).val * (seed k).val
  have e : (∑ k : Cell, (factor i k j).val * coefficient k) =
      ∑ k ∈ Finset.range 112, f k := by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Finset.sum_congr rfl fun k _ => by simp only [f,seed_eq]
  rw [e,show Finset.range 112 = Finset.range ((i.val + 1) + (111-i.val)) by congr 1;omega,
    Finset.sum_range_add,← Finset.sum_range_reflect (fun k => f (i.val+1+k)) (111-i.val)]
  simp only [val_add,val_mul,lowerSum,suffix,val_sumTo,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hki := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp only [f,factor,ite_eq_left hki,val_mul,mul_assoc]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki := Finset.mem_range.mp hk
  rw [show i.val+1+(111-i.val-1-k) = 111-k by omega]
  simp only [f,factor,ite_eq_right (show ¬111-k ≤ i.val by omega),val_mul,mul_assoc]

theorem col_eq (i : Cell) : (col i).val = residualColumn i := by
  simp only [col,val_sub,val_mul,val_div,val_num,Nat.cast_ofNat,seed_eq,val_sumTo,
    split_sum,residualColumn]
  rw [Finset.sum_comm,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc,factor_sum]

def totalCost := sumTo (fun i => seed i * col i) 112

theorem totalCost_eq : totalCost.val = directionCost := by
  rw [totalCost,val_sumTo,← Fin.sum_univ_eq_sum_range (fun i => (seed i * col i).val),cost_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [val_mul,seed_eq,col_eq]


end
end AtomicIonization.Unconditional.Li7.Interval
