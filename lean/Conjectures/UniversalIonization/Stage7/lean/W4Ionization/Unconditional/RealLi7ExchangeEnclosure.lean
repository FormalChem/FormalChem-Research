import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7CellEnclosure

namespace W4Ionization.Unconditional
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
end W4Ionization.Unconditional
namespace W4Ionization.Unconditional.Li7.Interval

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


/-- Each triple encloses a center, an amplitude and a residual coefficient.
The lists are the seven running sums from the left and from the right. -/
abbrev Hint := ℤ × ℤ × ℤ × List ℤ × List ℤ
def mkHint (x a z : ℤ) (lo hi : List ℤ) : Hint := (x,a,z,lo,hi)
def hints0 : List Hint := [
  mkHint (318839325241357212126847419376475605) (48508756174445467359599562284826224) (161520322894538101846) [-2085876515501155096463,-212047109707462,-21556394,-2,0,0,0] [-956612177420742813166362951818,190079774316423283443082223268,5484725998146140376706531115,169195887028947288696184294,5390355005859634547928943,175357425762407054659400,5794651474233767076945],
  mkHint (1338831635972772664596380165787416764) (418811494130759412109194172291222384) (1389274156968160247066) [-157883752332143656401083,-279475088863669628,-500592222592,-897260,-2,0,0] [-956612176662907279129055251862,190077594035881109700431930486,5484673678086018024467476174,169194392360716331978086171,5390308511000171916826246,175355904306507180672259,5794599985370188983064],
  mkHint (3261000576506743143668981760303503821) (1397676473494294911375983054307587323) (4625509932769600425346) [-1895195608885552231241430,-18754266118440422396,-196963824945621,-2090111788,-22219,0,0] [-956612120217665542199190285413,190038835667178090523058936798,5483743975190063815365190828,169167843640442076653586221,5389482992964915075795598,175328901815277897209488,5793686544140912023706],
  mkHint (6132471246907477919842062958123298868) (3152974078013967917694803308667119997) (10413690489771798007901) [-10745593845870760176210743,-351592994506022426468,-12714097647434397,-472824511865,-17725223,-666,0] [-956611494129581938646127070459,189861597932927600923821542573,5479495812679230439406903012,169046625736927130633563229,5385716683676765741327637,175205801408590846719028,5789525498276805929530],
  mkHint (9958419087526810310441076896150311574) (5796263964992402388512692554499848253) (19082014994417238473234) [-40706482280916488122432851,-3322817617963513844793,-307370772538077960,-29693959585988,-2915588424,-288047,-29] [-956608330011276818919190114404,189382296157583794180012943400,5468020735564985191321785564,168719569148842202621358346,5375566503369584427161724,174874427045430872958487,5778337212168173689154],
  mkHint (14739939885044526093895091610573498314) (9398132964114890737733436485978876010) (30826269397908162290843) [-119622604780589225647180517,-20468594300783269707918,-4032562137057346458,-839050745166537,-178761160440,-38493281,-8329] [-956597732912774525670486300038,188385398254506907580426295344,5444190206181660123187238852,168041400964105931868889706,5354551730549635762853439,174189402266941873549718,5755243839128650871456],
  mkHint (20477375636793146903571320169249559832) (13994037905063894120420626742887651033) (45722987341173522224651) [-294939911655229691187810129,-93983158113570690169279,-34858903180778543232,-13765241867836538,-5599009275610,-2311327510,-961381] [-956570195940782127047691966218,186616456485273534797831294943,5401984812497940122302073529,166842611028023079875601460,5317474969561048697431143,172983103788543980959732,5714654939165833333900],
  mkHint (27170862330284934928788545232557644178) (19587697862017637505732574524070860075) (63747120306218848477868) [-639095763090879582163531463,-348058197694933976031701,-222431264565840224510,-152241618034261519,-107829991572730,-77783939018,-56679471] [-956510019588233261384842685200,183797397201874708743874586921,5334878182339661966020456276,164940887557580198638216860,5258791893810092913707246,171078201673198305528532,5650706202634578554442]]
def hints1 : List Hint := [
  mkHint (34820464589330789178775860871002679136) (26153794153734950546799882319695255171) (84797040169349855557820) [-1253762233291958389914422297,-1093319628412617234689201,-1126034481988246145146,-1247828670955864211,-1436190678416472,-1688374452703,-2009463702] [-956394172476789677147807992754,179643367899380265228885260748,5236256248601953689412382398,162153494681806145968921243,5173007867946366803034274,168300990167402755674642,5557721609236996905427],
  mkHint (43426218154173284109174662773635266361) (33640599700409511657130166140554241911) (108718883682213629289811) [-2272197748622155945822380947,-3013922417876132973884930,-4747977176807840234651,-8078220127495100415,-14317191671693644,-25979835292764,-47819185326] [-956191912347325438293557729977,173880459006027725172264975707,5099852901695836229836877524,158309975848591072807352827,5055079967517862801372949,164494730498164421370713,5430670117499401922537],
  mkHint (52988145778192814916834993505666014945) (41972777220432368970454968235092392200) (135339625605340245920127) [-3859020564217822087119401476,-7469314011608560796086975,-17257574378465190792900,-43201961521597024059,-112935651533559027,-302875184122530,-825270326938] [-955865418149694013612571411091,166263295658007039235095636929,4920175617006954646490207349,153264364479123043323185430,4900796999998431206312420,159532048303109540464813,5265582517615208926789],
  mkHint (63506263956729613327890356051176941152) (51054422638836857622478805493684070899) (164495725078392539370087) [-6206911352532651495461956783,-16938464534876174354733129,-55447089869794822901699,-197222017478974278739,-734105554631685327,-2808081704900021,-10928882366806] [-955371592735944036543019797301,156591800162829172260447184432,4692902365398415374777646553,146906317522811821347312144,4707117924767287553970459,153325702521566994874361,5059904090552769774562],
  mkHint (74980586043434205862757541914891839925) (60772348720286512172865405526852876122) (196050416370418424427614) [-9530064925255358554098582888,-35621527300075318841317626,-160484918140362368973074,-787753961114482245504,-4054128275928248672,-21473542546979124,-115867751071635] [-954665049961836107151530101058,144726027283131082744205699194,4415222379518561498248712641,139170364215687984241754602,4472443010874077560650721,145836875688950810365415,4812754202529470006815],
  mkHint (87411123785463086000111416808065055643) (70999559462826103251097786050680551043) (229927279914812261590112) [-14054298853345563505465036011,-70189862111444674476192924,-424611351614892670080963,-2805866006159557637395,-19473926183996219526,-139291662759599268,-1016081199600199] [-953702121077480353828984990815,130597815907769343054188137825,4086090716783403181471645016,130042422514275424675135390,4196791982036747772445414,137080171649441985698914,4525066542382079673065],
  mkHint (100797888103707581025705460217507749405) (81598841015263444885018277481267142860) (266124467288468492563017) [-20004241543655528116145913750,-130642554597412481460960123,-1038823659030009045353569,-9046394642130068373020,-82879034134800378050,-783501143841151344,-7561387546801192] [-952445618598163485009573898128,114219222527610165934601376489,3706396326312472076129115733,119563600233959172602394284,3881890768044515312099923,127125418648754073449123,4199615137168692669317],
  mkHint (115140889484550332973727299165168151201) (92426382366614011921587205118218346088) (304750793888663331378573) [-27587918643218574408324065517,-231182580656200135277579799,-2371725456824658935255745,-26717239500727799707503,-317148924484769898683,-3889316511683271027,-48736500083517912] [-950869893116989980325311899199,95686647744955379027611276610,3279019686158806983782880100,107830669313602507607554283,3531150351728210005281924,116095827697587761171798,3840914202768471153170]]
def hints2 : List Hint := [
  mkHint (130440138158336981277682699937595740976) (103335335136584145963834852732135606751) (346019822934657281418391) [-36979963918447570850831051447,-390984752602312143230480027,-5090700228597371892627129,-72979588250464828286427,-1104285654866025966809,-17282156457338130235,-276610711623678191] [-948965728302641854325466757549,75181343825359392109390158350,2808798426631670094698930414,94993802825983074825771674,3149558269928382237782649,104163258045027489330930,3455020127804719903023],
  mkHint (146695644154320424715942009409616720670) (114179224351331508916871660550775644956) (390264028176857749577868) [-48304259389612629905206382741,-634679197471994266124805645,-10334910132123734519064633,-185832950693547157156756,-3532846229099662164879,-69543837766981181271,-1401261816598725275] [-946744390946481734818859813434,52964937402863239985233139248,2302372638299747276578758290,81250898348614010454464688,2743465919119385658677898,91540176604692929153781,3049226271330705617882],
  mkHint (163907417281414398581312359672069700999) (124815129630368573696134574843483881982) (437947132207543372640253) [-61617041115987741975636096493,-992335617899957731533370548,-19943579282006544988716916,-443976010788578732657798,-10468025121801968785486,-255861867219632342542,-6406815189655616324] [-944240340449030108712888166275,29371171140152448500596609373,1767941751109259974195256493,66839486109519076701048695,2320305441208180153424348,78469503588244173300227,2631693748043008870806],
  mkHint (182075467064009599509950964303751744315) (135106567499579958583277779381344771760) (489603767635394345638194) [-76892865170327749992854398619,-1498751727935358815843918563,-36732020651264492724422463,-1000537616992829996880284,-28918863689095815543882,-867534393749252793689,-26684662093283053771] [-941512131769842490534141279495,4794468163301599319354165235,1214950861276523866653856518,52026826383701767137714415,1888257756229675736302325,65213133743443062567795,2211047470118822257817],
  mkHint (201199802651663903095140555220177336442) (144926019442415357990659738062463441124) (545894695811355822745916) [-94012541069001948986217061497,-2191779501123335054954079911,-64786727834540082468192018,-2136230334643630015782940,-74893250108425626712302,-2728640108159367956598,-102024753608972655230] [-938640914886086706271129510128,-20326176076843100832797843265,653677336972599252038237621,37097539819868647740378466,1455856329631055437098266,52038775291795558386084,1795929683763278373768],
  mkHint (221280432715767541838083844511466577269) (154157065725195101795473196845903093567) (607517938405554781118312) [-112756498690528421413528647502,-3109577946559644142317371903,-109726756160143281037071825,-4336720165442944692481075,-182640300474491537912304,-8004477651280614660400,-360356296670627345268] [-935726809779685434677900861030,-45523019328351301920257603718,94833700699026056755305579,22341996706878163807203069,1031624104255182688042375,39208191871969818222546,1394611662086535754008],
  mkHint (242317365342937411862698486257547673671) (162696100970723029646214962262780037730) (675206325355403159059453) [-132802773379434118065327731647,-4286649201051928057552410885,-178841679488956136844106914,-8394989882349869193608877,-420932586741094800538581,-21996453950343121761346,-1181933041015980986344] [-932882715904153071055757734183,-70318696940985699791647623654,-450890473426433793758775842,8043475711679803879283368,623687563545141705988819,26965176526581014025921,1014611582585522542831],
  mkHint (264310607932726746284287268314929529697) (170453622995595782633276577527236968061) (749692132457126355221412) [-153730557849964381469693530006,-5748666263905749738189139247,-280978333996539387226850883,-15530266521077066213988172,-919403708167791379323176,-56819695077082618459470,-3614688060203928782881] [-930226189319078709815796789792,-94244579648445482722108949273,-973253706617335569336898350,-5533340754938361459833313,239443771778095062719760,15525596911535517501919,662392582691531519583]]
def hints3 : List Hint := [
  mkHint (287260167105640143900016666271320453327) (177355100796762756828452485418635386859) (831666664871595922938063) [-175029486614849214462736045885,-7506219864092594323306291468,-426008851335162988988101728,-27497953285948819604578416,-1906958114856400953794636,-138311108190662941387329,-10339229377897799196723] [-927869798894914128295661411932,-116858346022221194253315267056,-1462853402936654499079778609,-18152490454343894091742975,-114718758065707258829298,5069504238130936117647,343139025533465769008],
  mkHint (311166048626109460648611324736358652655) (183341440166022803502136238709287068664) (921734829935883568822886) [-196114485599702500956695721882,-9547760338305521926089502686,-623679598715497581053654049,-46637286972176175071180863,-3760110889393844809047975,-317741346571796089743425,-27712438369556002744873] [-925910654803925888691843788191,-137759923655806997269880092362,-1911463408783790147853645719,-29614995984866624803465176,-433632862368772477894689,-4264375244612194789793,60618399516978337144],
  mkHint (336028257343863461841118785792890398332) (188369075807707755898529132405033671564) (1020413924288022563826661) [-216344382496071275401418258056,-11832018938669852529481127661,-881606635124417780455105557,-75761115640295338146577095,-7048627704456297868278390,-689064188983191782410604,-69640353308272736413040] [-924419931775392855854090663600,-156605112745017979602003371178,-2312304274050626966070329405,-39764952844719923913768861,-713492307073665971439844,-12381646021801694035457,-182870747030372316072],
  mkHint (361846797155952958632716696274051051020) (192409726805677929832042671185980044158) (1128044026797708445184612) [-235045645892949141791443645482,-14280633415390228257753103372,-1202211330559356691826389840,-117738883766783443557690460,-12544907209940941125626734,-1408709128451721640128753,-163865699451217539998777] [-923433340453199718157612813684,-173115310139837141861823359409,-2660214564593627728589354774,-48492716905518003666378130,-951901109636689617552600,-19232360526865277931845,-386457239713552341972],
  mkHint (388621670990563786137091081749231680742) (195449857781654133719200731361792268879) (1244834531260508776395785) [-251536532193418427669867487990,-16771199254682828940882473857,-1578353527335932504589054601,-174546437280845093218024689,-21124370412709009378187607,-2704438028824648870161932,-359555493041095339609203] [-922943199587701058939954349266,-187085161010136969149468159797,-2951765352033408498695909271,-55736365630763663790041676,-1147868635833052870884639,-24809418165844275817596,-550601486021176129355],
  mkHint (416352880812680777385925957817812082129) (197489891215311364155820786807481087704) (1368436464605672201788873) [-265220014286053706158131842846,-19143227062689638954594396640,-1989543886914500187620680240,-245826171540126749982732126,-33480692485242919360896594,-4846403017145403121126155,-730864526931555045560593] [-922893039675161311376944485121,-198385010550579171396969129391,-3185255480709493304507538008,-61479977735851962843132066,-1301714294685019713656850,-29144324157255908498623,-676921926034616302587],
  mkHint (445040427650688573470907473997445398121) (198543217389507491699565912024413949482) (1498659317378836133638274) [-275543864503873316711525871139,-21187978977365842670066588942,-2394529459579562287684272794,-326038011856618440531644486,-49367528365886660795957324,-7992965336407105328876317,-1354075750574937675193819] [-923176446998209384509616289070,-207002940478727960381971247560,-3361510018208835991325092310,-65771371521570246777904024,-1415487500613196681550446,-32317366865024702467635,-768440943250107809094],
  mkHint (474684311642144809994400035996008260576) (198635047600855287129634997305259205688) (1642382166268546269188760) [-281815964766917923257931225814,-22601241196706669274007759456,-2712973045755052291593383421,-397791375237127286620314729,-65535369013109033937512834,-11635987194598949550956222,-2174940363781254323889978] [-923641324791405230200601345662,-212990194209078910014478145659,-3482674881444052847859704337,-68690454520537777812313841,-1492064748989173796061123,-34430599768003584980810,-828751658596383500641]]
def hints4 : List Hint := [
  mkHint (505284532096269462663699411387964453508) (197801154004942046699904849042643652767) (1798324830456273087713262) [-283451384708230784100046039106,-23018784282399973966297443821,-2819576997441204676297977125,-425008692214688101198024250,-72484289121042013378425703,-13410133070411972521449049,-2627901908852268120673843] [-924079683684946213530240189706,-216345403593497631665981231233,-3549841381034133880130420342,-70291141886100809864704739,-1533602586663743546043305,-35564501833345798637742,-860763209571241186494],
  mkHint (536841087570184108075572708295525017376) (196086536128667332694165927146839621099) (1965009715557040955548131) [-279992222124384963683988257985,-22021859321926396540207907027,-2532264865465524871617172732,-342205808895168371940054766,-48620634499571426263101610,-6532667104699782922032122,-645827542632887777405842] [-924235493872411112770405712400,-217153648049585145741245880935,-3565841913867017058693464080,-70668233496442078623620559,-1543279633907763721624908,-35825737906035816262531,-868056490451924561458],
  mkHint (569353975955618570404119373949934464728) (193544050044530059049195440050082222072) (2140785999236561871871738) [-271121324134643972957527434186,-19146233990088455996511042503,-1600090799359562650307767091,-40028581597918542825331176,49334329081955912360797598,25220800805771294055491715,9647502039406399665907758] [-923816403592286112588285269045,-215571934596831606494568617830,-3534885193749574580959734436,-69946955328466822100652191,-1524980345605630035409102,-35337355617484892550494,-854576638562114341111],
  mkHint (602823194572679587441763386984525111103) (190233031788842500885693763780409082959) (2323959744295624364577131) [-256666847680232353212729764932,-13893537898769842644068118874,308716919465348831114034095,653624133903256130478837258,301404815269196765041116883,116822157776980873115756237,42935050795646655158217917] [-922507833781172976989042833439,-211813910842720999659487909416,-3462190764994157047001779904,-68272924508697775774854606,-1483003544771949716513414,-34230095855472084760043,-824370917497347153797],
  mkHint (637248740267334512344093072250419988550) (186217942089001814470330890920669408885) (2512813416332060243251431) [-236601119548374051696293730112,-5745127487998067193181498408,3617671958926696211051844502,1997344307681247849648909638,847070707940824188338766439,338409413989685635489468824,132918523787650152428845205] [-919988022172616820832501922277,-206133491252133928650189253828,-3353618766704225933295150470,-65802475127466304326530355,-1421794210704568102716155,-32634754427612538580047,-781368869439251939491],
  mkHint (672630609509480105140484835612571524426) (181567055053914848724573753532148835351) (2705683161419737604401209) [-211032846855681762698899254140,5822775648242523207464847822,8851360780138743623988715592,4365232277927669808866900438,1918378848561084417206548020,823103431012712284548927968,352209576688546180719007088] [-915943249340687318383238344476,-198809748154164648734845435013,-3215341764491104355305908449,-62694428514508214690844754,-1345725044209950892602978,-30676252129671894046284,-729220705538098731598],
  mkHint (708968798488811746155906719827715645108) (176351209324614049638424974516730143221) (2900982073911051497077369) [-180195016285923802294826432546,21323002805854469232661764171,16642344694979567462289886840,8281267168519566920139742455,3886721927170354639859696069,1812465013162308370674253889,849499074068823645789223195] [-910082048644392948074331592693,-190132939732445997032824069501,-3053555275292457090923960117,-59103182086997124642941077,-1258922644965171556228702,-28469200232045088324500,-671185320496454460469],
  mkHint (746263303206146661090645315111251682121) (170642636370669006664330129960018873088) (3097218563280281612454739) [-144429514201086173181029487617,41241129863353008560500110974,27734927277424153688291746132,14458825329141418298492942848,7327059156506124949721765738,3728419496116506198873797488,1916511211556586343306688344] [-902147811541794321562651011453,-180392637215424418491689063167,-2874243687166907992843913965,-55173431545500852786629061,-1165143736354944825093027,-26115020266027915366929,-610066684481837223534]]
def hints5 : List Hint := [
  mkHint (784514119558349015338622599947812909326) (164513877196090225135553413661075144691) (3293016818789479826119542) [-104169349145904581105406585119,66019747825052756942118798833,42985235050637033729550157191,23844816409725614394463353665,13103783788880292557529899156,7283776324369685863981285651,4104699671391720206186574162] [-891929241628204756039966296147,-169868065501365609591655458474,-2683001087919446910375690190,-51036431195431917437577415,-1067696384001089237682505,-23700400098154009529517,-548189989003898923435],
  mkHint (823721243415519268625659115870560923344) (158036795692906575292635588603668269224) (3487132276692757755169475) [-59919520462277818743194498217,96043994977324688608362827155,63357187753682503846101026794,37667526262542602816723668213,22482723081557943943917032513,13647543139442209885207458823,8422621646666219118178036817] [-879268246374892786084003852361,-158820594035764016429383727219,-2484902961575851088550923445,-46807617412865795886143659,-969399371017669729244926,-21296832315350161799304,-487408415895957545889],
  mkHint (863884670689612920824329951080160683057) (151281694232459523400055171982987189717) (3678426919824896712082274) [-12238253510702761238918309001,131628368311494186416809871629,89913689007551245804077704212,57486556155912279367801095859,37273600168842126979864730433,24685926258503768428565400851,16660530809465964564870969169] [-864065078242132662396933687815,-147488286586312920205048359578,-2284424167638947096424103592,-42585413077660899721292947,-872573007844332580577374,-18960996644931978523950,-429132318411638411890],
  mkHint (905004397394118164316804179396245761367) (144316534779183910434794348039480998322) (3865895185242634934619071) [38281914236772254367437974445,173006050806177010920562923385,123803374750258471448100347690,85243325759599992313189530518,60007309318033454853574443934,43305583338892602229059956202,31910643649218133718890602063] [-846281001010142951640872430948,-136082519024280276714819782186,-2085400407539686652571923107,-38451074393659660342973392,-779055970154437165990828,-16735793190966327507994,-374374237648705797642],
  mkHint (947080419694828012103987202328187070904) (137206266808029750935830944613227360014) (4048628222084427033123294) [91031275129919716203970988595,220320187254282302473373861454,166242325098199846058646518631,123309422741216941524618384475,94151125966037717740227647667,73931266236078687329358075279,59380696648516303375401768036] [-825938220108915229342939473289,-124786064022908624764201938394,-1891019781582793987999994892,-34469228114197316978577242,-690238260508091778965497,-14651739308372445060303,-323801341448306788933],
  mkHint (990112733952077182243368608033595305469) (130012261563579573266179591507152665907) (4225863227443496877798481) [145399672658315858572848703992,273618790108184807720341273574,218492183385715674760155688995,174531172372231769913948712949,144364996802300756435064052895,123157090080920122462992748488,107637915079352872788071204976] [-803117778567515004507369326845,-113752707075406048900556589446,-1703843292723951060041699583,-30689020626314422879757642,-607107156906375410634258,-12728622128207741736703,-277791847358042060012],
  mkHint (1034101336755071092898517536569932090502) (122791850679846479366462870558388626452) (4396893590575975054752154) [200789725789637127103787073809,332851006106439745372377432025,281833076086178008689320808334,242265742495518793745296048124,216798014307799204599613142270,200614465471394371411535150711,190468165826885349528798421149] [-777955025124532073146764500689,-103107707285230546484033610427,-1525840459130193291309646155,-27145549581116260772426781,-530297747260949305557618,-10977186178801881642434,-236489607857483112119],
  mkHint (1079046224949113442015399947402060945396) (115597965855435286434076985388076704149) (4561147592082634861425117) [256629669990002708521627263832,397867728928067169078192657794,357534696261447688825382717146,330408224128790267716267651672,319425897971108428140407868727,320108293079193383480257380062,329599699350529795119014897657] [-750634179462119115872830341855,-92949439852277636641034744923,-1358444221111293852010494525,-23861630409833115943841960,-460148536249028433060778,-9400855179862839293563,-199856686797251543455]]
def hints6 : List Hint := [
  mkHint (1124947395656644603777142091350025441471) (108478875128012925713876245295413272452) (4718127431723172720756670) [312383038735295719769828243359,468423987444566733712818746024,446824110118926957500970877041,443404570514530383655489225341,462423524956389009530379437624,501072739961539458766939429531,558611409025994363414987210379] [-721380950432181676432967803769,-83351293960203826560212701205,-1202608252118183568254559522,-20849534623302074255464780,-396753768132401417852510,-7997290760002089661652,-167719282843914529267],
  mkHint (1171804846293043727048880902694462456678) (101478010301261568817455974241501495815) (4867404392568391632421261) [367556328502060730951172604186,544183899111210123197023920759,550852059875060167152529600640,586248115238848640740777656121,658565795540793452332939284505,770400908653058472252585331181,928433080991970358365610996102] [-690454783814357550869454550527,-74364173394644656059318341792,-1058871743311390093933417499,-18112789642466432835052092,-340014316438169849876146,-6759833429413227998645,-139808318663880099455],
  mkHint (1219618574578133612882657163874429461710) (94633879239328140244852396962579809244) (5008641987303352658899877) [421705077131770378174155186909,624728509398853058577626217904,670659708446071339293454574593,764458334455926044026828514709,923648055414836320462668233432,1164702676579933607087704621245,1514944921747118009650425916533] [-658140633130627051874257730538,-66019183922944977154552375533,-927424139633176424171211835,-15647884179855900494544432,-289683795258785418448293,-5678755797574950069756,-115793359957237131844],
  mkHint (1268388578544271014946459834133918381753) (87980056055324006719560756802603170132) (5141569971675399070823362) [474437683329649928081658317713,709565231754338631465655742936,807145840631799675288589895312,984038532297168848947776942926,1276910782637470432991222284872,1733035138576347618967828940192,2429283634745113943615631228828] [-624740355947997211016570141465,-58330324914905110993365266424,-808166655318579687861427125,-13445819331071403310539241,-245408839979376297889069,-4742314729357858207405,-95309948883477929974],
  mkHint (1318114856541817944200667590409218055759) (81545241681249717145716970151453686992) (5265965147865100380333747) [525417322071516813749646195943,798138621086133856130647945649,961035618812571489324831389086,1251410753312832216564854876435,1741450438330995856915031703403,2540138774444402837964892605042,3831567101931386846363434170584] [-590564469741049815609266238373,-51297206336476212474586339901,-700770837669867957826120376,-11493515026289440064559548,-206764025991484805738604,-3937623580713855474390,-77981218849783304363],
  mkHint (1368797407242683199639839615032380181767) (75353386917083443599099318051292692010) (5381680915109656811988782) [574362737776573779122223162487,889843062366591236726081888258,1132853641592015937086117540197,1573330090475064491558480076559,2344600550074506535167046528659,3670204649029862300628126027326,5948865691516435077699237886035] [-555924459384505000263540879121,-44907664664320098424723810345,-604732214783232020304852049,-9775041464481806658571247,-173281103901375267019545,-3251348636278072469432,-63434252210799434899],
  mkHint (1420436229642507763715371604160207122709) (69423869816110388980011783744690398291) (5488606554816997758797718) [621047235577636106854165966537,984035529676013969861425154980,1322900044910823378363597150403,1956775141296041591544918487500,3118254270594832025917986231084,5231158631858521659502012296028,9098307453225949957748142090844] [-521125454260572010109866492463,-39140142084070296262709633151,-519417157707381073362916469,-8272651127122951480987859,-144472418292862391386716,-2670238567840633217450,-51311733452351999360],
  mkHint (1473031323061951333342830230908152574287) (63771719169371336745282123672333079752) (5586682261785765957989736) [665296773444564473766961854818,1080049118513274234978630196402,1531232373016341499577280171846,2408819059865013772677465238839,4099108784022501431442051912256,7359437626424042084327166690006,13716292502690519834445994569988] [-486460010265299587423547193865,-33965907689568129867428841310,-444104447677490613958611317,-6967649160235900592198643,-119849607758475512579165,-2181520523643971483392,-41279938805103252135]]
def hints7 : List Hint := [
  mkHint (1526582687147426732548744590135957857952) (58407875899220428094560580378426294111) (5675871951662769698874984) [706986913472406434050584927638,1177206101313927142813287746479,1757652320289782888143422155677,2936480490320257018521488120664,5328799845004090095027711046165,10225176939895213821426358263219,20394768156745211195321957399552] [-452202659312051601977823663174,-29351006677595109297449676057,-378020158459600187475063077,-5841088010019516281916369,-98937640811191972554537,-1773173597338231335071,-33033561405487207865],
  mkHint (1581090321871529071963466220491700576982) (53339484352318046994909377769414003644) (5756191887423788374183298) [746039363601471739839860833662,1274831236221767694630377915773,2001700182441221681661747087176,3546562710200542073362321428412,6853911811701406889294750856774,14037722913485095301155779629179,29925548268721884398461523350667] [-418605612495734979347696175012,-25257983107450771757967958023,-320366906780210714304639377,-4874315969438171480519055,-81285071582419844780353,-1434106179852368311548,-26298156604366159509],
  mkHint (1636554227533320368864503014422363981156) (48570205784964515206544546722878474234) (5827683174835147052901260) [782417767751529172226349807534,1372263870370051799694256997649,2262654955441026035092189225377,4245480420335947342473504611991,8725829921975958623948582271146,19051299420074095818043572587455,43353459056835639088122805485786] [-385895241089022651347585508836,-21647321313064306562293734343,-270347059850665408684189283,-4049383077784253460382214,-66470863241896256232729,-1154251502571285661703,-20830689231846515347],
  mkHint (1692974404758559485785690751524513708518) (44100546744940434635476253824986183900) (5890412179145681736060214) [816123198221032717252159411665,1468869105672353216406549710224,2539541242244485616316245978839,5039081466696436552182505772614,11000419350203988214633136700660,25570641967231678488227456724113,62038953115554297856054031102938] [-354269728756709056808999123820,-18478672856853824640988294605,-227181237908497026299214588,-3349336906795445784241285,-54108630369344545017203,-924604146454275336866,-16418790981635924903],
  mkHint (1750350854499911981766990153362676978290) (39928195558307666310046575968150947903) (5944463913476950670061733) [847189450559760671947690080237,1564047656354428003133585667278,2831142443804519322941482482290,5932468265947935904234236838525,13737513603611997199838483917892,33956354581651163342630122874650,87730496607005884078708872451196] [-323897644935116485044305058512,-15711853842667878495901753917,-190122239831147774359428179,-2758418783915722711117554,-43848697675160732121338,-737210005694521833495,-12879086447124948800],
  mkHint (1808683578037134093594773620717009340786) (36048360709806411000381929701258310511) (5989942444387143665352221) [875678325835277839335647917752,1657244347775206031553365142861,3136020162134241911551953114393,6929825808548579573877487142759,17000205522299907108161257054375,44629717043535977890237839688208,122646654516449266066477670954833] [-294917415781838565711346479515,-13307637891026023483541923010,-158465073920802404355382714,-2262179314012694627756409,-35378488365861792695443,-585123292494256874122,-10054935439532218210],
  mkHint (1867972576977198138188053532055515916958) (32454105543592935107027161454401033562) (6026978352776963314707789) [901675037998862088144429884892,1747955235713562832823495731200,3452539618086499565388777194681,8034263966671276752156939462497,20853945386245087267209261101541,58076654592492263036459998071040,169567343465189022074331887838641] [-267437562295717159188404180019,-11228362507050353322834619557,-131553632533213755095008082,-1847528406149149761786523,-28421651042473379941222,-462341104232778394113,-7813850077298796425],
  mkHint (1928217853254311232226566298503562418963) (29136674388945928004112131175398638467) (6055715279546444096168020) [925283727702690861012033837868,1835732912756494257791871636254,3778899135862008048739617338357,9247676515633684448495423212083,25365442473920772210936229342283,74850509444669792910796049548375,231932939881184262655367070767914] [-241537578370092994469601248450,-9438370752120675321701617875,-108784568623257692061752653,-1502734139500996798781627,-22736284605124276498740,-363724241836362265657,-6044786630890945689]]
def hints8 : List Hint := [
  mkHint (1989419409129773178391567170374996400203) (26085805915482587531906284172311121143) (6076289575987511412335265) [946623169060239560777334709822,1920189931520129466604549213034,4113162245140535524381865560997,10570619568327101905964238004233,30601372709977506453124986130956,95573219602932629287507100266212,313949066327280903559888195524899] [-217269449091734428621844161400,-7904319262215194800709326130,-89609005945142755788125444,-1217384708954076259014604,-18112586498514304212337,-284911538619894260356,-4655465996614704450],
  mkHint (2051577247191620405948602111940065415208) (23290030227553860942981671051277873900) (6088880069489549634153328) [965823004179230412661509939804,2001001446203971565407502322996,4453295421546691657255377427453,12002229632125016845687533445890,36626975376622804842281559875585,120934795645477218837012371231324,420695158784099496383457182983527] [-194659699974118447172829729704,-6595372001634065992283280427,-73532517392581928304033288,-982323504787575905141468,-14370151345251262801688,-222232560865640363262,-3569818002242119816],
  mkHint (2114691370354008777601216095814666720871) (20736946902379063473691705584718822408) (6093645946294793943221659) [983020092034532662863052050170,2077905440306858503655064677484,4797203899466886742934325035112,13540160692339552552934685327431,43504479415710391615693485318158,151690440700898549773008602797339,558231930467413975699653971733729] [-173711575635954104741680089470,-5483282911708612798983854433,-60113574799741875686880350,-789563147018458089078108,-11355058301733491306374,-172621557865362643213,-2725599619445863664],
  mkHint (2178761781856296856250631319164757765973) (18413481847376479336393440049023962045) (6090783745185158102812559) [998355447361928758278218608026,2150702416550399346216327078050,5142771356957451096759770639770,15180570415910848090115068242134,51291509134099687269478408671575,188655493372657252553729007604546,733705142775704828922799040601173] [-154407710875044708475167682903,-4542415386457203379861286813,-48961193790552153376320387,-632191158836718788534283,-8936977376434651414909,-133536701119919500591,-2072249873738846671],
  mkHint (2243788485261801079503368390888301725438) (16306121487224237445118639981943472582) (6080472449408070441018244) [1011971401232312228253879019903,2219253117720778800283250601434,5487895809910545464728956421823,16918129419576299933621450645371,60039400700129067041590317089451,232697512486583199427737430954562,955438509380732083193499565284716] [-136712721038268340160507397163,-3749687334372531870440181093,-39731731642588748994502011,-504267971071981975095965,-7006317728326356557161,-102884867477009969810,-1568973308083870783],
  mkHint (2309771484456203717177605084170755972228) (14401123380696925415657049249147121339) (6062923659017767017993456) [1024009300266236788208826747370,2283475842470972125471239987801,5830526892187900143483468281746,18746081425648698820287462387203,69791605649822707927507978722635,284725958017369387493026772964255,1233012571689074219766841659298663] [-120576033456904353055492168651,-3084479075224489224371328054,-32125363137875581363540435,-400725671789090813105325,-5471552984887749172234,-78953907689550618351,-1183070509121795528],
  mkHint (2376710783645602291529150800521024242622) (12684702903655577082214182065943406516) (6038333822182809380509660) [1034607471019864252105633354199,2343342303488366846203230406236,6168697812251679917689930643432,20656325813463023809195174324135,80582106561278694552453210633180,345678844811794513183604364194288,1577320443868540744445677809645978] [-105934528479474764041711061326,-2528499243078459054537502106,-25882228690707590759133701,-317267848938435535350127,-4256724459812087630525,-60352012014599169160,-888493440296612169],
  mkHint (2444606387354194426290811519793553061340) (11143196112228402809145718401030532935) (6006920501855285368050550) [1043899637396302058238943449880,2398873222586113020774417146755,6500556159478408609132073917861,22639544611448412376771237752152,92434021191575579548060363600737,416507076445407866048787025102268,2000597066492941369752642574121522] [-92715225694136328641005310207,-2065633473593125410077262904,-20778579652400874377569589,-250275184193763594503929,-3299183698510614365477,-45954694532559920008,-664618542110495619]]
def hints9 : List Hint := [
  mkHint (2513458300421594248016155373091241628428) (9763199315751937883700913117194328885) (5968916653409389641671396) [1052013656610035810279205372155,2450133316871602988997644984039,6824390402033548496706599148986,24685358574786088080557396471417,105358394906856044970198240191556,498156453625194750796861696443065,2516414771916080650024362109648381] [-80837720937385241786077332313,-1681774611468180990233987314,-16622926037295785641515340,-196716755895600458062590,-2547561023769630787878,-34858700451706918158,-495211262670417825],
  mkHint (2583266527999775138467272201372469168653) (8531686240896975518138415782260771215) (5924543889277302322247219) [1059070529972272611918351826970,2497225709626334339989018452760,7138650463328305303926352175195,26782499542741299817450642809944,119353174330484636197560965208754,591547338696207783245559064358962,3139636985738279373975752022689581] [-70216461220422321840031113989,-1364647432450584051093408212,-13252343597387033531017941,-154068904392440133631444,-1959973011293083326503,-26342556566312198112,-367563689480552455],
  mkHint (2654031075549628702023312611422750419669) (7436103956759864009883564212517747914) (5874041708046238653712487) [1065183743599020939361013095225,2540286458634964096550551782340,7441965252962196920473138552280,28919012811291606172949902513061,134402519442212306632506664047125,697553134038427893638101006916323,3886329188137152849562087474415567] [-60762852804594062178031742308,-1103633971982308460804847265,-10529005796946107984225873,-120242110455468643719887,-1502459706964970411493,-19833157289741758396,-271783078406832451],
  mkHint (2725751948837121329917821050473866287776) (6464448957259491891703235870765476207) (5817661667720421551986403) [1070458843843776958156005094651,2579478995872561245590815046800,7733154975213908174063426997358,31082471987996523528203792730970,150476423332345957432561050468807,816977798506914815390212891900278,4773621446501657437659884218258021] [-52387072224704325710475857489,-889600516152129623850226020,-8336945622356447910487024,-93515493223373301450499,-1147630727454579295229,-14877646064821031947,-200208737948141012],
  mkHint (2798429153929017932002530913072122839930) (5605324964941335010377226355771133029) (5755654485679083190932382) [1074993215420916601699299648139,2614988592547410687594661445699,8011237932148349556909464847877,33260196833634474009465395367692,167530634620910778612821225308192,950532835663048412337737952565420,5819518418690353408778729350808800] [-44999649525121057848999984764,-714732306438430672161317836,-6579100557864764450555118,-72479111733721950898595,-873507997417510324879,-11120021793094212890,-146938925827608389],
  mkHint (2872062697188127608641602640780622938488) (4847984133307667672118356387965649223) (5688278051068348028652531) [1078876053176997112275917337901,2647017127721169466603951207729,8275433123866123919944143011497,35439475372228973364542695883571,185506945688115789127667129920007,1098814826175985678887955333073295,7042658618494288016530221281282218] [-38512823712330747710985740760,-572378149168536049065457150,-5174647775305911710050376,-55983636007595771463083,-662545084511671478424,-8281830420800011839,-107449870346062855],
  mkHint (2946652585268008686990631297473650801159) (4182353387939937430520625484238900597) (5615805338758926048495506) [1082188489607305706540701964846,2675778223091211257351153943702,8525158854242653864118321595981,37607784319079794061996247488749,204333855041446821730526403765674,1262284389087368064843512048140816,8462025838940932661219071888811296] [-32841644376554789566868928916,-456905679926181616701501508,-4056619944683741189111188,-43096764746799142538838,-500801921519297140051,-6146334887951027285,-78290985460787371],
  mkHint (3022198825107051154572846304186485148235) (3599047665409966874332354825877646000) (5538504217413741410924685) [1085003830247381991488280952079,2701492659744434785032423006369,8760026437575208875268550707584,39752991015395248412413095344358,223927498849671737770024122456714,1441246574103378377804932167546813,10096610195948606092774002076171612] [-27904839114218874104225141001,-363568495621121245790154541,-3169795833632714300865167,-33065839290921977706660,-377256094759439765777,-4545636709530989455,-56842811176059012]]
def hints10 : List Hint := [
  mkHint (3098701423921833647174350844100622567781) (3089371789104932819696239201948284879) (5456659147497861923290622) [1087387898457034268145240539871,2724384364716983199968277161991,8979831455916789447078917470534,41863547924375191326526169320667,244192961847976365190548078587147,1635834546968864776838594768793749,11965034282142291678675414562394889] [-23625490211804115603339977463,-288386056565338714820697345,-2468855875474633697326298,-25286083946185010373879,-283232981511228768828,-3350279766162965633,-41126156956544286],
  mkHint (3176160389199630382780060064415211595577) (2645312668584959796333955501316817589) (5370543768114097195179520) [1089399436535228968933729620978,2744676750425861600995631905626,9184540937791203791940950796688,43928656116703524436198808448274,265025762590630272070700875766671,1845995732903532890503266387660214,14085139236779302306887828710842034] [-19931498119894537011921514768,-228035463943418813057573258,-1916775876818525581519441,-19273748522642807492501,-211936523295611767833,-2460900492809393165,-29652402253110684],
  mkHint (3254575728689921400466282873178451190830) (2259523429890630850017535645405752354) (5280449374276955418427014) [1091090570067760321921532695479,2762589681864433760630118346143,9374279421802393483182936851171,45938416073543626231221327549814,286313668969600406196663154832303,2071482839688322070876298477199038,16473558014137466816650208695194687] [-16755895673575034176846903956,-179755561452182645850547034,-1483445803732472131117881,-14643631263167989525831,-158066307431613997565,-1801575201228934383,-21306942562945799],
  mkHint (3333947450394737805582728838843876240463) (1925300984072738506135619953606801449) (5186664288588537751364028) [1092507293170385326187580060744,2778336850431204923250151754581,9549312438071305409225853480414,47883944036509668220459391892845,307938612282395700160963461552568,2311848530741497770647495291037681,19145272089858781732432626944457067] [-14036992000573667274454095751,-141262007509297652129256828,-1144484791810207000107084,-11090328615410103978711,-117506282082184096888,-1314542043213301692,-15258851099865915],
  mkHint (3414275562557653101044697231359667591650) (1636558425562094173280504438439741572) (5089481133220748557085046) [1093689971755318880287031296642,2792123663027548773523574930712,9710029139961518821492871148904,49757463248145111365371167441527,329778745853359881225190604137880,2566445030972300597770204625822542,22113174173385809768596172971619562] [-11718404643543715502576132036,-110673188413342867326254636,-880236343331599957154701,-8372745128127026384725,-87073832570638247547,-956045296340326661,-10891349863987895],
  mkHint (3495560073651212777729261712983828605030) (1387793525845674139083640846976455024) (4989197009629345950546484) [1094673847975467170967934643821,2804145587753787644751974231866,9856924319623011577885216810645,51552366668284317148621546459023,351710563459979086826229632328746,2834428599410042678232104420231706,25387649378347917822345239053135476] [-9748981617575466799941390864,-86445792900041905841448641,-674919528604134451862092,-6301349664796647963911,-64318400311922284120,-693078174910606966,-7748545672821120],
  mkHint (3577800992362577842214720142209065548627) (1174054455781788033314976030377251414) (4886099594535691251386286) [1095489532875111670240172523253,2814586892773105335059976778006,9990579914515038455457138184076,53263246487702613488174776495649,373610954228187749293520389254795,3114768054207816665648780868154610,28976179407245727907404742248295628] [-8082639602047227248228736176,-67319253190301322506621969,-515917148091499201449217,-4727759761500330046833,-47360852099560378359,-500844771791062600,-5494855781150220],
  mkHint (3660998327577144594905720365212174496739) (990903735738747429899811772552503330) (4780481161435151066333124) [1096163485151033286178397151332,2823619813632185625705957358644,10111647328576115936921828152299,54885901991509247405485373527342,395359257885732043795255778220299,3406258583695534053431757615469916,32883000376777097863832781772410761] [-6678141340263748517006501463,-52268192676868601595083715,-393182715345150726016855,-3536280598815929119959,-34766087650477121674,-360793214791065902,-3884264507436060]]
def hints11 : List Hint := [
  mkHint (3745152088359893474093121350033071433756) (834381279972526719618461368535471044) (4672638537261552157034294) [1096718465515594212600684174727,2831404059333839020492004713093,10220830436687785383848171597499,56417322189922621794385281449699,416839208994192930628396718967214,3707539904197830379550211419306098,37108821637974159206885318584240791] [-5498818964273588969435452054,-40461873828934930981389662,-298748397229547342793326,-2637060710839245357944,-25442447043184763049,-259098252529545088,-2737133912640371],
  mkHint (3830262283934214909231224812814479391765) (700967273084703083670126527845086045) (4562852003897018617433362) [1097173960358350110426780775975,2838086582796457798296131229926,10318869131392352913575615790872,57855638974463886289149319020930,437940623888864523305927663162897,4017116845343714370050341433915499,41650596820710485963902414922800000] [-4512265383834438970573951195,-31229894635268980334048911,-226319589889426044346502,-1960590674475547700937,-18562749242679536389,-185497127555824646,-1922806505394301],
  mkHint (3916328923657960652387270959388857640545) (587545494273469593815194999487551218) (4451413154012482397686691) [1097546578185545379202360809753,2843801657995405769193704256411,10406524853007931342953153738888,59200070196184672092399967498457,458561015537279307465037242037630,4333384829056398997478979059636237,46501398843637946557484820770165917] [-3690010350464690315537529585,-24033368653103209939795531,-170942906566559574145732,-1453306051271746208336,-13502638499963021295,-132401025566830670,-1346617768529148],
  mkHint (4003352016996475760226320076154592274711) (491367591122781794835229548582768016) (4338596710304387977008176) [1097850410421840240097379225592,2848671124796549103594603892944,10484566956823490707213924916929,60450837521783544677539247080018,478606847547177735470605626652840,4654655918206947443518146078238518,51650355129064915831699480977838782] [-3007181059402750390394778754,-18440752875864479077800051,-128734974833285691524434,-1074083746582384463780,-9792610037986879237,-94219357024965534,-940238004748837],
  mkHint (4091331573492380053988825851781546438053) (410018700087389624851557245352789047) (4224681316605276678610244) [1098097361404753274169310319708,2852804835828753455873529483060,10553761121172233171151396487282,61609078226714390332483250681987,497994631808829608547144769978039,4979187923494051270130554995906258,57082694432736084856326519692971252] [-2442168541999676656082987700,-14107778339801224133066607,-96662761963825946803759,-791470555634385696998,-7080923420649669028,-66848974906088583,-654530444852163],
  mkHint (4180267602731889241258040738548410335966) (341384716397940370799825946636918853) (4109921308635348799636532) [1098297443914571659439172760497,2856301205103987651997302377406,10614858905880641495146544324649,62676739850077949896615575130153,516651631361980955795735451175397,5305212222494035386696155572024731,62779850786072510071065337038516901] [-1976297628756935627257859231,-10760804269404039338670691,-72365988557208054234403,-581496530783165062233,-5105018199414366847,-47289331252034404,-454288397757603],
  mkHint (4270160114307495641328104540701987235812) (283621432212001925098292572649833188) (3994588471370377298897825) [1098459045734217413896055265639,2859247895896029448200800745991,10668589653733220050234141787970,63656480674121772938537009931748,534516487532078054242130996808767,5630964786994686326365743396763761,68719710154006844784881955764158205] [-1593513481938398372190014407,-8183131536282382611308279,-54014624707454245921722,-425960995431602057103,-3669613125676276045,-33354117994032502,-314377265811955],
  mkHint (4361009117776867235699100976525658764378) (235125688520664874560521403878073097) (3878936789165493732969236) [1098589164055119061316972183624,2861722538238620783466448815615,10715653392961570312086449336624,64551557716986363461260450378219,551539421234307463843225836103648,5954713758259874447866894536683076,74876897759192707126719223877864091] [-1280080516868742595392919469,-6203751711977608610683291,-40194692300971577431481,-311091844080819833762,-2629969554422287289,-23455835917029714,-216915407433276]]
def hints12 : List Hint := [
  mkHint (4452814622617872068478280108124518651528) (194508623356286938933689521812436964) (3763195193926244255470338) [1098693612073723413702588551958,2863793487392105616033652334656,10756715257548638960693814373198,65365714221277916568323773181943,567682156595842631835508239169966,6274784780942805996029442271671346,81223124545850204396414380078410662] [-1024305451026862605601389362,-4688194940922256434208282,-29817541616760666872424,-226504624277517893821,-1879185664749518256,-16445813081131226,-149225576546778],
  mkHint (4545576638179693188008473932901976025802) (160571045783882292673895009915844734) (3647609315784414351585966) [1098777201024740266659332679505,2865520624614056079519094993055,10792401827928560827888476359253,66103079665838779187938610125192,582917798268440618507327118870996,6589587676695598013393140228890621,87727666021945744933203026845431592] [-816281690300531465159008230,-3531094855771188629543154,-22047919558377835240922,-164396333756782791125,-1338577221596907486,-11495754184951350,-102350993586559],
  mkHint (4639295173630067479474129121826280085683) (132280921377270387266859108963521331) (3532399239937616535367449) [1098843897065298686388592629868,2866956127477286621519907656394,10823298241764973261427813736112,66768065025605038751411842590348,597230317871680396275987878589318,6897636890689010565194651790710564,94357827647749145005578662321471222] [-647653560402667692834176174,-2650163349390675322782792,-16247104018747837307026,-118923011752511730750,-950419817027837130,-8010348285413582,-69984298447307],
  mkHint (4733970237898759753258883817621479563382) (108752919642005031863237708224554419) (3417773272564627676725898) [1098896957288533261717623607956,2868145232241837609845789518731,10849946643427868718812326360629,67365268343897317766951333648489,610613927436373419919936438596385,7197569927719589241657847841949557,101079469239843053689596183860466675] [-511406020790385156873837299,-1981356106879196889194426,-11928318275914373933662,-85722630986988169381,-672507345627298774,-5563160469113082,-47698608921522],
  mkHint (4829601839617470872000497722753120480918) (89229946333945868142019577272869964) (3303941718044388858891846) [1098939046697299198647842726022,2869126969971152766494105357596,10872845728908510892435314028429,67899390747663492043432315778583,623072361309032845588488602805205,7488163569673196570839599515911830,107857581609904174994124726971640789] [-401675433931804937593350667,-1474992755285746020172476,-8721801709054862387340,-61549916394766707124,-474080272300634497,-3849713281257364,-32396896773542],
  mkHint (4926189987056474696060828056366252962198) (73066562979097569644383342897254404) (3191088669092717958605377) [1098972337650056549978011948183,2869934853099928446752712448206,10892450909767032828680772227383,68375156490015166493895202635067,634617934044570719552449305546277,7768343998664788840161835266118900,114656817523795418246574527510755499] [-313581222863856830613777040,-1092659146914275810280137,-6347576713390533615994,-43998103357631950367,-332792147345687133,-2653293368075171,-21919313708177],
  mkHint (5023734688058381958714290900580357632454) (59714181262798459757172248186248540) (3079399810890817613033270) [1098998594692127977614348693907,2870597525970264899622417716637,10909175388171163930589198137626,68797247374388075739394723195330,645270625887366683025172322353053,8037195678952000119764510162502745,121442072092305075447741448697059176] [-243078511261651767844073899,-804749593673051071261385,-4594333528764330700556,-31288003664395180547,-232460181664401898,-1820141871913772,-14764338310976],
  mkHint (5122235949969538146532796716286673263036) (48707910477674736770931986523292730) (2969041239814267819840881) [1099019245969428123104594307192,2871139359751449307572647729101,10923391644248967144644375261465,69170243566002221997611441280787,655057039286031035647403951974278,8293964754247633362282714773176950,128178999640979110936912703415401444] [-186828489618499939397546537,-588517987835648347541784,-3303080664611655311466,-22108395658932134966,-161400944577833415,-1241498159241176,-9891281827428]]
def hints13 : List Hint := [
  mkHint (5221693779569674870877481399459602661182) (39654931090678712536985998249431636) (2860166296978628310067487) [1099035443343271559550159739419,2871580998738465851883597144266,10935433410817936977048452979244,69498575407991813974862405259161,664009363502485331834159553293184,8538059595585180430975574509635184,134834510559371736766272113872499365] [-142086390562344697887255376,-426543458304380186256792,-2354563783683320530765,-15495919552131810285,-111205219348115391,-840664997369068,-6581037390652],
  mkHint (5322108183000547395397043785884897256686) (32224265953167689006337494831686814) (2752929416494424706763465) [1099048112732346504818272538087,2871939857100045649498278750020,10945598014881633165393030031828,69786486146136156964000608771889,672164387802436070034327741353939,8769049317474071149365443313396183,141377256436735877460324805136618483] [-106604665948094501758111753,-305524512349721791973791,-1659605263291580564407,-10744918619658890046,-75838488794210804,-563716504909914,-4338175117624],
  mkHint (5423479165694401778887920403550018184237) (26137822040381264363139543276086268) (2647457988065172586656783) [1099057995861065125620428470959,2872230560696026121937053908849,10954148807158248478538016777778,70038000229789719841216552306429,679562454815371573724279810364338,8986656994677832922433966445678459,147777996129309598315717677829326156] [-78549852261119576867238874,-215335108950323907003680,-1151714924648568821852,-7340012806577062004,-50982913443054166,-372846874799454,-2822349118265],
  mkHint (5525806732303219917958415191636935602401) (21162579243094389180699692219763093) (2543880233361307613453323) [1099065684987956994563415829662,2872465344648999815271307825724,10961317827171722980240777010517,70256902958458559254997966958129,686246548949381339521915584127838,9190752734662382068348824240123978,154009965674426096348943996422545739] [-56432080163251997723607480,-148289996149198882454481,-781466711857721661642,-4905906565990930264,-33558039095821597,-241628675407793,-1800426523649],
  mkHint (5629090886629785687951617589797627124966) (17103808092114256512698653967415898) (2442304095454012614334080) [1099071651463268039608543462948,2872654402348697788022486118958,10967308435018356035452467088274,70446725337708243672623787663723,692261386940197688616436196967296,9381342886354560913941299350770366,160049131812817410704416319022306718] [-39045051399848532429768494,-98573109968415462951027,-512223732405301819147,-3170083044303948704,-21372343737515136,-151639689489707,-1113155699751],
  mkHint (5733331631561696193224105943516834309781) (13799204895475495249011608494677762) (2342831140489333993780932) [1099076269229194261528273592193,2872806193355434285713068864430,10972297971104463014704579396933,70610736835423527697933052932112,697652623904634359203436444574351,9558558730436202728431593378721275,165874410056147294220530400623008975] [-25415664478188310867542318,-61795798015836747211762,-316907205676080899441,-1935220221463481773,-12871109058300095,-90073880831940,-652054045955],
  mkHint (5838528969009504552248823946132830451650) (11113840198824524424041920982350474) (2245542470718086646431014) [1099079834004551874693307128063,2872927710916890934991024852874,10976440312840200780880587958004,70751942722457035580070855961024,702466109562009404947200750812183,9722642853701241705190032351579151,171467778650983586283859811099360427] [-14761690139151675683734665,-34655790382224462451052,-175558407699071168466,-1058835116454232421,-6954383545801448,-48053290429260,-343421027210],
  mkHint (5944682899850220429241107727002156489332) (8935824398333606409307871901765342) (2150533647964542973817666) [1099082578964705501200525577711,2873024715763120263192757797707,10979868391815971579114823031277,70873088478786978381282741690191,706747310310441384788245175280000,9873937297713428410898580123108004,176814411554694145968414332454851152] [-6456556501852750839451718,-14675285516589866194446,-73507464575371278434,-438325807000579596,-2846074112770988,-19439704670348,-137319631430]]
def hints : List Hint := hints0 ++ hints1 ++ hints2 ++ hints3 ++ hints4 ++ hints5 ++ hints6 ++ hints7 ++ hints8 ++ hints9 ++ hints10 ++ hints11 ++ hints12 ++ hints13
def hint (i : ℕ) := hints[i]?.getD (0,0,0,[],[])

def fits (x : Sample) (c w : ℤ) := x.ok && decide (c-w ≤ x.lo) && decide (x.hi ≤ c+w)

def enclose (r : ℝ) (c : ℤ) (w : ℕ) : Sample :=
  let l := c-w
  let h := c+w
  ⟨max (l:ℝ) (min (scale*r) (h:ℝ)) / scale,l,h,true,fun _ => by
    rw [mul_div_cancel₀ _ scale_pos.ne']
    have he : (l:ℝ) ≤ h := by exact_mod_cast (show l ≤ h by unfold l h;omega)
    exact ⟨le_max_left _ _,max_le he (min_le_right _ _)⟩⟩

theorem enclose_eq {r : ℝ} {c : ℤ} {w : ℕ} {x : Sample} (hf : fits x c w = true)
    (he : x.val = r) : (enclose r c w).val = r := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hf
  subst r
  have hl := (show ((c-w:ℤ):ℝ) ≤ x.lo by exact_mod_cast hf.1.2).trans (x.bound hf.1.1).1
  have hu := (x.bound hf.1.1).2.trans (show (x.hi:ℝ) ≤ ((c+w:ℤ):ℝ) by exact_mod_cast hf.2)
  simp only [enclose,min_eq_left hu,max_eq_right hl,mul_div_cancel_left₀ _ scale_pos.ne']

def cm (i : ℕ) := (hint i).1 * 10^57
def am (i : ℕ) := (hint i).2.1 * 10^57
def zm (i : ℕ) := (hint i).2.2.1 * 10^70
def ctr (i : ℕ) := enclose (midpoint i).val (cm i) (10^59)
def size (i : ℕ) := enclose (amp i).val (am i) (10^59)
def fastHi (j i : ℕ) : Sample :=
  let x := ctr i
  let u := 1+x/5
  if j = 0 then size i * (4/11-x/u)
  else -size i * (1/5)^(2*j-2) / (x*u^(2*j+1)*integer (2*j+1 : ℕ))
def fastLo (j i : ℕ) : Sample := size i * ctr i ^ (2*j)
def accum (rev : Bool) (j n : ℕ) :=
  if rev then sumTo (fun k => upperFactor j (111-k) * seed (111-k)) n
  else sumTo (fun k => lowerFactor j k * seed k) n
def sumHint (rev : Bool) (j n : ℕ) : ℤ :=
  let l := if rev then (hint (112-n)).2.2.2.2 else (hint (n-1)).2.2.2.1
  (l[j]?.getD 0)*10^65
def cached (rev : Bool) (j n : ℕ) : Sample :=
  if n = 0 then 0 else enclose (accum rev j n).val (sumHint rev j n) (n*(if rev then 10^66 else 10^69))
def advance (rev : Bool) (j n : ℕ) :=
  cached rev j n + if rev then fastHi j (111-n) * seed (111-n) else fastLo j n * seed n
def compressed (i : ℕ) : Sample := 7/10 * seed i - 9967237/10000000 * sumTo
  (fun j => fastHi j i * cached false j (i+1) + fastLo j i * cached true j (111-i)) 7

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

def sumOK (rev : Bool) (j n : ℕ) :=
  fits (advance rev j n) (sumHint rev j (n+1)) ((n+1)*(if rev then 10^66 else 10^69) : ℕ)
def valid (i : ℕ) :=
  fits (midpoint i) (cm i) (10^59 : ℕ) && fits (amp i) (am i) (10^59 : ℕ) &&
  allBelow (fun j => sumOK false j i && sumOK true j (111-i)) 7 &&
  fits (compressed i) (zm i) (10^73 : ℕ)

theorem below {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with e|e
    · exact ih h.1 e
    exact e.symm ▸ h.2

theorem valid_parts {i : ℕ} (h : valid i = true) :
    (ctr i).val = (midpoint i).val ∧ (size i).val = (amp i).val ∧
    (∀ j < 7, sumOK false j i = true ∧ sumOK true j (111-i) = true) ∧
    fits (compressed i) (zm i) (10^73 : ℕ) = true := by
  simp only [valid,Bool.and_eq_true] at h
  refine ⟨enclose_eq h.1.1.1 rfl,enclose_eq h.1.1.2 rfl,fun j hj => ?_,h.2⟩
  simpa only [Bool.and_eq_true] using below h.1.2 hj

theorem factors_exact {i : ℕ} (h : valid i = true) (j : ℕ) :
    (fastHi j i).val = (upperFactor j i).val ∧ (fastLo j i).val = (lowerFactor j i).val := by
  simp only [fastHi,fastLo,upperFactor,lowerFactor,apply_ite Sample.val,val_div,val_sub,val_add,
    val_mul,val_pow,val_neg,(valid_parts h).1,(valid_parts h).2.1,and_self]

theorem cached_eq (h : ∀ i < 112, valid i = true) (rev : Bool) {j n : ℕ} (hj : j < 7)
    (hn : n ≤ 112) : (cached rev j n).val = (accum rev j n).val := by
  induction n with
  | zero => cases rev <;> simp [cached,accum,sumTo]
  | succ n ih =>
    have hm : 111-n < 112 := by omega
    have hs : sumOK rev j n = true := by
      cases rev
      · exact ((valid_parts (h n hn)).2.2.1 j hj).1
      have he := ((valid_parts (h _ hm)).2.2.1 j hj).2
      rwa [show 111-(111-n) = n by omega] at he
    rw [cached,ite_eq_right (by omega : n+1 ≠ 0)]
    apply enclose_eq hs
    rw [advance,val_add,ih (by omega)]
    cases rev
    · simp only [accum, Bool.false_eq_true,↓reduceIte,sumTo,val_add,val_mul,
        (factors_exact (h n hn) j).2]
    simp only [accum,↓reduceIte,sumTo,val_add,val_mul,(factors_exact (h _ hm) j).1]

theorem compressed_eq (h : ∀ i < 112, valid i = true) {i : ℕ} (hi : i < 112) :
    (compressed i).val = (col i).val := by
  unfold compressed col
  simp only [val_sub,val_mul,val_sumTo]
  apply congrArg (fun r : ℝ => (7/10 : Sample).val * (seed i).val - (9967237/10000000 : Sample).val * r)
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [val_add,val_mul,val_mul,(factors_exact (h i hi) j).1,(factors_exact (h i hi) j).2,
    cached_eq h false hj' hi,cached_eq h true hj' (by omega),val_add,val_mul,val_mul]
  rfl

set_option maxHeartbeats 200000000 in
theorem all_valid : ∀ i < 112, valid i = true := by
  intro i hi
  interval_cases i <;> as_aux_lemma => decide +kernel

def checkedCol (i : ℕ) := enclose (col i).val (zm i) (10^73)

theorem checkedCol_eq {i : ℕ} (hi : i < 112) : (checkedCol i).val = (col i).val :=
  enclose_eq (valid_parts (all_valid i hi)).2.2.2 (compressed_eq all_valid hi)

theorem checkedCol_value (i : Cell) : (checkedCol i).val = residualColumn i :=
  (checkedCol_eq i.isLt).trans (col_eq i)

def checkedCost := sumTo (fun i => seed i * checkedCol i) 112

theorem checkedCost_eq : checkedCost.val = directionCost := by
  rw [← totalCost_eq,checkedCost,totalCost,val_sumTo,val_sumTo]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [val_mul,val_mul,checkedCol_eq (Finset.mem_range.mp hi)]

set_option maxHeartbeats 6000000 in
theorem cost_enclosure :
    22298831514721472493 / (10:ℝ)^20 ≤ directionCost ∧
    directionCost ≤ 22298831514721472494 / (10:ℝ)^20 := by
  have h : fits checkedCost (222988315147214724935*10^75) (5*10^75) = true := by decide +kernel
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := checkedCost.bound h.1.1
  rw [checkedCost_eq] at a
  have hl : (((222988315147214724935*10^75-5*10^75 : ℤ)) : ℝ) ≤ checkedCost.lo := by
    exact_mod_cast h.1.2
  have hu : (checkedCost.hi:ℝ) ≤ ((222988315147214724935*10^75+5*10^75 : ℤ) : ℝ) := by
    exact_mod_cast h.2
  norm_num [scale] at hl hu a
  constructor <;> linarith only [hl,hu,a.1,a.2]

end
end W4Ionization.Unconditional.Li7.Interval
