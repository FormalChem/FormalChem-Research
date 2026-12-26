module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeTrial
public import FormalChemResearch.UniversalIonization.Spectral.RealEigenstate
public import FormalChemResearch.UniversalIonization.Radii.FieldAnalysis.ConfigurationMeasurableEquiv

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! Spin exchange on the two-electron form domain and the double 1s projection. -/
namespace AtomicIonization.Unconditional

open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 210000

def he1sOrbital (x : Space) : ℂ :=
  ((Real.sqrt (8 / Real.pi) * Real.exp (-2 * ‖x‖) : ℝ) : ℂ)

theorem he1sOrbital_mass : (∫ x, ‖he1sOrbital x‖ ^ 2) = 1 := by
  have h := space_moment 0 (show (0 : ℝ) < 4 by norm_num)
  norm_num [Nat.factorial] at h
  have e (x : Space) : ‖he1sOrbital x‖ ^ 2 = 8 / Real.pi * Real.exp (-4 * ‖x‖) := by
    rw [he1sOrbital, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    congr 2
    ring
  simp_rw [e, integral_const_mul]
  norm_num [neg_mul] at h ⊢
  rw [h]
  field_simp
  norm_num

theorem he1sOrbital_mem : MemLp he1sOrbital 2 volume :=
  (memLp_two_iff_integrable_sq_norm (show Continuous he1sOrbital by
    unfold he1sOrbital
    fun_prop).aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero (he1sOrbital_mass.trans_ne one_ne_zero))

def he1sPair (x : Configuration 2) : ℂ := he1sOrbital (x 0) * he1sOrbital (x 1)

theorem he1sPair_mass : (∫ x, ‖he1sPair x‖ ^ 2) = 1 := by
  simp only [he1sPair, norm_mul, mul_pow]
  let f := fun x => ‖he1sOrbital x‖ ^ 2
  have h := (volume_preserving_finTwoArrow Space).integral_comp' (fun p => f p.1 * f p.2)
  exact (h.trans (integral_prod_mul f f)).trans (by
    unfold f
    rw [he1sOrbital_mass, one_mul])

theorem he1sPair_mem : MemLp he1sPair 2 volume :=
  (memLp_two_iff_integrable_sq_norm (show Continuous he1sPair by
    unfold he1sPair he1sOrbital
    fun_prop).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (he1sPair_mass.trans_ne one_ne_zero))

def heSpinSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem he_two_perms (p : Equiv.Perm (Fin 2)) : p = 1 ∨ p = heSpinSwap := by
  have h := p.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  by_cases e : p 0 = 0
  · left
    ext i
    fin_cases i <;> simp <;> omega
  · right
    ext i
    fin_cases i <;> simp [heSpinSwap] <;> omega

def heSpin (a b : Fin 2) : Spins 2 := (finTwoArrowEquiv (Fin 2)).symm (a,b)

theorem heSpin_sum {A : Type*} [AddCommMonoid A] (f : Spins 2 → A) :
    ∑ s, f s = (f (heSpin 0 0) + f (heSpin 0 1)) + (f (heSpin 1 0) + f (heSpin 1 1)) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, heSpin]

theorem heSpin_cases (s : Spins 2) : s = heSpin (s 0) (s 1) :=
  ((finTwoArrowEquiv (Fin 2)).symm_apply_apply s).symm

theorem heSpin_swap (a b : Fin 2) : heSpin a b ∘ heSpinSwap = heSpin b a := by
  funext i
  fin_cases i <;> simp [heSpin, heSpinSwap, finTwoArrowEquiv]

def heSingletSpin (s : Spins 2) : ℂ :=
  if s 0 = 0 ∧ s 1 = 1 then 1 / (Real.sqrt 2 : ℂ)
  else if s 0 = 1 ∧ s 1 = 0 then -(1 / (Real.sqrt 2 : ℂ)) else 0

theorem heSingletSpin_swap (s : Spins 2) : heSingletSpin (s ∘ heSpinSwap) = -heSingletSpin s := by
  rw [heSpin_cases s, heSpin_swap]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> norm_num [heSpin, finTwoArrowEquiv, heSingletSpin]

theorem heSingletSpin_mass : ∑ s, ‖heSingletSpin s‖ ^ 2 = 1 := by
  rw [heSpin_sum]
  norm_num [heSingletSpin, heSpin, finTwoArrowEquiv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt]

def he1sPairValue : Lp ℂ 2 (volume : Measure (Configuration 2)) := he1sPair_mem.toLp he1sPair

theorem he1sPairValue_norm : ‖he1sPairValue‖ ^ 2 = 1 :=
  (OAI.Coulomb.norm_toLp_sq_complex he1sPair_mem).trans he1sPair_mass

theorem pair_spin_ae (s : Spins 2) :
    (fun x => (heSingletSpin s • he1sPairValue) x) =ᵐ[volume]
      fun x => heSingletSpin s * he1sPair x := by
  filter_upwards [Lp.coeFn_smul (heSingletSpin s) he1sPairValue,
    he1sPair_mem.coeFn_toLp] with x hx hy
  exact hx.trans (congrArg (heSingletSpin s * ·) hy)

def he1s2Singlet : fermionSpace 2 := by
  let F : SectorHilbert 2 := WithLp.toLp 2 fun s => heSingletSpin s • he1sPairValue
  refine ⟨F, (mem_fermionSpace_ae F).mpr ?_⟩
  intro p s
  filter_upwards [(permuteConfiguration_preserving p).quasiMeasurePreserving.ae
    (pair_spin_ae (s ∘ p)), pair_spin_ae s] with x hx hy
  rw [permuteConfiguration_apply] at hx
  change (heSingletSpin (s ∘ p) • he1sPairValue) (x ∘ p) =
    _ * (heSingletSpin s • he1sPairValue) x
  rw [hx, hy]
  rcases he_two_perms p with rfl | rfl
  · simp
  rw [heSingletSpin_swap]
  simp [heSpinSwap, he1sPair, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), mul_comm]

abbrev he1s2SingletValue := he1s2Singlet

theorem he1s2Singlet_component (s : Spins 2) :
    he1s2Singlet.val s = heSingletSpin s • he1sPairValue := rfl

theorem he1s2Singlet_ae (s : Spins 2) :
    (fun x => he1s2Singlet.val s x) =ᵐ[volume] fun x => heSingletSpin s * he1sPair x :=
  pair_spin_ae s

theorem he1s2Singlet_norm : ‖he1s2Singlet‖ ^ 2 = 1 := by
  change ‖he1s2Singlet.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [he1s2Singlet_component, norm_smul, mul_pow, he1sPairValue_norm, mul_one,
    heSingletSpin_mass]


/-- Only spin labels are interchanged. This preserves the weak derivatives. -/
def heSpinExchange : fermionGraph 2 →ₗ[ℂ] fermionGraph 2 where
  toFun F := by
    let G : SectorGraph 2 := WithLp.toLp 2 fun s => F.val (s ∘ heSpinSwap)
    refine ⟨G, (mem_fermionSpace_ae (sectorGraphValue 2 G)).mpr ?_⟩
    intro p s
    have h : (s ∘ p) ∘ heSpinSwap = (s ∘ heSpinSwap) ∘ p := by
      rcases he_two_perms p with rfl | rfl <;> rfl
    change ∀ᵐ x, (F.val ((s ∘ p) ∘ heSpinSwap)).val none (x ∘ p) =
      _ * (F.val (s ∘ heSpinSwap)).val none x
    rw [h]
    exact (graphFormVector_sobolev F).2.2.2 p (s ∘ heSpinSwap)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem heSpinExchange_involutive (F : fermionGraph 2) :
    heSpinExchange (heSpinExchange F) = F := by
  apply Subtype.ext
  apply PiLp.ext
  intro s
  change F.val ((s ∘ heSpinSwap) ∘ heSpinSwap) = F.val s
  simp [Function.comp_def, heSpinSwap]

theorem heSpinExchange_component (F : fermionGraph 2) (s : Spins 2) (k) :
    graphComponent s k (heSpinExchange F) = graphComponent (s ∘ heSpinSwap) k F := rfl

theorem heSpinExchange_energy (F : fermionGraph 2) :
    formEnergy 2 (graphFormVector (heSpinExchange F)) = formEnergy 2 (graphFormVector F) := by
  unfold formEnergy
  conv_rhs =>
    enter [1, 1, 2]
    rw [← sum_spins_permutation heSpinSwap]
  conv_rhs =>
    enter [1, 2, 2]
    rw [← sum_spins_permutation heSpinSwap]
  conv_rhs =>
    enter [2]
    rw [← sum_spins_permutation heSpinSwap]
  rfl

theorem heSpinExchange_inner (F G : fermionGraph 2) :
    ⟪fermionGraphValue 2 (heSpinExchange F), fermionGraphValue 2 (heSpinExchange G)⟫_ℂ =
      ⟪fermionGraphValue 2 F, fermionGraphValue 2 G⟫_ℂ := by
  change ⟪(fermionGraphValue 2 (heSpinExchange F)).val,
    (fermionGraphValue 2 (heSpinExchange G)).val⟫_ℂ =
    ⟪(fermionGraphValue 2 F).val, (fermionGraphValue 2 G).val⟫_ℂ
  simp only [PiLp.inner_apply]
  let e : Spins 2 ≃ Spins 2 :=
    Function.Involutive.toPerm (fun s => s ∘ heSpinSwap)
      (by intro s; simp [Function.comp_def, heSpinSwap])
  exact Equiv.sum_comp e (fun s => ⟪(fermionGraphValue 2 F).val s,
    (fermionGraphValue 2 G).val s⟫_ℂ)

section
attribute [local irreducible] formEnergy coulombFormOperator graphFormVector
  heSpinExchange fermionGraphValue fermionGraph fermionSpace

def heSingletSpace := LinearMap.ker (heSpinExchange + LinearMap.id)
def heTripletSpace := LinearMap.ker (heSpinExchange - LinearMap.id)

theorem mem_heSingletSpace (F : fermionGraph 2) :
    F ∈ heSingletSpace ↔ heSpinExchange F = -F := by
  simp [heSingletSpace, eq_neg_iff_add_eq_zero]

theorem mem_heTripletSpace (F : fermionGraph 2) :
    F ∈ heTripletSpace ↔ heSpinExchange F = F := by
  simp [heTripletSpace, sub_eq_zero]

theorem he_spin_orthogonal {S T : fermionGraph 2} (hS : S ∈ heSingletSpace)
    (hT : T ∈ heTripletSpace) :
    ⟪fermionGraphValue 2 S, fermionGraphValue 2 T⟫_ℂ = 0 := by
  have h := heSpinExchange_inner S T
  simp only [(mem_heSingletSpace S).mp hS, (mem_heTripletSpace T).mp hT, map_neg,
    inner_neg_left] at h
  exact neg_eq_self.mp h

theorem he_spin_energy_add {S T : fermionGraph 2} (hS : S ∈ heSingletSpace)
    (hT : T ∈ heTripletSpace) :
    formEnergy 2 (graphFormVector (S + T)) =
      formEnergy 2 (graphFormVector S) + formEnergy 2 (graphFormVector T) := by
  have h := heSpinExchange_energy (S + T)
  simp only [map_add, (mem_heSingletSpace S).mp hS, (mem_heTripletSpace T).mp hT] at h
  simp only [← coulombFormOperator_inner, map_add, map_neg, inner_add_left,
    inner_add_right, inner_neg_left, inner_neg_right, Complex.add_re, Complex.neg_re] at h ⊢
  linarith

theorem he_spin_decomposition (F : fermionGraph 2) :
    ∃ S ∈ heSingletSpace, ∃ T ∈ heTripletSpace, F = S + T ∧
      ⟪fermionGraphValue 2 S, fermionGraphValue 2 T⟫_ℂ = 0 ∧
      formEnergy 2 (graphFormVector F) =
        formEnergy 2 (graphFormVector S) + formEnergy 2 (graphFormVector T) := by
  let S := (2⁻¹ : ℂ) • (F - heSpinExchange F)
  let T := (2⁻¹ : ℂ) • (F + heSpinExchange F)
  have hS : S ∈ heSingletSpace := by
    rw [mem_heSingletSpace]
    simp only [S, map_smul, map_sub, heSpinExchange_involutive, ← smul_neg, neg_sub]
  have hT : T ∈ heTripletSpace := by
    rw [mem_heTripletSpace]
    simp only [T, map_smul, map_add, heSpinExchange_involutive, add_comm]
  have e : F = S + T := by unfold S T; module
  exact ⟨S, hS, T, hT, e, he_spin_orthogonal hS hT,
    (congrArg (fun G => formEnergy 2 (graphFormVector G)) e).trans (he_spin_energy_add hS hT)⟩

end

/-- Spatial tensor coefficient in each of the four spin components. -/
def hePairCoeff (F : fermionSpace 2) (s : Spins 2) : ℂ := ⟪he1sPairValue, F.val s⟫_ℂ

theorem hePairCoeff_integral (F : fermionSpace 2) (s : Spins 2) :
    hePairCoeff F s = ∫ x, star (he1sPair x) * F.val s x := by
  unfold hePairCoeff he1sPairValue
  simpa only [Lp.toLp_coeFn] using
    OAI.Coulomb.inner_toLp_complex he1sPair_mem (Lp.memLp (F.val s))

theorem hePairCoeff_swap (F : fermionSpace 2) (s : Spins 2) :
    hePairCoeff F (s ∘ heSpinSwap) = -hePairCoeff F s := by
  rw [hePairCoeff_integral, hePairCoeff_integral, ← integral_neg,
    ← (permuteConfiguration_preserving heSpinSwap).integral_comp
      (permuteConfiguration heSpinSwap).toHomeomorph.measurableEmbedding
      (fun x => star (he1sPair x) * F.val (s ∘ heSpinSwap) x)]
  apply integral_congr_ae
  filter_upwards [(mem_fermionSpace_ae F.val).mp F.property heSpinSwap s] with x hx
  simp only [permuteConfiguration_apply, hx]
  simp [he1sPair, heSpinSwap, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), mul_comm]

private theorem spin_line (f : Spins 2 → ℂ)
    (h : ∀ s, f (s ∘ heSpinSwap) = -f s) :
    ∃ c : ℂ, ∀ s, f s = heSingletSpin s * c := by
  have e (a b) : f (heSpin b a) = -f (heSpin a b) := by
    rw [← heSpin_swap, h]
  have z (a) : f (heSpin a a) = 0 := neg_eq_self.mp (e a a).symm
  refine ⟨(Real.sqrt 2 : ℂ) * f (heSpin 0 1), fun s => ?_⟩
  rw [heSpin_cases s]
  generalize s 0 = a
  generalize s 1 = b
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  fin_cases a <;> fin_cases b <;>
    norm_num [heSingletSpin, z, e 0 1, show ∀ i j, heSpin i j 0 = i by intros; rfl,
      show ∀ i j, heSpin i j 1 = j by intros; rfl, hn]

theorem hePairCoeff_eq (F : fermionSpace 2) (s : Spins 2) :
    hePairCoeff F s = heSingletSpin s * ⟪he1s2Singlet, F⟫_ℂ := by
  obtain ⟨c, hc⟩ := spin_line _ (hePairCoeff_swap F)
  have h : ⟪he1s2Singlet, F⟫_ℂ = c := by
    change ⟪he1s2Singlet.val, F.val⟫_ℂ = c
    rw [PiLp.inner_apply]
    simp only [he1s2Singlet_component, inner_smul_left]
    change ∑ t, conj (heSingletSpin t) * hePairCoeff F t = c
    simp only [hc, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Finset.sum_mul,
      ← Complex.ofReal_sum, heSingletSpin_mass, Complex.ofReal_one, one_mul]
  rw [h, hc]

theorem hePairCoeff_mass (F : fermionSpace 2) :
    ∑ s, ‖hePairCoeff F s‖ ^ 2 = ‖⟪he1s2Singlet, F⟫_ℂ‖ ^ 2 := by
  simp only [hePairCoeff_eq, norm_mul, mul_pow, ← Finset.sum_mul, heSingletSpin_mass, one_mul]

/-- Apply the spatial 1s tensor projector independently in each spin slot. -/
def heDoubleProjection (F : fermionSpace 2) : fermionSpace 2 :=
  ⟪he1s2Singlet, F⟫_ℂ • he1s2Singlet

theorem heDoubleProjection_component (F : fermionSpace 2) (s : Spins 2) :
    (heDoubleProjection F).val s = hePairCoeff F s • he1sPairValue := by
  change ⟪he1s2Singlet, F⟫_ℂ • he1s2Singlet.val s = _
  simp only [he1s2Singlet_component, hePairCoeff_eq, mul_smul]
  exact smul_comm _ _ _

theorem heDoubleProjection_range :
    Set.range heDoubleProjection = (ℂ ∙ he1s2Singlet : Submodule ℂ (fermionSpace 2)) := by
  ext F
  change (∃ G, heDoubleProjection G = F) ↔ F ∈ ℂ ∙ he1s2Singlet
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨_, rfl⟩
  rintro ⟨c, rfl⟩
  refine ⟨c • he1s2Singlet, ?_⟩
  have h : ⟪he1s2Singlet, c • he1s2Singlet⟫_ℂ = c := by
    rw [inner_smul_right he1s2Singlet he1s2Singlet c, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, he1s2Singlet_norm, Complex.ofReal_one, mul_one]
  exact congrArg (fun a : ℂ => a • he1s2Singlet) h

theorem heDoubleProjection_rank_one :
    Module.finrank ℂ (Submodule.span ℂ (Set.range heDoubleProjection)) = 1 := by
  rw [heDoubleProjection_range, Submodule.span_eq]
  apply finrank_span_singleton
  intro h
  have hn := he1s2Singlet_norm
  simp [h] at hn

theorem he_triplet_overlap {F : fermionGraph 2} (hF : F ∈ heTripletSpace) :
    ⟪he1s2Singlet, fermionGraphValue 2 F⟫_ℂ = 0 := by
  have h (s : Spins 2) : hePairCoeff (fermionGraphValue 2 F) s = 0 := by
    have e := hePairCoeff_swap (fermionGraphValue 2 F) s
    change hePairCoeff (fermionGraphValue 2 (heSpinExchange F)) s = _ at e
    rw [(mem_heTripletSpace F).mp hF] at e
    exact neg_eq_self.mp e.symm
  have he := hePairCoeff_mass (fermionGraphValue 2 F)
  simpa [h] using he.symm

end
end AtomicIonization.Unconditional
