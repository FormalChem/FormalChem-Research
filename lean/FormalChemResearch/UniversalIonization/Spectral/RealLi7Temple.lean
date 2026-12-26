module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7TrialImage
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Bare
public import FormalChemResearch.UniversalIonization.Spectral.RealHeTempleForm
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Kernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open HeSpatial LiBare

theorem Li7.gg_eq (x : X) : ggFn x = Li7.gg (x 0,x 1) := by
  change hydFn 3 (x 0) * hydFn 3 (x 1) = _
  rw [hydFn,hydFn,← Complex.ofReal_mul,mul_mul_mul_comm,← sq,
    Real.sq_sqrt (by positivity),← Real.exp_add,← mul_add]
  norm_num [Li7.gg]

theorem Li7.pairMass_bridge (φ : Wave) :
    Li7.pairMass φ = AtomicIonization.Unconditional.pairMass 3 φ := by
  rw [Li7.pairMass,AtomicIonization.Unconditional.pairMass,Nat.cast_ofNat,← ggValue_eq]
  congr 2
  rw [← (volume_preserving_finTwoArrow Space).integral_comp'
    (fun p => conj (Li7.gg p) * φ p.1 p.2)]
  apply integral_congr_ae
  filter_upwards [ggFn_mem.coeFn_toLp] with x hx
  change ggValue x = _ at hx
  rw [hx,Li7.gg_eq]
  rfl

theorem li_pairMass_inner {u : H1} {φ : Wave} (hr : Represents u φ) :
    pairMass 3 φ = ‖⟪hyd1sPair 3,val u⟫_ℂ‖^2 := by
  rw [pairMass,Nat.cast_ofNat,L2.inner_def]
  congr 2
  apply integral_congr_ae
  filter_upwards [hr] with x hx
  rw [RCLike.inner_apply, hx, mul_comm]
  rfl

namespace LiCore
theorem heSpinExchange_energy (F : fermionGraph 2) :
    formEnergy 3 (graphFormVector (heSpinExchange F)) = formEnergy 3 (graphFormVector F) := by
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

attribute [local irreducible] formEnergy coulombFormOperator graphFormVector heSpinExchange fermionGraphValue fermionGraph fermionSpace E

theorem he_spin_energy_add {S T : fermionGraph 2} (hS : S ∈ heSingletSpace)
    (hT : T ∈ heTripletSpace) :
    formEnergy 3 (graphFormVector (S + T)) =
      formEnergy 3 (graphFormVector S) + formEnergy 3 (graphFormVector T) := by
  have h := heSpinExchange_energy (S + T)
  simp only [map_add, (mem_heSingletSpace S).mp hS, (mem_heTripletSpace T).mp hT] at h
  simp only [← coulombFormOperator_inner, map_add, map_neg, inner_add_left,
    inner_add_right, inner_neg_left, inner_neg_right, Complex.add_re, Complex.neg_re] at h ⊢
  linarith

theorem he_spin_decomposition (F : fermionGraph 2) :
    ∃ S ∈ heSingletSpace, ∃ T ∈ heTripletSpace, F = S + T ∧
      ⟪fermionGraphValue 2 S, fermionGraphValue 2 T⟫_ℂ = 0 ∧
      formEnergy 3 (graphFormVector F) =
        formEnergy 3 (graphFormVector S) + formEnergy 3 (graphFormVector T) := by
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
    (congrArg (fun G => formEnergy 3 (graphFormVector G)) e).trans (he_spin_energy_add hS hT)⟩

variable {Φ τ : fermionGraph 2} {β μ L : ℝ}

/-- The form pairing with a weak image, in the same convention as H_graph. -/
def HeWeakImage (τ : fermionGraph 2) (Y : fermionSpace 2) : Prop :=
  ∀ G : fermionGraph 2, ⟪G, coulombFormOperator 3 2 τ⟫_ℂ = ⟪fermionGraphValue 2 G, Y⟫_ℂ

def HeComplementFloor (Φ : fermionGraph 2) (β : ℝ) : Prop :=
  ∀ G : fermionGraph 2, ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0 →
    β * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 3 (graphFormVector G)

theorem he_rayleigh_lower (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 3 (graphFormVector τ) = μ) : E 3 2 ≤ μ := by
  rw [E_eq_variational, ← hm]
  have h := energy_le_graphForm (Z := 3) (by norm_num) τ ht
  rw [coulombFormOperator_inner] at h
  norm_num
  exact h


theorem below : E 3 2 < -(45/8:ℝ) :=
  (he_rayleigh_lower Li7.trial_norm Li7.trial_energy).trans_lt Li7.trial_separator

theorem exists_ground :
    ∃ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧ WeakEigen 3 (E 3 2) Φ := by
  have ht : E 3 2 < E 3 (2-1) := by
    change E 3 2 < E 3 1
    rw [real_hydrogenic_energy_eq 3 (by decide)]
    exact below.trans (by norm_num)
  obtain ⟨Φ, hn, hw, _⟩ := normalized_threshold_ground_state (by decide : 1 ≤ 3)
    (by decide : 1 ≤ 2) (real_eigen_of_lt_threshold 3 (by decide) 2 (by decide) ht)
  exact ⟨Φ, hn, by simpa only [Nat.cast_ofNat] using hw⟩

variable {G : fermionGraph 2} {e : ℝ}

theorem li_weak_left (h : WeakEigen 3 e Φ) (G : fermionGraph 2) :
    ⟪Φ, coulombFormOperator 3 2 G⟫_ℂ =
      (e : ℂ) * ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ := by
  have hs : ⟪coulombFormOperator 3 2 Φ, G⟫_ℂ = ⟪Φ, coulombFormOperator 3 2 G⟫_ℂ :=
    (coulombFormOperator_selfAdjoint 3 2).isSymmetric Φ G
  refine hs.symm.trans ?_
  have hc := congrArg (conj : ℂ → ℂ) (h G)
  simp only [inner_conj_symm, map_mul, Complex.conj_ofReal] at hc
  exact hc.trans (congrArg ((e : ℂ) * ·)
    (inner_conj_symm (𝕜 := ℂ) (fermionGraphValue 2 Φ) (fermionGraphValue 2 G)))

theorem li_weak_energy (h : WeakEigen 3 e Φ) :
    formEnergy 3 (graphFormVector Φ) = e * ‖fermionGraphValue 2 Φ‖ ^ 2 := by
  rw [← coulombFormOperator_inner, h Φ, Complex.re_ofReal_mul]
  exact congrArg (e * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (fermionGraphValue 2 Φ)).symm

private theorem he_add_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y : V} (hn : ‖x‖ ^ 2 = 1) (ho : ⟪x, y⟫_ℂ = 0) (c : ℂ) :
    ‖c • x + y‖ ^ 2 = ‖c‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, ho, norm_smul, mul_pow, hn]
  simp

private theorem he_diag_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →L[ℂ] V) (x y : V) (c : ℂ)
    (hx : ⟪x, A x⟫_ℂ = (e : ℂ)) (hxy : ⟪x, A y⟫_ℂ = 0) (hyx : ⟪y, A x⟫_ℂ = 0) :
    (⟪c • x + y, A (c • x + y)⟫_ℂ).re = e * ‖c‖ ^ 2 + (⟪y, A y⟫_ℂ).re := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hx, hxy, hyx, mul_zero, add_zero, zero_add, Complex.add_re]
  rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

private theorem he_cancel_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y z : V) (hz : ⟪z, x⟫_ℂ ≠ 0) :
    ⟪z, (-⟪z, y⟫_ℂ / ⟪z, x⟫_ℂ) • x + y⟫_ℂ = 0 := by
  rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ hz, neg_add_cancel]

private theorem he_project_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) (hx : ‖x‖ ^ 2 = 1) : ⟪x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_smul_right, he_inner_one hx, mul_one, sub_self]

set_option maxHeartbeats 950000 in
theorem li_weak_split (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1) (h : WeakEigen 3 e Φ)
    (ho : ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0) (c : ℂ) :
    ‖fermionGraphValue 2 (c • Φ + G)‖ ^ 2 = ‖c‖ ^ 2 + ‖fermionGraphValue 2 G‖ ^ 2 ∧
    formEnergy 3 (graphFormVector (c • Φ + G)) =
      e * ‖c‖ ^ 2 + formEnergy 3 (graphFormVector G) := by
  have ho' : ⟪fermionGraphValue 2 G, fermionGraphValue 2 Φ⟫_ℂ = 0 :=
    (inner_conj_symm (𝕜 := ℂ) (fermionGraphValue 2 G) (fermionGraphValue 2 Φ)).symm.trans
      ((congrArg (conj : ℂ → ℂ) ho).trans (map_zero _))
  constructor
  · rw [map_add, map_smul]
    exact he_add_sq hn ho c
  have hself := he_inner_one (x := fermionGraphValue 2 Φ) hn
  rw [← coulombFormOperator_inner, ← coulombFormOperator_inner]
  refine he_diag_sum _ Φ G c ?_ ?_ ?_
  · rw [h Φ, hself, mul_one]
  · rw [li_weak_left h G, ho, mul_zero]
  · rw [h G, ho', mul_zero]

set_option maxHeartbeats 950000 in
/-- Remove the single bad direction by adding a multiple of the ground state.
The remaining coefficient of that multiple in the inequality is nonnegative. -/
theorem li_ground_floor (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) (G : fermionGraph 2)
    (ho : ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0) :
    -(45/8 : ℝ) * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 3 (graphFormVector G) := by
  have he := below
  have hp : ⟪ggSpin, fermionGraphValue 2 Φ⟫_ℂ ≠ 0 := by
    intro hz
    have H := li_pair_separator Φ
    rw [hz, hn, li_weak_energy h, hn, norm_zero] at H
    linarith
  let c := -⟪ggSpin, fermionGraphValue 2 G⟫_ℂ /
    ⟪ggSpin, fermionGraphValue 2 Φ⟫_ℂ
  have hc : ⟪ggSpin, fermionGraphValue 2 (c • Φ + G)⟫_ℂ = 0 := by
    rw [map_add, map_smul]
    exact he_cancel_inner (fermionGraphValue 2 Φ) (fermionGraphValue 2 G) ggSpin hp
  have H := li_pair_separator (c • Φ + G)
  obtain ⟨hm, hq⟩ := li_weak_split hn h ho c
  rw [hc, hm, hq, norm_zero] at H
  linarith only [H, mul_le_mul_of_nonneg_right he.le (sq_nonneg ‖c‖)]

theorem li_ground_simple (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) (hG : WeakEigen 3 (E 3 2) G) :
    G = ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ • Φ := by
  let c := ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ
  let R := G - c • Φ
  have hr : WeakEigen 3 (E 3 2) R := by
    intro U
    simp only [R, map_sub, map_smul, inner_sub_right, inner_smul_right U _ c,
      inner_smul_right (fermionGraphValue 2 U) (fermionGraphValue 2 Φ) c, hG U, h U]
    ring
  have hf := li_ground_floor hn h R (he_ground_residual_orthogonal hn G)
  rw [li_weak_energy hr] at hf
  apply sub_eq_zero.mp
  apply fermionGraphValue_injective 2
  rw [map_zero]
  change fermionGraphValue 2 R = 0
  by_contra hne
  exact (not_lt_of_ge hf) (mul_lt_mul_of_pos_right below
    (sq_pos_of_pos (norm_pos_iff.mpr hne)))

theorem li_ground_unique_phase (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) (hnG : ‖fermionGraphValue 2 G‖ ^ 2 = 1)
    (hG : WeakEigen 3 (E 3 2) G) : ∃ z : ℂ, ‖z‖ = 1 ∧ G = z • Φ := by
  let z := ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ
  have he : G = z • Φ := li_ground_simple hn h hG
  refine ⟨z, ?_, he⟩
  rw [he, map_smul, norm_smul, mul_pow, hn, mul_one] at hnG
  nlinarith [norm_nonneg z]

theorem he_ground_singlet (h : WeakEigen 3 (E 3 2) Φ) : Φ ∈ heSingletSpace := by
  obtain ⟨S,hS,T,hT,eq,ho,hq⟩ := he_spin_decomposition Φ
  have hm : ‖fermionGraphValue 2 Φ‖ ^ 2 =
      ‖fermionGraphValue 2 S‖ ^ 2 + ‖fermionGraphValue 2 T‖ ^ 2 := by
    rw [eq, map_add]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (fermionGraphValue 2 S) (fermionGraphValue 2 T) ho
  have hs := quantum_form_above_sector (Z := 3) (by norm_num) S
  have ev : E 3 2 = OAI.CoulombAtom.energy 3 2 := by simpa only [Nat.cast_ofNat] using E_eq_variational 3 2
  rw [← ev] at hs
  rw [li_weak_energy h, hm] at hq
  have ht : T = 0 := by
    apply fermionGraphValue_injective 2
    rw [map_zero]
    by_contra hn
    have hp := mul_lt_mul_of_pos_right below
      (sq_pos_of_pos (norm_pos_iff.mpr hn))
    linarith only [hp, hq, hs, li_triplet_floor hT]
  rwa [eq, ht, add_zero]

theorem he_ground_overlap_ne (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) : ⟪ggSpin, fermionGraphValue 2 Φ⟫_ℂ ≠ 0 := by
  intro hz
  have H := li_pair_separator Φ
  rw [hz, hn, li_weak_energy h, hn, norm_zero] at H
  linarith only [H, below]

theorem he_overlap_floor (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 3 (graphFormVector τ) = μ) :
    (β - E 3 2) * (1 - ‖⟪fermionGraphValue 2 Φ, fermionGraphValue 2 τ⟫_ℂ‖ ^ 2) ≤
      μ - E 3 2 := by
  let c := ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 τ⟫_ℂ
  let R := τ - c • Φ
  have ho : ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 R⟫_ℂ = 0 :=
    he_ground_residual_orthogonal hn τ
  obtain ⟨hM, hQ⟩ := li_weak_split hn h ho c
  have he : c • Φ + R = τ := by unfold R; abel
  rw [he, ht] at hM
  rw [he, hm] at hQ
  change (β - E 3 2) * (1 - ‖c‖ ^ 2) ≤ _
  linarith [hf R ho, congrArg (β * ·) hM]

private theorem he_variance_projection {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y r : V} (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1)
    (ho : ⟪y, r⟫_ℂ = 0) :
    ‖⟪x, r⟫_ℂ‖ ^ 2 ≤ (1 - ‖⟪x, y⟫_ℂ‖ ^ 2) * ‖r‖ ^ 2 := by
  let v := x - ⟪y, x⟫_ℂ • y
  have hv : ‖v‖ ^ 2 = 1 - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
    unfold v
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow, hy, hx,
      ← inner_conj_symm (𝕜 := ℂ) y x, Complex.conj_mul', RCLike.norm_conj, ← Complex.ofReal_pow]
    change 1 - 2 * ‖⟪x, y⟫_ℂ‖ ^ 2 + ‖⟪x, y⟫_ℂ‖ ^ 2 * 1 = _
    ring
  have hr : ⟪v, r⟫_ℂ = ⟪x, r⟫_ℂ := by
    unfold v
    rw [inner_sub_left, inner_smul_left, ho, mul_zero, sub_zero]
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) v r) 2
  rw [mul_pow, hv, hr] at H
  exact H

private theorem he_residual_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y Y : V} {e : ℝ} (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1)
    (hX : ⟪x, Y⟫_ℂ = (e : ℂ) * ⟪x, y⟫_ℂ) (hY : ⟪y, Y⟫_ℂ = (μ : ℂ)) :
    (e - μ) ^ 2 * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (1 - ‖⟪x, y⟫_ℂ‖ ^ 2) * ‖Y - (μ : ℂ) • y‖ ^ 2 := by
  have hr : ⟪y, Y - (μ : ℂ) • y⟫_ℂ = 0 := by
    rw [inner_sub_right, hY, inner_smul_right, he_inner_one hy, mul_one, sub_self]
  have hp : ⟪x, Y - (μ : ℂ) • y⟫_ℂ = ((e - μ : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
    rw [inner_sub_right, hX, inner_smul_right, Complex.ofReal_sub, sub_mul]
  have H := he_variance_projection hx hy hr
  rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at H
  exact H

private theorem he_temple_arithmetic {w v e : ℝ}
    (he : e ≤ μ) (hb : μ < β) (hv : 0 ≤ v)
    (hw : (β - e) * (1 - w) ≤ μ - e)
    (hc : (e - μ) ^ 2 * w ≤ (1 - w) * v) :
    μ - v / (β - μ) ≤ e := by
  rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hb)]
  rcases he.eq_or_lt with rfl | h
  · simpa using hv
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (μ - e)),
    mul_le_mul_of_nonneg_right hw hv, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (h.trans hb).le)]

private theorem he_real_diagonal {a : ℂ} (ha : conj a = a) (hr : a.re = μ) :
    a = (μ : ℂ) := by
  have hi := congrArg Complex.im ha
  rw [Complex.conj_im] at hi
  exact Complex.ext (hr.trans (Complex.ofReal_re μ).symm)
    ((neg_eq_self.mp hi).trans (Complex.ofReal_im μ).symm)

set_option maxHeartbeats 1200000 in
/-- Temple's inequality with a form-domain trial and a weak Hamiltonian image. -/
theorem he_temple_form (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1) (hm : formEnergy 3 (graphFormVector τ) = μ)
    (hb : μ < β) {Y : fermionSpace 2} (hy : HeWeakImage τ Y) :
    μ - ‖Y - (μ : ℂ) • fermionGraphValue 2 τ‖ ^ 2 / (β - μ) ≤ E 3 2 := by
  have hq : ⟪τ, coulombFormOperator 3 2 τ⟫_ℂ = (μ : ℂ) := by
    have hs : ⟪coulombFormOperator 3 2 τ, τ⟫_ℂ = ⟪τ, coulombFormOperator 3 2 τ⟫_ℂ :=
      (coulombFormOperator_selfAdjoint 3 2).isSymmetric τ τ
    have hc : conj ⟪τ, coulombFormOperator 3 2 τ⟫_ℂ =
        ⟪τ, coulombFormOperator 3 2 τ⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) (coulombFormOperator 3 2 τ) τ).trans hs
    exact he_real_diagonal hc ((coulombFormOperator_inner 3 2 τ).trans hm)
  refine he_temple_arithmetic (he_rayleigh_lower ht hm) hb (sq_nonneg _)
    (he_overlap_floor hn h hf ht hm) ?_
  exact he_residual_bound (x := fermionGraphValue 2 Φ) (y := fermionGraphValue 2 τ)
    (Y := Y) hn ht ((hy Φ).symm.trans (li_weak_left h τ)) ((hy τ).symm.trans hq)

theorem he_infidelity (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 3 (E 3 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 3 (graphFormVector τ) = μ) (hb : μ < β) (hL : L ≤ E 3 2) :
    1 - ‖⟪fermionGraphValue 2 Φ, fermionGraphValue 2 τ⟫_ℂ‖ ^ 2 ≤
      heInfidelityBound μ β (E 3 2) ∧
    heInfidelityBound μ β (E 3 2) ≤ heInfidelityBound μ β L ∧
    heInfidelityBound μ β L < 1 := by
  have he := (he_rayleigh_lower ht hm).trans_lt hb
  have hl := hL.trans_lt he
  unfold heInfidelityBound
  refine ⟨(le_div_iff₀ (sub_pos.mpr he)).mpr ?_,
    (div_le_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr hl)).mpr ?_,
    (div_lt_one (sub_pos.mpr hl)).mpr (by linarith)⟩
  · rw [mul_comm]
    exact he_overlap_floor hn h hf ht hm
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb.le)]
set_option maxHeartbeats 1200000 in
private theorem he_rephase (h : WeakEigen 3 (E 3 2) Φ) (z : ℂ) :
    WeakEigen 3 (E 3 2) (z • Φ) := by
  intro G
  simp only [map_smul, inner_smul_right G _ z,
    inner_smul_right (fermionGraphValue 2 G) (fermionGraphValue 2 Φ) z, h G]
  ring


theorem temple_lower : -(727992018/100000000:ℝ) ≤ E 3 2 := by
  obtain ⟨F,hn,h⟩ := exists_ground
  have hh := he_temple_form hn h (β := -(45/8)) (li_ground_floor hn h)
    Li7.trial_norm Li7.trial_energy Li7.trial_separator (Y := Li7.trialImage) Li7.trial_weakImage
  rw [← Li7.trialY,Li7.trial_residual] at hh
  exact Li7.trial_temple_sharp.trans hh

theorem core_close {u : H1} (hn : ‖val u‖^2 = 1) (h : WeakEigen 3 (E 3 2) (lift u)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • val u - val Li7.trialU‖ ≤ 2065/1000000 := by
  have hu := (lift_mass u).trans hn
  obtain ⟨ha,hb,_⟩ := he_infidelity hu h (β := -(45/8)) (li_ground_floor hu h)
    Li7.trial_norm Li7.trial_energy Li7.trial_separator temple_lower
  have hi : 1 - ‖⟪val u,val Li7.trialU⟫_ℂ‖^2 ≤ Li7.trialInfidelity := by
    rw [← lift_inner,Li7.trial_lift]
    simpa only [heInfidelityBound, sub_neg_eq_add, Li7.trialInfidelity] using ha.trans hb
  obtain ⟨z,hz,_,hd⟩ := he_phase_distance_of_infidelity hn Li7.trialU_norm hi Li7.trial_phase_distance.1
  exact ⟨z,hz,le_of_sq_le_sq (hd.trans Li7.trial_phase_distance.2) (by norm_num)⟩

end LiCore

theorem li_core_temple :
    -(727992018/100000000:ℝ) ≤ E 3 2 ∧ E 3 2 ≤ -(7279913/1000000:ℝ) ∧
    ∃ (u : H1) (φ : Wave), CoreBound 3 u φ ∧ ‖val u - val Li7.trialU‖ ≤ 2065/1000000 := by
  obtain ⟨Φ, hn, h⟩ := LiCore.exists_ground
  have hs := LiCore.he_ground_singlet h
  have h0 := extract_symmetric hs
  rw [← lift_extract hs,lift_mass] at hn
  rw [← lift_extract hs] at h
  obtain ⟨z,hz,hd⟩ := LiCore.core_close hn h
  let u := z • extract Φ
  have hu : exchange u = u := by simp only [u,map_smul,h0]
  refine ⟨LiCore.temple_lower,(LiCore.he_rayleigh_lower Li7.trial_norm Li7.trial_energy).trans
    Li7.trial_rayleigh.2,u,symmetricRep u,⟨?_,hu,?_,symmetricRep_rep hu⟩,hd⟩
  · change ‖z • val (extract Φ)‖^2 = _
    rw [norm_smul,hz,one_mul,hn]
  · rw [Nat.cast_ofNat,show lift u = z • lift (extract Φ) from map_smul lift z _]
    exact LiCore.he_rephase h z

end
end AtomicIonization.Unconditional
