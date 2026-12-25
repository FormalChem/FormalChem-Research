module

public import FormalChemResearch.UniversalIonization.Spectral.RealHeBareSeparator

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! Form-domain Temple and overlap estimates. The trial image is used only
in two pairings, so no spectral resolution or second operator power is needed. -/
namespace AtomicIonization.Unconditional
open OAI.CoulombAtom RealHamiltonian
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

attribute [local irreducible] E H fermionGraph fermionGraphValue graphFormVector coulombFormOperator formEnergy

variable {Φ τ : fermionGraph 2} {β μ L : ℝ}

/-- The form pairing with a weak image, in the same convention as H_graph. -/
def HeWeakImage (τ : fermionGraph 2) (Y : fermionSpace 2) : Prop :=
  ∀ G : fermionGraph 2, ⟪G, coulombFormOperator 2 2 τ⟫_ℂ = ⟪fermionGraphValue 2 G, Y⟫_ℂ

def HeComplementFloor (Φ : fermionGraph 2) (β : ℝ) : Prop :=
  ∀ G : fermionGraph 2, ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 G⟫_ℂ = 0 →
    β * ‖fermionGraphValue 2 G‖ ^ 2 ≤ formEnergy 2 (graphFormVector G)

theorem he_rayleigh_lower (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 2 (graphFormVector τ) = μ) : E 2 2 ≤ μ := by
  rw [E_eq_variational, ← hm]
  have h := energy_le_graphForm (Z := 2) (by norm_num) τ ht
  rw [coulombFormOperator_inner] at h
  norm_num
  exact h

theorem he_overlap_floor (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 2 (graphFormVector τ) = μ) :
    (β - E 2 2) * (1 - ‖⟪fermionGraphValue 2 Φ, fermionGraphValue 2 τ⟫_ℂ‖ ^ 2) ≤
      μ - E 2 2 := by
  let c := ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 τ⟫_ℂ
  let R := τ - c • Φ
  have ho : ⟪fermionGraphValue 2 Φ, fermionGraphValue 2 R⟫_ℂ = 0 :=
    he_ground_residual_orthogonal hn τ
  obtain ⟨hM, hQ⟩ := he_weak_split hn h ho c
  have he : c • Φ + R = τ := by unfold R; abel
  rw [he, ht] at hM
  rw [he, hm] at hQ
  change (β - E 2 2) * (1 - ‖c‖ ^ 2) ≤ _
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
    (h : WeakEigen 2 (E 2 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1) (hm : formEnergy 2 (graphFormVector τ) = μ)
    (hb : μ < β) {Y : fermionSpace 2} (hy : HeWeakImage τ Y) :
    μ - ‖Y - (μ : ℂ) • fermionGraphValue 2 τ‖ ^ 2 / (β - μ) ≤ E 2 2 := by
  have hq : ⟪τ, coulombFormOperator 2 2 τ⟫_ℂ = (μ : ℂ) := by
    have hs : ⟪coulombFormOperator 2 2 τ, τ⟫_ℂ = ⟪τ, coulombFormOperator 2 2 τ⟫_ℂ :=
      (coulombFormOperator_selfAdjoint 2 2).isSymmetric τ τ
    have hc : conj ⟪τ, coulombFormOperator 2 2 τ⟫_ℂ =
        ⟪τ, coulombFormOperator 2 2 τ⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) (coulombFormOperator 2 2 τ) τ).trans hs
    exact he_real_diagonal hc ((coulombFormOperator_inner 2 2 τ).trans hm)
  refine he_temple_arithmetic (he_rayleigh_lower ht hm) hb (sq_nonneg _)
    (he_overlap_floor hn h hf ht hm) ?_
  exact he_residual_bound (x := fermionGraphValue 2 Φ) (y := fermionGraphValue 2 τ)
    (Y := Y) hn ht ((hy Φ).symm.trans (he_weak_left h τ)) ((hy τ).symm.trans hq)

theorem real_he_temple_form (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 2 (graphFormVector τ) = μ) (hb : μ < -(5/2 : ℝ))
    {Y : fermionSpace 2} (hy : HeWeakImage τ Y) :
    μ - ‖Y - (μ : ℂ) • fermionGraphValue 2 τ‖ ^ 2 / (-(5/2 : ℝ) - μ) ≤ E 2 2 := by
  obtain ⟨Φ, hn, h, hf⟩ := real_he_ground_with_floor
  exact he_temple_form hn h (β := -(5/2)) hf ht hm hb hy

def heInfidelityBound (μ β L : ℝ) : ℝ := (μ - L) / (β - L)

theorem he_infidelity (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 2 (graphFormVector τ) = μ) (hb : μ < β) (hL : L ≤ E 2 2) :
    1 - ‖⟪fermionGraphValue 2 Φ, fermionGraphValue 2 τ⟫_ℂ‖ ^ 2 ≤
      heInfidelityBound μ β (E 2 2) ∧
    heInfidelityBound μ β (E 2 2) ≤ heInfidelityBound μ β L ∧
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

/-- A unit complex phase aligns the ground vector with the trial. -/
private theorem phase_of_overlap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y : V} (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1)
    (hp : 0 < ‖⟪x, y⟫_ℂ‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • x - y‖ ^ 2 = 2 * (1 - ‖⟪x, y⟫_ℂ‖) := by
  let a := ⟪x,y⟫_ℂ
  let z := a / (‖a‖ : ℂ)
  have h : ‖z‖ = 1 := by
    rw [show z = a / (‖a‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self hp.ne']
  have he : ⟪z • x, y⟫_ℂ = (‖a‖ : ℂ) := by
    rw [inner_smul_left]
    change conj (a / (‖a‖ : ℂ)) * a = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  refine ⟨z, h, ?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, h, one_mul, hx, hy, he]
  change 1 - 2 * ‖⟪x, y⟫_ℂ‖ + 1 = _
  ring

theorem he_phase_distance_of_infidelity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {x y : V} (hx : ‖x‖ ^ 2 = 1) (hy : ‖y‖ ^ 2 = 1) {δ : ℝ}
    (hδ : 1 - ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ δ) (hb : δ < 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • x - y‖ ^ 2 ≤ 2 * (1 - Real.sqrt (1 - δ)) ∧
      ‖z • x - y‖ ^ 2 ≤ 2 * δ / (2 - δ) := by
  have hp : 0 < ‖⟪x, y⟫_ℂ‖ := by nlinarith [norm_nonneg ⟪x, y⟫_ℂ]
  obtain ⟨z, hz, he⟩ := phase_of_overlap hx hy hp
  have hs : Real.sqrt (1 - δ) ≤ ‖⟪x, y⟫_ℂ‖ :=
    (Real.sqrt_le_iff.mpr ⟨hp.le, by linarith⟩)
  have hu : 1 - δ ≤ Real.sqrt (1 - δ) := by
    have hxy := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) x y) 2
    rw [mul_pow, hx, hy, one_mul] at hxy
    have ha : 0 ≤ δ := by linarith
    exact (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)
  refine ⟨z, hz, by linarith, (le_div_iff₀ (by linarith : 0 < 2 - δ)).mpr ?_⟩
  have hv := mul_le_mul_of_nonneg_left (show 1 - δ ≤ ‖⟪x, y⟫_ℂ‖ from hu.trans hs)
    (sq_nonneg ‖z • x - y‖)
  linarith [congrArg (· * ‖⟪x, y⟫_ℂ‖) he]

theorem he_temple_distance (hn : ‖fermionGraphValue 2 Φ‖ ^ 2 = 1)
    (h : WeakEigen 2 (E 2 2) Φ) (hf : HeComplementFloor Φ β)
    (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 2 (graphFormVector τ) = μ) (hb : μ < β) (hL : L ≤ E 2 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖z • fermionGraphValue 2 Φ - fermionGraphValue 2 τ‖ ^ 2 ≤
        2 * (1 - Real.sqrt (1 - heInfidelityBound μ β L)) ∧
      ‖z • fermionGraphValue 2 Φ - fermionGraphValue 2 τ‖ ^ 2 ≤
        2 * heInfidelityBound μ β L / (2 - heInfidelityBound μ β L) := by
  obtain ⟨ha, he, hl⟩ := he_infidelity hn h hf ht hm hb hL
  exact he_phase_distance_of_infidelity hn ht (ha.trans he) hl

set_option maxHeartbeats 1200000 in
private theorem he_rephase (h : WeakEigen 2 (E 2 2) Φ) (z : ℂ) :
    WeakEigen 2 (E 2 2) (z • Φ) := by
  intro G
  simp only [map_smul, inner_smul_right G _ z,
    inner_smul_right (fermionGraphValue 2 G) (fermionGraphValue 2 Φ) z, h G]
  ring

set_option maxHeartbeats 1200000 in
/-- Rephase the weak eigenstate itself, so downstream estimates can use
the same normalized graph vector and its complementary bound. -/
theorem real_he_ground_phase_distance (ht : ‖fermionGraphValue 2 τ‖ ^ 2 = 1)
    (hm : formEnergy 2 (graphFormVector τ) = μ) (hb : μ < -(5/2 : ℝ))
    (hL : L ≤ E 2 2) :
    ∃ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧ WeakEigen 2 (E 2 2) Φ ∧
      HeComplementFloor Φ (-(5/2)) ∧
      ‖fermionGraphValue 2 Φ - fermionGraphValue 2 τ‖ ^ 2 ≤
        2 * (1 - Real.sqrt (1 - heInfidelityBound μ (-(5/2)) L)) ∧
      ‖fermionGraphValue 2 Φ - fermionGraphValue 2 τ‖ ^ 2 ≤
        2 * heInfidelityBound μ (-(5/2)) L / (2 - heInfidelityBound μ (-(5/2)) L) := by
  obtain ⟨Φ, hn, h, hf⟩ := real_he_ground_with_floor
  obtain ⟨z, hz, hs, hr⟩ := he_temple_distance hn h (β := -(5/2)) hf ht hm hb hL
  have hn' : ‖fermionGraphValue 2 (z • Φ)‖ ^ 2 = 1 := by rw [map_smul, norm_smul, hz, one_mul, hn]
  have h' := he_rephase h z
  refine ⟨z • Φ, hn', h', real_he_ground_floor hn' h', ?_⟩
  rw [map_smul]
  exact ⟨hs, hr⟩

end
end AtomicIonization.Unconditional
