import Batteries.Tactic.OpenPrivate
import Conjectures.LJCrystallization.Lean.LJStage4Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness Filter Topology
open LJMod36PoissonDeriv (aStar)
open LJMod36Spectral (Node)
open private separated_tail_sum_bound latticePair_hasSum from Conjectures.LJCrystallization.Lean.LJ2DAnalyticBridgeAndUniqueness

noncomputable section
namespace LJStage4

private theorem scale_lower : 98 / 100 ≤ aStar := LJEwaldConstants.a_star_ge_98_100

private theorem scale_positive : 0 < aStar := by linarith [scale_lower]

private theorem sep_lower {δ : ℝ} (hδ : δ ≤ min (aStar / 100) (1 / 100)) :
    97 / 100 ≤ aStar - δ := by
  linarith [scale_lower, (le_min_iff.mp hδ).2]

def HasNearEquilateral (S : Finset Point2) (δ : ℝ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, |‖u‖ - aStar| ≤ δ ∧ |‖v‖ - aStar| ≤ δ ∧ |‖u - v‖ - aStar| ≤ δ

private theorem sqrt_three_lower : 173 / 100 ≤ Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

private theorem shell_dichotomy {r δ : ℝ}
    (h : ∃ m : Node, |r - aStar * Real.sqrt (m.val : ℝ)| < δ) :
    |r - aStar| ≤ δ ∨ Real.sqrt 3 * aStar - δ ≤ r := by
  obtain ⟨m, hm⟩ := h
  by_cases h1 : m.val = 1
  · left
    simpa [h1] using hm.le
  have h2 : m.val ≠ 2 := by
    intro he
    have hn := m.property.2
    rw [he] at hn
    exact (by decide : ¬ (2 : ℤ) % 36 ∈ mod36Residues) hn
  have h3 : (3 : ℝ) ≤ m.val := by exact_mod_cast (show 3 ≤ m.val by have := m.property.1; omega)
  right
  linarith [(abs_lt.mp hm).1, mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h3) scale_positive.le]

theorem four_near_neighbors_contradiction {δ : ℝ} (hδ : δ ≤ min (aStar / 100) (1 / 100))
    (u : Fin 4 → Point2) (hu : ∀ k, |‖u k‖ - aStar| ≤ δ)
    (hd : ∀ k l, k ≠ l → Real.sqrt 3 * aStar - δ ≤ ‖u k - u l‖) : False := by
  have hs := mul_le_mul_of_nonneg_right sqrt_three_lower scale_positive.le
  have hδ' := (le_min_iff.mp hδ).1
  have ha := scale_positive
  have hmin : 17 / 10 * aStar ≤ Real.sqrt 3 * aStar - δ := by linarith
  have hup (k) : ‖u k‖ ^ 2 ≤ (aStar + δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith [(abs_le.mp (hu k)).2]) _
  have hlow (k l) (hkl : k ≠ l) :
      (Real.sqrt 3 * aStar - δ) ^ 2 ≤ ‖u k - u l‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) (hd k l hkl) _
  have hbound : ‖u 0 + u 1 + u 2 + u 3‖ ^ 2 ≤
      16 * (aStar + δ) ^ 2 - 6 * (Real.sqrt 3 * aStar - δ) ^ 2 := by
    simp only [norm_add_sq_real, inner_add_left]
    simp only [norm_sub_sq_real] at hlow
    linarith only [hup 0, hup 1, hup 2, hup 3, hlow 0 1 (by decide), hlow 0 2 (by decide),
      hlow 0 3 (by decide), hlow 1 2 (by decide), hlow 1 3 (by decide), hlow 2 3 (by decide)]
  have hupper : (aStar + δ) ^ 2 ≤ (101 / 100 * aStar) ^ 2 :=
    pow_le_pow_left₀ (by linarith [abs_nonneg (‖u 0‖ - aStar), hu 0]) (by linarith) _
  linarith only [(sq_nonneg _).trans hbound, hupper, sq_pos_of_pos ha,
    pow_le_pow_left₀ (by positivity) hmin 2]

private theorem tail_lower {ι : Type} (s : Finset ι) (x : ι → Point2) {b : ℝ}
    (hb : 97 / 100 ≤ b)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → b ≤ ‖x j - x k‖)
    (hmin : ∀ j ∈ s, Real.sqrt 3 * b ≤ ‖x j‖) :
    -4 / (b ^ 6 * (Real.sqrt 3 - 1 / 2) ^ 4) ≤ ∑ j ∈ s, ljPotential ‖x j‖ := by
  have hb0 : 0 < b := by linarith
  let Y (j : ι) := b⁻¹ • x j
  have hY (j) : ‖Y j‖ = ‖x j‖ / b := by
    simp [Y, norm_smul, abs_of_pos hb0, div_eq_inv_mul]
  have h := separated_tail_sum_bound s Y (by
    intro j hj k hk hjk
    rw [dist_eq_norm, show Y j - Y k = b⁻¹ • (x j - x k) by rw [smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0), ← div_eq_inv_mul]
    exact (one_le_div hb0).mpr (hsep j hj k hk hjk)) (by
      intro j hj
      rw [hY, le_div_iff₀ hb0]
      exact hmin j hj)
  calc
    _ = -(4 / (Real.sqrt 3 - 1 / 2) ^ 4 / b ^ 6) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ -((∑ j ∈ s, 2 * ‖Y j‖⁻¹ ^ 6) / b ^ 6) :=
      neg_le_neg (div_le_div_of_nonneg_right h (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hY, div_eq_mul_inv ‖x j‖ b, mul_inv_rev, inv_inv, mul_pow, ljPotential]
      have he : 2 * (b ^ 6 * ‖x j‖⁻¹ ^ 6) / b ^ 6 = 2 * ‖x j‖⁻¹ ^ 6 := by
        field_simp
      rw [he]
      linarith [(show Even 12 by decide).pow_nonneg (‖x j‖⁻¹)]

theorem separated_energy_gap {b : ℝ} (hb : 97 / 100 ≤ b) :
    -(532 / 100 : ℝ) < -3 - 4 / (b ^ 6 * (Real.sqrt 3 - 1 / 2) ^ 4) := by
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 97 / 100) hb 6)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 123 / 100)
      (show 123 / 100 ≤ Real.sqrt 3 - 1 / 2 by linarith [sqrt_three_lower]) 4)
    (by norm_num) (pow_nonneg (by linarith) _)
  norm_num at h
  have hpos : 0 < b ^ 6 * (Real.sqrt 3 - 1 / 2) ^ 4 := by linarith
  have : 4 / (b ^ 6 * (Real.sqrt 3 - 1 / 2) ^ 4) < 232 / 100 :=
    (div_lt_iff₀ hpos).mpr (by linarith)
  linarith

variable {N : ℕ}

def nearby (X : Fin N → Point2) (C : Finset (Fin N)) (i : Fin N) (r : ℝ) :=
  C.filter (fun j => ‖X j - X i‖ ≤ r)

def shifted (X : Fin N → Point2) (C : Finset (Fin N)) (i : Fin N) (r : ℝ) :=
  (nearby X C i r).image (fun j => X j - X i)

theorem case_a_energy_lower (X : Fin N → Point2) (C : Finset (Fin N)) (i : Fin N)
    (hi : i ∈ C) {r δ : ℝ} (hr : 2 * aStar ≤ r) (hd : 0 < δ)
    (hδ : δ ≤ min (aStar / 100) (1 / 100))
    (hsep : ∀ j ∈ C, ∀ k : Fin N, k ≠ j → aStar - δ ≤ ‖X j - X k‖)
    (hshell : ∀ j k, j ∈ C → k ∈ C → j ≠ k → ‖X j - X k‖ ≤ 2 * r →
      ∃ m : Node, |‖X j - X k‖ - aStar * Real.sqrt (m.val : ℝ)| < δ)
    (hno : ¬ HasNearEquilateral (shifted X C i r) δ) :
    2 * e_tri Z_A2_6 Z_A2_12 + 1 / 5 ≤ ∑ j ∈ C.erase i, ljPotential ‖X i - X j‖ := by
  classical
  let x (j) := X j - X i
  let P (j) := |‖x j‖ - aStar| ≤ δ
  let A := (C.erase i).filter P
  let B := (C.erase i).filter (fun j => ¬ P j)
  have diff (j k) : x j - x k = X j - X k := by simp [x]
  have hA (j) (hj : j ∈ A) : j ∈ C ∧ ‖x j‖ ≤ r ∧ P j := by
    obtain ⟨hj', hp⟩ := Finset.mem_filter.mp hj
    exact ⟨(Finset.mem_erase.mp hj').2, by
      linarith [(abs_le.mp hp).2, (le_min_iff.mp hδ).1, scale_positive], hp⟩
  have hmem (j) (hj : j ∈ A) : x j ∈ shifted X C i r :=
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨(hA j hj).1, (hA j hj).2.1⟩, rfl⟩
  have hcard : A.card ≤ 3 := by
    by_contra! hc
    obtain ⟨T, hT, he⟩ := Finset.le_card_iff_exists_subset_card.mp (show 4 ≤ A.card by omega)
    let f := (Finset.equivFinOfCardEq he).symm
    have hf (j) := hT (f j).property
    apply four_near_neighbors_contradiction hδ (fun k => x (f k))
      (fun k => (hA _ (hf k)).2.2)
    intro k l hkl
    have hn := norm_sub_le (x (f k)) (x (f l))
    rw [diff] at hn
    have hne : (f k).val ≠ (f l).val := fun e => hkl (f.injective (Subtype.ext e))
    have h := hshell _ _ (hA _ (hf k)).1 (hA _ (hf l)).1 hne
      (by linarith [(hA _ (hf k)).2.1, (hA _ (hf l)).2.1])
    rw [← diff] at h
    exact (shell_dichotomy h).resolve_left fun heq =>
      hno ⟨_, hmem _ (hf k), _, hmem _ (hf l), (hA _ (hf k)).2.2, (hA _ (hf l)).2.2, heq⟩
  have hnear : -3 ≤ ∑ j ∈ A, ljPotential ‖x j‖ := by
    calc
      _ ≤ ∑ _j ∈ A, (-1 : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith [show (A.card : ℝ) ≤ 3 by exact_mod_cast hcard]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        unfold ljPotential
        nlinarith [sq_nonneg (‖x j‖⁻¹ ^ 6 - 1)]
  have hB (j) (hj : j ∈ B) := Finset.mem_erase.mp (Finset.mem_filter.mp hj).1
  have hfar := tail_lower B x (sep_lower hδ) (by
    intro j hj k _ hjk
    rw [diff]
    exact hsep j (hB j hj).2 k hjk.symm) (by
      intro j hj
      have hs : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      by_cases h : ‖x j‖ ≤ r
      · have hs' := shell_dichotomy (hshell j i (hB j hj).2 hi (hB j hj).1
          (show ‖x j‖ ≤ 2 * r by linarith [scale_positive]))
        have hl : Real.sqrt 3 * aStar - δ ≤ ‖x j‖ := hs'.resolve_left (Finset.mem_filter.mp hj).2
        nlinarith [mul_le_mul_of_nonneg_right sqrt_three_lower hd.le]
      · exact le_trans (mul_le_mul hs (sub_le_self _ hd.le) (by linarith [sep_lower hδ])
          (by norm_num)) (by linarith))
  simp_rw [norm_sub_rev (X i)]
  change _ ≤ ∑ j ∈ C.erase i, ljPotential ‖x j‖
  rw [← Finset.sum_filter_add_sum_filter_not _ P]
  rw [neg_div] at hfar
  linarith only [hnear, hfar, separated_energy_gap (sep_lower hδ), e_tri_lt_neg_thirteen_fourths]

theorem exact_equilateral_frame (u v : Point2)
    (hu : ‖u‖ = aStar) (hv : ‖v‖ = aStar) (huv : ‖u - v‖ = aStar) :
    ∃ Q : Point2 ≃ₗᵢ[ℝ] Point2, ∀ m n : ℤ,
      Q (a2Pt (m, n)) = (m : ℝ) • u + (n : ℝ) • v := by
  have ha := scale_positive
  let U := aStar⁻¹ • u
  let V := aStar⁻¹ • v
  have nU : ‖U‖ = 1 := by simp [U, norm_smul, abs_of_pos ha, hu, ha.ne']
  have nV : ‖V‖ = 1 := by simp [V, norm_smul, abs_of_pos ha, hv, ha.ne']
  have nUV : ‖U-V‖ = 1 := by simp [U,V,← smul_sub, norm_smul, abs_of_pos ha, huv, ha.ne']
  have hinner := norm_sub_sq_real U V
  rw [nU,nV,nUV] at hinner
  have hI : inner ℝ U V = 1/2 := by linarith
  let coeff (x : Point2) := x 1 / Real.sqrt 3
  let L (x : Point2) := (x 0 - coeff x) • U + (2*coeff x) • V
  have hQ (b c : ℝ) : ‖b • U + c • V‖^2 = b^2+b*c+c^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      (real_inner_self_eq_norm_sq U).trans (congrArg (·^2) nU),
      (real_inner_self_eq_norm_sq V).trans (congrArg (·^2) nV), hI, (real_inner_comm U V).trans hI]
    ring
  have hn (x : Point2) : ‖L x‖ = ‖x‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    dsimp only [L]
    rw [hQ,EuclideanSpace.norm_sq_eq]
    simp [coeff, Fin.sum_univ_two]
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      show (x 1)^2 * Real.sqrt 3^2 = (x 1)^2*3 by rw [Real.sq_sqrt (by norm_num)],
      show (x 0)^2 * Real.sqrt 3^2 = (x 0)^2*3 by rw [Real.sq_sqrt (by norm_num)]]
  let F : Point2 →ₗᵢ[ℝ] Point2 :=
    { toFun := L
      map_add' := by
        intro x y
        simp [L, coeff, add_div]
        module
      map_smul' := by
        intro c x
        simp [L, coeff, mul_div_assoc]
        module
      norm_map' := hn }
  refine ⟨F.toLinearIsometryEquiv rfl, ?_⟩
  intro m n
  change L (aStar • a2Vec m n) = _
  have hcoeff : coeff (aStar • a2Vec m n) = aStar*n/2 := by
    change (aStar * (Real.sqrt 3 * n / 2)) / Real.sqrt 3 = _
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  dsimp only [L]
  rw [hcoeff]
  change (aStar * ((m:ℝ)+n/2)-aStar*n/2) • U + (2*(aStar*n/2)) • V = _
  simp only [U,V,smul_smul]
  rw [show (aStar * ((m:ℝ)+n/2)-aStar*n/2)*aStar⁻¹ = m by field_simp [ha.ne']; ring,
      show (2*(aStar*n/2))*aStar⁻¹ = n by field_simp [ha.ne']]

private theorem limit_shell {d δ : ℕ → ℝ} {r : ℝ}
    (hd : Tendsto d atTop (𝓝 r)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∃ m : Node, |d n - aStar * Real.sqrt (m.val : ℝ)| < δ n) :
    ∃ q : ℕ, 0 < q ∧ r ^ 2 = (q : ℝ) * aStar ^ 2 := by
  choose m hm using h
  let v (n : ℕ) := aStar * Real.sqrt ((m n).val : ℝ)
  have hv : Tendsto v atTop (𝓝 r) := by
    have he : Tendsto (fun n => d n - v n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
        rw [Real.norm_eq_abs]; exact (hm n).le) hδ
    simpa [sub_sub_cancel] using hd.sub he
  have ha := scale_positive
  have ht : Tendsto (fun n => ((m n).val : ℝ)) atTop (𝓝 (r ^ 2 / aStar ^ 2)) := by
    apply ((hv.pow 2).div_const (aStar ^ 2)).congr'
    refine Eventually.of_forall fun n => ?_
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (m n).property.1.le)]
    field_simp
  obtain ⟨z, hz⟩ := Real.isClosedEmbedding_intCast.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun n => Set.mem_range_self _)
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
    rw [hz]
    exact ge_of_tendsto' ht fun n => by
      exact_mod_cast (show 1 ≤ (m n).val from (m n).property.1)
  have hzpos : 0 < z := by exact_mod_cast (show (0 : ℝ) < z by linarith)
  refine ⟨z.toNat, by omega, ?_⟩
  have hcast : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hzpos.le
  rw [hcast]
  exact ((eq_div_iff (by positivity : aStar ^ 2 ≠ 0)).mp hz).symm


private def Marked {k : ℕ} (r δ : ℝ) (o u v : Fin k) (p : Fin k → Point2) : Prop :=
  (∀ j, ‖p j‖ ≤ r) ∧ p o = 0 ∧
  |‖p u‖ - aStar| ≤ δ ∧ |‖p v‖ - aStar| ≤ δ ∧ |‖p u - p v‖ - aStar| ≤ δ ∧
  ∀ j l, j ≠ l → ∃ m : Node, |‖p j - p l‖ - aStar * Real.sqrt (m.val : ℝ)| < δ

private def Snaps {ι : Type} (p : ι → Point2) (o : ι) (η : ℝ) : Prop :=
  ∃ (Q : Point2 ≃ₗᵢ[ℝ] Point2) (y : ι → ℤ × ℤ), Function.Injective y ∧
    y o = (0, 0) ∧ ∀ j, ‖p j - Q (a2Pt (y j))‖ < η

private theorem exact_marked {k : ℕ} {o u v : Fin k} {p : Fin k → Point2}
    (ho : p o = 0) (hu : ‖p u‖ = aStar) (hv : ‖p v‖ = aStar)
    (huv : ‖p u - p v‖ = aStar)
    (hs : ∀ j l, j ≠ l → ∃ q : ℕ, 0 < q ∧ ‖p j - p l‖ ^ 2 = (q : ℝ) * aStar ^ 2) :
    ∃ (Q : Point2 ≃ₗᵢ[ℝ] Point2) (y : Fin k → ℤ × ℤ), Function.Injective y ∧
      y o = (0, 0) ∧ ∀ j, p j = Q (a2Pt (y j)) := by
  have ha := scale_positive
  have hinj : Function.Injective p := by
    intro j l he
    by_contra hne
    obtain ⟨q, hq, heq⟩ := hs _ _ hne
    rw [he, sub_self, norm_zero, zero_pow (by decide)] at heq
    exact (show 0 < (q : ℝ) * aStar ^ 2 by positivity).ne heq
  obtain ⟨Q, hQ⟩ := exact_equilateral_frame _ _ hu hv huv
  have hP := equilateral_triangle_forces_a2_sublattice ha (Set.range p) (by
    rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ h
    exact hs j l (fun e => h (congrArg _ e)))
    (show (0 : Point2) ∈ Set.range p from ⟨o, ho⟩)
    (Set.mem_range_self u) (Set.mem_range_self v) (by simpa using hu) (by simpa using hv) huv
  have hsite (j) : ∃ a : ℤ × ℤ, p j = Q (a2Pt a) := by
    obtain ⟨m, n, hm⟩ := hP _ (Set.mem_range_self j)
    exact ⟨(m, n), by rw [hQ]; simpa using hm⟩
  choose y hy using hsite
  refine ⟨Q, y, fun j l he => hinj (by rw [hy j, hy l, he]), ?_, hy⟩
  apply a2Pt_injective
  apply Q.injective
  rw [← hy, ho, a2Pt_zero, map_zero]


private theorem marked_snap {r η : ℝ} (hr : 0 ≤ r) (hη : 0 < η) {k : ℕ}
    (o u v : Fin k) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p, Marked r δ o u v p → Snaps p o η := by
  by_contra hf
  obtain ⟨δ, hδ, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  simp only [not_forall] at hbad
  choose x hx hno using hbad
  have hball (n) : x n ∈ Metric.closedBall (0 : Fin k → Point2) r := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    exact (hx n).1
  obtain ⟨p, _, φ, hφ, hp⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have ht := tendsto_pi_nhds.mp hp
  have hd := (tendsto_nhds_of_tendsto_nhdsWithin hδ).comp hφ.tendsto_atTop
  have edge {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a))
      (he : ∀ n, |f n - aStar| ≤ δ (φ n)) : a = aStar := by
    have h := le_of_tendsto_of_tendsto' (hf.sub_const aStar).abs hd he
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have ho : p o = 0 := tendsto_nhds_unique (ht o)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx (φ n)).2.1.symm))
  have hu := edge (ht u).norm fun n => (hx (φ n)).2.2.1
  have hv := edge (ht v).norm fun n => (hx (φ n)).2.2.2.1
  have huv := edge ((ht u).sub (ht v)).norm fun n => (hx (φ n)).2.2.2.2.1
  obtain ⟨Q, y, hy, h0, he⟩ := exact_marked ho hu hv huv fun j l hjl =>
    limit_shell ((ht j).sub (ht l)).norm hd fun n => (hx (φ n)).2.2.2.2.2 j l hjl
  have hall : ∀ᶠ n in atTop, ∀ j, ‖x (φ n) j - p j‖ < η :=
    eventually_all.mpr fun j => (tendsto_iff_norm_sub_tendsto_zero.mp (ht j)).eventually
      (gt_mem_nhds hη)
  obtain ⟨n, hn⟩ := hall.exists
  exact hno (φ n) ⟨Q, y, hy, h0, fun j => by rw [← he]; exact hn j⟩

theorem near_equilateral_compactness_snap (R₁ η : ℝ) (hr : 2 * aStar ≤ R₁) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (aStar / 100) (1 / 100) ∧
      ∀ (S : Finset Point2) (h0 : (0 : Point2) ∈ S),
        (∀ z ∈ S, ‖z‖ ≤ R₁) → S.card ≤ K_pack R₁ → HasNearEquilateral S δ →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          ∃ m : Node, |‖z - w‖ - aStar * Real.sqrt (m.val : ℝ)| < δ) →
        ∃ (Q : Point2 ≃ₗᵢ[ℝ] Point2) (y : S → ℤ × ℤ), Function.Injective y ∧
          y ⟨0, h0⟩ = (0, 0) ∧ ∀ z : S, ‖z.1 - Q (a2Pt (y z))‖ < η := by
  have ha := scale_positive
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k : Fin (K_pack R₁ + 1), ∀ o u v : Fin k.val,
      ∀ p, Marked R₁ δ o u v p → Snaps p o η :=
    eventually_all.mpr fun _ => eventually_all.mpr fun o => eventually_all.mpr fun u =>
      eventually_all.mpr fun v => marked_snap (by linarith) hη o u v
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ min (aStar / 100) (1 / 100) :=
    (eventually_le_nhds (by positivity : (0 : ℝ) < min (aStar / 100) (1 / 100))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hs, hd, ht⟩ := (hall.and (small.and (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
    self_mem_nhdsWithin))).exists
  refine ⟨δ, ht, hd, ?_⟩
  rintro S h0 hrad hcard ⟨u, hu, v, hv, hu', hv', huv⟩ hpair
  let e := S.equivFin
  let p (j : Fin S.card) := (e.symm j).val
  have hpe (z : S) : p (e z) = z.val := by simp [p]
  have hm : Marked R₁ δ (e ⟨0,h0⟩) (e ⟨u,hu⟩) (e ⟨v,hv⟩) p := by
    refine ⟨fun j => hrad _ (e.symm j).property, hpe _, ?_, ?_, ?_, ?_⟩
    · simpa only [hpe] using hu'
    · simpa only [hpe] using hv'
    · simpa only [hpe] using huv
    · exact fun j l hjl => hpair _ (e.symm j).property _ (e.symm l).property
        (fun he => hjl (e.symm.injective (Subtype.ext he)))
  obtain ⟨Q, y, hy, hy0, hdist⟩ := hs ⟨S.card, Nat.lt_succ_of_le hcard⟩ _ _ _ p hm
  exact ⟨Q, y ∘ e, hy.comp e.injective, hy0, fun z => by simpa only [hpe, Function.comp_apply] using hdist (e z)⟩


/-! Energy of an injective patch and the cost of a missing site. -/

private theorem site_radius {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    ∃ q : ℕ, 1 ≤ q ∧ ‖a2Pt p‖ = aStar * Real.sqrt q := by
  have hq : 0 < a2QuadForm p.1 p.2 :=
    lt_of_le_of_ne (a2QuadForm_nonneg _ _) fun h =>
      hp (Prod.ext ((a2QuadForm_eq_zero_iff _ _).mp h.symm).1
        ((a2QuadForm_eq_zero_iff _ _).mp h.symm).2)
  let q := (a2QuadForm p.1 p.2).toNat
  have hcast : (q : ℝ) = (a2QuadForm p.1 p.2 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hq.le
  refine ⟨q, by dsimp [q]; omega, ?_⟩
  rw [a2Pt, norm_smul, Real.norm_eq_abs, abs_of_pos scale_positive, hcast, ← a2Vec_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem a2Pt_potential_neg {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : ljPotential ‖a2Pt p‖ < 0 := by
  obtain ⟨q, hq, h⟩ := site_radius hp
  rw [h]
  exact a2_pair_potential_strictly_neg (by linarith [scale_lower]) hq

private def vacancyValues (R : ℝ) : Finset ℝ :=
  {1} ∪ (a2BallNonzero R).image (fun p => |ljPotential ‖a2Pt p‖|)

def vacancyFloor (R : ℝ) : ℝ :=
  (vacancyValues R).min' ⟨1, by simp [vacancyValues]⟩

theorem vacancyFloor_pos (R : ℝ) : 0 < vacancyFloor R := by
  suffices ∀ v ∈ vacancyValues R, 0 < v from this _ (Finset.min'_mem _ _)
  intro v hv
  rcases Finset.mem_union.mp hv with he | hi
  · rw [Finset.mem_singleton.mp he]
    norm_num
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
  exact abs_pos.mpr (a2Pt_potential_neg (mem_a2BallNonzero.mp hp).1).ne

theorem a2_potential_hasSum :
    HasSum (fun p => ljPotential ‖a2Pt p‖) (2 * e_tri Z_A2_6 Z_A2_12) := by
  rw [← (a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).2.1]
  exact latticePair_hasSum scale_positive

theorem lattice_patch_bound (T : Finset (ℤ × ℤ)) :
    2 * e_tri Z_A2_6 Z_A2_12 ≤ ∑ p ∈ T, ljPotential ‖a2Pt p‖ := by
  have h := a2_potential_hasSum.neg.summable.sum_le_tsum T (by
    intro p _
    by_cases hp : p = (0, 0)
    · simp [hp, ljPotential]
    exact neg_nonneg.mpr (a2Pt_potential_neg hp).le)
  rw [a2_potential_hasSum.neg.tsum_eq, Finset.sum_neg_distrib] at h
  exact neg_le_neg_iff.mp h

theorem lattice_vacancy_penalty (T : Finset (ℤ × ℤ)) {R : ℝ}
    (h : ∃ p ∈ a2BallNonzero R, p ∉ T) :
    2 * e_tri Z_A2_6 Z_A2_12 + vacancyFloor R ≤ ∑ p ∈ T, ljPotential ‖a2Pt p‖ := by
  obtain ⟨p, hp, hn⟩ := h
  have hb := lattice_patch_bound (insert p T)
  rw [Finset.sum_insert hn] at hb
  have hμ : vacancyFloor R ≤ |ljPotential ‖a2Pt p‖| :=
    Finset.min'_le _ _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  rw [abs_of_neg (a2Pt_potential_neg (mem_a2BallNonzero.mp hp).1)] at hμ
  linarith

def L_V : ℝ := 12 * (100 / 97 : ℝ) ^ 13 + 12 * (100 / 97 : ℝ) ^ 7

theorem L_V_pos : 0 < L_V := by unfold L_V; positivity

theorem ljPotential_lipschitz {x y : ℝ} (hx : 97 / 100 ≤ x) (hy : 97 / 100 ≤ y) :
    |ljPotential x - ljPotential y| ≤ L_V * |x - y| := by
  let D (r : ℝ) := -(12 * r⁻¹ ^ 13) + 12 * r⁻¹ ^ 7
  have hd (r) (hr : r ∈ Set.Ici (97 / 100 : ℝ)) :
      HasDerivWithinAt ljPotential (D r) (Set.Ici (97 / 100)) r := by
    have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr
    have hi := hasDerivAt_inv hr'.ne'
    apply HasDerivAt.hasDerivWithinAt
    refine ((hi.pow 12).sub ((hi.pow 6).const_mul 2)).congr_deriv ?_
    norm_num [D]
    field_simp
    ring
  have hb (r) (hr : r ∈ Set.Ici (97 / 100 : ℝ)) : ‖D r‖ ≤ L_V := by
    have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr
    have hi : r⁻¹ ≤ 100 / 97 := by
      rw [inv_le_comm₀ hr' (by norm_num)]
      simpa using (show 97 / 100 ≤ r from hr)
    dsimp only [D]
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) (by norm_num))
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici _) hy hx


private theorem radial_error (Q : Point2 ≃ₗᵢ[ℝ] Point2) {z : Point2} {p : ℤ × ℤ}
    {η : ℝ} (h : ‖z - Q (a2Pt p)‖ < η) : |‖z‖ - ‖a2Pt p‖| < η := by
  simpa only [Q.norm_map] using (abs_norm_sub_norm_le z (Q (a2Pt p))).trans_lt h

private theorem snapped_site_energy (Q : Point2 ≃ₗᵢ[ℝ] Point2) {z : Point2} {p : ℤ × ℤ}
    {η : ℝ} (h : ‖z - Q (a2Pt p)‖ < η) (hz : 97 / 100 ≤ ‖z‖) (hp : p ≠ (0, 0)) :
    ljPotential ‖a2Pt p‖ - L_V * η ≤ ljPotential ‖z‖ := by
  obtain ⟨q, hq, he⟩ := site_radius hp
  have hl : 97 / 100 ≤ ‖a2Pt p‖ := by
    rw [he]
    have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
    linarith [scale_lower, mul_le_mul_of_nonneg_left hs scale_positive.le]
  have hd := (ljPotential_lipschitz hz hl).trans
    (mul_le_mul_of_nonneg_left (radial_error Q h).le L_V_pos.le)
  linarith [(abs_le.mp hd).1]

theorem case_b_energy_lower (X : Fin N → Point2) (C : Finset (Fin N)) (i : Fin N)
    {r η C_far : ℝ} (hη : 0 < η) (hi : i ∈ nearby X C i r)
    (hsep : ∀ j : Fin N, j ≠ i → 97 / 100 ≤ ‖X i - X j‖)
    (hcard : (nearby X C i r).card ≤ K_pack r)
    (htail : ∑ j ∈ C.filter (fun j => r < ‖X j - X i‖), |ljPotential ‖X i - X j‖| ≤
      C_far * r ^ (-4 : ℝ))
    (Q : Point2 ≃ₗᵢ[ℝ] Point2) (y : nearby X C i r → ℤ × ℤ)
    (hy : Function.Injective y) (h0 : y ⟨i, hi⟩ = (0, 0))
    (hs : ∀ j : nearby X C i r, ‖(X j.val - X i) - Q (a2Pt (y j))‖ < η) :
    let E := ∑ j ∈ C.erase i, ljPotential ‖X i - X j‖
    2 * e_tri Z_A2_6 Z_A2_12 - C_far * r ^ (-4 : ℝ) - K_pack r * L_V * η ≤ E ∧
      ∀ R : ℝ, (∃ p ∈ a2BallNonzero R, p ∉ Set.range y) →
        2 * e_tri Z_A2_6 Z_A2_12 + vacancyFloor R - C_far * r ^ (-4 : ℝ) -
          K_pack r * L_V * η ≤ E := by
  classical
  let T := nearby X C i r
  let U := T.attach.image y
  let V (j : Fin N) := ljPotential ‖X i - X j‖
  let B := C.filter (fun j => r < ‖X j - X i‖)
  have hpt (j : T) : ljPotential ‖a2Pt (y j)‖ - L_V * η ≤ V j := by
    by_cases he : j.val = i
    · have he' : j = ⟨i, hi⟩ := Subtype.ext he
      rw [he', h0, a2Pt_zero]
      simp only [V, sub_self, norm_zero]
      exact sub_le_self _ (mul_nonneg L_V_pos.le hη.le)
    dsimp only [V]
    rw [norm_sub_rev]
    exact snapped_site_energy Q (hs j) (by rw [norm_sub_rev]; exact hsep _ he)
      (fun e => he (congrArg Subtype.val (hy (e.trans h0.symm))))
  have hnear : (∑ p ∈ U, ljPotential ‖a2Pt p‖) - K_pack r * L_V * η ≤ ∑ j ∈ T, V j := by
    have hl := Finset.sum_le_sum (s := T.attach) (fun j _ => hpt j)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_attach,
      Finset.sum_attach] at hl
    rw [show U = T.attach.image y from rfl, Finset.sum_image hy.injOn, mul_assoc]
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show (T.card : ℝ) ≤ K_pack r by exact_mod_cast hcard) (mul_nonneg L_V_pos.le hη.le)) _) hl
  have hfar : -(C_far * r ^ (-4 : ℝ)) ≤ ∑ j ∈ B, V j := by
    have h : |∑ j ∈ B, V j| ≤ C_far * r ^ (-4 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans htail
    exact (abs_le.mp h).1
  have hsplit : ∑ j ∈ C.erase i, V j = (∑ j ∈ T, V j) + ∑ j ∈ B, V j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_filter.mp hi).1,
      show V i = 0 by simp [V, ljPotential], sub_zero]
    simpa only [T, nearby, B, not_le] using
      (Finset.sum_filter_add_sum_filter_not C (fun j => ‖X j - X i‖ ≤ r) V).symm
  dsimp only
  constructor
  · linarith only [hnear, hfar, hsplit, lattice_patch_bound U]
  rintro R ⟨p, hp, hn⟩
  have hu : p ∉ U := by
    intro h
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp h
    exact hn ⟨j, he⟩
  linarith only [hnear, hfar, hsplit, lattice_vacancy_penalty U ⟨p, hp, hu⟩]


private theorem vacancy_free_geometry (X : Fin N → Point2) (T : Finset (Fin N)) (i : Fin N)
    {R ε η : ℝ} (hη : η < ε) (hi : i ∈ T)
    (hfull : ∀ j, ‖X j - X i‖ ≤ R → j ∈ T)
    (Q : Point2 ≃ₗᵢ[ℝ] Point2) (y : T → ℤ × ℤ) (hy : Function.Injective y)
    (h0 : y ⟨i, hi⟩ = (0, 0)) (hs : ∀ j : T, ‖(X j.val - X i) - Q (a2Pt (y j))‖ < η)
    (hn : ¬ ∃ p ∈ a2BallNonzero R, p ∉ Set.range y) :
    HasCollarBijection X R ε i ∧
      ((∀ p, η ≤ |‖a2Pt p‖ - R|) → HasNonShellBijection X R ε i) := by
  classical
  have onto (p : a2BallFinset R) : ∃ j : T, y j = p.val := by
    by_cases he : p.val = (0, 0)
    · exact ⟨⟨i, hi⟩, h0.trans he.symm⟩
    exact Classical.byContradiction fun hc => hn ⟨p.val, Finset.mem_erase.mpr ⟨he, p.property⟩, hc⟩
  choose f hf using onto
  let S := Finset.univ.image (fun p => (f p).val)
  let g (p : a2BallFinset R) : S :=
    ⟨(f p).val, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q h
      have he : f p = f q := Subtype.ext (congrArg (fun a : S => a.val) h)
      exact Subtype.ext (by rw [← hf, ← hf, he])
    · intro j
      obtain ⟨p, _, he⟩ := Finset.mem_image.mp j.property
      exact ⟨p, Subtype.ext he⟩
  let φ := Equiv.ofBijective g hg
  have cover (j : T) (hj : ‖a2Pt (y j)‖ ≤ R) : j.val ∈ S := by
    let p : a2BallFinset R := ⟨y j, mem_a2BallFinset.mpr hj⟩
    have he : f p = j := hy (hf p)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, congrArg Subtype.val he⟩
  have inner (j : Fin N) (hj : ‖X j - X i‖ ≤ R - ε) : j ∈ S := by
    have hε : 0 < ε := lt_trans (lt_of_le_of_lt (norm_nonneg _) (hs ⟨i,hi⟩)) hη
    let t : T := ⟨j, hfull j (by linarith)⟩
    apply cover t
    have hl : ‖X j - X i‖ ≤ R - ε := hj
    change ‖X t.val - X i‖ ≤ R - ε at hl
    linarith [(abs_lt.mp (radial_error Q (hs t))).1]
  have matched (p : a2BallFinset R) : ‖(X (φ p).val - X i) - Q (a2Pt p.val)‖ < η := by
    change ‖(X (f p).val - X i) - Q (a2Pt p.val)‖ < η
    rw [← hf p]
    exact hs _
  have center (hz : (0,0) ∈ a2BallFinset R) : (φ ⟨(0,0), hz⟩).val = i :=
    congrArg Subtype.val (hy ((hf ⟨(0,0), hz⟩).trans h0.symm))
  have outer (j) (hj : j ∈ S) : ‖X j - X i‖ ≤ R + ε := by
    obtain ⟨p, he⟩ := φ.surjective ⟨j,hj⟩
    have h := radial_error Q (matched p)
    rw [he] at h
    linarith [(abs_lt.mp h).2, mem_a2BallFinset.mp p.property]
  refine ⟨⟨Q, S, φ, inner, outer, center, fun p => (matched p).trans hη⟩, ?_⟩
  intro hgap
  have he (j) : j ∈ S ↔ ‖X j - X i‖ ≤ R := by
    constructor
    · intro hj
      obtain ⟨p, he⟩ := φ.surjective ⟨j,hj⟩
      have h := radial_error Q (matched p)
      rw [he] at h
      have hp := hgap p.val
      rw [abs_of_nonpos (sub_nonpos.mpr (mem_a2BallFinset.mp p.property))] at hp
      linarith [(abs_lt.mp h).2]
    · intro hj
      let t : T := ⟨j, hfull _ hj⟩
      apply cover t
      by_contra! h
      have hp := hgap (y t)
      rw [abs_of_pos (sub_pos.mpr h)] at hp
      have hl : ‖X t.val - X i‖ ≤ R := hj
      linarith [(abs_lt.mp (radial_error Q (hs t))).1]
  exact ⟨Q, φ.trans (Equiv.subtypeEquivRight he), center, fun p => (matched p).trans hη⟩

private def SnapAt (r δ η : ℝ) : Prop :=
  ∀ (S : Finset Point2) (h0 : (0 : Point2) ∈ S),
    (∀ z ∈ S, ‖z‖ ≤ r) → S.card ≤ K_pack r → HasNearEquilateral S δ →
    (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      ∃ m : Node, |‖z - w‖ - aStar * Real.sqrt (m.val : ℝ)| < δ) →
    Snaps (fun z : S => z.val) ⟨0, h0⟩ η

private theorem snap_nearby (X : Fin N → Point2) (C : Finset (Fin N)) (i : Fin N)
    {r δ η : ℝ} (hi : i ∈ nearby X C i r)
    (hsep : ∀ j ∈ C, ∀ k : Fin N, k ≠ j → 97 / 100 ≤ ‖X j - X k‖)
    (hshell : ∀ j k, j ∈ C → k ∈ C → j ≠ k → ‖X j - X k‖ ≤ 2 * r →
      ∃ m : Node, |‖X j - X k‖ - aStar * Real.sqrt (m.val : ℝ)| < δ)
    (hcard : (nearby X C i r).card ≤ K_pack r) (hsnap : SnapAt r δ η)
    (htri : HasNearEquilateral (shifted X C i r) δ) :
    Snaps (fun j : nearby X C i r => X j.val - X i) ⟨i, hi⟩ η := by
  let S := shifted X C i r
  have h0 : (0 : Point2) ∈ S := Finset.mem_image.mpr ⟨i, hi, sub_self _⟩
  have hrad (z) (hz : z ∈ S) : ‖z‖ ≤ r := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hj).2
  have hs (z) (hz : z ∈ S) (w) (hw : w ∈ S) (hne : z ≠ w) :
      ∃ m : Node, |‖z - w‖ - aStar * Real.sqrt (m.val : ℝ)| < δ := by
    have hb := (norm_sub_le z w).trans (add_le_add (hrad _ hz) (hrad _ hw))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    rw [sub_sub_sub_cancel_right] at hb ⊢
    exact hshell _ _ (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1
      (fun e => hne (by rw [e])) (by linarith)
  obtain ⟨Q, y, hy, hy0, he⟩ := hsnap S h0 hrad (Finset.card_image_le.trans hcard) htri hs
  let f (j : nearby X C i r) : S :=
    ⟨X j.val - X i, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro j k heq
    by_contra hn
    have hd := hsep _ (Finset.mem_filter.mp j.property).1 k.val (Subtype.val_injective.ne (Ne.symm hn))
    have h : X j.val - X i = X k.val - X i := congrArg Subtype.val heq
    rw [sub_left_inj.mp h, sub_self, norm_zero] at hd
    norm_num at hd
  have he0 : f ⟨i, hi⟩ = ⟨0, h0⟩ := Subtype.ext (sub_self _)
  exact ⟨Q, y ∘ f, hy.comp hf, (congrArg y he0).trans hy0, fun j => he (f j)⟩


/-! Keep the geometric event fixed while shrinking the energy error. -/

private theorem markov_split (C G good : Finset (Fin N)) (f : Fin N → ℝ)
    (hN : 1 ≤ N) (hG : G ⊆ C) {gap τ : ℝ} (hg : 0 < gap) (hτ : 0 < τ)
    (hall : ∀ i ∈ C, -(τ * gap / 8) ≤ f i)
    (hbad : ∀ i ∈ G, i ∉ good → gap / 2 ≤ f i)
    (havg : (∑ i ∈ C, f i) / (N : ℝ) < τ * gap / 8)
    (hfew : ((Gᶜ : Finset (Fin N)).card : ℝ) / (N : ℝ) < τ / 2) :
    dist ((good.card : ℝ) / (N : ℝ)) 1 < τ := by
  let BadGeom := goodᶜ
  let D := G ∩ BadGeom
  have hsub : D ⊆ C := fun _ h => hG (Finset.mem_inter.mp h).1
  have hD : (D.card : ℝ) * (gap / 2) ≤ ∑ i ∈ D, f i := by
    rw [← nsmul_eq_mul]
    exact D.card_nsmul_le_sum f _ fun i hi =>
      hbad i (Finset.mem_inter.mp hi).1 (Finset.mem_compl.mp (Finset.mem_inter.mp hi).2)
  have he : ((C \ D).card : ℝ) ≤ N := by
    exact_mod_cast (show (C \ D).card ≤ N by simpa using (C \ D).card_le_univ)
  have hrest : -(N * (τ * gap / 8)) ≤ ∑ i ∈ C \ D, f i := by
    have h := (C \ D).card_nsmul_le_sum f (-(τ * gap / 8))
      (fun i hi => hall i (Finset.mem_sdiff.mp hi).1)
    rw [nsmul_eq_mul, mul_neg] at h
    exact (neg_le_neg (mul_le_mul_of_nonneg_right he (by positivity))).trans h
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hsmall : (D.card : ℝ) < τ / 2 * N := by
    apply lt_of_mul_lt_mul_right _ hg.le
    linarith only [hD, hrest, Finset.sum_sdiff (f := f) hsub, (div_lt_iff₀ hn).mp havg]
  have hcov : BadGeom ⊆ Gᶜ ∪ D := by
    intro i hi
    by_cases h : i ∈ G
    · exact Finset.mem_union.mpr (.inr (Finset.mem_inter.mpr ⟨h, hi⟩))
    exact Finset.mem_union.mpr (.inl (Finset.mem_compl.mpr h))
  have hbound : (BadGeom.card : ℝ) ≤ (Gᶜ : Finset (Fin N)).card + (D.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have htotal : (good.card : ℝ) + (BadGeom.card : ℝ) = N := by
    exact_mod_cast (show good.card + BadGeom.card = N by
      rw [show BadGeom = goodᶜ from rfl, Finset.card_add_card_compl, Fintype.card_fin])
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hn, div_lt_iff₀ hn]
  constructor
  · linarith only [hsmall, hbound, htotal, (div_lt_iff₀ hn).mp hfew]
  · linarith [mul_pos hτ hn, show (0 : ℝ) ≤ BadGeom.card by positivity]

private theorem choose_errors (R ε gap τ C_far : ℝ)
    (hε : 0 < ε) (hg : 0 < gap) (hτ : 0 < τ) :
    ∃ r η : ℝ, 2 * aStar ≤ r ∧ R + 2 ≤ r ∧ 0 < η ∧ η < min ε (aStar / 4) ∧
      C_far * r ^ (-4 : ℝ) ≤ min (τ * gap / 16) (gap / 4) ∧
      K_pack r * L_V * η ≤ min (τ * gap / 16) (gap / 4) := by
  let t := min (τ * gap / 16) (gap / 4)
  have ht : 0 < t := by unfold t; positivity
  have hlim : Tendsto (fun x : ℝ => C_far * x ^ (-4 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).const_mul C_far
  obtain ⟨r, hr, hR, htail⟩ := ((eventually_ge_atTop (2 * aStar)).and
    ((eventually_ge_atTop (R + 2)).and (hlim.eventually (gt_mem_nhds ht)))).exists
  have ha := scale_positive
  have hlim' : Tendsto (fun x : ℝ => K_pack r * L_V * x) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using h.const_mul (K_pack r * L_V)
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η < min ε (aStar / 4) :=
    (eventually_lt_nhds (by positivity : (0 : ℝ) < min ε (aStar / 4))).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη, hη', hle⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (hsmall.and (hlim'.eventually (gt_mem_nhds ht)))).exists
  exact ⟨r, η, hr, hR, hη, hη', htail.le, hle.le⟩

open scoped Classical

private theorem excess_estimates (X : ∀ n : ℕ, Fin n → Point2) (hF : CleanEnergyFamily X)
    (R ε gap τ r η δ : ℝ) (hgap : gap = min (1 / 5) (vacancyFloor R))
    (hg : 0 < gap) (hτ : 0 < τ) (hr : 2 * aStar ≤ r) (hR : R + 2 ≤ r)
    (hη : 0 < η) (hε : η < ε) (hd : 0 < δ) (hδ : δ ≤ min (aStar / 100) (1 / 100))
    (htail : hF.C_far * r ^ (-4 : ℝ) ≤ min (τ * gap / 16) (gap / 4))
    (hmove : K_pack r * L_V * η ≤ min (τ * gap / 16) (gap / 4))
    (hsnap : SnapAt r δ η) (P : Fin N → Prop)
    (hgeom : ∀ i, HasCollarBijection (X N) R ε i →
      ((∀ p, η ≤ |‖a2Pt p‖ - R|) → HasNonShellBijection (X N) R ε i) → P i)
    (i : Fin N) (hi : i ∈ hF.C r δ N) :
    let e := (∑ j ∈ (hF.C r δ N).erase i, ljPotential ‖X N i - X N j‖) -
      2 * e_tri Z_A2_6 Z_A2_12
    (-(τ * gap / 8) ≤ e) ∧ (i ∈ hF.G r δ N → ¬ P i → gap / 2 ≤ e) := by
  let C := hF.C r δ N
  have hsep := hF.C_sep r δ hr hd hδ N
  have hshell := hF.C_near_shell r δ hr hd hδ N
  have hg₁ : gap ≤ 1 / 5 := hgap.le.trans (min_le_left _ _)
  have hg₂ : gap ≤ vacancyFloor R := hgap.le.trans (min_le_right _ _)
  dsimp only
  by_cases htri : HasNearEquilateral (shifted (X N) C i r) δ
  · have hr0 : 0 ≤ r := by linarith [scale_positive]
    have hmem : i ∈ nearby (X N) C i r := Finset.mem_filter.mpr ⟨hi, by simpa using hr0⟩
    have hc := hF.C_card_le r δ hr hd hδ N (X N i) r hr0
    have hsep' (j) (hj : j ∈ C) (k) (hne : k ≠ j) :
        97 / 100 ≤ ‖X N j - X N k‖ := (sep_lower hδ).trans (hsep j hj k hne)
    obtain ⟨Q, y, hy, h0, he⟩ := snap_nearby (X N) C i hmem hsep' hshell hc hsnap htri
    obtain ⟨hbase, hvac⟩ := case_b_energy_lower (X N) C i hη hmem (hsep' i hi) hc
      (hF.C_far_tail r δ hr hd hδ N i hi) Q y hy h0 he
    constructor
    · linarith only [hbase, (le_min_iff.mp htail).1, (le_min_iff.mp hmove).1]
    intro hiG hbad
    have hfull (j) (hj : ‖X N j - X N i‖ ≤ R) : j ∈ nearby (X N) C i r := by
      have hj' : ‖X N j - X N i‖ ≤ r := by linarith
      exact Finset.mem_filter.mpr ⟨hF.G_ball_eq_C_ball r δ hr hd hδ N i hiG j hj', hj'⟩
    have missing : ∃ p ∈ a2BallNonzero R, p ∉ Set.range y := by
      by_contra hn
      obtain ⟨hcol, hns⟩ := vacancy_free_geometry (X N) _ i hε hmem hfull Q y hy h0 he hn
      exact hbad (hgeom i hcol hns)
    linarith only [hvac R missing, hg₂, (le_min_iff.mp htail).2, (le_min_iff.mp hmove).2]
  · have hA := case_a_energy_lower (X N) C i hi hr hd hδ hsep hshell htri
    exact ⟨by linarith only [hA, mul_pos hτ hg], fun _ _ => by linarith only [hA, hg₁]⟩

private theorem local_concentration (X : ∀ n : ℕ, Fin n → Point2) (hF : CleanEnergyFamily X)
    (R ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (P : ∀ n, Fin n → Prop)
    (hgeom : ∀ η < ρ, ∀ n i, HasCollarBijection (X n) R ε i →
      ((∀ p, η ≤ |‖a2Pt p‖ - R|) → HasNonShellBijection (X n) R ε i) → P n i) :
    Tendsto (fun n => (((Finset.univ : Finset (Fin n)).filter (P n)).card : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun τ hτ => ?_
  let gap := min (1 / 5) (vacancyFloor R)
  have hg : 0 < gap := lt_min (by norm_num) (vacancyFloor_pos R)
  obtain ⟨r, η, hr, hR, hη, hsmall, htail, hmove⟩ :=
    choose_errors R (min ε ρ) gap τ hF.C_far (lt_min hε hρ) hg hτ
  have hηε := (lt_min_iff.mp (lt_min_iff.mp hsmall).1).1
  have hηρ := (lt_min_iff.mp (lt_min_iff.mp hsmall).1).2
  obtain ⟨δ, hd, hδ, hsnap⟩ := near_equilateral_compactness_snap r η hr hη
  obtain ⟨rhs, ht, havg⟩ := hF.avg_excess_tendsto r δ hr hd hδ
  have hfew := hF.G_compl_tendsto r δ hr hd hδ
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (show 0 < τ * gap / 8 by positivity)),
    hfew.eventually (gt_mem_nhds (half_pos hτ))] with n hn hsum hf
  have he := excess_estimates X hF R ε gap τ r η δ rfl hg hτ hr hR hη hηε hd hδ
    htail hmove hsnap (P n) (hgeom η hηρ n)
  refine markov_split (hF.C r δ n) (hF.G r δ n) _
    (fun i => (∑ j ∈ (hF.C r δ n).erase i, ljPotential ‖X n i - X n j‖) -
      2 * e_tri Z_A2_6 Z_A2_12) hn (hF.G_subset_C r δ n) hg hτ (fun i hi => (he i hi).1)
    ?_ ((havg n hn).trans_lt hsum) hf
  intro i hi hbad
  exact (he i (hF.G_subset_C r δ n hi)).2 hi
    (fun hp => hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))

/-- Theorem 4.2(b), with the geometric event fixed independently of the energy tolerances. -/
theorem local_crystallization_collar_of_clean_family
    (X : ∀ N : ℕ, Fin N → Point2) (hF : CleanEnergyFamily X)
    (R : ℝ) (_hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (hε' : ε < aStar / 4) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
      (fun i => HasCollarBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (nhds 1) :=
  local_concentration X hF R ε (aStar / 4) hε (hε.trans hε')
    (fun N => HasCollarBijection (X N) R ε) (fun _ _ _ _ h _ => h)

private theorem nonshell_clearance (R : ℝ) (hns : ∀ p : ℤ × ℤ, ‖a2Pt p‖ ≠ R) :
    ∃ ρ > 0, ∀ p, ρ ≤ |‖a2Pt p‖ - R| := by
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p : a2BallFinset (R + 1), ρ ≤ |‖a2Pt p.val‖ - R| :=
    eventually_all.mpr fun p =>
      (eventually_le_nhds (abs_pos.mpr (sub_ne_zero.mpr (hns p.val)))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ρ, hl, hp, hu⟩ := (hsmall.and
    ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ρ, hp, fun p => ?_⟩
  by_cases h : ‖a2Pt p‖ ≤ R + 1
  · exact hl ⟨p, mem_a2BallFinset.mpr h⟩
  exact le_trans (by linarith : ρ ≤ ‖a2Pt p‖ - R) (le_abs_self _)

/-- Theorem 4.2(a). A positive distance to the lattice shells fixes the exact closed ball. -/
theorem local_crystallization_nonshell_of_clean_family
    (X : ∀ N : ℕ, Fin N → Point2) (hF : CleanEnergyFamily X) (R : ℝ) (_hR : 0 < R)
    (hns : ∀ p : ℤ × ℤ, ‖a2Pt p‖ ≠ R) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
      (fun i => HasNonShellBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (nhds 1) := by
  obtain ⟨ρ, hρ, hclear⟩ := nonshell_clearance R hns
  exact local_concentration X hF R ε ρ hε hρ (fun N => HasNonShellBijection (X N) R ε)
    (fun _ h _ _ _ hs => hs (fun p => h.le.trans (hclear p)))

end LJStage4
