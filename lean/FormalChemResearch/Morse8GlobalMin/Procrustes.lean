module

public import FormalChemResearch.Morse8GlobalMin.Rigidity
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open scoped BigOperators
open Matrix Set
open FormalChemResearch.Common

variable {d N K m : ℕ}
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def rigidSlice (Y D : Points d N) : Prop :=
  centered D ∧ (Dᵀ * Y)ᵀ = Dᵀ * Y

private theorem gram_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q * Qᵀ = 1) :
    gram (X * Q) = gram X := by
  simp only [gram]
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

private theorem squaredDistances_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) : squaredDistances (X * Q) = squaredDistances X := by
  have hrow (Z : Points d N) (i : Fin N) : gram Z i i = ∑ a : Fin d, Z i a ^ 2 := by
    simp only [gram, Matrix.mul_apply, transpose_apply, pow_two]
  rw [dist_expansion, dist_expansion]
  simp_rw [← hrow, gram_rotate X Q hQ]

def relabelP (σ : Equiv.Perm (Fin N)) (X : Points d N) : Points d N := Matrix.of fun i => X (σ i)

def translate (b : Fin d → ℝ) (X : Points d N) : Points d N := Matrix.of fun i a => X i a + b a

def centerShift (X : Points d N) (a : Fin d) : ℝ := -(N : ℝ)⁻¹ * ∑ i, X i a

private theorem centered_translate (X : Points d N) : centered (translate (centerShift X) X) := by
  intro a
  by_cases hn : N = 0
  · subst N
    simp
  · have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [translate, Matrix.of_apply, centerShift, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn']
    ring

private theorem centered_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hc : centered X) : centered (X * Q) := by
  intro a
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, hc j, zero_mul]

def procrustesScore (X Y : Points d N) (Q : OrthogonalMatrix d) : ℝ :=
  trace (Qᵀ * (Xᵀ * Y))

theorem orthogonal_group_isCompact (d : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin d) ℝ : Set (OrthogonalMatrix d)) := by
  let box : Set (OrthogonalMatrix d) :=
    Set.pi univ (fun _ => Set.pi univ fun _ => Icc (-1 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have hid : Continuous (id : OrthogonalMatrix d → OrthogonalMatrix d) := continuous_id
    have h : Continuous (fun Q : OrthogonalMatrix d => Q * Qᵀ) :=
      hid.matrix_mul hid.matrix_transpose
    change IsClosed {Q : OrthogonalMatrix d | Q ∈ Matrix.orthogonalGroup (Fin d) ℝ}
    simp_rw [Matrix.mem_orthogonalGroup_iff]
    exact isClosed_eq h continuous_const
  · intro Q hQ i _ j _
    have hu := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
    have hr : ∑ k, Q i k ^ 2 = 1 := by
      simpa [Matrix.mul_apply, pow_two] using congrArg (fun A : OrthogonalMatrix d => A i i) hu
    have hsq : Q i j ^ 2 ≤ 1 := hr ▸
      Finset.single_le_sum (f := fun k => Q i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    exact ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩

theorem exists_orthogonal_procrustes (X Y : Points d N) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, procrustesScore X Y R ≤ procrustesScore X Y Q := by
  have hc : Continuous (procrustesScore X Y) := by
    have hid : Continuous (id : OrthogonalMatrix d → OrthogonalMatrix d) := continuous_id
    have hmul : Continuous (fun Q : OrthogonalMatrix d => Qᵀ * (Xᵀ * Y)) :=
      hid.matrix_transpose.matrix_mul continuous_const
    change Continuous (fun Q : OrthogonalMatrix d => ∑ i : Fin d, (Qᵀ * (Xᵀ * Y)) i i)
    exact continuous_finsetSum Finset.univ fun i _ => hmul.matrix_elem i i
  exact (orthogonal_group_isCompact d).exists_isMaxOn
    ⟨1, (Matrix.orthogonalGroup (Fin d) ℝ).one_mem⟩ hc.continuousOn

private theorem symmetric_of_trace_maximum (C : OrthogonalMatrix d)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, trace (R * C) ≤ trace C) :
    Cᵀ = C := by
  ext i j
  by_cases hij : i = j
  · subst j
    rfl
  let P : OrthogonalMatrix d := single i i 1 + single j j 1
  let S : OrthogonalMatrix d := single i j 1 - single j i 1
  have hPt : Pᵀ = P := by simp [P, transpose_add]
  have hSt : Sᵀ = -S := by simp [S, transpose_sub, neg_sub]
  have hPP : P * P = P := by simp [P, Matrix.add_mul, Matrix.mul_add, hij, Ne.symm hij]
  have hSS : S * S = -P := by
    simp only [S, P, Matrix.sub_mul, Matrix.mul_sub, single_mul_single_same, mul_one,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ (Ne.symm hij)]
    abel
  have hPS : P * S = S := by simp [P, S, Matrix.add_mul, Matrix.mul_sub, hij, Ne.symm hij]
  have hSP : S * P = S := by
    simp [P, S, Matrix.mul_add, Matrix.sub_mul, hij, Ne.symm hij]
    abel
  let rotation (t : ℝ) : OrthogonalMatrix d :=
    1 + (Real.cos t - 1) • P + Real.sin t • S
  have hrot (t : ℝ) : rotation t ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    have hcoef : 2 * (Real.cos t - 1) + (Real.cos t - 1)^2 + (Real.sin t)^2 = 0 := by
      nlinarith only [Real.sin_sq_add_cos_sq t]
    calc
      rotation t * (rotation t)ᵀ =
          1 + (2 * (Real.cos t - 1) + (Real.cos t - 1)^2 + (Real.sin t)^2) • P := by
        simp only [rotation, transpose_add, transpose_one, transpose_smul, hPt, hSt,
          Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hPP, Matrix.mul_neg, hPS, hSP, hSS]
        module
      _ = 1 := by rw [hcoef, zero_smul, add_zero]
  let f : ℝ → ℝ :=
    (fun t => trace C + (Real.cos t - 1) * trace (P * C)) + (fun t => Real.sin t * trace (S * C))
  have hle (t : ℝ) : f t ≤ f 0 := by
    simpa [f, Pi.add_apply, rotation, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul] using
      hmax (rotation t) (hrot t)
  have hder : HasDerivAt f (trace (S * C)) 0 := by
    simpa [f] using (((Real.hasDerivAt_cos 0).sub_const 1).mul_const (trace (P * C))).const_add
      (trace C) |>.add ((Real.hasDerivAt_sin 0).mul_const (trace (S * C)))
  have hloc : IsLocalMax f 0 := Filter.Eventually.of_forall hle
  have hzero : trace (S * C) = 0 := IsLocalMax.hasDerivAt_eq_zero hloc hder
  simpa [S, Matrix.sub_mul, trace_sub, trace_single_mul, sub_eq_zero] using hzero

private theorem posSemidef_of_trace_maximum (C : OrthogonalMatrix d)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, trace (R * C) ≤ trace C) :
    C.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using symmetric_of_trace_maximum C hmax, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  let a : ℝ := 2 / (v ⬝ᵥ v)
  let P := vecMulVec v v
  let R : OrthogonalMatrix d := 1 - a • P
  have hPP : P * P = (v ⬝ᵥ v) • P := by
    simp only [P, vecMulVec_mul_vecMulVec, ← vecMulVec_smul]
  have hRt : Rᵀ = R := by
    simp [R, P, transpose_sub, transpose_smul, transpose_vecMulVec]
  have ha : a * a * (v ⬝ᵥ v) = 2 * a := by
    dsimp [a]
    field_simp
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    rw [hRt]
    calc
      R * R = 1 + (a * a * (v ⬝ᵥ v) - 2 * a) • P := by
        simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hPP]
        module
      _ = 1 := by rw [ha, sub_self, zero_smul, add_zero]
  have htrace : trace (P * C) = quadratic C v := by
    rw [trace_mul_comm, show C * P = vecMulVec (C *ᵥ v) v by simp only [P, mul_vecMulVec],
      trace_vecMulVec, quadratic, dotProduct_comm]
  have hn := hmax R hR
  simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    htrace, smul_eq_mul] at hn
  simpa only [quadratic, star_trivial] using
    (nonneg_of_mul_nonneg_right (by linarith only [hn] : 0 ≤ a * quadratic C v)
      (show 0 < a from div_pos (by norm_num) hp))

theorem procrustes_cross_posSemidef (X Y : Points d N) (Q : OrthogonalMatrix d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, procrustesScore X Y R ≤ procrustesScore X Y Q) :
    ((X * Q)ᵀ * Y).PosSemidef := by
  apply posSemidef_of_trace_maximum
  intro R hR
  have hRt : Rᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    simpa only [transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR
  simpa only [procrustesScore, transpose_mul, transpose_transpose, Matrix.mul_assoc] using
    hmax (Q * Rᵀ) ((Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hQ hRt)

private theorem procrustes_objective (X Y : Points d N) (Q : OrthogonalMatrix d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    frobSq (X * Q - Y) = frobSq X + frobSq Y - 2 * procrustesScore X Y Q := by
  have hnorm : frobSq (X * Q) = frobSq X := by
    rw [frobSq_eq_trace, transpose_mul, Matrix.mul_assoc, trace_mul_comm Qᵀ,
      ← Matrix.mul_assoc Xᵀ X Q, Matrix.mul_assoc (Xᵀ * X),
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ, Matrix.mul_one, ← frobSq_eq_trace]
  have htrace : trace (Yᵀ * (X * Q)) = procrustesScore X Y Q := by
    rw [← trace_transpose (Yᵀ * (X * Q)), transpose_mul, transpose_transpose,
      transpose_mul, Matrix.mul_assoc, procrustesScore]
  have hxy : trace ((X * Q)ᵀ * Y) = procrustesScore X Y Q := by
    simp only [procrustesScore, transpose_mul, Matrix.mul_assoc]
  rw [frobSq_eq_trace (X * Q - Y), transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, ← frobSq_eq_trace, ← frobSq_eq_trace,
    hnorm, htrace, hxy]
  ring

theorem procrustes_orthogonal_to_rigid_motions (X Y : Points d N) (Q : OrthogonalMatrix d)
    (hx : centered X) (hy : centered Y) (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, procrustesScore X Y R ≤ procrustesScore X Y Q) :
    rigidSlice Y (X * Q - Y) ∧
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, frobSq (X * Q - Y) ≤ frobSq (X * R - Y) := by
  have hc := procrustes_cross_posSemidef X Y Q hQ hmax
  have hs : ((X * Q)ᵀ * Y)ᵀ = (X * Q)ᵀ * Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  constructor
  · constructor
    · intro a
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, centered_rotate X Q hx a, hy a, sub_self]
    · simp only [transpose_sub, Matrix.sub_mul, hs, transpose_mul Yᵀ Y, transpose_transpose]
  · intro R hR
    rw [procrustes_objective X Y Q hQ, procrustes_objective X Y R hR]
    linarith only [hmax R hR]

theorem procrustes_gram_bound (X Y : Points d N) (Q : OrthogonalMatrix d)
    {lam Dmax ε : ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, procrustesScore X Y R ≤ procrustesScore X Y Q)
    (hY : gramLower lam (Yᵀ * Y)) (hD : frobNorm (gram X - gram Y) ≤ Dmax)
    (hgap : Dmax < lam) (hε : 0 ≤ ε) (hrad : Dmax ^ 2 ≤ 2 * ε ^ 2 * (lam - Dmax)) :
    frobNorm (X * Q - Y) ≤ ε := by
  have hGram : frobNorm (gram (X * Q) - gram Y) ≤ Dmax := by
    rwa [gram_rotate X Q ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)]
  exact (procrustes_displacement_bound (X * Q) Y hY hGram hgap
    (procrustes_cross_posSemidef X Y Q hQ hmax)).2.2 hε hrad

/-- Gram perturbations bound the optimal displacement for every error size. -/
theorem procrustes_displacement_le_gram_error (X Y : Points d N) (Q : OrthogonalMatrix d)
    {lam : ℝ} (hlam : 0 < lam)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, procrustesScore X Y R ≤ procrustesScore X Y Q)
    (hY : gramLower lam (Yᵀ * Y)) :
    frobNorm (X * Q - Y) ≤ frobNorm (gram X - gram Y) / Real.sqrt (lam / 2) := by
  let A := X * Q
  have hc := procrustes_cross_posSemidef X Y Q hQ hmax
  have hs : (Aᵀ * Y)ᵀ = Aᵀ * Y := by
    simpa only [A, conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  have hmid : gramLower (lam / 4) ((midpoint A Y)ᵀ * midpoint A Y) := by
    intro v
    have hA : 0 ≤ quadratic (Aᵀ * A) v := quadratic_gram A v ▸ dot_self_nonneg _
    have hC : 0 ≤ quadratic (Aᵀ * Y) v := by
      simpa only [quadratic, star_trivial] using hc.dotProduct_mulVec_nonneg v
    rw [midpoint_gram A Y hs, quadratic_smul, quadratic_add, quadratic_add, quadratic_add]
    linarith only [hA, hC, hY v]
  have hbound := (sym_product_frobenius_lower (midpoint A Y) (A - Y)
    (midpoint_cross_symmetric A Y hs) hmid).2
  rw [← gram_diff_eq_sym_product, gram_rotate X Q ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ),
    ← frobNorm_sq, ← frobNorm_sq] at hbound
  have hp : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.2 (by positivity)
  apply (le_div_iff₀ hp).2
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hp.le) (Real.sqrt_nonneg _)).1
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ lam / 2)]
  change frobNorm (X * Q - Y) ^ 2 * (lam / 2) ≤ frobNorm (gram X - gram Y) ^ 2
  calc
    _ = 2 * (lam / 4) * frobNorm (X * Q - Y) ^ 2 := by ring
    _ ≤ _ := hbound

/-- A rigid motion translates after applying its orthogonal transformation. -/
structure RigidMotion (d : ℕ) where
  orthogonal : Matrix.orthogonalGroup (Fin d) ℝ
  translation : Fin d → ℝ

def RigidMotion.act (g : RigidMotion d) (X : Points d N) : Points d N :=
  translate g.translation (X * (g.orthogonal : OrthogonalMatrix d))

def congruent (X Y : Points d N) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (g : RigidMotion d), g.act (relabelP σ X) = Y

def SymmetryInvariant (E : Points d N → ℝ) : Prop :=
  ∀ X Y, congruent X Y → E X = E Y

/-- The centered configuration, using the same centering as the soundness kernel. -/
def center (X : Points d N) : Points d N := translate (centerShift X) X

theorem centered_center (X : Points d N) : centered (center X) := centered_translate X

theorem procrustes_glue_of_gram_bound (X Y : Points d N) (σ : Equiv.Perm (Fin N))
    {lam Dmax R : ℝ}
    (hy : centered Y) (hY : gramLower lam (Yᵀ * Y))
    (hD : frobNorm (gram (center (relabelP σ X)) - gram Y) ≤ Dmax)
    (hgap : Dmax < lam) (hR : 0 ≤ R) (hrad : Dmax ^ 2 ≤ 2 * R ^ 2 * (lam - Dmax)) :
    ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R := by
  let W := relabelP σ X
  let A := center W
  obtain ⟨Q, hQ, hmax⟩ := exists_orthogonal_procrustes A Y
  let g : RigidMotion d := ⟨⟨Q, hQ⟩, (centerShift W) ᵥ* Q⟩
  have he : g.act W = A * Q := by
    ext i j
    change (∑ a, W i a * Q a j) + (∑ a, centerShift W a * Q a j) =
      ∑ a, (W i a + centerShift W a) * Q a j
    simp only [add_mul, Finset.sum_add_distrib]
  exact ⟨A * Q, ⟨σ, g, he⟩,
    (procrustes_orthogonal_to_rigid_motions A Y Q (centered_center W) hy hQ hmax).1,
    procrustes_gram_bound A Y Q hQ hmax hY hD hgap hR hrad⟩

private theorem sqDist_translate (b : Fin d → ℝ) (X : Points d N) (i j : Fin N) :
    sqDist (translate b X) i j = sqDist X i j := by
  rw [sqDist_points, sqDist_points]
  apply Finset.sum_congr rfl
  intro a _
  change ((X i a + b a) - (X j a + b a)) ^ 2 = (X i a - X j a) ^ 2
  ring

private theorem sqDist_act_relabel (g : RigidMotion d) (σ : Equiv.Perm (Fin N))
    (X : Points d N) (i j : Fin N) :
    sqDist (g.act (relabelP σ X)) i j = sqDist X (σ i) (σ j) := by
  simp only [RigidMotion.act, sqDist_translate]
  have hr := squaredDistances_rotate (relabelP σ X) (g.orthogonal : OrthogonalMatrix d)
    ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp g.orthogonal.property)
  exact congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i j) hr

theorem congruent_collisionFree {X Y : Points d N} (hXY : congruent X Y) :
    CollisionFree X ↔ CollisionFree Y := by
  obtain ⟨σ, g, rfl⟩ := hXY
  constructor
  · intro h i j hij
    rw [sqDist_act_relabel]
    exact h (σ i) (σ j) (σ.injective.ne hij)
  · intro h i j hij
    have hp := h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    simpa only [sqDist_act_relabel, Equiv.apply_symm_apply] using hp

theorem procrustes_glue_of_distance_bound (X Y : Points d N) (σ : Equiv.Perm (Fin N))
    {lam Dmax R : ℝ}
    (hy : centered Y) (hY : gramLower lam (Yᵀ * Y))
    (hD : distanceError (relabelP σ X) Y ≤ 2 * Dmax ^ 2)
    (hDmax : 0 ≤ Dmax) (hgap : Dmax < lam) (hR : 0 ≤ R)
    (hrad : Dmax ^ 2 ≤ 2 * R ^ 2 * (lam - Dmax)) :
    ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R := by
  refine procrustes_glue_of_gram_bound X Y σ hy hY ?_ hgap hR hrad
  apply (Real.sqrt_le_iff).2
  refine ⟨hDmax, ?_⟩
  obtain ⟨hbound, heq⟩ := gram_frob_le_half_dist_sq (center (relabelP σ X)) Y
    (centered_center (relabelP σ X)) hy
  have herror : distanceError (center (relabelP σ X)) Y = distanceError (relabelP σ X) Y := by
    simp only [distanceError, center, sqDist_translate]
  rw [heq, herror] at hbound
  linarith only [hbound, hD]


end FormalChemResearch.Morse8GlobalMin
