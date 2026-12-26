module

public import FormalChemResearch.Morse8GlobalMin.Full.KernelRigidity

@[expose] public section

open scoped BigOperators Matrix.Norms.Frobenius
open Matrix Set MeasureTheory
open GeneralSoundnessKernel (sqDist unorderedPairs Edge CollisionFree)

namespace GeneralRigidityUniqueness

noncomputable section

variable {d N K m : ℕ}

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]


def rigidSlice (Y D : Points d N) : Prop :=
  centered D ∧ (Dᵀ * Y)ᵀ = Dᵀ * Y

theorem gram_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q * Qᵀ = 1) :
    gram (X * Q) = gram X := by
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, gram]

theorem squaredDistances_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) : squaredDistances (X * Q) = squaredDistances X := by
  have hrow (Z : Points d N) (i : Fin N) : gram Z i i = ∑ a : Fin d, Z i a ^ 2 := by
    simp only [gram, Matrix.mul_apply, transpose_apply, pow_two]
  rw [dist_expansion, dist_expansion]
  simp_rw [← hrow, gram_rotate X Q hQ]

def relabel (σ : Equiv.Perm (Fin N)) (X : Points d N) : Points d N := Matrix.of fun i => X (σ i)

def translate (b : Fin d → ℝ) (X : Points d N) : Points d N := Matrix.of fun i a => X i a + b a

def centerShift (X : Points d N) (a : Fin d) : ℝ := -(N : ℝ)⁻¹ * ∑ i, X i a

theorem centered_translate (X : Points d N) : centered (translate (centerShift X) X) := by
  intro a
  by_cases hn : N = 0
  · subst N
    simp
  · have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [translate, Matrix.of_apply, centerShift, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn']
    ring

theorem centered_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ)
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

theorem symmetric_of_trace_maximum (C : OrthogonalMatrix d)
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
  have hzero := (show IsLocalMax f 0 from Filter.Eventually.of_forall hle).hasDerivAt_eq_zero hder
  simpa [S, Matrix.sub_mul, trace_sub, trace_single_mul, sub_eq_zero] using hzero

theorem posSemidef_of_trace_maximum (C : OrthogonalMatrix d)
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

theorem procrustes_objective (X Y : Points d N) (Q : OrthogonalMatrix d)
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
  ∃ (σ : Equiv.Perm (Fin N)) (g : RigidMotion d), g.act (relabel σ X) = Y

def SymmetryInvariant (E : Points d N → ℝ) : Prop :=
  ∀ X Y, congruent X Y → E X = E Y

/-- The centered configuration, using the same centering as the soundness kernel. -/
def center (X : Points d N) : Points d N := translate (centerShift X) X

theorem centered_center (X : Points d N) : centered (center X) := centered_translate X

theorem gram_center (X : Points d N) : gram (center X) = GeneralSoundnessKernel.centeredGram X := by
  have h (i : Fin N) (a : Fin d) : center X i a = GeneralSoundnessKernel.centered X i a := by
    change X i a + -(N : ℝ)⁻¹ * (∑ j, X j a) = X i a - (∑ j, X j a) / (N : ℝ)
    rw [div_eq_mul_inv]
    ring
  ext i j
  simp only [gram, Matrix.mul_apply, transpose_apply, h, GeneralSoundnessKernel.centeredGram,
    GeneralSoundnessKernel.coordDot]

theorem procrustes_glue_of_gram_bound (X Y : Points d N) (σ : Equiv.Perm (Fin N))
    {lam Dmax R : ℝ}
    (hy : centered Y) (hY : gramLower lam (Yᵀ * Y))
    (hD : frobNorm (gram (center (relabel σ X)) - gram Y) ≤ Dmax)
    (hgap : Dmax < lam) (hR : 0 ≤ R) (hrad : Dmax ^ 2 ≤ 2 * R ^ 2 * (lam - Dmax)) :
    ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R := by
  let W := relabel σ X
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

theorem sqDist_translate (b : Fin d → ℝ) (X : Points d N) (i j : Fin N) :
    sqDist (translate b X) i j = sqDist X i j := by
  simp only [translate, of_apply, sqDist, add_sub_add_right_eq_sub]

theorem sqDist_act_relabel (g : RigidMotion d) (σ : Equiv.Perm (Fin N))
    (X : Points d N) (i j : Fin N) :
    sqDist (g.act (relabel σ X)) i j = sqDist X (σ i) (σ j) := by
  simp only [RigidMotion.act, sqDist_translate]
  have hr := squaredDistances_rotate (relabel σ X) (g.orthogonal : OrthogonalMatrix d)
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
    (hD : distanceError (relabel σ X) Y ≤ 2 * Dmax ^ 2)
    (hDmax : 0 ≤ Dmax) (hgap : Dmax < lam) (hR : 0 ≤ R)
    (hrad : Dmax ^ 2 ≤ 2 * R ^ 2 * (lam - Dmax)) :
    ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R := by
  refine procrustes_glue_of_gram_bound X Y σ hy hY ?_ hgap hR hrad
  apply (Real.sqrt_le_iff).2
  refine ⟨hDmax, ?_⟩
  obtain ⟨hbound, heq⟩ := gram_frob_le_half_dist_sq (center (relabel σ X)) Y
    (centered_center (relabel σ X)) hy
  have herror : distanceError (center (relabel σ X)) Y = distanceError (relabel σ X) Y := by
    simp only [distanceError, center, sqDist_translate]
  rw [heq, herror] at hbound
  linarith only [hbound, hD]

/-- A radial pair energy expressed using squared distances. Each pair is counted once. -/
def pairEnergy (potential : ℝ → ℝ) (X : Points d N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then 0 else potential (sqDist X i j)

theorem pairEnergy_symmetryInvariant (potential : ℝ → ℝ) :
    SymmetryInvariant (pairEnergy (d := d) (N := N) potential) := by
  rintro X Y ⟨σ, g, rfl⟩
  simp only [pairEnergy, sqDist_act_relabel]
  congr 1
  conv_rhs =>
    enter [2, i]
    rw [show (∑ j : Fin N, if i = j then 0 else potential (sqDist X (σ i) (σ j))) =
        ∑ j, if σ i = σ j then 0 else potential (sqDist X (σ i) (σ j)) by
      simp only [σ.injective.eq_iff]]
    rw [Equiv.sum_comp σ (fun j => if σ i = j then 0 else potential (sqDist X (σ i) j))]
  exact (Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else potential (sqDist X i j))).symm

def sliceEndpoint (K k : ℕ) : ℝ := (k : ℝ) / K

def sliceWeight (K k : ℕ) : ℝ := (2 * (K : ℝ) - 2 * (k : ℝ) - 1) / (2 * (K : ℝ) ^ 2)

theorem integral_taylor_weight {a b c : ℝ} :
    (∫ t in a..b, (1 - t) * c) = c * (b - b ^ 2 / 2) - c * (a - a ^ 2 / 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hi := hasDerivAt_id t
    have hpoly : c * (1 - (2 * t ^ (2 - 1) * 1) / 2) = (1 - t) * c := by
      norm_num
      ring
    have hder := (hi.sub ((hi.pow 2).div_const 2)).const_mul c
    change HasDerivAt (fun b : ℝ => c * (b - b ^ 2 / 2))
      (c * (1 - (2 * t ^ (2 - 1) * 1) / 2)) t at hder
    exact hpoly ▸ hder
  · exact (by fun_prop : Continuous fun t : ℝ => (1 - t) * c).intervalIntegrable a b

theorem taylor_second_order_integral_remainder (f f' f'' : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (1 - t) * f'' t) = f 1 - f 0 - f' 0 := by
  have hinterval : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc' : ContinuousOn f' (Icc (0 : ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => 1 - t) (u' := fun _ => -1) (v := f') (v' := f'')
    (a := 0) (b := 1) (by fun_prop) (hinterval ▸ hc')
    (fun t _ => by simpa using (hasDerivAt_id t).const_sub 1)
    (fun t ht => hd t ⟨(by simpa using ht.1 : 0 < t).le, (by simpa using ht.2 : t < 1).le⟩)
    (continuous_const.intervalIntegrable _ _) ((hinterval ▸ hc).intervalIntegrable)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t ht => hf t (hinterval ▸ ht))
    ((hinterval ▸ hc').intervalIntegrable)
  simp only [neg_one_mul, intervalIntegral.integral_neg, hFTC, sub_self, zero_mul,
    sub_zero, zero_sub, one_mul] at hIBP
  linarith only [hIBP]

theorem weighted_integral_lower (g : ℝ → ℝ) (c : ℕ → ℝ) (hK : 0 < K)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1))
    (hs : ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)), c k ≤ g t) :
    ∑ k ∈ Finset.range K, sliceWeight K k * c k ≤ ∫ t in (0 : ℝ)..1, (1 - t) * g t := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have ha (k : ℕ) (hk : k < K) :
      sliceEndpoint K k ≤ sliceEndpoint K (k + 1) ∧
      Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
    unfold sliceEndpoint
    have hlast : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hKr.le,
      Icc_subset_Icc (by positivity) ((div_le_iff₀ hKr).2 (by simpa using hlast))⟩
  have hint (k : ℕ) (hk : k < K) :
      IntervalIntegrable (fun t : ℝ => (1 - t) * g t) volume
        (sliceEndpoint K k) (sliceEndpoint K (k + 1)) :=
    (((continuous_const.sub continuous_id).continuousOn.mul hc).mono
      (by simpa only [uIcc_of_le (ha k hk).1] using (ha k hk).2)).intervalIntegrable
  have hjoin := intervalIntegral.sum_integral_adjacent_intervals (a := sliceEndpoint K) hint
  have hstart : sliceEndpoint K 0 = 0 := by simp [sliceEndpoint]
  have hend : sliceEndpoint K K = 1 := by simp [sliceEndpoint, hKr.ne']
  rw [hstart, hend] at hjoin
  rw [← hjoin]
  apply Finset.sum_le_sum
  intro k hkm
  have hk := Finset.mem_range.mp hkm
  have hmono := intervalIntegral.integral_mono_on (ha k hk).1
    (f := fun t : ℝ => (1 - t) * c k) (g := fun t : ℝ => (1 - t) * g t)
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) * c k).intervalIntegrable _ _)
    (hint k hk) (fun t ht => mul_le_mul_of_nonneg_left (hs k hk t ht)
      (sub_nonneg.mpr ((ha k hk).2 ht).2))
  convert hmono using 1
  rw [integral_taylor_weight]
  unfold sliceEndpoint sliceWeight
  push_cast
  field_simp
  ring

theorem taylor_second_order_integral_coercivity
    (f f' f'' : ℝ → ℝ) (c : ℕ → ℝ) (hK : 0 < K)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0 : ℝ) 1)) (hstat : f' 0 = 0)
    (hs : ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)), c k ≤ f'' t) :
    ∑ k ∈ Finset.range K, sliceWeight K k * c k ≤ f 1 - f 0 := by
  simpa only [taylor_second_order_integral_remainder f f' f'' hf hd hc, hstat, sub_zero]
    using weighted_integral_lower f'' c hK hc hs

def integratedHessian (K : ℕ) (H : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range K, sliceWeight K k • H k

theorem quadratic_sum (s : Finset ℕ) (H : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (∑ k ∈ s, H k) v = ∑ k ∈ s, quadratic (H k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadratic]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, quadratic_add, ih]

/-- A row-wise lower bound for the quadratic form of a real symmetric matrix. -/
def gershgorinMargin (A : Matrix ι ι ℝ) (i : ι) : ℝ := by
  classical
  exact A i i - ∑ j, if i = j then 0 else |A i j|

theorem gershgorin_lower_bound (A : Matrix ι ι ℝ) (hs : Aᵀ = A) (v : ι → ℝ) :
    (∑ i, gershgorinMargin A i * v i ^ 2) ≤ quadratic A v := by
  classical
  let w (i j : ι) : ℝ := if i = j then 0 else |A i j|
  have hA (i j : ι) : A i j = A j i :=
    (congrArg (fun B : Matrix ι ι ℝ => B i j) hs).symm
  have hw (i j : ι) : w i j = w j i := by simp [w, eq_comm, hA i j]
  have hterm (i j : ι) : (if i = j then A i i * v i ^ 2 else 0) -
      w i j * ((v i ^ 2 + v j ^ 2) / 2) ≤ v i * (A i j * v j) := by
    by_cases h : i = j
    · subst j
      simp [w, pow_two, mul_left_comm, mul_comm]
    · have hbound : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      have ha := mul_le_mul_of_nonneg_left hbound (abs_nonneg (A i j))
      have hn := neg_abs_le (v i * (A i j * v j))
      rw [abs_mul, abs_mul] at hn
      simp only [w, ite_eq_right h, zero_sub]
      linarith only [ha, hn, show |A i j| * (|v i| * |v j|) = |v i| * (|A i j| * |v j|) by ring]
  have hpairs : (∑ i, ∑ j, w i j * ((v i ^ 2 + v j ^ 2) / 2)) =
      ∑ i, (∑ j, w i j) * v i ^ 2 := by
    have hswap : (∑ i, ∑ j, w i j * v j ^ 2) = ∑ i, ∑ j, w i j * v i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hw j i]
    simp only [add_div, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div,
      hswap, ← Finset.sum_mul]
    ring
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hterm i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hpairs,
    ← Finset.mul_sum] at hsum
  unfold gershgorinMargin quadratic dotProduct mulVec
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact hsum

theorem gershgorin_posDef (A : Matrix ι ι ℝ) (hs : Aᵀ = A)
    (hd : ∀ i, 0 < gershgorinMargin A i) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hs) ?_
  intro v hv
  simp only [star_trivial]
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩).trans_le
      (gershgorin_lower_bound A hs v)

open scoped Matrix.Norms.Frobenius

theorem frobNorm_eq_norm (A : Matrix ι κ ℝ) : frobNorm A = ‖A‖ := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp [frobSq, Real.norm_eq_abs, sq_abs]

def Stationary (E : Points d N → ℝ) (Y : Points d N) : Prop :=
  DifferentiableAt ℝ E Y ∧ fderiv ℝ E Y = 0

/-- The second Fréchet derivative evaluated twice in the displacement direction. -/
def directionalHessian (E : Points d N → ℝ) (Z D : Points d N) : ℝ :=
  iteratedFDeriv ℝ 2 E Z (fun _ => D)

/-- Each slice matrix bounds the directional Hessian in coordinates of the slice basis. -/
structure SlicedHessianCertificate (E : Points d N → ℝ) (Y : Points d N) (R : ℝ)
    (K : ℕ) (basis : Fin m → Points d N) where
  basis_slice : ∀ a, rigidSlice Y (basis a)
  span_slice : ∀ D, rigidSlice Y D → ∃ c : Fin m → ℝ, D = ∑ a, c a • basis a
  H : ℕ → Matrix (Fin m) (Fin m) ℝ
  symmetric : (integratedHessian K H)ᵀ = integratedHessian K H
  positive_margin : ∀ i, 0 < gershgorinMargin (integratedHessian K H) i
  smooth_on_segments : ∀ D, rigidSlice Y D → frobNorm D ≤ R →
    ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 E (Y + t • D)
  path_bounds : ∀ (D : Points d N) (c : Fin m → ℝ),
    D = ∑ a, c a • basis a → rigidSlice Y D → frobNorm D ≤ R →
    ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)),
      quadratic (H k) c ≤ directionalHessian E (Y + t • D) D

theorem sliced_hessian_integral_coercivity {E : Points d N → ℝ} {Y : Points d N}
    {R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y)
    {D : Points d N} {c : Fin m → ℝ} (hc : D = ∑ a, c a • basis a)
    (hs : rigidSlice Y D) (hR : frobNorm D ≤ R) :
    quadratic (integratedHessian K cert.H) c ≤ E (Y + D) - E Y := by
  have hsmooth := cert.smooth_on_segments D hs hR
  have hcont : ContinuousOn (fun t : ℝ => directionalHessian E (Y + t • D) D) (Icc 0 1) := by
    intro t ht
    have h := (hsmooth t ht).continuousAt_iteratedFDeriv (k := 2) (by norm_num)
    exact (h.comp (x := t) (by fun_prop)).continuousWithinAt.eval_const _
  have hsum := weighted_integral_lower _ (fun k => quadratic (cert.H k) c) hK hcont
    (cert.path_bounds D c hc hs hR)
  have hzero : (fderiv ℝ E Y) D = 0 := by
    rw [hstat.2]
    rfl
  have htaylor : E (Y + D) = E Y + ∫ t in (0 : ℝ)..1,
      (1 - t) * directionalHessian E (Y + t • D) D := by
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hsmooth
    norm_num [Finset.sum_range_succ (n := 1), Finset.range_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply, smul_eq_mul] at ht
    calc
      E (Y + D) = E Y + (fderiv ℝ E Y) D + (∫ t in (0 : ℝ)..1,
          (1 - t) * directionalHessian E (Y + t • D) D) := ht
      _ = _ := by rw [hzero, add_zero]
  rw [htaylor, add_sub_cancel_left]
  simpa only [integratedHessian, quadratic_sum, quadratic_smul] using hsum

theorem sliced_hessian_strict_minimum {E : Points d N → ℝ} {Y : Points d N}
    {R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y)
    {D : Points d N} (hs : rigidSlice Y D) (hD : 0 < frobNorm D)
    (hR : frobNorm D ≤ R) :
    E Y < E (Y + D) := by
  obtain ⟨c, hc⟩ := cert.span_slice D hs
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hc
    simp [hc, frobNorm_eq_norm] at hD
  have hp : 0 < quadratic (integratedHessian K cert.H) c :=
    (gershgorin_posDef _ cert.symmetric cert.positive_margin).dotProduct_mulVec_pos hc0
  exact sub_pos.mp (hp.trans_le (sliced_hessian_integral_coercivity hK cert hstat hc hs hR))

abbrev WeakGraph (N : ℕ) := Finset (Edge N)

theorem isOpen_collisionFree : IsOpen {X : Points d N | CollisionFree X} := by
  let s (i : Fin N) (j : {j : Fin N // i ≠ j}) : Set (Points d N) := {X | 0 < sqDist X i j.1}
  have hset : {X : Points d N | CollisionFree X} = ⋂ i, ⋂ j, s i j :=
    Set.ext fun _ => ⟨fun h => Set.mem_iInter₂.mpr (fun i j => h i j.1 j.2),
      fun h i j hij => Set.mem_iInter₂.mp h i ⟨j, hij⟩⟩
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  change IsOpen {X : Points d N | 0 < sqDist X i j.1}
  refine isOpen_lt continuous_const ?_
  unfold sqDist
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply_apply i k).sub (continuous_apply_apply j.1 k)).pow 2

def GlobalMinimizer (E : Points d N → ℝ) (X : Points d N) : Prop :=
  CollisionFree X ∧ ∀ Z, CollisionFree Z → E X ≤ E Z

theorem congruent_globalMinimizer {E : Points d N → ℝ} {X Y : Points d N}
    (hinv : SymmetryInvariant E) (hXY : congruent X Y) :
    GlobalMinimizer E X ↔ GlobalMinimizer E Y := by
  rw [GlobalMinimizer, GlobalMinimizer, congruent_collisionFree hXY, hinv X Y hXY]

theorem global_minimizer_stationary {E : Points d N → ℝ} {X : Points d N}
    (hmin : GlobalMinimizer E X) (hdiff : DifferentiableAt ℝ E X) : Stationary E X := by
  have hminOn : IsMinOn E {Z : Points d N | CollisionFree Z} X := isMinOn_iff.mpr hmin.2
  exact ⟨hdiff, (hminOn.isLocalMin (isOpen_collisionFree.mem_nhds hmin.1)).fderiv_eq_zero⟩

theorem congruent_of_glued_below {E : Points d N → ℝ} {Y X : Points d N}
    {R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y)
    (hinv : SymmetryInvariant E) (hE : E X ≤ E Y)
    (hglue : ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R) :
    congruent X Y := by
  obtain ⟨Z, hXZ, hs, hr⟩ := hglue
  have hZY : Z = Y := by
    by_contra hne
    have hp : 0 < frobNorm (Z - Y) := by
      rw [frobNorm_eq_norm]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hstrict := sliced_hessian_strict_minimum hK cert hstat hs hp hr
    rw [add_comm Y, sub_add_cancel, ← hinv X Z hXZ] at hstrict
    exact (not_lt_of_ge hE) hstrict
  exact hZY ▸ hXZ

/-- Completeness and gluing on the collision-free sublevel set establish attainment and uniqueness. -/
theorem global_optimality_and_uniqueness_assembly {E : Points d N → ℝ} {Y : Points d N}
    {U R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y) (hYfree : CollisionFree Y)
    (hinv : SymmetryInvariant E) (hU : E Y ≤ U)
    (weakGraph : Points d N → WeakGraph N) (candidate : WeakGraph N) (excluded : Set (WeakGraph N))
    (hpartition : ∀ X, CollisionFree X → E X ≤ U → weakGraph X ∈ excluded ∨ weakGraph X = candidate)
    (hexclude : ∀ X, CollisionFree X → E X ≤ U → weakGraph X ∈ excluded → U < E X)
    (hglue : ∀ X, CollisionFree X → E X ≤ U → weakGraph X = candidate →
      ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R) :
    GlobalMinimizer E Y ∧ ∀ X, GlobalMinimizer E X ↔ congruent X Y := by
  have hsame (X : Points d N) (hXfree : CollisionFree X) (hX : E X ≤ E Y) : congruent X Y := by
    have hsub := hX.trans hU
    have hgraph := (hpartition X hXfree hsub).resolve_left
      (fun hx => (not_lt_of_ge hsub) (hexclude X hXfree hsub hx))
    exact congruent_of_glued_below hK cert hstat hinv hX (hglue X hXfree hsub hgraph)
  have hmin : GlobalMinimizer E Y := by
    refine ⟨hYfree, fun X hXfree => ?_⟩
    by_contra! h
    exact h.ne (hinv X Y (hsame X hXfree h.le))
  exact ⟨hmin, fun X => ⟨fun hX => hsame X hX.1 (hX.2 Y hYfree),
    fun hXY => (congruent_globalMinimizer hinv hXY).mpr hmin⟩⟩

/-- When only stationary configurations are glued, an attainment proof supplies a minimizer. -/
theorem global_optimality_and_uniqueness_of_stationary_gluing
    {E : Points d N → ℝ} {Y : Points d N}
    {U R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y) (hYfree : CollisionFree Y)
    (hinv : SymmetryInvariant E) (hU : E Y ≤ U)
    (weakGraph : Points d N → WeakGraph N) (candidate : WeakGraph N) (excluded : Set (WeakGraph N))
    (hpartition : ∀ X, CollisionFree X → E X ≤ U → weakGraph X ∈ excluded ∨ weakGraph X = candidate)
    (hexclude : ∀ X, CollisionFree X → Stationary E X → E X ≤ U → weakGraph X ∈ excluded → False)
    (hattains : ∃ X, GlobalMinimizer E X)
    (hdiff : ∀ X, CollisionFree X → E X ≤ U → DifferentiableAt ℝ E X)
    (hglue : ∀ X, CollisionFree X → E X ≤ U → weakGraph X = candidate → Stationary E X →
      ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R) :
    GlobalMinimizer E Y ∧ ∀ X, GlobalMinimizer E X ↔ congruent X Y := by
  have hsame (X : Points d N) (hX : GlobalMinimizer E X) : congruent X Y := by
    have hXle := hX.2 Y hYfree
    have hsub := hXle.trans hU
    have hstatX := global_minimizer_stationary hX (hdiff X hX.1 hsub)
    have hgraph := (hpartition X hX.1 hsub).resolve_left (hexclude X hX.1 hstatX hsub)
    exact congruent_of_glued_below hK cert hstat hinv hXle (hglue X hX.1 hsub hgraph hstatX)
  obtain ⟨X₀, hX₀⟩ := hattains
  have hmin := (congruent_globalMinimizer hinv (hsame X₀ hX₀)).mp hX₀
  exact ⟨hmin, fun X => ⟨hsame X, fun hXY => (congruent_globalMinimizer hinv hXY).mpr hmin⟩⟩

end

end GeneralRigidityUniqueness
