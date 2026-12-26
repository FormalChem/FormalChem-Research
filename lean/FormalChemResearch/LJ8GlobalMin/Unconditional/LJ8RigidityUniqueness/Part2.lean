module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8SoundnessKernel
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8RigidityUniqueness.Part1

@[expose] public section
set_option warningAsError false

set_option autoImplicit false
open scoped BigOperators
open Matrix Set MeasureTheory
open LJ8SoundnessKernel
namespace LJ8RigidityUniqueness
noncomputable section
variable {N K : ℕ}
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
omit [Fintype κ] in
theorem frobNorm_of_gram_bounds (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hx : centered X) (hy : centered Y) (hG : frobSq (gram X - gramRef ref) ≤ gramMax)
    (hY : referenceError Y ref ≤ referenceErrorSq) :
    frobNorm (gram X - gram Y) ≤ epsilonMax := by
  have hR : frobSq (gramRef ref - gram Y) ≤ referenceErrorSq / 2 := by
    have heq : frobSq (gramRef ref - gram Y) = frobSq (gram Y - gramRef ref) := by
      simp only [frobSq, Matrix.sub_apply, sub_sq_comm (gramRef ref _ _) (gram Y _ _)]
    rw [heq]
    linarith only [gram_ref_frob_le Y ref hy, hY]
  rw [gram_from_squared_distances X hx] at hG ⊢
  calc
    _ = frobNorm ((_ - gramRef ref) + (gramRef ref - gram Y)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := frobNorm_triangle _ _
    _ ≤ Real.sqrt gramMax + Real.sqrt (referenceErrorSq / 2) :=
      add_le_add (Real.sqrt_le_sqrt hG) (Real.sqrt_le_sqrt hR)
    _ ≤ _ := certificate_gram_error_margin
theorem distanceError_eq_reference (X Y : Points N) :
    distanceError X Y = referenceError X (distVector Y) := by
  classical
  unfold distanceError referenceError
  apply Finset.sum_subtype
  intro p
  simp [unorderedPairs]
theorem distance_error_triangle (X Y : Points N) (ref : Edge N → ℝ) :
    Real.sqrt (distanceError X Y) ≤
      Real.sqrt (referenceError X ref) + Real.sqrt (referenceError Y ref) := by
  let x : EuclideanSpace ℝ (Edge N) := WithLp.toLp 2 (distVector X)
  let y : EuclideanSpace ℝ (Edge N) := WithLp.toLp 2 (distVector Y)
  let r : EuclideanSpace ℝ (Edge N) := WithLp.toLp 2 ref
  have hn (a b : EuclideanSpace ℝ (Edge N)) :
      ‖a - b‖ = Real.sqrt (∑ e, (a e - b e) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [distanceError_eq_reference]
  simpa only [dist_eq_norm, hn, referenceError, x, y, r, WithLp.ofLp_toLp]
    using (dist_triangle x r y).trans_eq (congrArg (dist x r + ·) (dist_comm r y))
theorem frobNorm_of_reference_bounds (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hx : centered X) (hy : centered Y) (hX : referenceError X ref ≤ distanceMax)
    (hY : referenceError Y ref ≤ referenceErrorSq) :
    frobNorm (gram X - gram Y) ≤ epsilonMax := by
  have hg := gram_frob_le_half_dist_sq X Y hx hy
  have hs := hg.1.trans_eq hg.2
  have hD := (distance_error_triangle X Y ref).trans
    (add_le_add (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY))
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hD.trans certificate_reference_error_margin) 2
  have hd0 : 0 ≤ distanceError X Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hd0, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at he
  apply (Real.sqrt_le_iff).mpr
  exact ⟨certificate_procrustes_constants.1.le, by linarith only [he, hs]⟩
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_orthogonal_procrustes (X Y : Points N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 ∧ ((X * Q)ᵀ * Y).PosSemidef := by
  let C := Xᵀ * Y
  let S := CFC.sqrt (Cᵀ * C)
  have hC : IsUnit C := mulVec_injective_iff_isUnit.mp (cross_mulVec_injective X Y hY hε hlam)
  have hCt : IsUnit Cᵀ := (isUnit_transpose (A := C)).mpr hC
  have hCtC : (Cᵀ * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hSt : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hSS : S * S = Cᵀ * C := CFC.sqrt_mul_sqrt_self _ hCtC.nonneg
  have hSd : IsUnit S.det := by
    have hdet := congrArg Matrix.det hSS
    rw [det_mul] at hdet
    exact isUnit_of_mul_isUnit_left (hdet ▸ (isUnit_iff_isUnit_det _).mp (hCt.mul hC))
  let Q := C * S⁻¹
  have hQt : Qᵀ = S⁻¹ * Cᵀ := by simp only [Q, transpose_mul, transpose_nonsing_inv, hSt]
  have hQc : Qᵀ * C = S := by
    rw [hQt, Matrix.mul_assoc, ← hSS, nonsing_inv_mul_cancel_left _ _ hSd]
  have hQ : Qᵀ * Q = 1 := by
    rw [show Qᵀ * Q = Qᵀ * (C * S⁻¹) from rfl, ← Matrix.mul_assoc, hQc, mul_nonsing_inv _ hSd]
  refine ⟨Q, mul_eq_one_comm.mp hQ, ?_⟩
  rwa [transpose_mul, Matrix.mul_assoc, hQc]
theorem gram_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q * Qᵀ = 1) :
    gram (X * Q) = gram X := by
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, gram]
theorem squaredDistances_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q * Qᵀ = 1) : squaredDistances (X * Q) = squaredDistances X := by
  have hrow (Z : Points N) (i : Fin N) : gram Z i i = ∑ a : Fin 3, Z i a ^ 2 := by
    simp only [gram, Matrix.mul_apply, transpose_apply, pow_two]
  rw [dist_expansion, dist_expansion]
  simp_rw [← hrow, gram_rotate X Q hQ]
def relabel (σ : Equiv.Perm (Fin N)) (X : Points N) : Points N := Matrix.of fun i => X (σ i)
def translate (b : Fin 3 → ℝ) (X : Points N) : Points N := Matrix.of fun i a => X i a + b a
def centerShift (X : Points N) (a : Fin 3) : ℝ := -(N : ℝ)⁻¹ * ∑ i, X i a
theorem centered_translate (X : Points N) : centered (translate (centerShift X) X) := by
  intro a
  by_cases hn : N = 0
  · subst N
    simp
  · have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [translate, Matrix.of_apply, centerShift, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn']
    ring
theorem centered_rotate (X : Points N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hc : centered X) : centered (X * Q) := by
  intro a
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, hc j, zero_mul]
theorem sqDist_translate (b : Fin 3 → ℝ) (X : Points N) (i j : Fin N) :
    sqDist (translate b X) i j = sqDist X i j := by
  change (∑ a : Fin 3, ((X i a + b a) - (X j a + b a)) ^ 2) = _
  simp only [sqDist, add_sub_add_right_eq_sub]
def gramReferenceError (X : Points N) (ref : Edge N → ℝ) : ℝ :=
  frobSq (gram (translate (centerShift X) X) - gramRef ref)
theorem gramReferenceError_eq_double_centering (X : Points N) (ref : Edge N → ℝ) :
    gramReferenceError X ref = frobSq ((-(1 / 2 : ℝ)) •
      (centering N * (squaredDistances X - refDistMatrix ref) * centering N)) := by
  have hd : squaredDistances (translate (centerShift X) X) = squaredDistances X := by
    ext i j
    exact sqDist_translate _ _ i j
  rw [gramReferenceError, gram_from_squared_distances _ (centered_translate X), hd, gramRef,
    ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
theorem energy_of_eq_distances {X Y : Points N} (h : ∀ i j, sqDist X i j = sqDist Y i j) :
    ljEnergy X = ljEnergy Y := by
  unfold ljEnergy
  apply Finset.sum_congr rfl
  intro p _
  rw [h]
theorem energy_relabel (σ : Equiv.Perm (Fin N)) (X : Points N) :
    ljEnergy (relabel σ X) = ljEnergy X := by
  classical
  let q (Z : Points N) (i j : Fin N) := ljPair (sqDist Z i j)
  have hdouble (Z : Points N) : ∑ i, ∑ j, q Z i j = 2 * ljEnergy Z :=
    sum_symmetric_over_pairs (q Z) (fun i j => by simp only [q, sqDist_symm Z i j])
      (fun i => by simp [q, sqDist, ljPair])
  have heq : ∑ i, ∑ j, q (relabel σ X) i j = ∑ i, ∑ j, q X i j := by
    change (∑ i, ∑ j, q X (σ i) (σ j)) = _
    simp_rw [Equiv.sum_comp σ]
    exact Equiv.sum_comp σ (fun i => ∑ j, q X i j)
  rw [hdouble, hdouble] at heq
  linarith only [heq]
def congruent (X Y : Points N) : Prop :=
  ∃ (σ : Equiv.Perm (Fin N)) (b : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ),
    Q * Qᵀ = 1 ∧ translate b (relabel σ X) * Q = Y
def separated (X : Points 8) : Prop :=
  ∀ i j, i ≠ j → (9013 / 10000 : ℝ) ^ 2 < sqDist X i j
def globalMinimizer (X : Points 8) : Prop :=
  CollisionFree X ∧ ∀ Z : Points 8, CollisionFree Z → ljEnergy X ≤ ljEnergy Z
theorem csAlignment (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hY : centered Y) (hgram : gramLower lambdaZero (Yᵀ * Y))
    (hRef : referenceError Y ref ≤ referenceErrorSq)
    (σ : Equiv.Perm (Fin 8)) (hleaf : referenceError (relabel σ X) ref ≤ distanceMax ∨
      gramReferenceError (relabel σ X) ref ≤ gramMax) :
    ∃ Z : Points 8, (∃ (b : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q * Qᵀ = 1 ∧ Z = translate b (relabel σ X) * Q) ∧
      ljEnergy Z = ljEnergy X ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ radiusMax := by
  let W := relabel σ X
  let T := translate (centerShift W) W
  have hT : centered T := centered_translate W
  have hf : frobNorm (gram T - gram Y) ≤ epsilonMax := by
    rcases hleaf with hD | hG
    · apply frobNorm_of_reference_bounds T Y ref hT hY _ hRef
      simpa only [referenceError, distVector, T, sqDist_translate] using hD
    · exact frobNorm_of_gram_bounds T Y ref hT hY hG hRef
  obtain ⟨Q, hQ, hC⟩ := exists_orthogonal_procrustes T Y hgram hf
    certificate_procrustes_constants.2.1
  let Z := T * Q
  have hZ : centered Z := centered_rotate T Q hT
  have hgf : frobNorm (gram Z - gram Y) ≤ epsilonMax := by
    simpa only [Z, gram_rotate T Q hQ] using hf
  have hsym : (Zᵀ * Y)ᵀ = Zᵀ * Y := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have he : ljEnergy Z = ljEnergy X := by
    calc
      _ = ljEnergy T := energy_of_eq_distances fun i j =>
        congrArg (fun A : Matrix (Fin 8) (Fin 8) ℝ => A i j) (squaredDistances_rotate T Q hQ)
      _ = ljEnergy W := energy_of_eq_distances (sqDist_translate _ _)
      _ = _ := energy_relabel σ X
  exact ⟨Z, ⟨centerShift W, Q, hQ, rfl⟩, he,
    procrustes_orthogonal_to_rigid_motions Z Y hZ hY hsym,
    (procrustes_displacement_bound Z Y hgram hgf certificate_procrustes_constants.2.1 hC).2.2
      certificate_procrustes_constants.2.2.1.le certificate_procrustes_constants.2.2.2⟩
/-- Edges of the canonical weak graph with mask 223711232 in lexicographic edge order. -/
def csWeakEdges : Finset (Fin 8 × Fin 8) :=
  {(1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 5), (4, 7), (5, 7), (6, 7)}
/-- Incident weak-edge bounds used to reduce the graph census. -/
def passesIncidentFilters (X : Points 8) : Prop :=
  ∀ S : Finset (Fin 8),
    let m := ((weakEdges X).filter fun p => p.1 ∈ S ∨ p.2 ∈ S).card
    (S.card = 1 → m ≤ 4) ∧ (S.card = 2 → m ≤ 7) ∧ (S.card = 3 → m ≤ 9)
/-- A leaf can bound the distance or centered Gram error in the reference labeling.
The local certificate refers to the exact centered critical point. -/
theorem lj8_global_uniqueness_assembly
    (X Y : Points 8) (ref : Edge 8 → ℝ)
    (hmin : globalMinimizer X) (hYfree : CollisionFree Y) (hYupper : ljEnergy Y ≤ energyUpper)
    (hY : centered Y) (hgram : gramLower lambdaZero (Yᵀ * Y))
    (hRef : referenceError Y ref ≤ referenceErrorSq)
    (hsep : ∀ W, globalMinimizer W → separated W)
    (hincident : ∀ W, globalMinimizer W → ljEnergy W ≤ energyUpper → passesIncidentFilters W)
    (hexclude : ∀ W, globalMinimizer W → separated W → (weakEdges W).card ≤ 10 →
      passesIncidentFilters W →
      (∀ σ : Equiv.Perm (Fin 8), weakEdges (relabel σ W) ≠ csWeakEdges) →
      energyUpper < ljEnergy W)
    (hleaves : ∀ W, globalMinimizer W → separated W → weakEdges W = csWeakEdges →
      energyUpper < ljEnergy W ∨
        ∃ τ : Equiv.Perm (Fin 8), weakEdges (relabel τ W) = csWeakEdges ∧
          (referenceError (relabel τ W) ref ≤ distanceMax ∨
           gramReferenceError (relabel τ W) ref ≤ gramMax))
    (cert : SlicedHessianCertificate ljEnergy Y radiusMax 32 κ) :
    ljEnergy X = ljEnergy Y ∧ congruent X Y := by
  have hle := hmin.2 Y hYfree
  have hsub := hle.trans hYupper
  have hs := hsep X hmin
  have hw := lj8_at_most_ten_weak_edges X hsub
  have hcs : ∃ σ : Equiv.Perm (Fin 8), weakEdges (relabel σ X) = csWeakEdges := by
    by_contra! hn
    exact (not_lt_of_ge hsub) (hexclude X hmin hs hw (hincident X hmin hsub) hn)
  obtain ⟨σ, hσ⟩ := hcs
  have hsr : separated (relabel σ X) := fun i j hij => hs (σ i) (σ j) (σ.injective.ne hij)
  have hrfree : CollisionFree (relabel σ X) :=
    fun i j hij => hmin.1 (σ i) (σ j) (σ.injective.ne hij)
  have hrmin : globalMinimizer (relabel σ X) := by
    refine ⟨hrfree, fun W hW => ?_⟩
    rw [energy_relabel]
    exact hmin.2 W hW
  obtain ⟨τ, _, hleaf⟩ := (hleaves _ hrmin hsr hσ).resolve_left
    (by simpa only [energy_relabel] using (not_lt_of_ge hsub))
  obtain ⟨Z, ⟨b, Q, hQ, hZ⟩, he, hsZ, hrad⟩ :=
    csAlignment X Y ref hY hgram hRef (τ.trans σ) hleaf
  have heq : Z = Y := by
    by_contra hn
    have hh := sliced_hessian_strict_minimum ljEnergy Y (by norm_num) cert
      (Z - Y) hsZ hrad (sub_ne_zero.mpr hn)
    rw [add_comm Y (Z - Y), sub_add_cancel, he] at hh
    exact (not_lt_of_ge hle) hh
  exact ⟨he.symm.trans (congrArg ljEnergy heq), ⟨τ.trans σ, b, Q, hQ, hZ.symm.trans heq⟩⟩
end
end LJ8RigidityUniqueness

