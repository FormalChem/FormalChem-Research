module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.GeneralSoundnessKernel

@[expose] public section




set_option synthInstance.maxSize 100000

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Orthogonal alignment, rigorous Hessian bounds, and energy minimizer assembly. -/

open scoped BigOperators
open Matrix Set MeasureTheory
open GeneralSoundnessKernel (sqDist unorderedPairs Edge CollisionFree)

namespace GeneralRigidityUniqueness

noncomputable section

variable {d N K m : ℕ}


abbrev Points (d N : ℕ) := Matrix (Fin N) (Fin d) ℝ

abbrev OrthogonalMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace (A : Matrix ι κ ℝ) : frobSq A = trace (Aᵀ * A) := by
  simp only [frobSq, trace, diag, Matrix.mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_transpose (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_smul (a : ℝ) (A : Matrix ι κ ℝ) : frobSq (a • A) = a ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_projector_left_contraction [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : Pᵀ = P) (hi : P * P = P) (A : Matrix ι κ ℝ) :
    frobSq (P * A) ≤ frobSq A := by
  have hQ : (1 - P)ᵀ = 1 - P := by simp [hP]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have heq : frobSq (P * A) + frobSq ((1 - P) * A) = frobSq A := by
    simp only [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace, transpose_mul, hP, hQ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P A, hi, ← Matrix.mul_assoc (1 - P) (1 - P) A, hQi,
      ← trace_add, ← Matrix.mul_add, ← Matrix.add_mul]
    simp
  linarith only [heq, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_nonneg ((1 - P) * A)]

theorem projector_frobenius_contraction [DecidableEq ι] (P A : Matrix ι ι ℝ)
    (hP : Pᵀ = P) (hi : P * P = P) :
    frobSq (P * A * P) ≤ frobSq A := by
  calc
    _ = frobSq (P * (P * A)ᵀ) := by rw [← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_transpose ((P * A) * P), transpose_mul, hP]
    _ ≤ frobSq (P * A)ᵀ := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_projector_left_contraction P hP hi _
    _ = frobSq (P * A) := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_transpose _
    _ ≤ _ := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_projector_left_contraction P hP hi _

def centered (X : Points d N) : Prop := ∀ a, ∑ i, X i a = 0

def squaredDistances (X : Points d N) : Matrix (Fin N) (Fin N) ℝ := sqDist X

def gram (X : Points d N) : Matrix (Fin N) (Fin N) ℝ := X * Xᵀ

def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of (fun _ _ => (N : ℝ)⁻¹)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_transpose (N : ℕ) : (centering N)ᵀ = centering N := by
  ext i j
  simp [centering, Matrix.one_apply, eq_comm]

omit [Fintype κ] in
theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_mul (A : Matrix (Fin N) κ ℝ) (i : Fin N) (a : κ) :
    (centering N * A) i a = A i a - (N : ℝ)⁻¹ * ∑ j, A j a := by
  rw [centering, Matrix.sub_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, Finset.mul_sum]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_idempotent (N : ℕ) : centering N * centering N = centering N := by
  ext i j
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_mul]
  simp [centering, Matrix.one_apply, Finset.sum_sub_distrib, hN]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_gram (X : Points d N) (hc : centered X) :
    centering N * gram X * centering N = gram X := by
  have hleft : centering N * X = X := by
    ext i a
    simp [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_mul, hc a]
  have hright : (X : Matrix (Fin N) (Fin d) ℝ)ᵀ * centering N = Xᵀ := by
    simpa only [transpose_mul, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_transpose] using congrArg Matrix.transpose hleft
  rw [gram, ← Matrix.mul_assoc _ X Xᵀ, hleft, Matrix.mul_assoc, hright]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dist_expansion (X : Points d N) :
    squaredDistances X = Matrix.of (fun i j => (∑ a : Fin d, X i a ^ 2) +
        ∑ a : Fin d, X j a ^ 2) - (2 : ℝ) • gram X := by
  ext i j
  simp only [squaredDistances, sqDist, Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul, gram,
    Matrix.mul_apply, transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_annihilates_norms (u : Fin N → ℝ) :
    centering N * Matrix.of (fun i j => u i + u j) * centering N = 0 := by
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun _ j => u j)
  have hL : centering N * L = 0 := by
    ext i a
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
    rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_mul]
    simp [L, nsmul_eq_mul, hN]
  have hLt : Lᵀ * centering N = 0 := by
    simpa only [transpose_mul, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_transpose, transpose_zero] using
      congrArg Matrix.transpose hL
  have heq : Matrix.of (fun i j => u i + u j) = Lᵀ + L := rfl
  rw [heq, Matrix.mul_add, Matrix.add_mul, hL, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc, hLt, Matrix.mul_zero]

theorem gram_from_squared_distances (X : Points d N) (hc : centered X) :
    gram X = (-(1 / 2 : ℝ)) • (centering N * squaredDistances X * centering N) := by
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dist_expansion, Matrix.mul_sub, Matrix.sub_mul, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_annihilates_norms,
    Matrix.mul_smul, Matrix.smul_mul, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_gram X hc, zero_sub, smul_neg, smul_smul]
  norm_num

def distanceError (X Y : Points d N) : ℝ :=
  ∑ p ∈ unorderedPairs N, (sqDist X p.1 p.2 - sqDist Y p.1 p.2) ^ 2

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sqDist_symm (X : Points d N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sum_symmetric_over_pairs (q : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, q i j = q j i) (hdiag : ∀ i, q i i = 0) :
    (∑ i, ∑ j, q i j) = 2 * ∑ p ∈ unorderedPairs N, q p.1 p.2 := by
  have hsplit (i : Fin N) : ∑ j, q i j =
      (∑ j, if i < j then q i j else 0) + ∑ j, if j < i then q j i else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h, hsym i j]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => if j < i then q j i else 0)]
  simp only [unorderedPairs, Finset.sum_filter, Fintype.sum_prod_type, two_mul]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dist_frob_eq_twice (X Y : Points d N) :
    frobSq (squaredDistances X - squaredDistances Y) = 2 * distanceError X Y := by
  exact _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sum_symmetric_over_pairs
    (fun i j => (sqDist X i j - sqDist Y i j) ^ 2)
    (fun i j => by rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sqDist_symm X i j, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sqDist_symm Y i j])
    (fun i => by simp [sqDist])

theorem gram_frob_le_half_dist_sq (X Y : Points d N) (hx : centered X) (hy : centered Y) :
    frobSq (gram X - gram Y) ≤ (1 / 4 : ℝ) *
      frobSq (squaredDistances X - squaredDistances Y) ∧
    (1 / 4 : ℝ) * frobSq (squaredDistances X - squaredDistances Y) =
      (1 / 2 : ℝ) * distanceError X Y := by
  constructor
  · rw [gram_from_squared_distances X hx, gram_from_squared_distances Y hy, ← smul_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_smul]
    convert mul_le_mul_of_nonneg_left
      (projector_frobenius_contraction (centering N) (squaredDistances X - squaredDistances Y)
        (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_transpose N) (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centering_idempotent N)) (by norm_num : (0 : ℝ) ≤ 1 / 4) using 1
    norm_num
  · rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dist_frob_eq_twice]
    ring

def midpoint (X Y : Points d N) : Points d N := (1 / 2 : ℝ) • (X + Y)

theorem gram_diff_eq_sym_product (X Y : Points d N) :
    gram X - gram Y = midpoint X Y * (X - Y)ᵀ + (X - Y) * (midpoint X Y)ᵀ := by
  ext i j
  simp only [gram, midpoint, Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

def quadratic (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (A *ᵥ v)

def gramLower (a : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ v, a * (v ⬝ᵥ v) ≤ quadratic A v

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    quadratic (Aᵀ * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [quadratic, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (A - B) v = quadratic A v - quadratic B v := by
  simp only [quadratic, sub_mulVec, dotProduct_sub]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_add (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (A + B) v = quadratic A v + quadratic B v := by
  simp only [quadratic, add_mulVec, dotProduct_add]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_smul (a : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (a • A) v = a * quadratic A v := by
  simp only [quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_sq_le (v w : ι → ℝ) :
    (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_trace_gram_product (M D : Matrix ι κ ℝ) :
    trace ((Mᵀ * M) * (Dᵀ * D)) = frobSq (M * Dᵀ) := by
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace, transpose_mul, transpose_transpose]
  calc
    _ = trace (D * ((Mᵀ * M) * Dᵀ)) := by
      rw [trace_mul_comm D]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sym_product_frob_identity [DecidableEq κ] (M D : Matrix ι κ ℝ)
    (hs : (Mᵀ * D)ᵀ = Mᵀ * D) :
    frobSq (M * Dᵀ + D * Mᵀ) =
      2 * trace ((Mᵀ * M) * (Dᵀ * D)) + 2 * trace ((Mᵀ * D) ^ 2) := by
  let Z := M * Dᵀ
  have hz : Zᵀ = D * Mᵀ := by simp [Z, transpose_mul]
  have hcross : trace (Z * Z) = trace ((Mᵀ * D) ^ 2) := by
    have hs' : Dᵀ * M = Mᵀ * D := by simpa only [transpose_mul, transpose_transpose] using hs
    rw [show Z * Z = M * ((Dᵀ * M) * Dᵀ) by simp only [Z, Matrix.mul_assoc],
      trace_mul_comm M, Matrix.mul_assoc (Dᵀ * M) Dᵀ M, hs', pow_two]
  have hzsq : trace (Zᵀ * Z) = trace ((Mᵀ * M) * (Dᵀ * D)) :=
    (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace Z).symm.trans (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_trace_gram_product M D).symm
  rw [← hz]
  change frobSq (Z + Zᵀ) = _
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace, transpose_add, transpose_transpose, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add]
  simp only [trace_add, hzsq, trace_mul_comm Z Zᵀ, trace_transpose_mul, hcross]
  ring

theorem sym_product_frobenius_lower [DecidableEq κ] (M D : Matrix ι κ ℝ) {μ : ℝ}
    (hs : (Mᵀ * D)ᵀ = Mᵀ * D) (hM : gramLower μ (Mᵀ * M)) :
    frobSq (M * Dᵀ + D * Mᵀ) =
      2 * trace ((Mᵀ * M) * (Dᵀ * D)) + 2 * trace ((Mᵀ * D) ^ 2) ∧
    2 * μ * frobSq D ≤ frobSq (M * Dᵀ + D * Mᵀ) := by
  have hid := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_sym_product_frob_identity M D hs
  refine ⟨hid, ?_⟩
  have hsq : 0 ≤ trace ((Mᵀ * D) ^ 2) := by
    simpa only [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace, hs, pow_two] using _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_nonneg (Mᵀ * D)
  have hbound : μ * frobSq D ≤ frobSq (M * Dᵀ) := by
    rw [← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_transpose (M * Dᵀ), transpose_mul, transpose_transpose, frobSq, frobSq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hM (D i)
    rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram] at hi
    simpa only [dotProduct, pow_two, mulVec, Matrix.mul_apply, transpose_apply, mul_comm] using hi
  rw [hid, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_trace_gram_product]
  linarith only [hsq, hbound]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_midpoint_cross_symmetric (X Y : Points d N)
    (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    ((midpoint X Y)ᵀ * (X - Y))ᵀ = (midpoint X Y)ᵀ * (X - Y) := by
  have hxy : Yᵀ * X = Xᵀ * Y := by simpa only [transpose_mul, transpose_transpose] using hs
  simp only [midpoint, transpose_mul, transpose_smul, transpose_sub, transpose_add,
    transpose_transpose, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, hxy]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_midpoint_gram (X Y : Points d N) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    (midpoint X Y)ᵀ * midpoint X Y =
      (1 / 4 : ℝ) • ((Xᵀ * X + Yᵀ * Y) + (Xᵀ * Y + Xᵀ * Y)) := by
  have hxy : Yᵀ * X = Xᵀ * Y := by simpa only [transpose_mul, transpose_transpose] using hs
  have hcoef : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [midpoint, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoef]
  congr 1
  simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, hxy]
  abel

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_midpoint_lower (X Y : Points d N) {lam ε : ℝ}
    (he : 0 ≤ ε) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y)
    (hx : gramLower (lam - ε) (Xᵀ * X)) (hy : gramLower lam (Yᵀ * Y))
    (hc : gramLower (lam - ε) (Xᵀ * Y)) :
    gramLower (lam - ε) ((midpoint X Y)ᵀ * midpoint X Y) := by
  intro v
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_midpoint_gram X Y hs, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_smul, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_add, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_add, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_add]
  linarith only [hx v, hy v, hc v, mul_nonneg he (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg v)]

def frobNorm (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (frobSq A)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobNorm_sq (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_nonneg A)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_bound (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    |quadratic A v| ≤ frobNorm A * (v ⬝ᵥ v) := by
  have hq : quadratic A v = ∑ p : ι × ι, A p.1 p.2 * (v p.1 * v p.2) := by
    simp only [quadratic, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => A p.1 p.2) (fun p => v p.1 * v p.2)
  have hv : (∑ p : ι × ι, (v p.1 * v p.2) ^ 2) = (v ⬝ᵥ v) ^ 2 := by
    simp only [Fintype.sum_prod_type, pow_two, dotProduct, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ha : (∑ p : ι × ι, A p.1 p.2 ^ 2) = frobSq A := Fintype.sum_prod_type _
  rw [← hq, ha, hv, ← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobNorm_sq A, ← mul_pow] at hcs
  have hn : 0 ≤ frobNorm A * (v ⬝ᵥ v) := mul_nonneg (Real.sqrt_nonneg _) (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg v)
  simpa only [abs_of_nonneg hn] using (sq_le_sq.mp hcs)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_cross_gram_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε) :
    ∀ v, (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) ≤
      ((Xᵀ * Y) *ᵥ v) ⬝ᵥ ((Xᵀ * Y) *ᵥ v) := by
  intro v
  let u := Y *ᵥ v
  have hub := neg_abs_le (quadratic (gram X - gram Y) u)
  have he := mul_le_mul_of_nonneg_right hε (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg u)
  have hb := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_bound (gram X - gram Y) u
  -- Rayleigh on the image of Y: use Cauchy–Schwarz on v and YᵀYv.
  have hd : v ⬝ᵥ (Yᵀ *ᵥ u) = u ⬝ᵥ u := by
    simp only [dotProduct_mulVec, vecMul_transpose, u]
  have hl := hY v
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram] at hl
  change lam * (v ⬝ᵥ v) ≤ u ⬝ᵥ u at hl
  have hcs := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_sq_le v (Yᵀ *ᵥ u)
  rw [hd] at hcs
  have hgram : lam * (u ⬝ᵥ u) ≤ (Yᵀ *ᵥ u) ⬝ᵥ (Yᵀ *ᵥ u) := by
    by_cases hz : v = 0
    · simp [hz, u]
    · have hv : 0 < v ⬝ᵥ v :=
        lt_of_le_of_ne (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
      apply le_of_mul_le_mul_right _ hv
      calc
        _ ≤ (u ⬝ᵥ u) ^ 2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hl (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg u)]
        _ ≤ _ := by simpa only [mul_comm ((Yᵀ *ᵥ u) ⬝ᵥ (Yᵀ *ᵥ u))] using hcs
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_sub] at hub hb
  have hg (A : Points d N) : quadratic (gram A) u = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
    simpa only [gram, transpose_transpose] using _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram Aᵀ u
  rw [hg X, hg Y] at hub hb
  rw [← Matrix.mulVec_mulVec]
  change (lam - ε) * (u ⬝ᵥ u) ≤ (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u)
  nlinarith only [hub, hb, he, hgram]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_cross_mulVec_injective (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) : Function.Injective (Xᵀ * Y).mulVec := by
  have hlampos : 0 < lam := (Real.sqrt_nonneg _).trans hε |>.trans_lt hlam
  intro v w h
  have hz : (Xᵀ * Y) *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
  have hb := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_cross_gram_lower X Y hY hε (v - w)
  rw [hz, zero_dotProduct] at hb
  have h0 : (Y *ᵥ (v - w)) ⬝ᵥ (Y *ᵥ (v - w)) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr hlam)) (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg _)
  have hv := hY (v - w)
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram, h0] at hv
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hv hlampos) (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg _)))

theorem procrustes_configuration_gram_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) : gramLower (lam - ε) (Xᵀ * X) := by
  intro w
  have hu := mulVec_injective_iff_isUnit.mp (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_cross_mulVec_injective X Y hY hε hlam)
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu w
  let z := (Xᵀ * Y) *ᵥ v
  change (lam - ε) * (z ⬝ᵥ z) ≤ quadratic (Xᵀ * X) z
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram]
  have hz : (X *ᵥ z) ⬝ᵥ (Y *ᵥ v) = z ⬝ᵥ z := by
    rw [dotProduct_comm, dotProduct_mulVec, ← X.transpose_transpose, vecMul_transpose, Matrix.mulVec_mulVec]
  have hcs := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_sq_le (X *ᵥ z) (Y *ᵥ v)
  rw [hz] at hcs
  have hb := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_cross_gram_lower X Y hY hε v
  change (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) ≤ z ⬝ᵥ z at hb
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hp : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg z) (Ne.symm (mt dotProduct_self_eq_zero.mp hz0))
    apply le_of_mul_le_mul_right _ hp
    have hl := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hlam.le)
    have hr := mul_le_mul_of_nonneg_right hb (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg (X *ᵥ z))
    nlinarith only [hl, hr]

theorem procrustes_cross_gram_square_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    (Xᵀ * Y) ^ 2 = Yᵀ * gram X * Y ∧ gramLower (lam * (lam - ε)) ((Xᵀ * Y) ^ 2) := by
  let C := Xᵀ * Y
  have ht : Cᵀ = Yᵀ * X := by simp only [C, transpose_mul, transpose_transpose]
  change C ^ 2 = _ ∧ _
  constructor
  · calc
      C ^ 2 = Cᵀ * C := by rw [pow_two, hs]
      _ = Yᵀ * gram X * Y := by simp only [ht, C, gram, Matrix.mul_assoc]
  · intro v
    have hy := hY v
    rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram] at hy
    rw [pow_two, show C * C = Cᵀ * C by rw [hs], _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_quadratic_gram]
    calc
      _ ≤ (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hlam.le)]
      _ ≤ _ := _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_cross_gram_lower X Y hY hε v

section MatrixOrder

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_lower_iff_smul_one_le [DecidableEq ι] {a : ℝ} {A : Matrix ι ι ℝ}
    (hA : Aᵀ = A) : gramLower a A ↔ a • (1 : Matrix ι ι ℝ) ≤ A := by
  have hsym : (A - a • (1 : Matrix ι ι ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
      transpose_smul, hA]
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  simp only [hsym, true_and, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, gramLower, quadratic]

theorem procrustes_cross_gram_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hc : (Xᵀ * Y).PosSemidef) :
    gramLower (Real.sqrt (lam * (lam - ε))) (Xᵀ * Y) := by
  let C := Xᵀ * Y
  have hs : Cᵀ = C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  have hlampos : 0 < lam := (Real.sqrt_nonneg _).trans hε |>.trans_lt hlam
  have ha : 0 ≤ lam * (lam - ε) := mul_nonneg hlampos.le (sub_nonneg.mpr hlam.le)
  have hsq : gramLower (lam * (lam - ε)) (C * C) := by
    simpa only [C, pow_two] using (procrustes_cross_gram_square_lower X Y hY hε hlam hs).2
  let a := Real.sqrt (lam * (lam - ε))
  let hHerm := hc.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := hHerm.eigenvectorUnitary
  have hEig (i : Fin d) : a ≤ hHerm.eigenvalues i := by
    let v : Fin d → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hv : v ≠ 0 := (WithLp.ofLp_eq_zero (p := 2)).not.mpr
      (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
    have hp : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
    have hev : C *ᵥ v = hHerm.eigenvalues i • v := hHerm.mulVec_eigenvectorBasis i
    have hq := hsq v
    rw [quadratic, ← Matrix.mulVec_mulVec, hev, mulVec_smul, hev, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hq
    have hpow : lam * (lam - ε) ≤ (hHerm.eigenvalues i) ^ 2 := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [hq]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (hc.eigenvalues_nonneg i)).mp
      (by simpa only [a, Real.sq_sqrt ha] using hpow)
  have hUU : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hSpectral : C = U * diagonal hHerm.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hHerm.spectral_theorem
  apply (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_lower_iff_smul_one_le hs).mpr
  rw [Matrix.le_iff]
  have hdiag : diagonal (fun i => hHerm.eigenvalues i - a) =
      diagonal hHerm.eigenvalues - a • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hpos : (diagonal (fun i => hHerm.eigenvalues i - a)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hEig i)
  have hcong := hpos.mul_mul_conjTranspose_same U
  rw [conjTranspose_eq_transpose_of_trivial, hdiag, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, ← hSpectral] at hcong
  exact hcong

theorem procrustes_midpoint_gram_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hc : (Xᵀ * Y).PosSemidef) :
    gramLower (lam - ε) ((midpoint X Y)ᵀ * midpoint X Y) := by
  have he : 0 ≤ ε := (Real.sqrt_nonneg _).trans hε
  have hs : (Xᵀ * Y)ᵀ = Xᵀ * Y := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  apply _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_midpoint_lower X Y he hs (procrustes_configuration_gram_lower X Y hY hε hlam) hY
  intro v
  refine (mul_le_mul_of_nonneg_right ?_ (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg v)).trans
    (procrustes_cross_gram_lower X Y hY hε hlam hc v)
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_nonneg he (sub_nonneg.mpr hlam.le)]

end MatrixOrder

theorem procrustes_displacement_bound (X Y : Points d N) {lam ε R : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) (hc : (Xᵀ * Y).PosSemidef) :
    2 * (lam - ε) * frobSq (X - Y) ≤ frobSq (gram X - gram Y) ∧
    frobSq (gram X - gram Y) ≤ ε ^ 2 ∧
    (0 ≤ R → ε ^ 2 ≤ 2 * R ^ 2 * (lam - ε) → frobNorm (X - Y) ≤ R) := by
  have hs : (Xᵀ * Y)ᵀ = Xᵀ * Y := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  have hlow := (sym_product_frobenius_lower (midpoint X Y) (X - Y)
    (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_midpoint_cross_symmetric X Y hs) (procrustes_midpoint_gram_lower X Y hY hε hlam hc)).2
  rw [← gram_diff_eq_sym_product] at hlow
  have hu : frobSq (gram X - gram Y) ≤ ε ^ 2 := by
    rw [← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobNorm_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hε 2
  refine ⟨hlow, hu, fun hR hrad => ?_⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hR, le_of_mul_le_mul_left ?_ (show 0 < 2 * (lam - ε) by positivity)⟩
  calc
    _ ≤ frobSq (gram X - gram Y) := hlow
    _ ≤ ε ^ 2 := hu
    _ ≤ 2 * R ^ 2 * (lam - ε) := hrad
    _ = _ := by ring

def rigidSlice (Y D : Points d N) : Prop :=
  centered D ∧ (Dᵀ * Y)ᵀ = Dᵀ * Y

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_gram_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q * Qᵀ = 1) :
    gram (X * Q) = gram X := by
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, gram]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_squaredDistances_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) : squaredDistances (X * Q) = squaredDistances X := by
  have hrow (Z : Points d N) (i : Fin N) : gram Z i i = ∑ a : Fin d, Z i a ^ 2 := by
    simp only [gram, Matrix.mul_apply, transpose_apply, pow_two]
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dist_expansion, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dist_expansion]
  simp_rw [← hrow, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_gram_rotate X Q hQ]

def relabel (σ : Equiv.Perm (Fin N)) (X : Points d N) : Points d N := Matrix.of fun i => X (σ i)

def translate (b : Fin d → ℝ) (X : Points d N) : Points d N := Matrix.of fun i a => X i a + b a

def centerShift (X : Points d N) (a : Fin d) : ℝ := -(N : ℝ)⁻¹ * ∑ i, X i a

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centered_translate (X : Points d N) : centered (translate (centerShift X) X) := by
  intro a
  by_cases hn : N = 0
  · subst N
    simp
  · have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [translate, Matrix.of_apply, centerShift, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn']
    ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centered_rotate (X : Points d N) (Q : Matrix (Fin d) (Fin d) ℝ)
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

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_symmetric_of_trace_maximum (C : OrthogonalMatrix d)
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

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_posSemidef_of_trace_maximum (C : OrthogonalMatrix d)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, trace (R * C) ≤ trace C) :
    C.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_symmetric_of_trace_maximum C hmax, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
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
  apply _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_posSemidef_of_trace_maximum
  intro R hR
  have hRt : Rᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr
    simpa only [transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hR
  simpa only [procrustesScore, transpose_mul, transpose_transpose, Matrix.mul_assoc] using
    hmax (Q * Rᵀ) ((Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hQ hRt)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_procrustes_objective (X Y : Points d N) (Q : OrthogonalMatrix d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    frobSq (X * Q - Y) = frobSq X + frobSq Y - 2 * procrustesScore X Y Q := by
  have hnorm : frobSq (X * Q) = frobSq X := by
    rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace, transpose_mul, Matrix.mul_assoc, trace_mul_comm Qᵀ,
      ← Matrix.mul_assoc Xᵀ X Q, Matrix.mul_assoc (Xᵀ * X),
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ, Matrix.mul_one, ← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace]
  have htrace : trace (Yᵀ * (X * Q)) = procrustesScore X Y Q := by
    rw [← trace_transpose (Yᵀ * (X * Q)), transpose_mul, transpose_transpose,
      transpose_mul, Matrix.mul_assoc, procrustesScore]
  have hxy : trace ((X * Q)ᵀ * Y) = procrustesScore X Y Q := by
    simp only [procrustesScore, transpose_mul, Matrix.mul_assoc]
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace (X * Q - Y), transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, ← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace, ← _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_frobSq_eq_trace,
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
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_centered_rotate X Q hx a, hy a, sub_self]
    · simp only [transpose_sub, Matrix.sub_mul, hs, transpose_mul Yᵀ Y, transpose_transpose]
  · intro R hR
    rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_procrustes_objective X Y Q hQ, _ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_procrustes_objective X Y R hR]
    linarith only [hmax R hR]

theorem procrustes_gram_bound (X Y : Points d N) (Q : OrthogonalMatrix d)
    {lam Dmax ε : ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hmax : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, procrustesScore X Y R ≤ procrustesScore X Y Q)
    (hY : gramLower lam (Yᵀ * Y)) (hD : frobNorm (gram X - gram Y) ≤ Dmax)
    (hgap : Dmax < lam) (hε : 0 ≤ ε) (hrad : Dmax ^ 2 ≤ 2 * ε ^ 2 * (lam - Dmax)) :
    frobNorm (X * Q - Y) ≤ ε := by
  have hGram : frobNorm (gram (X * Q) - gram Y) ≤ Dmax := by
    rwa [_ljp_Conjectures_MorseAnd2DLJ_GeneralRigidityUniqueness_gram_rotate X Q ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ)]
  exact (procrustes_displacement_bound (X * Q) Y hY hGram hgap
    (procrustes_cross_posSemidef X Y Q hQ hmax)).2.2 hε hrad

end
end GeneralRigidityUniqueness
