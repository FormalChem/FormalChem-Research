module

public import Mathlib
public import FormalChemResearch.Morse8GlobalMin.Full.KernelSoundness

@[expose] public section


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

theorem frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_eq_trace (A : Matrix ι κ ℝ) : frobSq A = trace (Aᵀ * A) := by
  simp only [frobSq, trace, diag, Matrix.mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

theorem frobSq_transpose (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

theorem frobSq_smul (a : ℝ) (A : Matrix ι κ ℝ) : frobSq (a • A) = a ^ 2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem projector_left_contraction [DecidableEq ι] (P : Matrix ι ι ℝ)
    (hP : Pᵀ = P) (hi : P * P = P) (A : Matrix ι κ ℝ) :
    frobSq (P * A) ≤ frobSq A := by
  have hQ : (1 - P)ᵀ = 1 - P := by simp [hP]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have heq : frobSq (P * A) + frobSq ((1 - P) * A) = frobSq A := by
    simp only [frobSq_eq_trace, transpose_mul, hP, hQ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P A, hi, ← Matrix.mul_assoc (1 - P) (1 - P) A, hQi,
      ← trace_add, ← Matrix.mul_add, ← Matrix.add_mul]
    simp
  linarith only [heq, frobSq_nonneg ((1 - P) * A)]

theorem projector_frobenius_contraction [DecidableEq ι] (P A : Matrix ι ι ℝ)
    (hP : Pᵀ = P) (hi : P * P = P) :
    frobSq (P * A * P) ≤ frobSq A := by
  calc
    _ = frobSq (P * (P * A)ᵀ) := by rw [← frobSq_transpose ((P * A) * P), transpose_mul, hP]
    _ ≤ frobSq (P * A)ᵀ := projector_left_contraction P hP hi _
    _ = frobSq (P * A) := frobSq_transpose _
    _ ≤ _ := projector_left_contraction P hP hi _

def centered (X : Points d N) : Prop := ∀ a, ∑ i, X i a = 0

def squaredDistances (X : Points d N) : Matrix (Fin N) (Fin N) ℝ := sqDist X

def gram (X : Points d N) : Matrix (Fin N) (Fin N) ℝ := X * Xᵀ

def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of (fun _ _ => (N : ℝ)⁻¹)

theorem centering_transpose (N : ℕ) : (centering N)ᵀ = centering N := by
  ext i j
  simp [centering, Matrix.one_apply, eq_comm]

omit [Fintype κ] in
theorem centering_mul (A : Matrix (Fin N) κ ℝ) (i : Fin N) (a : κ) :
    (centering N * A) i a = A i a - (N : ℝ)⁻¹ * ∑ j, A j a := by
  rw [centering, Matrix.sub_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, Finset.mul_sum]

theorem centering_idempotent (N : ℕ) : centering N * centering N = centering N := by
  ext i j
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  rw [centering_mul]
  simp [centering, Matrix.one_apply, Finset.sum_sub_distrib, hN]

theorem centering_gram (X : Points d N) (hc : centered X) :
    centering N * gram X * centering N = gram X := by
  have hleft : centering N * X = X := by
    ext i a
    simp [centering_mul, hc a]
  have hright : (X : Matrix (Fin N) (Fin d) ℝ)ᵀ * centering N = Xᵀ := by
    simpa only [transpose_mul, centering_transpose] using congrArg Matrix.transpose hleft
  rw [gram, ← Matrix.mul_assoc _ X Xᵀ, hleft, Matrix.mul_assoc, hright]

theorem dist_expansion (X : Points d N) :
    squaredDistances X = Matrix.of (fun i j => (∑ a : Fin d, X i a ^ 2) +
        ∑ a : Fin d, X j a ^ 2) - (2 : ℝ) • gram X := by
  ext i j
  simp only [squaredDistances, sqDist, Matrix.sub_apply, of_apply, Matrix.smul_apply, smul_eq_mul, gram,
    Matrix.mul_apply, transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem centering_annihilates_norms (u : Fin N → ℝ) :
    centering N * Matrix.of (fun i j => u i + u j) * centering N = 0 := by
  let L : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun _ j => u j)
  have hL : centering N * L = 0 := by
    ext i a
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
    rw [centering_mul]
    simp [L, nsmul_eq_mul, hN]
  have hLt : Lᵀ * centering N = 0 := by
    simpa only [transpose_mul, centering_transpose, transpose_zero] using
      congrArg Matrix.transpose hL
  have heq : Matrix.of (fun i j => u i + u j) = Lᵀ + L := rfl
  rw [heq, Matrix.mul_add, Matrix.add_mul, hL, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc, hLt, Matrix.mul_zero]

theorem gram_from_squared_distances (X : Points d N) (hc : centered X) :
    gram X = (-(1 / 2 : ℝ)) • (centering N * squaredDistances X * centering N) := by
  rw [dist_expansion, Matrix.mul_sub, Matrix.sub_mul, centering_annihilates_norms,
    Matrix.mul_smul, Matrix.smul_mul, centering_gram X hc, zero_sub, smul_neg, smul_smul]
  norm_num

def distanceError (X Y : Points d N) : ℝ :=
  ∑ p ∈ unorderedPairs N, (sqDist X p.1 p.2 - sqDist Y p.1 p.2) ^ 2

theorem sqDist_symm (X : Points d N) (i j : Fin N) : sqDist X i j = sqDist X j i := by
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem sum_symmetric_over_pairs (q : Fin N → Fin N → ℝ)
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

theorem dist_frob_eq_twice (X Y : Points d N) :
    frobSq (squaredDistances X - squaredDistances Y) = 2 * distanceError X Y := by
  exact sum_symmetric_over_pairs
    (fun i j => (sqDist X i j - sqDist Y i j) ^ 2)
    (fun i j => by rw [sqDist_symm X i j, sqDist_symm Y i j])
    (fun i => by simp [sqDist])

theorem gram_frob_le_half_dist_sq (X Y : Points d N) (hx : centered X) (hy : centered Y) :
    frobSq (gram X - gram Y) ≤ (1 / 4 : ℝ) *
      frobSq (squaredDistances X - squaredDistances Y) ∧
    (1 / 4 : ℝ) * frobSq (squaredDistances X - squaredDistances Y) =
      (1 / 2 : ℝ) * distanceError X Y := by
  constructor
  · rw [gram_from_squared_distances X hx, gram_from_squared_distances Y hy, ← smul_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub, frobSq_smul]
    convert mul_le_mul_of_nonneg_left
      (projector_frobenius_contraction (centering N) (squaredDistances X - squaredDistances Y)
        (centering_transpose N) (centering_idempotent N)) (by norm_num : (0 : ℝ) ≤ 1 / 4) using 1
    norm_num
  · rw [dist_frob_eq_twice]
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

theorem quadratic_gram (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    quadratic (Aᵀ * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [quadratic, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quadratic_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (A - B) v = quadratic A v - quadratic B v := by
  simp only [quadratic, sub_mulVec, dotProduct_sub]

theorem quadratic_add (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (A + B) v = quadratic A v + quadratic B v := by
  simp only [quadratic, add_mulVec, dotProduct_add]

theorem quadratic_smul (a : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (a • A) v = a * quadratic A v := by
  simp only [quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_sq_le (v w : ι → ℝ) :
    (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

theorem trace_gram_product (M D : Matrix ι κ ℝ) :
    trace ((Mᵀ * M) * (Dᵀ * D)) = frobSq (M * Dᵀ) := by
  rw [frobSq_eq_trace, transpose_mul, transpose_transpose]
  calc
    _ = trace (D * ((Mᵀ * M) * Dᵀ)) := by
      rw [trace_mul_comm D]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem sym_product_frob_identity [DecidableEq κ] (M D : Matrix ι κ ℝ)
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
    (frobSq_eq_trace Z).symm.trans (trace_gram_product M D).symm
  rw [← hz]
  change frobSq (Z + Zᵀ) = _
  rw [frobSq_eq_trace, transpose_add, transpose_transpose, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add]
  simp only [trace_add, hzsq, trace_mul_comm Z Zᵀ, trace_transpose_mul, hcross]
  ring

theorem sym_product_frobenius_lower [DecidableEq κ] (M D : Matrix ι κ ℝ) {μ : ℝ}
    (hs : (Mᵀ * D)ᵀ = Mᵀ * D) (hM : gramLower μ (Mᵀ * M)) :
    frobSq (M * Dᵀ + D * Mᵀ) =
      2 * trace ((Mᵀ * M) * (Dᵀ * D)) + 2 * trace ((Mᵀ * D) ^ 2) ∧
    2 * μ * frobSq D ≤ frobSq (M * Dᵀ + D * Mᵀ) := by
  have hid := sym_product_frob_identity M D hs
  refine ⟨hid, ?_⟩
  have hsq : 0 ≤ trace ((Mᵀ * D) ^ 2) := by
    simpa only [frobSq_eq_trace, hs, pow_two] using frobSq_nonneg (Mᵀ * D)
  have hbound : μ * frobSq D ≤ frobSq (M * Dᵀ) := by
    rw [← frobSq_transpose (M * Dᵀ), transpose_mul, transpose_transpose, frobSq, frobSq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := hM (D i)
    rw [quadratic_gram] at hi
    simpa only [dotProduct, pow_two, mulVec, Matrix.mul_apply, transpose_apply, mul_comm] using hi
  rw [hid, trace_gram_product]
  linarith only [hsq, hbound]

theorem midpoint_cross_symmetric (X Y : Points d N)
    (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    ((midpoint X Y)ᵀ * (X - Y))ᵀ = (midpoint X Y)ᵀ * (X - Y) := by
  have hxy : Yᵀ * X = Xᵀ * Y := by simpa only [transpose_mul, transpose_transpose] using hs
  simp only [midpoint, transpose_mul, transpose_smul, transpose_sub, transpose_add,
    transpose_transpose, Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, hxy]

theorem midpoint_gram (X Y : Points d N) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y) :
    (midpoint X Y)ᵀ * midpoint X Y =
      (1 / 4 : ℝ) • ((Xᵀ * X + Yᵀ * Y) + (Xᵀ * Y + Xᵀ * Y)) := by
  have hxy : Yᵀ * X = Xᵀ * Y := by simpa only [transpose_mul, transpose_transpose] using hs
  have hcoef : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  rw [midpoint, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoef]
  congr 1
  simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, hxy]
  abel

theorem midpoint_lower (X Y : Points d N) {lam ε : ℝ}
    (he : 0 ≤ ε) (hs : (Xᵀ * Y)ᵀ = Xᵀ * Y)
    (hx : gramLower (lam - ε) (Xᵀ * X)) (hy : gramLower lam (Yᵀ * Y))
    (hc : gramLower (lam - ε) (Xᵀ * Y)) :
    gramLower (lam - ε) ((midpoint X Y)ᵀ * midpoint X Y) := by
  intro v
  rw [midpoint_gram X Y hs, quadratic_smul, quadratic_add, quadratic_add, quadratic_add]
  linarith only [hx v, hy v, hc v, mul_nonneg he (dot_self_nonneg v)]

def frobNorm (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (frobSq A)

theorem frobNorm_sq (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

theorem quadratic_bound (A : Matrix ι ι ℝ) (v : ι → ℝ) :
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
  rw [← hq, ha, hv, ← frobNorm_sq A, ← mul_pow] at hcs
  have hn : 0 ≤ frobNorm A * (v ⬝ᵥ v) := mul_nonneg (Real.sqrt_nonneg _) (dot_self_nonneg v)
  simpa only [abs_of_nonneg hn] using (sq_le_sq.mp hcs)

theorem cross_gram_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε) :
    ∀ v, (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) ≤
      ((Xᵀ * Y) *ᵥ v) ⬝ᵥ ((Xᵀ * Y) *ᵥ v) := by
  intro v
  let u := Y *ᵥ v
  have hub := neg_abs_le (quadratic (gram X - gram Y) u)
  have he := mul_le_mul_of_nonneg_right hε (dot_self_nonneg u)
  have hb := quadratic_bound (gram X - gram Y) u
  -- Rayleigh on the image of Y: use Cauchy–Schwarz on v and YᵀYv.
  have hd : v ⬝ᵥ (Yᵀ *ᵥ u) = u ⬝ᵥ u := by
    simp only [dotProduct_mulVec, vecMul_transpose, u]
  have hl := hY v
  rw [quadratic_gram] at hl
  change lam * (v ⬝ᵥ v) ≤ u ⬝ᵥ u at hl
  have hcs := dot_sq_le v (Yᵀ *ᵥ u)
  rw [hd] at hcs
  have hgram : lam * (u ⬝ᵥ u) ≤ (Yᵀ *ᵥ u) ⬝ᵥ (Yᵀ *ᵥ u) := by
    by_cases hz : v = 0
    · simp [hz, u]
    · have hv : 0 < v ⬝ᵥ v :=
        lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
      apply le_of_mul_le_mul_right _ hv
      calc
        _ ≤ (u ⬝ᵥ u) ^ 2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hl (dot_self_nonneg u)]
        _ ≤ _ := by simpa only [mul_comm ((Yᵀ *ᵥ u) ⬝ᵥ (Yᵀ *ᵥ u))] using hcs
  rw [quadratic_sub] at hub hb
  have hg (A : Points d N) : quadratic (gram A) u = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
    simpa only [gram, transpose_transpose] using quadratic_gram Aᵀ u
  rw [hg X, hg Y] at hub hb
  rw [← Matrix.mulVec_mulVec]
  change (lam - ε) * (u ⬝ᵥ u) ≤ (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u)
  nlinarith only [hub, hb, he, hgram]

theorem cross_mulVec_injective (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) : Function.Injective (Xᵀ * Y).mulVec := by
  have hlampos : 0 < lam := (Real.sqrt_nonneg _).trans hε |>.trans_lt hlam
  intro v w h
  have hz : (Xᵀ * Y) *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
  have hb := cross_gram_lower X Y hY hε (v - w)
  rw [hz, zero_dotProduct] at hb
  have h0 : (Y *ᵥ (v - w)) ⬝ᵥ (Y *ᵥ (v - w)) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hb (sub_pos.mpr hlam)) (dot_self_nonneg _)
  have hv := hY (v - w)
  rw [quadratic_gram, h0] at hv
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hv hlampos) (dot_self_nonneg _)))

theorem procrustes_configuration_gram_lower (X Y : Points d N) {lam ε : ℝ}
    (hY : gramLower lam (Yᵀ * Y)) (hε : frobNorm (gram X - gram Y) ≤ ε)
    (hlam : ε < lam) : gramLower (lam - ε) (Xᵀ * X) := by
  intro w
  have hu := mulVec_injective_iff_isUnit.mp (cross_mulVec_injective X Y hY hε hlam)
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hu w
  let z := (Xᵀ * Y) *ᵥ v
  change (lam - ε) * (z ⬝ᵥ z) ≤ quadratic (Xᵀ * X) z
  rw [quadratic_gram]
  have hz : (X *ᵥ z) ⬝ᵥ (Y *ᵥ v) = z ⬝ᵥ z := by
    rw [dotProduct_comm, dotProduct_mulVec, ← X.transpose_transpose, vecMul_transpose, Matrix.mulVec_mulVec]
  have hcs := dot_sq_le (X *ᵥ z) (Y *ᵥ v)
  rw [hz] at hcs
  have hb := cross_gram_lower X Y hY hε v
  change (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) ≤ z ⬝ᵥ z at hb
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hp : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (dot_self_nonneg z) (Ne.symm (mt dotProduct_self_eq_zero.mp hz0))
    apply le_of_mul_le_mul_right _ hp
    have hl := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hlam.le)
    have hr := mul_le_mul_of_nonneg_right hb (dot_self_nonneg (X *ᵥ z))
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
    rw [quadratic_gram] at hy
    rw [pow_two, show C * C = Cᵀ * C by rw [hs], quadratic_gram]
    calc
      _ ≤ (lam - ε) * ((Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hlam.le)]
      _ ≤ _ := cross_gram_lower X Y hY hε v

section MatrixOrder

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem lower_iff_smul_one_le [DecidableEq ι] {a : ℝ} {A : Matrix ι ι ℝ}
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
      lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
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
  apply (lower_iff_smul_one_le hs).mpr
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
  apply midpoint_lower X Y he hs (procrustes_configuration_gram_lower X Y hY hε hlam) hY
  intro v
  refine (mul_le_mul_of_nonneg_right ?_ (dot_self_nonneg v)).trans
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
    (midpoint_cross_symmetric X Y hs) (procrustes_midpoint_gram_lower X Y hY hε hlam hc)).2
  rw [← gram_diff_eq_sym_product] at hlow
  have hu : frobSq (gram X - gram Y) ≤ ε ^ 2 := by
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hε 2
  refine ⟨hlow, hu, fun hR hrad => ?_⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hR, le_of_mul_le_mul_left ?_ (show 0 < 2 * (lam - ε) by positivity)⟩
  calc
    _ ≤ frobSq (gram X - gram Y) := hlow
    _ ≤ ε ^ 2 := hu
    _ ≤ 2 * R ^ 2 * (lam - ε) := hrad
    _ = _ := by ring

