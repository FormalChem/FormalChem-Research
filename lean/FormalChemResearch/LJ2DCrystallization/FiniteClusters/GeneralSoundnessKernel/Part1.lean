module

public import Mathlib

@[expose] public section




set_option synthInstance.maxSize 100000

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Soundness of finite-dimensional distance, certificate, and energy bounds. -/

open scoped BigOperators

namespace GeneralSoundnessKernel

noncomputable section


abbrev Config (d N : ℕ) := Fin N → Fin d → ℝ

def unorderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

abbrev Edge (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

variable {d N : ℕ}

def sqDist (X : Config d N) (i j : Fin N) : ℝ :=
  ∑ k : Fin d, (X i k - X j k) ^ 2

def CollisionFree (X : Config d N) : Prop :=
  ∀ i j, i ≠ j → 0 < sqDist X i j

def coordDot (x y : Fin d → ℝ) : ℝ := ∑ a, x a * y a

def edgeVec (X : Config d N) (e : Edge N) : Fin d → ℝ :=
  fun a => X e.val.1 a - X e.val.2 a

def edgeSqDist (X : Config d N) (e : Edge N) : ℝ := sqDist X e.val.1 e.val.2

def tracelessTensor (X : Config d N) (e : Edge N) (a b : Fin d) : ℝ :=
  edgeVec X e a * edgeVec X e b - (if a = b then edgeSqDist X e / d else 0)

theorem edge_inner_eq_sqDist (X : Config d N) (e f : Edge N) :
    coordDot (edgeVec X e) (edgeVec X f) =
      (sqDist X e.val.1 f.val.2 + sqDist X e.val.2 f.val.1 -
        sqDist X e.val.1 f.val.1 - sqDist X e.val.2 f.val.2) / 2 := by
  simp only [coordDot, edgeVec, sqDist, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_weighted_gram_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (w : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (∑ a, v i a * v j a)) =
      ∑ a, (∑ i, w i * v i a) ^ 2 := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, (w i * v i a) * (w j * v j a) := by
      congr 1
      funext i
      congr 1
      funext j
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_tensor_contraction (X : Config d N) (hd : 0 < d) (e f : Edge N) :
    (∑ a : Fin d, ∑ b : Fin d, tracelessTensor X e a b * tracelessTensor X f a b) =
      coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / d := by
  let x := edgeVec X e
  let y := edgeVec X f
  let q := edgeSqDist X e
  let r := edgeSqDist X f
  let t := coordDot x y
  have hq : ∑ a, x a * x a = q := by simp only [x, q, edgeVec, edgeSqDist, sqDist, pow_two]
  have hr : ∑ a, y a * y a = r := by simp only [y, r, edgeVec, edgeSqDist, sqDist, pow_two]
  have hrow (a : Fin d) :
      (∑ b, tracelessTensor X e a b * tracelessTensor X f a b) =
        x a * y a * t - (x a * x a) * (r / d) -
          (y a * y a) * (q / d) + q / d * (r / d) := by
    change (∑ b, (x a * x b - if a = b then q / d else 0) *
      (y a * y b - if a = b then r / d else 0)) = _
    calc
      _ = ∑ b, (x a * y a * (x b * y b) -
          (if a = b then (x a * x a) * (r / d) + (y a * y a) * (q / d) -
            q / d * (r / d) else 0)) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : a = b
        · subst b
          simp only [ite_true]
          ring
        · simp only [h, ite_false, sub_zero]
          ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, t, coordDot]
        ring
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  change (∑ a : Fin d, ∑ b, tracelessTensor X e a b * tracelessTensor X f a b) = t ^ 2 - q * r / d
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hq, hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change t * t - q * (r / d) - r * (q / d) + (d : ℝ) * (q / d) * (r / d) = _
  field_simp
  ring

theorem traceless_tensor_gram_sum_squares (X : Config d N) (hd : 0 < d) (α : Edge N → ℝ) :
    (∑ e, ∑ f, α e * α f *
      (coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / d)) =
      ∑ a : Fin d, ∑ b : Fin d, (∑ e, α e * tracelessTensor X e a b) ^ 2 := by
  simp_rw [← _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_tensor_contraction X hd]
  simpa only [Fintype.sum_prod_type] using
    _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_weighted_gram_eq (fun e (ab : Fin d × Fin d) => tracelessTensor X e ab.1 ab.2) α

theorem traceless_tensor_gram_psd (X : Config d N) (hd : 0 < d) (α : Edge N → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      (coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / d) := by
  rw [traceless_tensor_gram_sum_squares X hd]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem traceless_tensor_gram_psd_dim2 (X : Config 2 N) (α : Edge N → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      ((2 * coordDot (edgeVec X e) (edgeVec X f)) ^ 2 - 2 * edgeSqDist X e * edgeSqDist X f) := by
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (traceless_tensor_gram_psd X (by decide) α)
  simp only [Finset.mul_sum, Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem traceless_tensor_gram_psd_dim3 (X : Config 3 N) (α : Edge N → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      (3 * (2 * coordDot (edgeVec X e) (edgeVec X f)) ^ 2 - 4 * edgeSqDist X e * edgeSqDist X f) := by
  have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 12)
    (traceless_tensor_gram_psd X (by decide) α)
  simp only [Finset.mul_sum, Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

/-- The edge represented by an ordered pair, with a diagonal pair represented by none. -/
def edgeOf (i j : Fin N) : Option (Edge N) :=
  if h : i < j then some ⟨(i, j), h⟩
  else if h : j < i then some ⟨(j, i), h⟩
  else none

/-- Extend an edge-indexed lift to ordered pairs by symmetry and diagonal zeros. -/
def liftEntry (W : Edge N → Edge N → ℝ) (p r : Fin N × Fin N) : ℝ :=
  match edgeOf p.1 p.2, edgeOf r.1 r.2 with
  | some e, some f => W e f
  | _, _ => 0

def _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_distanceContrast (F : (Fin N × Fin N) → ℝ) (e f : Edge N) : ℝ :=
  F (e.val.1, f.val.2) + F (e.val.2, f.val.1) - F (e.val.1, f.val.1) - F (e.val.2, f.val.2)

/-- The coefficient of a pair of weights in the lifted tensor Gram cut. -/
def liftedTensorEntry (d : ℕ) (W : Edge N → Edge N → ℝ) (e f : Edge N) : ℝ :=
  _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_distanceContrast (fun p => _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_distanceContrast (liftEntry W p) e f) e f / 4 - W e f / d

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm (X : Config d N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  unfold sqDist
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_edgeOf_distance (X : Config d N) (i j : Fin N) :
    (edgeOf i j).elim 0 (edgeSqDist X) = sqDist X i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [edgeOf, h, edgeSqDist]
  · simp [edgeOf, sqDist]
  · simp [edgeOf, not_lt_of_gt h, h, edgeSqDist, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm X j i]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_liftEntry_eq (X : Config d N) (p r : Fin N × Fin N) :
    liftEntry (fun e f => edgeSqDist X e * edgeSqDist X f) p r =
      sqDist X p.1 p.2 * sqDist X r.1 r.2 := by
  rw [← _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_edgeOf_distance X p.1 p.2, ← _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_edgeOf_distance X r.1 r.2]
  unfold liftEntry
  cases edgeOf p.1 p.2 <;> cases edgeOf r.1 r.2 <;> simp

theorem lifted_tensor_entry_eq (X : Config d N) (e f : Edge N) :
    liftedTensorEntry d (fun g h => edgeSqDist X g * edgeSqDist X h) e f =
      coordDot (edgeVec X e) (edgeVec X f) ^ 2 - edgeSqDist X e * edgeSqDist X f / d := by
  simp only [liftedTensorEntry, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_distanceContrast, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_liftEntry_eq, edge_inner_eq_sqDist]
  ring

theorem traceless_tensor_lifted_cut_nonneg (X : Config d N) (hd : 0 < d) (α : Edge N → ℝ) :
    0 ≤ ∑ e, ∑ f, α e * α f *
      liftedTensorEntry d (fun g h => edgeSqDist X g * edgeSqDist X h) e f := by
  simpa only [lifted_tensor_entry_eq] using traceless_tensor_gram_psd X hd α

def centered (X : Config d N) (i : Fin N) (a : Fin d) : ℝ :=
  X i a - (∑ j, X j a) / N

def centeredGram (X : Config d N) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => coordDot (centered X i) (centered X j)

theorem centered_gram_psd (X : Config d N) (u : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * u j * centeredGram X i j := by
  unfold centeredGram coordDot
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_weighted_gram_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem centered_gram_sqDist (X : Config d N) (i j : Fin N) :
    sqDist X i j = centeredGram X i i + centeredGram X j j - 2 * centeredGram X i j := by
  simp only [centeredGram, coordDot, sqDist, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold centered
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_centered (X : Config d N) (hN : 0 < N) (a : Fin d) :
    ∑ i, centered X i a = 0 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_row_sum (X : Config d N) (hN : 0 < N) (i : Fin N) :
    ∑ j, centeredGram X i j = 0 := by
  simp only [centeredGram, coordDot]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_centered X hN]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_symm (X : Config d N) (i j : Fin N) :
    centeredGram X i j = centeredGram X j i := by
  simp [centeredGram, coordDot, mul_comm]

def distanceMatrix (X : Config d N) : Matrix (Fin N) (Fin N) ℝ := sqDist X

def centeringMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (if i = j then 1 else 0) - 1 / (N : ℝ)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_row_sum (X : Config d N) (hN : 0 < N) (i : Fin N) :
    ∑ j, sqDist X i j = N * centeredGram X i i + (centeredGram X).trace := by
  simp only [centered_gram_sqDist, Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_row_sum X hN, mul_zero, sub_zero]

/-- The Euclidean Gram matrix of the centered points is the double-centered distance matrix. -/
theorem centered_gram_eq_double_centered (X : Config d N) :
    centeredGram X = (-1 / 2 : ℝ) • (centeringMatrix N * distanceMatrix X * centeringMatrix N) := by
  ext i j
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let g := centeredGram X
  let J := centeringMatrix N
  let S := distanceMatrix X
  have hleft (u v : Fin N) : (J * S) u v = g u u - g.trace / N - 2 * g u v := by
    have hcol : (∑ k, sqDist X k v) = N * g v v + g.trace := by
      simp_rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm X _ v]
      exact _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_row_sum X hN v
    calc
      _ = sqDist X u v - (1 / (N : ℝ)) * ∑ k, sqDist X k v := by
        rw [Matrix.mul_apply]
        simp only [J, S, centeringMatrix, distanceMatrix, sub_mul,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
        simp
      _ = _ := by
        rw [hcol, centered_gram_sqDist]
        change g u u + g v v - 2 * g u v - 1 / (N : ℝ) * (N * g v v + g.trace) = _
        field_simp
        ring
  have hsum : ∑ k, (J * S) i k = N * (g i i - g.trace / N) := by
    simp only [hleft, Finset.sum_sub_distrib, ← Finset.mul_sum,
      show (∑ k, g i k) = 0 from _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_row_sum X hN i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, sub_zero]
    ring
  have hright : (J * S * J) i j = (J * S) i j - (∑ k, (J * S) i k) * (1 / (N : ℝ)) := by
    simp only [Matrix.mul_apply, J, centeringMatrix, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, mul_ite, mul_one, mul_zero]
    simp
  change g i j = (-1 / 2 : ℝ) * (J * S * J) i j
  rw [hright, hleft i j, hsum]
  field_simp
  ring

theorem double_centered_distance_psd (X : Config d N) (u : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * u j *
      ((-1 / 2 : ℝ) • (centeringMatrix N * distanceMatrix X * centeringMatrix N)) i j := by
  rw [← centered_gram_eq_double_centered]
  exact centered_gram_psd X u

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_two_mul_sum_unordered {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ p ∈ unorderedPairs N, F p.1 p.2) = ∑ i, ∑ j, F i j := by
  classical
  rw [unorderedPairs, Finset.sum_filter, ← Fintype.sum_prod_type' F]
  let lower (p : Fin N × Fin N) := if p.1 < p.2 then F p.1 p.2 else 0
  have hpoint (p : Fin N × Fin N) : F p.1 p.2 = lower p + lower p.swap := by
    obtain ⟨i, j⟩ := p
    rcases lt_trichotomy i j with h | rfl | h
    · simp [lower, h, not_lt_of_gt h]
    · simp [lower, hdiag]
    · simp [lower, h, not_lt_of_gt h, hsymm j i]
  change 2 * (∑ p, lower p) = _
  rw [show (∑ p : Fin N × Fin N, F p.1 p.2) = ∑ p, (lower p + lower p.swap) from
    Finset.sum_congr rfl fun p _ => hpoint p]
  rw [Finset.sum_add_distrib, show (∑ p : Fin N × Fin N, lower p.swap) = ∑ p, lower p from
    Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) lower]
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_finite_cauchy_schwarz {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) f

def _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance (X : Config d N) (a b : Fin d) : ℝ :=
  ∑ i, centered X i a * centered X i b

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_gram_squares_eq_covariance_squares (X : Config d N) :
    (∑ i, ∑ j, centeredGram X i j ^ 2) = ∑ a, ∑ b, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance X a b ^ 2 := by
  simp only [centeredGram, coordDot, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance, pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b,
        (centered X i a * centered X i b) * (centered X j a * centered X j b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, i]
        rw [Finset.sum_comm]
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm

theorem centered_gram_trace_sq_le (X : Config d N) :
    (∑ i, centeredGram X i i) ^ 2 ≤ (d : ℝ) * ∑ i, ∑ j, centeredGram X i j ^ 2 := by
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_gram_squares_eq_covariance_squares]
  have htrace : ∑ i, centeredGram X i i = ∑ a, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance X a a := by
    unfold centeredGram coordDot _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance
    rw [Finset.sum_comm]
  have hdiag : (∑ a, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance X a a ^ 2) ≤ ∑ a, ∑ b, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance X a b ^ 2 :=
    Finset.sum_le_sum fun a _ => Finset.single_le_sum
      (f := fun b => _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance X a b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  rw [htrace]
  have hcs := _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_finite_cauchy_schwarz fun a => _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_covariance X a a
  rw [Fintype.card_fin] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg d))

theorem sum_sqDist (X : Config d N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) = N * ∑ i, centeredGram X i i := by
  have h := _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_two_mul_sum_unordered
    (F := sqDist X) (_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm X) (fun i => by simp [sqDist])
  conv at h =>
    rhs
    simp only [centered_gram_sqDist, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_row_sum X hN, mul_zero, Finset.sum_const_zero, sub_zero]
  linarith

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_sqDist_sq_entries (X : Config d N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2) =
      2 * (∑ i, ∑ j, centeredGram X i j ^ 2) +
        N * (∑ i, centeredGram X i i ^ 2) + (∑ i, centeredGram X i i) ^ 2 := by
  have h := _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_two_mul_sum_unordered
    (F := fun i j => sqDist X i j ^ 2) (fun i j => by rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm X i j]) (fun i => by simp [sqDist])
  let g := centeredGram X
  have hrow (i : Fin N) : ∑ j, g i j = 0 := _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_row_sum X hN i
  have hcol (j : Fin N) : ∑ i, g i j = 0 := by
    simp only [show ∀ i, g i j = g j i from fun i => _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_symm X i j]
    exact hrow j
  have hcross : (∑ i, ∑ j, g j j * g i j) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hcol]
  have hpoly (i j : Fin N) :
      sqDist X i j ^ 2 =
        g i i ^ 2 + g j j ^ 2 + 4 * g i j ^ 2 + 2 * (g i i * g j j) -
          4 * (g i i * g i j) - 4 * (g j j * g i j) := by
    rw [centered_gram_sqDist]
    change (g i i + g j j - 2 * g i j) ^ 2 = _
    ring
  conv at h =>
    rhs
    simp only [hpoly, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hrow, mul_zero, Finset.sum_const_zero,
      sub_zero, hcross]
  rw [pow_two]
  change _ = 2 * (∑ i, ∑ j, g i j ^ 2) + N * (∑ i, g i i ^ 2) + _
  linarith

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_trace_gram_mul (X : Config d N) :
    (centeredGram X * centeredGram X).trace = ∑ i, ∑ j, centeredGram X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_gram_symm X j i]

/-- Exact fourth moment of pair distances in terms of the centered Gram matrix. -/
theorem sum_sqDist_sq (X : Config d N) (hN : 0 < N) :
    (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2) =
      N * (∑ i, centeredGram X i i ^ 2) + (centeredGram X).trace ^ 2 +
        2 * (centeredGram X * centeredGram X).trace := by
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_trace_gram_mul, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_sqDist_sq_entries X hN]
  change _ = N * (∑ i, centeredGram X i i ^ 2) + (∑ i, centeredGram X i i) ^ 2 + _
  ring

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_moment_lower (X : Config d N) (hd : 0 < d) (hN : 0 < N) :
    N * (∑ i, centeredGram X i i ^ 2) + (1 + 2 / (d : ℝ)) * (centeredGram X).trace ^ 2 ≤
      ∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have htrace : (centeredGram X).trace ^ 2 / d ≤ (centeredGram X * centeredGram X).trace := by
    rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_trace_gram_mul, div_le_iff₀ hd', mul_comm]
    exact centered_gram_trace_sq_le X
  rw [sum_sqDist_sq X hN]
  calc
    _ = N * (∑ i, centeredGram X i i ^ 2) + (centeredGram X).trace ^ 2 +
        2 * ((centeredGram X).trace ^ 2 / d) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htrace (by norm_num))

theorem rank_d_distance_moment_ineq (X : Config d N) (hd : 0 < d) (hN : 0 < N) :
    (2 * ((d : ℝ) + 1) / ((d : ℝ) * (N : ℝ) ^ 2)) *
      (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) ^ 2 ≤
      ∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdiag : (centeredGram X).trace ^ 2 ≤ N * ∑ i, centeredGram X i i ^ 2 := by
    simpa only [Fintype.card_fin, Matrix.trace, Matrix.diag_apply] using
      _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_finite_cauchy_schwarz (fun i => centeredGram X i i)
  rw [sum_sqDist X hN]
  calc
    _ = (centeredGram X).trace ^ 2 +
        (1 + 2 / (d : ℝ)) * (centeredGram X).trace ^ 2 := by
      change 2 * ((d : ℝ) + 1) / ((d : ℝ) * (N : ℝ) ^ 2) *
        (N * (centeredGram X).trace) ^ 2 = _
      field_simp
      ring
    _ ≤ _ := (add_le_add hdiag le_rfl).trans (_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_moment_lower X hd hN)

theorem rank_d_distance_moment_ineq_dim2 (X : Config 2 N) (hN : 0 < N) :
    (3 / (N : ℝ) ^ 2) * (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) ^ 2 ≤
      ∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2 := by
  have h := rank_d_distance_moment_ineq X (by decide) hN
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

theorem rank_d_distance_moment_ineq_dim3 (X : Config 3 N) (hN : 0 < N) :
    (8 / (3 * (N : ℝ) ^ 2)) * (∑ p ∈ unorderedPairs N, sqDist X p.1 p.2) ^ 2 ≤
      ∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 ^ 2 := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * (3 + 1) = 8 by norm_num] using
    rank_d_distance_moment_ineq X (by decide) hN

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_edges_eq_sum_unordered (F : Fin N × Fin N → ℝ) :
    (∑ e : Edge N, F e.val) = ∑ p ∈ unorderedPairs N, F p := by
  exact (Finset.sum_subtype (unorderedPairs N) (by simp [unorderedPairs]) F).symm

def edgeVertices (e : Edge N) : Finset (Fin N) := {e.val.1, e.val.2}

/-- The number of common endpoints of two unordered edges. -/
def edgeOverlap (e f : Edge N) : ℕ := (edgeVertices e ∩ edgeVertices f).card

def _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator (i : Fin N) (e : Edge N) : ℝ :=
  if i ∈ edgeVertices e then 1 else 0

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_overlap_eq_indicator_gram (e f : Edge N) :
    (edgeOverlap e f : ℝ) = ∑ i, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator i e * _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator i f := by
  simp only [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator, ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Finset.sum_boole]
  have hinter : (Finset.univ.filter fun i => i ∈ edgeVertices e ∧ i ∈ edgeVertices f) =
      edgeVertices e ∩ edgeVertices f := by
    ext i
    simp
  rw [hinter]
  rfl

def _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum (X : Config d N) (i : Fin N) : ℝ :=
  ∑ e, edgeSqDist X e * _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator i e

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum_eq_row_sum (X : Config d N) (i : Fin N) :
    _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum X i = ∑ j, sqDist X i j := by
  let F (j k : Fin N) := if i = j ∨ i = k then sqDist X j k else 0
  have h := _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_two_mul_sum_unordered (F := F)
    (fun j k => by simp only [F, or_comm, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm X k j]) (fun j => by simp [F, sqDist])
  have hpoint (j k : Fin N) :
      F j k = (if i = j then sqDist X i k else 0) + (if i = k then sqDist X i j else 0) := by
    by_cases hj : i = j <;> by_cases hk : i = k
    · subst j
      subst k
      simp [F, sqDist]
    · subst j
      simp [F, hk]
    · subst k
      simp [F, hj, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_comm X j i]
    · simp [F, hj, hk]
  conv at h =>
    rhs
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hfirst : (∑ j : Fin N, ∑ k : Fin N, if i = j then sqDist X i k else 0) =
      ∑ k, sqDist X i k := by
    rw [Finset.sum_comm]
    simp
  rw [hfirst] at h
  have hsum : _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum X i = ∑ p ∈ unorderedPairs N, F p.1 p.2 := by
    unfold _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum
    rw [show (fun e : Edge N => edgeSqDist X e * _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator i e) =
        (fun e : Edge N => F e.val.1 e.val.2) by
      funext e
      simp [F, edgeSqDist, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator, edgeVertices, mul_ite]]
    exact _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_edges_eq_sum_unordered (fun p => F p.1 p.2)
  rw [hsum]
  linarith only [h]

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum_sq (X : Config d N) (hN : 0 < N) :
    (∑ i, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum X i ^ 2) =
      (N : ℝ) ^ 2 * (∑ i, centeredGram X i i ^ 2) + 3 * N * (centeredGram X).trace ^ 2 := by
  simp only [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum_eq_row_sum, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sqDist_row_sum X hN]
  let g := centeredGram X
  have hpoint (i : Fin N) : ((N : ℝ) * g i i + g.trace) ^ 2 =
      (N : ℝ) ^ 2 * g i i ^ 2 + (2 * N * g.trace) * g i i + g.trace ^ 2 := by ring
  change (∑ i, ((N : ℝ) * g i i + g.trace) ^ 2) = _
  simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ + 2 * (N : ℝ) * g.trace * g.trace + (N : ℝ) * g.trace ^ 2 = _
  ring

def _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centeredMomentCoeff (d N overlap : ℕ) : ℝ :=
  ((d : ℝ) * N * overlap - 2 * ((d : ℝ) - 1)) / ((d : ℝ) * (N : ℝ) ^ 2)

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_moment_lift_eq (X : Config d N) (hd : 0 < d) (hN : 0 < N) :
    (∑ e, ∑ f, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centeredMomentCoeff d N (edgeOverlap e f) * edgeSqDist X e * edgeSqDist X f) =
      N * (∑ i, centeredGram X i i ^ 2) + (1 + 2 / (d : ℝ)) * (centeredGram X).trace ^ 2 := by
  let q := edgeSqDist X
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcoeff (e f : Edge N) :
      _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centeredMomentCoeff d N (edgeOverlap e f) * q e * q f =
        (1 / (N : ℝ)) * (q e * q f * (edgeOverlap e f : ℝ)) -
        (2 * ((d : ℝ) - 1) / ((d : ℝ) * (N : ℝ) ^ 2)) * (q e * q f) := by
    unfold _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centeredMomentCoeff
    field_simp
  change (∑ e, ∑ f, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centeredMomentCoeff d N (edgeOverlap e f) * q e * q f) = _
  simp only [hcoeff, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_overlap_eq_indicator_gram]
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_weighted_gram_eq (fun e i => _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentIndicator i e) q]
  change 1 / (N : ℝ) * (∑ i, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum X i ^ 2) -
    (2 * ((d : ℝ) - 1) / ((d : ℝ) * (N : ℝ) ^ 2)) * (∑ e, q e * (∑ f, q f)) = _
  have hq : ∑ e, q e = N * (centeredGram X).trace := by
    calc
      _ = ∑ p ∈ unorderedPairs N, sqDist X p.1 p.2 :=
        _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_edges_eq_sum_unordered (fun p => sqDist X p.1 p.2)
      _ = _ := sum_sqDist X hN
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_incidentDistanceSum_sq X hN, ← Finset.sum_mul, ← pow_two, hq]
  field_simp
  ring

theorem rank_d_centered_distance_moment_ineq (X : Config d N) (hd : 0 < d) (hN : 0 < N) :
    (∑ e, ∑ f, (((d : ℝ) * N * (edgeOverlap e f : ℝ) - 2 * ((d : ℝ) - 1)) /
      ((d : ℝ) * (N : ℝ) ^ 2)) * edgeSqDist X e * edgeSqDist X f) ≤
      ∑ e, edgeSqDist X e ^ 2 := by
  change (∑ e, ∑ f, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centeredMomentCoeff d N (edgeOverlap e f) *
    edgeSqDist X e * edgeSqDist X f) ≤ _
  rw [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_moment_lift_eq X hd hN]
  simpa only [edgeSqDist, _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_sum_edges_eq_sum_unordered (fun p => sqDist X p.1 p.2 ^ 2)] using
    _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_centered_moment_lower X hd hN

theorem rank_d_centered_distance_moment_ineq_dim2 (X : Config 2 N) (hN : 0 < N) :
    (∑ e, ∑ f, (((N : ℝ) * (edgeOverlap e f : ℝ) - 1) / (N : ℝ) ^ 2) *
      edgeSqDist X e * edgeSqDist X f) ≤ ∑ e, edgeSqDist X e ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine le_trans (le_of_eq ?_) (rank_d_centered_distance_moment_ineq X (by decide) hN)
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  norm_num only [Nat.cast_ofNat]
  field_simp

theorem rank_d_centered_distance_moment_ineq_dim3 (X : Config 3 N) (hN : 0 < N) :
    (∑ e, ∑ f, ((3 * (N : ℝ) * (edgeOverlap e f : ℝ) - 4) / (3 * (N : ℝ) ^ 2)) *
      edgeSqDist X e * edgeSqDist X f) ≤ ∑ e, edgeSqDist X e ^ 2 := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * (3 - 1) = 4 by norm_num] using
    rank_d_centered_distance_moment_ineq X (by decide) hN

/-- The Shor block on the physical lift is the outer product of `(1, q)` with itself. -/
theorem shor_lift_psd (X : Config d N) (t : ℝ) (α : Edge N → ℝ) :
    0 ≤ t ^ 2 + 2 * t * (∑ e, α e * edgeSqDist X e) +
      ∑ e, ∑ f, α e * α f * (edgeSqDist X e * edgeSqDist X f) := by
  calc
    0 ≤ (t + ∑ e, α e * edgeSqDist X e) ^ 2 := sq_nonneg _
    _ = _ := by
      rw [add_sq, pow_two (∑ e, α e * edgeSqDist X e), Finset.sum_mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring

section DualCertificates

variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]

/-- A cone constraint with matrix entries affine in the primal variables. -/
structure AffineCone (ι : Type*) where
  size : ℕ
  offset : Matrix (Fin size) (Fin size) ℝ
  coeff : ι → Matrix (Fin size) (Fin size) ℝ

def AffineCone.eval (P : AffineCone ι) (z : ι → ℝ) : Matrix (Fin P.size) (Fin P.size) ℝ :=
  fun a b => P.offset a b + ∑ i, P.coeff i a b * z i

def quadraticForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, v a * v b * M a b

theorem _ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_quadraticForm_eval (P : AffineCone ι) (z : ι → ℝ) (v : Fin P.size → ℝ) :
    quadraticForm (P.eval z) v =
      quadraticForm P.offset v + ∑ i, quadraticForm (P.coeff i) v * z i := by
  simp only [quadraticForm, AffineCone.eval, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  calc
    _ = ∑ a, ∑ b, ∑ i, (v a * v b * P.coeff i a b) * z i := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      conv_lhs =>
        enter [2, a]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

/-- The affine Lagrangian minimized over the box. Each factor represents one outer product. -/
def lpSdpDualValue (A : κ → ι → ℝ) (b : κ → ℝ) (P : γ → AffineCone ι)
    (ℓ u c : ι → ℝ) (μ : κ → ℝ) (width : γ → ℕ)
    (v : (r : γ) → Fin (width r) → Fin (P r).size → ℝ) : ℝ :=
  -(∑ k, μ k * b k) - (∑ r, ∑ f, quadraticForm (P r).offset (v r f)) +
    ∑ i, let residual := c i + (∑ k, μ k * A k i) -
              (∑ r, ∑ f, quadraticForm ((P r).coeff i) (v r f))
         min (residual * ℓ i) (residual * u i)

/-- Outer-product dual factors and nonnegative linear multipliers give a primal lower bound. -/
theorem lp_sdp_dual_certificate_sound (A : κ → ι → ℝ) (b : κ → ℝ) (P : γ → AffineCone ι)
    (ℓ u c : ι → ℝ) (μ : κ → ℝ) (width : γ → ℕ)
    (v : (r : γ) → Fin (width r) → Fin (P r).size → ℝ) (z : ι → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hA : ∀ k, (∑ i, A k i * z i) ≤ b k)
    (hP : ∀ r w, 0 ≤ quadraticForm ((P r).eval z) w)
    (hbox : ∀ i, ℓ i ≤ z i ∧ z i ≤ u i) :
    lpSdpDualValue A b P ℓ u c μ width v ≤ ∑ i, c i * z i := by
  let residual (i : ι) := c i + (∑ k, μ k * A k i) -
    (∑ r, ∑ f, quadraticForm ((P r).coeff i) (v r f))
  have hmin : (∑ i, min (residual i * ℓ i) (residual i * u i)) ≤ ∑ i, residual i * z i := by
    apply Finset.sum_le_sum
    intro i _
    rcases le_total 0 (residual i) with hp | hn
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hbox i).1 hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hbox i).2 hn)
  have hlinear : (∑ k, μ k * (∑ i, A k i * z i)) ≤ ∑ k, μ k * b k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hA k) (hμ k)
  have hcones : 0 ≤ ∑ r, ∑ f, quadraticForm ((P r).eval z) (v r f) :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun f _ => hP r (v r f)
  have hlinearExpand :
      (∑ i, (∑ k, μ k * A k i) * z i) = ∑ k, μ k * (∑ i, A k i * z i) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hconeExpand :
      (∑ r, ∑ f, quadraticForm ((P r).eval z) (v r f)) =
        (∑ r, ∑ f, quadraticForm (P r).offset (v r f)) +
          ∑ i, (∑ r, ∑ f, quadraticForm ((P r).coeff i) (v r f)) * z i := by
    simp only [_ljp_Conjectures_MorseAnd2DLJ_GeneralSoundnessKernel_quadraticForm_eval, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    conv_lhs =>
      enter [2, r]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hconeExpand] at hcones
  have hexpand : (∑ i, residual i * z i) = (∑ i, c i * z i) +
      (∑ k, μ k * (∑ i, A k i * z i)) -
        (∑ i, (∑ r, ∑ f, quadraticForm ((P r).coeff i) (v r f)) * z i) := by
    simp only [residual, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hlinearExpand]
  rw [hexpand] at hmin
  change -(∑ k, μ k * b k) - (∑ r, ∑ f, quadraticForm (P r).offset (v r f)) +
    (∑ i, min (residual i * ℓ i) (residual i * u i)) ≤ _
  linarith only [hmin, hlinear, hcones]

theorem farkas_infeasibility_sound (A : κ → ι → ℝ) (b : κ → ℝ) (P : γ → AffineCone ι)
    (ℓ u : ι → ℝ) (μ : κ → ℝ) (width : γ → ℕ)
    (v : (r : γ) → Fin (width r) → Fin (P r).size → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hdual : 0 < lpSdpDualValue A b P ℓ u (fun _ => 0) μ width v) :
    ¬ ∃ z : ι → ℝ, (∀ k, (∑ i, A k i * z i) ≤ b k) ∧
      (∀ r w, 0 ≤ quadraticForm ((P r).eval z) w) ∧ (∀ i, ℓ i ≤ z i ∧ z i ≤ u i) := by
  rintro ⟨z, hA, hP, hbox⟩
  have h := lp_sdp_dual_certificate_sound A b P ℓ u (fun _ => 0) μ width v z hμ hA hP hbox
  simp only [zero_mul, Finset.sum_const_zero] at h
  exact (not_lt_of_ge h) hdual

/-- Exact cancellation of the linear residual gives a lower bound without box constraints. -/
theorem lp_sdp_dual_certificate_sound_of_zero_residual
    (A : κ → ι → ℝ) (b : κ → ℝ) (P : γ → AffineCone ι) (c : ι → ℝ)
    (μ : κ → ℝ) (width : γ → ℕ)
    (v : (r : γ) → Fin (width r) → Fin (P r).size → ℝ) (z : ι → ℝ)
    (hμ : ∀ k, 0 ≤ μ k) (hA : ∀ k, (∑ i, A k i * z i) ≤ b k)
    (hP : ∀ r w, 0 ≤ quadraticForm ((P r).eval z) w)
    (hres : ∀ i, c i + (∑ k, μ k * A k i) -
      (∑ r, ∑ f, quadraticForm ((P r).coeff i) (v r f)) = 0) :
    -(∑ k, μ k * b k) - (∑ r, ∑ f, quadraticForm (P r).offset (v r f)) ≤
      ∑ i, c i * z i := by
  have h := lp_sdp_dual_certificate_sound A b P z z c μ width v z hμ hA hP
    (fun _ => ⟨le_rfl, le_rfl⟩)
  simpa only [lpSdpDualValue, hres, zero_mul, min_self, Finset.sum_const_zero, add_zero] using h

end DualCertificates
end
end GeneralSoundnessKernel
