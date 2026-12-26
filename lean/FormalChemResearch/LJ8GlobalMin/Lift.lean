module

public import FormalChemResearch.LJ8GlobalMin.Cuts

/-!
# The squared-distance lift and quadratic rows

The certificate layer represents every configuration `X : Config 3 8` by the
29-vector `z X = (1, q₀, …, q₂₇)`, where `qₑ = sqDist X a b` runs over the 28
unordered particle pairs in lexicographic order.  A quadratic row is an integer
matrix `R : Fin 29 → Fin 29 → ℤ` evaluating to `∑ a b, R a b * z a * z b`.

This module provides:

* the 29-vector `zOf` and the 28-edge table;
* the bilinear evaluation `qeval` with its algebraic laws;
* the box lower-bound `rowLower` and its soundness;
* the always-nonnegative Gram form `gramForm` and tensor form `tensorMatrix`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-! ### The 28-edge table -/

/-- The lexicographically ordered edges of `K₈`. -/
def edgeList : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
   (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
   (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
   (3, 4), (3, 5), (3, 6), (3, 7),
   (4, 5), (4, 6), (4, 7),
   (5, 6), (5, 7),
   (6, 7)]

theorem edgeList_length : edgeList.length = 28 := rfl

/-- The `e`-th edge. -/
def edgeAt (e : Fin 28) : Fin 8 × Fin 8 :=
  edgeList.get ⟨e.val, by rw [edgeList_length]; exact e.isLt⟩

theorem edgeAt_lt (e : Fin 28) : (edgeAt e).1 < (edgeAt e).2 := by
  revert e
  decide +kernel

/-- The lexicographic edge number of a pair of particles (symmetric, `0` on the diagonal). -/
def edgeNum (i j : Fin 8) : ℕ :=
  if i = j then 0
  else (natMin i.val j.val * (15 - natMin i.val j.val)) / 2 +
    natMax i.val j.val - natMin i.val j.val - 1
where
  natMin (a b : ℕ) := if a ≤ b then a else b
  natMax (a b : ℕ) := if a ≤ b then b else a

theorem edgeNum_lt (i j : Fin 8) : edgeNum i j < 28 := by
  revert i j
  decide +kernel

/-- Edge number as an element of `Fin 28`. -/
def edgeIdx (i j : Fin 8) : Fin 28 := ⟨edgeNum i j, edgeNum_lt i j⟩

theorem edgeAt_edgeIdx (i j : Fin 8) (h : i ≠ j) :
    edgeAt (edgeIdx i j) = (i, j) ∨ edgeAt (edgeIdx i j) = (j, i) := by
  revert i j
  decide +kernel

/-- The 29-vector `z X = (1, q₀, …, q₂₇)`. -/
def zOf (X : Config 3 8) : Fin 29 → ℝ :=
  Fin.cases 1 (fun e => sqDist X (edgeAt e).1 (edgeAt e).2)

theorem zOf_zero (X : Config 3 8) : zOf X 0 = 1 := rfl

theorem zOf_succ (X : Config 3 8) (e : Fin 28) :
    zOf X e.succ = sqDist X (edgeAt e).1 (edgeAt e).2 := rfl

theorem zOf_pos (X : Config 3 8) (hf : CollisionFree X) :
    ∀ i : Fin 29, 0 < zOf X i := by
  intro i
  cases i using Fin.cases with
  | zero => rw [zOf_zero]; norm_num
  | succ e => rw [zOf_succ]; exact hf _ _ (ne_of_lt (edgeAt_lt e))

theorem zOf_le_nine (X : Config 3 8)
    (hbox : ∀ e : Fin 28, sqDist X (edgeAt e).1 (edgeAt e).2 ≤ 9) (i : Fin 29) :
    zOf X i ≤ 9 := by
  cases i using Fin.cases with
  | zero => rw [zOf_zero]; norm_num
  | succ e => rw [zOf_succ]; exact hbox e

/-! ### Forms and quadratic rows -/

/-- A linear form in `z = (1, q₀, …, q₂₇)`. -/
abbrev Form := Fin 29 → ℤ

/-- Evaluation of a form at a lift vector. -/
def evalForm (u : Form) (z : Fin 29 → ℝ) : ℝ := ∑ i, (u i : ℝ) * z i

/-- A quadratic row in the lift: coefficients of `z a * z b`. -/
abbrev Row := Fin 29 → Fin 29 → ℤ

/-- Evaluation of a quadratic row. -/
def qeval (R : Row) (z : Fin 29 → ℝ) : ℝ := ∑ a, ∑ b, (R a b : ℝ) * z a * z b

/-- The outer-product row of two linear forms. -/
def outer (u v : Form) : Row := fun a b => u a * v b

theorem qeval_outer (u v : Form) (z : Fin 29 → ℝ) :
    qeval (outer u v) z = evalForm u z * evalForm v z := by
  unfold qeval outer evalForm
  rw [Finset.sum_mul_sum]
  simp only [Int.cast_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem qeval_zero (z : Fin 29 → ℝ) : qeval (fun _ _ => 0) z = 0 := by
  simp [qeval]

theorem qeval_scale (c : ℤ) (R : Row) (z : Fin 29 → ℝ) :
    qeval (fun a b => c * R a b) z = (c : ℝ) * qeval R z := by
  unfold qeval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  push_cast
  ring

theorem qeval_add (R S : Row) (z : Fin 29 → ℝ) :
    qeval (fun a b => R a b + S a b) z = qeval R z + qeval S z := by
  unfold qeval
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem qeval_sub (R S : Row) (z : Fin 29 → ℝ) :
    qeval (fun a b => R a b - S a b) z = qeval R z - qeval S z := by
  unfold qeval
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private theorem sum_swap4 (F : Fin 29 → Fin 29 → Fin 28 → Fin 28 → ℝ) :
    (∑ a, ∑ b, ∑ e, ∑ f, F a b e f) = ∑ e, ∑ f, ∑ a, ∑ b, F a b e f := by
  calc
    ∑ a, ∑ b, ∑ e, ∑ f, F a b e f
      = ∑ a, ∑ e, ∑ b, ∑ f, F a b e f := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
    _ = ∑ e, ∑ a, ∑ b, ∑ f, F a b e f := by rw [Finset.sum_comm]
    _ = ∑ e, ∑ a, ∑ f, ∑ b, F a b e f := by
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
    _ = ∑ e, ∑ f, ∑ a, ∑ b, F a b e f := by
          apply Finset.sum_congr rfl; intro e _
          rw [Finset.sum_comm]

theorem qeval_linear_comb (c : Fin 28 → Fin 28 → ℤ) (M : Fin 28 → Fin 28 → Row)
    (z : Fin 29 → ℝ) :
    qeval (fun a b => ∑ e : Fin 28, ∑ f : Fin 28, c e f * M e f a b) z =
      ∑ e : Fin 28, ∑ f : Fin 28, (c e f : ℝ) * qeval (M e f) z := by
  unfold qeval
  dsimp only
  calc
    (∑ a, ∑ b, ((∑ e : Fin 28, ∑ f : Fin 28, c e f * M e f a b : ℤ) : ℝ) * z a * z b)
      = ∑ a, ∑ b, ∑ e, ∑ f, (c e f : ℝ) * ((M e f a b : ℝ) * z a * z b) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro f _
          ring
    _ = ∑ e, ∑ f, ∑ a, ∑ b, (c e f : ℝ) * ((M e f a b : ℝ) * z a * z b) :=
          sum_swap4 (fun a b e f => (c e f : ℝ) * ((M e f a b : ℝ) * z a * z b))
    _ = ∑ e, ∑ f, (c e f : ℝ) * ∑ a, ∑ b, (M e f a b : ℝ) * z a * z b := by
          apply Finset.sum_congr rfl; intro e _
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]

/-- Basis one-hot form at coordinate `a`. -/
def unitForm (a : Fin 29) : Form := fun i => if i = a then (1 : ℤ) else 0

theorem evalForm_unitForm (a : Fin 29) (z : Fin 29 → ℝ) :
    evalForm (unitForm a) z = z a := by
  unfold evalForm unitForm
  simp

/-- Form of the squared distance between particles `i` and `j` (zero on the diagonal). -/
def pairForm (i j : Fin 8) : Form :=
  if i = j then 0 else unitForm (edgeIdx i j).succ

theorem evalForm_pairForm (X : Config 3 8) (i j : Fin 8) :
    evalForm (pairForm i j) (zOf X) = sqDist X i j := by
  unfold pairForm
  by_cases hij : i = j
  · subst hij
    simp [evalForm, sqDist, dotProduct]
  · simp only [hij, ite_false]
    rw [evalForm_unitForm]
    rw [zOf_succ]
    rcases edgeAt_edgeIdx i j hij with h | h
    · rw [h]
    · rw [h, sqDist_comm]

theorem evalForm_add (u v : Form) (z : Fin 29 → ℝ) :
    evalForm (fun i => u i + v i) z = evalForm u z + evalForm v z := by
  unfold evalForm
  simp only [Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem evalForm_sub (u v : Form) (z : Fin 29 → ℝ) :
    evalForm (fun i => u i - v i) z = evalForm u z - evalForm v z := by
  unfold evalForm
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem evalForm_neg (u : Form) (z : Fin 29 → ℝ) :
    evalForm (fun i => -u i) z = -evalForm u z := by
  unfold evalForm
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- Contrast form for a pair of edges: `(-e, -f)` contrast of squared distances. -/
def contrastForm (e f : Fin 28) : Form :=
  fun i => pairForm (edgeAt e).1 (edgeAt f).2 i + pairForm (edgeAt e).2 (edgeAt f).1 i -
    pairForm (edgeAt e).1 (edgeAt f).1 i - pairForm (edgeAt e).2 (edgeAt f).2 i

theorem evalForm_contrastForm (X : Config 3 8) (e f : Fin 28) :
    evalForm (contrastForm e f) (zOf X) =
      2 * coordDot (edgeVec8 X ⟨edgeAt e, edgeAt_lt e⟩) (edgeVec8 X ⟨edgeAt f, edgeAt_lt f⟩) := by
  unfold contrastForm
  rw [evalForm_sub, evalForm_sub, evalForm_add]
  simp only [evalForm_pairForm]
  have h := edge_inner_eq_sqDist8 X ⟨edgeAt e, edgeAt_lt e⟩ ⟨edgeAt f, edgeAt_lt f⟩
  linarith only [h]

/-- Bijection between the 28 lexicographically ordered edges and the edge subtype. -/
def edgeEquiv : Fin 28 ≃ Edge8 where
  toFun e := ⟨edgeAt e, edgeAt_lt e⟩
  invFun p := edgeIdx p.val.1 p.val.2
  left_inv e := by
    revert e
    decide +kernel
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have h := edgeAt_edgeIdx i j hne
    rcases h with h | h
    · exact Subtype.ext h
    · have hlt := edgeAt_lt (edgeIdx i j)
      rw [h] at hlt
      exact False.elim (lt_asymm hij hlt)

theorem traceless_tensor_gram_psd28 (X : Config 3 8) (α : Fin 28 → ℝ) :
    0 ≤ ∑ e : Fin 28, ∑ f : Fin 28, α e * α f *
      (coordDot (edgeVec8 X ⟨edgeAt e, edgeAt_lt e⟩) (edgeVec8 X ⟨edgeAt f, edgeAt_lt f⟩) ^ 2 -
        edgeSqDist8 X ⟨edgeAt e, edgeAt_lt e⟩ *
          edgeSqDist8 X ⟨edgeAt f, edgeAt_lt f⟩ / 3) := by
  have h := traceless_tensor_gram_psd8 X (fun p : Edge8 => α (edgeEquiv.symm p))
  calc
    0 ≤ ∑ p : Edge8, ∑ q : Edge8, α (edgeEquiv.symm p) * α (edgeEquiv.symm q) *
          (coordDot (edgeVec8 X p) (edgeVec8 X q) ^ 2 -
            edgeSqDist8 X p * edgeSqDist8 X q / 3) := h
    _ = ∑ e : Fin 28, ∑ f : Fin 28, α e * α f *
          (coordDot (edgeVec8 X ⟨edgeAt e, edgeAt_lt e⟩)
              (edgeVec8 X ⟨edgeAt f, edgeAt_lt f⟩) ^ 2 -
            edgeSqDist8 X ⟨edgeAt e, edgeAt_lt e⟩ *
              edgeSqDist8 X ⟨edgeAt f, edgeAt_lt f⟩ / 3) := by
      rw [← Equiv.sum_comp edgeEquiv (fun p : Edge8 =>
        ∑ q : Edge8, α (edgeEquiv.symm p) * α (edgeEquiv.symm q) *
          (coordDot (edgeVec8 X p) (edgeVec8 X q) ^ 2 -
            edgeSqDist8 X p * edgeSqDist8 X q / 3))]
      apply Finset.sum_congr rfl
      intro e _
      rw [← Equiv.sum_comp edgeEquiv (fun q : Edge8 =>
        α (edgeEquiv.symm (edgeEquiv e)) * α (edgeEquiv.symm q) *
          (coordDot (edgeVec8 X (edgeEquiv e)) (edgeVec8 X q) ^ 2 -
            edgeSqDist8 X (edgeEquiv e) * edgeSqDist8 X q / 3))]
      apply Finset.sum_congr rfl
      intro f _
      simp only [Equiv.symm_apply_apply]
      rfl

/-- Tensor quadratic row for the traceless-tensor Gram cut. -/
def tensorMatrix (v : Fin 28 → ℤ) : Row :=
  fun a b => ∑ e : Fin 28, ∑ f : Fin 28,
    (v e * v f) * (3 * contrastForm e f a * contrastForm e f b -
      4 * pairForm (edgeAt e).1 (edgeAt e).2 a * pairForm (edgeAt f).1 (edgeAt f).2 b)

theorem tensorMatrix_nonneg (X : Config 3 8) (v : Fin 28 → ℤ) :
    0 ≤ qeval (tensorMatrix v) (zOf X) := by
  unfold tensorMatrix
  rw [qeval_linear_comb]
  have hterm (e f : Fin 28) :
      qeval (fun a b => 3 * contrastForm e f a * contrastForm e f b -
        4 * pairForm (edgeAt e).1 (edgeAt e).2 a * pairForm (edgeAt f).1 (edgeAt f).2 b)
          (zOf X) =
        3 * (evalForm (contrastForm e f) (zOf X)) ^ 2 -
          4 * sqDist X (edgeAt e).1 (edgeAt e).2 * sqDist X (edgeAt f).1 (edgeAt f).2 := by
    have h1 : (fun a b => 3 * contrastForm e f a * contrastForm e f b -
        4 * pairForm (edgeAt e).1 (edgeAt e).2 a * pairForm (edgeAt f).1 (edgeAt f).2 b) =
        fun a b => (fun a b => (3 : ℤ) * outer (contrastForm e f) (contrastForm e f) a b) a b -
          (fun a b => (4 : ℤ) * outer (pairForm (edgeAt e).1 (edgeAt e).2)
            (pairForm (edgeAt f).1 (edgeAt f).2) a b) a b := by
      funext a b
      simp only [outer]
      ring
    rw [h1, qeval_sub, qeval_scale, qeval_scale, qeval_outer, qeval_outer]
    rw [evalForm_pairForm, evalForm_pairForm]
    push_cast
    ring
  simp_rw [hterm]
  have hpsd := traceless_tensor_gram_psd28 X (fun e => (v e : ℝ))
  have heq :
      (∑ e : Fin 28, ∑ f : Fin 28, ((v e * v f : ℤ) : ℝ) *
        (3 * (evalForm (contrastForm e f) (zOf X)) ^ 2 -
          4 * sqDist X (edgeAt e).1 (edgeAt e).2 * sqDist X (edgeAt f).1 (edgeAt f).2)) =
      (12 : ℝ) * ∑ e : Fin 28, ∑ f : Fin 28, ((v e : ℝ) * (v f : ℝ)) *
        (coordDot (edgeVec8 X ⟨edgeAt e, edgeAt_lt e⟩) (edgeVec8 X ⟨edgeAt f, edgeAt_lt f⟩) ^ 2 -
          sqDist X (edgeAt e).1 (edgeAt e).2 * sqDist X (edgeAt f).1 (edgeAt f).2 / 3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [evalForm_contrastForm]
    push_cast
    ring
  rw [heq]
  exact mul_nonneg (by norm_num) hpsd

/-! ### Box lower bounds on rows -/

/-- Lower endpoint for a product of lift coordinates. -/
def loBound (a b : Fin 29) : ℤ :=
  if a = 0 ∧ b = 0 then 1 else 0

/-- Upper endpoint for a product of lift coordinates. -/
def hiBound (a b : Fin 29) : ℤ :=
  if a = 0 ∧ b = 0 then 1 else if a = 0 ∨ b = 0 then 9 else 81

/-- Certificate lower bound for a row on the ambient sublevel box. -/
def rowLower (R : Row) : ℤ :=
  ∑ a : Fin 29, ∑ b : Fin 29,
    if 0 ≤ R a b then R a b * loBound a b else R a b * hiBound a b

private theorem zOf_mul_bounds (X : Config 3 8) (hf : CollisionFree X)
    (hbox : ∀ e : Fin 28, sqDist X (edgeAt e).1 (edgeAt e).2 ≤ 9) (a b : Fin 29) :
    (loBound a b : ℝ) ≤ zOf X a * zOf X b ∧ zOf X a * zOf X b ≤ (hiBound a b : ℝ) := by
  have hpos : ∀ i, 0 ≤ zOf X i := fun i => (zOf_pos X hf i).le
  have hle : ∀ i, zOf X i ≤ 9 := zOf_le_nine X hbox
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst ha; subst hb
    simp [loBound, hiBound, zOf_zero]
  · subst ha
    have hbne : b ≠ 0 := hb
    have hlo : loBound 0 b = 0 := by simp [loBound, hbne]
    have hhi : hiBound 0 b = 9 := by simp [hiBound, hbne]
    rw [hlo, hhi, zOf_zero, one_mul]
    norm_num
    exact ⟨hpos b, hle b⟩
  · subst hb
    have hane : a ≠ 0 := ha
    have hlo : loBound a 0 = 0 := by simp [loBound, hane]
    have hhi : hiBound a 0 = 9 := by simp [hiBound, hane]
    rw [hlo, hhi, zOf_zero, mul_one]
    norm_num
    exact ⟨hpos a, hle a⟩
  · have hane : a ≠ 0 := ha
    have hbne : b ≠ 0 := hb
    have hlo : loBound a b = 0 := by simp [loBound, hane, hbne]
    have hhi : hiBound a b = 81 := by simp [hiBound, hane, hbne]
    rw [hlo, hhi]
    norm_num
    constructor
    · exact mul_nonneg (hpos a) (hpos b)
    · have h3 := hle a
      have h4 := hle b
      have h2 := hpos b
      have hmul := mul_le_mul h3 h4 h2 (by norm_num : (0 : ℝ) ≤ 9)
      norm_num at hmul ⊢
      linarith

/-- Soundness of the box lower bound for a quadratic row. -/
theorem rowLower_sound (X : Config 3 8) (hf : CollisionFree X)
    (hbox : ∀ e : Fin 28, sqDist X (edgeAt e).1 (edgeAt e).2 ≤ 9) (R : Row) :
    (rowLower R : ℝ) ≤ qeval R (zOf X) := by
  unfold rowLower qeval
  push_cast
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  have hb := zOf_mul_bounds X hf hbox a b
  split_ifs with h
  · have h' : (R a b : ℝ) ≥ 0 := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left hb.1 h'
    simpa only [mul_assoc] using h2
  · have h' : (R a b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    have h2 := mul_le_mul_of_nonpos_left hb.2 h'
    simpa only [mul_assoc] using h2

end FormalChemResearch.LJ8GlobalMin
