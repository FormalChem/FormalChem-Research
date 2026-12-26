module

public import FormalChemResearch.LJ8GlobalMin.Sublevel

/-!
# Pure-Lean dual / Farkas / order tree replay checker

This module implements the kernel-checked soundness theorem for the archived
rational tree certificates.  Each configuration `X` is represented by the
28-vector `qOf X` of squared distances, with the lift `zOf X = zOfQ (qOf X) ∈ ℝ²⁹`.

A *dual* (or *Farkas*) leaf carries:
* per-edge integer scalars `(c, x, y)` together with a common virial multiplier `v`
  and cut lists `cuts` for the Bernstein substitution;
* a list of nonnegative quadratic terms (`pos`, `square`, `tensor`, `gram`,
  `loc`), each carrying an integer refit weight `w`; `gram` and `loc`
  cover the archived centred-Gram factors (`gram_ok`).

The checker `checkDual` verifies, using integer arithmetic only, that the
scalar intervals cover the leaf box and that the residual quadratic row has a
strictly positive lower bound on the ambient sublevel box.  `dualCert_sound`
turns a successful check into a contradiction with collision-freeness,
stationarity, the energy ceiling and the leaf box.

An *order* leaf carries two edge indices `(i, j)` whose archived ordering
hypothesis `q_j ≤ q_i` contradicts the leaf box.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-! ### Squared-distance vectors and their sums -/

/-- The 28-vector of squared distances indexed by the edge table. -/
def qOf (X : Config 3 8) : Fin 28 → ℝ :=
  fun e => sqDist X (edgeAt e).1 (edgeAt e).2

/-- Lift of an arbitrary 28-vector. -/
def zOfQ (q : Fin 28 → ℝ) : Fin 29 → ℝ := Fin.cases 1 q

theorem zOf_eq_zOfQ (X : Config 3 8) : zOf X = zOfQ (qOf X) := rfl

/-- Transport of a sum over the 28 edges to the unordered-pair sum. -/
theorem sum_qOf_eq (f : ℝ → ℝ) (X : Config 3 8) :
    (∑ e : Fin 28, f (qOf X e)) =
      ∑ p ∈ unorderedPairs 8, f (sqDist X p.1 p.2) := by
  have h1 : (∑ e : Fin 28, f (qOf X e)) =
      ∑ p : Edge8, f (sqDist X p.val.1 p.val.2) := by
    rw [← Equiv.sum_comp edgeEquiv (fun p : Edge8 => f (sqDist X p.val.1 p.val.2))]
    rfl
  rw [h1]
  refine Finset.sum_bij (fun (p : Edge8) _ => p.val) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro q hq
    exact ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    rfl

theorem sum_qOf_ljPair (X : Config 3 8) :
    (∑ e : Fin 28, ljPair (qOf X e)) = energy 8 X := by
  rw [sum_qOf_eq, energy_eq_sum_unordered]

theorem sum_qOf_tau_zero {X : Config 3 8} (hs : Stationary 8 X) :
    (∑ e : Fin 28, tau (qOf X e)) = 0 := by
  rw [sum_qOf_eq]
  have h := stationary_virial_identity X hs.dilation
  unfold tau
  rw [← Finset.mul_sum]
  have h' : (∑ p ∈ unorderedPairs 8,
      ((sqDist X p.1 p.2)⁻¹ ^ 6 - (sqDist X p.1 p.2)⁻¹ ^ 3)) = 0 := h
  rw [h', mul_zero]

/-! ### Scaled box endpoints -/

/-- Floor of `10⁸` times an interval lower endpoint. -/
def scaledLo (I : QInterval) : ℤ := ⌊(I.lo : ℝ) * (scaleD : ℝ)⌋

/-- Ceiling of `10⁸` times an interval upper endpoint. -/
def scaledHi (I : QInterval) : ℤ := ⌈(I.hi : ℝ) * (scaleD : ℝ)⌉

theorem scaledLo_le {I : QInterval} {q : ℝ} (h : I.mem q) :
    (scaledLo I : ℝ) ≤ (scaleD : ℝ) * q := by
  calc (scaledLo I : ℝ) ≤ (I.lo : ℝ) * (scaleD : ℝ) := Int.floor_le _
    _ ≤ q * (scaleD : ℝ) := mul_le_mul_of_nonneg_right h.1 scaleD_pos.le
    _ = (scaleD : ℝ) * q := by ring

theorem le_scaledHi {I : QInterval} {q : ℝ} (h : I.mem q) :
    (scaleD : ℝ) * q ≤ (scaledHi I : ℝ) := by
  calc (scaleD : ℝ) * q = q * (scaleD : ℝ) := by ring
    _ ≤ (I.hi : ℝ) * (scaleD : ℝ) := mul_le_mul_of_nonneg_right h.2 scaleD_pos.le
    _ ≤ (scaledHi I : ℝ) := Int.le_ceil _

/-! ### The target row -/

/-- The integer constant `12 · 10⁴⁰` multiplying the energy in scalar certificates. -/
def Uconst : ℤ := 12 * 10 ^ 40

/-- `K = (12 · 10⁴⁰) · (-U8)`. -/
def K : ℤ := 2378578703058000000000000000000000000000000

theorem K_eq_real : (K : ℝ) = (Uconst : ℝ) * (-U8) := by
  unfold K Uconst U8
  norm_num

/-- Target quadratic row `K - ∑ᵢ (cᵢ + xᵢ qᵢ + yᵢ qᵢ²)` in matrix form. -/
def targetRow (c x y : Fin 28 → ℤ) : Row :=
  Fin.cases
    (Fin.cases (K - ∑ i : Fin 28, c i) (fun j => -x j))
    (fun i => Fin.cases 0 (fun j => if i = j then -y i else 0))

theorem qeval_targetRow (c x y : Fin 28 → ℤ) (X : Config 3 8) :
    qeval (targetRow c x y) (zOf X) =
      (K : ℝ) - ∑ i : Fin 28,
        ((c i : ℝ) + (x i : ℝ) * qOf X i + (y i : ℝ) * (qOf X i) ^ 2) := by
  unfold qeval
  rw [Fin.sum_univ_succ]
  have h0 : (∑ b : Fin 29, (targetRow c x y 0 b : ℝ) * zOf X 0 * zOf X b) =
      ((K - ∑ i : Fin 28, c i : ℤ) : ℝ) +
        ∑ j : Fin 28, (-(x j : ℝ)) * qOf X j := by
    rw [Fin.sum_univ_succ]
    simp only [targetRow, Fin.cases_zero, Fin.cases_succ, zOf_zero, zOf_eq_zOfQ, zOfQ,
      Int.cast_add, Int.cast_sub, Int.cast_neg, mul_one, Fin.sum_univ_succ]
  have hi (i : Fin 28) :
      (∑ b : Fin 29, (targetRow c x y i.succ b : ℝ) * zOf X i.succ * zOf X b) =
      (-(y i : ℝ)) * qOf X i * qOf X i := by
    rw [Fin.sum_univ_succ]
    simp only [targetRow, Fin.cases_zero, Fin.cases_succ, zOf_zero, zOf_eq_zOfQ, zOfQ,
      Int.cast_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have h : ¬ (i = j) := fun hh => hji hh.symm
      simp [h]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  rw [h0]
  simp_rw [hi]
  have hK : ((K - ∑ i : Fin 28, c i : ℤ) : ℝ) = (K : ℝ) - ∑ i : Fin 28, (c i : ℝ) := by
    push_cast; ring
  rw [hK]
  have h1 : (∑ j : Fin 28, -(x j : ℝ) * qOf X j) =
      -(∑ j : Fin 28, (x j : ℝ) * qOf X j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have h2 : (∑ x : Fin 28, -(y x : ℝ) * qOf X x * qOf X x) =
      -(∑ x : Fin 28, (y x : ℝ) * (qOf X x) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-! ### Facts and terms -/

/-- Elementary nonnegative factoring facts available at a leaf. -/
inductive Fact where
  | low (e : Fin 28)
  | high (e : Fin 28)
  | ord (i j : Fin 28)
  | one
  deriving DecidableEq

/-- Linear form represented by a fact. -/
def factForm (B : Box 28) : Fact → Form
  | .low e => fun k => Fin.cases (-scaledLo (B e)) (fun j => if j = e then scaleD else 0) k
  | .high e => fun k => Fin.cases (scaledHi (B e)) (fun j => if j = e then -scaleD else 0) k
  | .ord i j => fun k => Fin.cases 0
      (fun m => (if m = i then (1 : ℤ) else 0) - (if m = j then 1 else 0)) k
  | .one => fun k => Fin.cases 1 (fun _ => 0) k

theorem evalForm_factForm_low (B : Box 28) (e : Fin 28) (q : Fin 28 → ℝ) :
    evalForm (factForm B (.low e)) (zOfQ q) = -(scaledLo (B e) : ℝ) + (scaleD : ℝ) * q e := by
  unfold evalForm factForm
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zOfQ, Int.cast_neg, mul_one,
    Int.cast_ite, Int.cast_zero]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hje
    simp [hje]
  · intro he
    exact absurd (Finset.mem_univ e) he

theorem evalForm_factForm_high (B : Box 28) (e : Fin 28) (q : Fin 28 → ℝ) :
    evalForm (factForm B (.high e)) (zOfQ q) = (scaledHi (B e) : ℝ) - (scaleD : ℝ) * q e := by
  unfold evalForm factForm
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zOfQ, mul_one,
    Int.cast_ite, Int.cast_neg, Int.cast_zero]
  rw [Finset.sum_eq_single e]
  · simp
    ring
  · intro j _ hje
    simp [hje]
  · intro he
    exact absurd (Finset.mem_univ e) he

theorem evalForm_factForm_ord (B : Box 28) (i j : Fin 28) (q : Fin 28 → ℝ) :
    evalForm (factForm B (.ord i j)) (zOfQ q) = q i - q j := by
  unfold evalForm factForm
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zOfQ, Int.cast_zero, zero_mul, zero_add,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hsplit : (∑ m : Fin 28,
      ((if m = i then (1 : ℝ) else 0) - (if m = j then 1 else 0)) * q m) =
      (∑ m : Fin 28, (if m = i then (1 : ℝ) else 0) * q m) -
      (∑ m : Fin 28, (if m = j then (1 : ℝ) else 0) * q m) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hsplit]
  have h1 : (∑ m : Fin 28, (if m = i then (1 : ℝ) else 0) * q m) = q i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi
      simp [hmi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ m : Fin 28, (if m = j then (1 : ℝ) else 0) * q m) = q j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      simp [hmj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]

theorem evalForm_factForm_one (B : Box 28) (q : Fin 28 → ℝ) :
    evalForm (factForm B .one) (zOfQ q) = 1 := by
  unfold evalForm factForm
  rw [Fin.sum_univ_succ]
  simp [zOfQ]


/-- Integer centred Gram weights: seven free coefficients and the negative sum. -/
def gramWeightInt (v : Fin 7 → ℤ) : Fin 8 → ℤ :=
  fun i => if h : i.val < 7 then v ⟨i.val, h⟩ else -∑ k : Fin 7, v k

/-- The always-nonnegative Gram form in `z = (1, q₀, …, q₂₇)`. -/
def gramForm (v : Fin 7 → ℤ) : Form :=
  fun k => Fin.cases 0 (fun e =>
    (-2 : ℤ) * gramWeightInt v (edgeAt e).1 * gramWeightInt v (edgeAt e).2) k

/-- The constant form `1`. -/
def oneForm : Form := fun k => Fin.cases 1 (fun _ => 0) k

theorem evalForm_oneForm (X : Config 3 8) : evalForm oneForm (zOf X) = 1 := by
  unfold evalForm oneForm
  rw [Fin.sum_univ_succ]
  simp [zOf]

theorem gramWeight_sum (v : Fin 7 → ℤ) : (∑ i : Fin 8, gramWeightInt v i) = 0 := by
  rw [Fin.sum_univ_castSucc]
  have h (i : Fin 7) : gramWeightInt v i.castSucc = v i := by
    simp [gramWeightInt]
  have hlast : gramWeightInt v (Fin.last 7) = -∑ k : Fin 7, v k := by
    simp [gramWeightInt]
  simp only [h]
  rw [hlast]
  ring

theorem sum_edges8 (F : Fin 8 → Fin 8 → ℝ) :
    (∑ e : Fin 28, F (edgeAt e).1 (edgeAt e).2) =
      ∑ p ∈ unorderedPairs 8, F p.1 p.2 := by
  have h1 : (∑ e : Fin 28, F (edgeAt e).1 (edgeAt e).2) =
      ∑ p : Edge8, F p.val.1 p.val.2 := by
    rw [← Equiv.sum_comp edgeEquiv (fun p : Edge8 => F p.val.1 p.val.2)]
    rfl
  rw [h1]
  refine Finset.sum_bij (fun (p : Edge8) _ => p.val) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro q hq
    exact ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    rfl

theorem evalForm_gramForm (X : Config 3 8) (v : Fin 7 → ℤ) :
    evalForm (gramForm v) (zOf X) =
      ∑ p ∈ unorderedPairs 8,
        (-2 : ℝ) * (gramWeightInt v p.1 : ℝ) * (gramWeightInt v p.2 : ℝ) *
          sqDist X p.1 p.2 := by
  unfold evalForm gramForm zOf
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Int.cast_zero, zero_mul, zero_add, Fin.cases_succ]
  push_cast
  rw [sum_edges8 (fun i j => (-2 : ℝ) * (gramWeightInt v i : ℝ) *
    (gramWeightInt v j : ℝ) * sqDist X i j)]

theorem sum_unordered_two {N : ℕ} {F : Fin N → Fin N → ℝ}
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

theorem gramForm_nonneg (X : Config 3 8) (v : Fin 7 → ℤ) :
    0 ≤ evalForm (gramForm v) (zOf X) := by
  let w : Fin 8 → ℝ := fun i => (gramWeightInt v i : ℝ)
  have hwsum : (∑ i : Fin 8, w i) = 0 := by
    have h := gramWeight_sum v
    have h' : (∑ i : Fin 8, w i) = ((∑ i : Fin 8, gramWeightInt v i : ℤ) : ℝ) := by
      simp [w]
    rw [h', h]
    norm_num
  have hF (i j : Fin 8) :
      (-2 : ℝ) * w i * w j * sqDist X i j =
        (-2 : ℝ) * w i * w j * centeredGram X i i +
        (-2 : ℝ) * w i * w j * centeredGram X j j +
        4 * w i * w j * centeredGram X i j := by
    rw [centered_gram_sqDist]; ring
  have hsumF : (∑ i : Fin 8, ∑ j : Fin 8,
      (-2 : ℝ) * w i * w j * sqDist X i j) =
      4 * ∑ i : Fin 8, ∑ j : Fin 8, w i * w j * centeredGram X i j := by
    have hsplit :
        (∑ i : Fin 8, ∑ j : Fin 8, (-2 : ℝ) * w i * w j * sqDist X i j) =
        (∑ i : Fin 8, ∑ j : Fin 8, (-2 : ℝ) * w i * w j * centeredGram X i i) +
        (∑ i : Fin 8, ∑ j : Fin 8, (-2 : ℝ) * w i * w j * centeredGram X j j) +
        (∑ i : Fin 8, ∑ j : Fin 8, 4 * w i * w j * centeredGram X i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [hF i j]
    have hA : (∑ i : Fin 8, ∑ j : Fin 8, (-2 : ℝ) * w i * w j * centeredGram X i i) = 0 := by
      have h : (∑ i : Fin 8, ∑ j : Fin 8, (-2 : ℝ) * w i * w j * centeredGram X i i) =
          ∑ i : Fin 8, (-2 : ℝ) * w i * centeredGram X i i * (∑ j : Fin 8, w j) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h, hwsum]
      simp
    have hB : (∑ i : Fin 8, ∑ j : Fin 8, (-2 : ℝ) * w i * w j * centeredGram X j j) = 0 := by
      rw [Finset.sum_comm]
      have h : (∑ j : Fin 8, ∑ i : Fin 8, (-2 : ℝ) * w i * w j * centeredGram X j j) =
          ∑ j : Fin 8, (-2 : ℝ) * w j * centeredGram X j j * (∑ i : Fin 8, w i) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h, hwsum]
      simp
    have hC : (∑ i : Fin 8, ∑ j : Fin 8, (4 : ℝ) * w i * w j * centeredGram X i j) =
        4 * ∑ i : Fin 8, ∑ j : Fin 8, w i * w j * centeredGram X i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsplit, hA, hB, hC]
    ring
  have hsymm (i j : Fin 8) :
      (-2 : ℝ) * w i * w j * sqDist X i j = (-2 : ℝ) * w j * w i * sqDist X j i := by
    rw [sqDist_comm X j i]; ring
  have hdiag (i : Fin 8) : (-2 : ℝ) * w i * w i * sqDist X i i = 0 := by
    rw [sqDist_self]; ring
  have h2 := sum_unordered_two (N := 8)
    (F := fun i j => (-2 : ℝ) * w i * w j * sqDist X i j) hsymm hdiag
  rw [evalForm_gramForm]
  have hcast : (∑ p ∈ unorderedPairs 8,
        (-2 : ℝ) * (gramWeightInt v p.1 : ℝ) * (gramWeightInt v p.2 : ℝ) *
          sqDist X p.1 p.2) =
      ∑ p ∈ unorderedPairs 8, (-2 : ℝ) * w p.1 * w p.2 * sqDist X p.1 p.2 := rfl
  rw [hcast]
  have hG := centered_gram_psd X w
  have h4 : 2 * (∑ p ∈ unorderedPairs 8, (-2 : ℝ) * w p.1 * w p.2 * sqDist X p.1 p.2) =
      4 * ∑ i : Fin 8, ∑ j : Fin 8, w i * w j * centeredGram X i j := by
    rw [h2, hsumF]
  linarith only [h4, hG]

/-- Facts that are allowed by the order list. -/
def FactOk (ord : List (Fin 28 × Fin 28)) : Fact → Prop
  | .ord i j => (i, j) ∈ ord
  | _ => True

/-- A nonnegative quadratic term of a leaf certificate.

`gram` is an always-nonnegative centred Gram form (the archived `gram_ok`
factor); `loc` is the product of a box fact with such a Gram form.  The
natural number `w` is the integer refit weight of the term. -/
inductive Term where
  | pos (f g : Fact) (w : ℕ)
  | square (u : Form) (w : ℕ)
  | tensor (v : Fin 28 → ℤ) (w : ℕ)
  | gram (v : Fin 7 → ℤ) (w : ℕ)
  | loc (f : Fact) (v : Fin 7 → ℤ) (w : ℕ)

/-- Each term is allowed if all of its elementary facts are allowed. -/
def TermOk (ord : List (Fin 28 × Fin 28)) : Term → Prop
  | .pos f g _ => FactOk ord f ∧ FactOk ord g
  | .square _ _ => True
  | .tensor _ _ => True
  | .gram _ _ => True
  | .loc f _ _ => FactOk ord f

/-- Matrix row of a term. -/
def termRow (B : Box 28) : Term → Row
  | .pos f g w => fun a b => (w : ℤ) * (factForm B f a * factForm B g b)
  | .square u w => fun a b => (w : ℤ) * (u a * u b)
  | .tensor v w => fun a b => (w : ℤ) * tensorMatrix v a b
  | .gram v w => fun a b => (w : ℤ) * outer (gramForm v) oneForm a b
  | .loc f v w => fun a b => (w : ℤ) * outer (factForm B f) (gramForm v) a b

theorem factForm_nonneg (B : Box 28) (ord : List (Fin 28 × Fin 28)) (q : Fin 28 → ℝ)
    (hbox : ∀ e, (B e).mem (q e)) (hord : ∀ (i j : Fin 28), (i, j) ∈ ord → q j ≤ q i)
    (f : Fact) (hf : FactOk ord f) : 0 ≤ evalForm (factForm B f) (zOfQ q) := by
  cases f with
  | low e =>
    rw [evalForm_factForm_low]
    have h := scaledLo_le (hbox e)
    linarith only [h]
  | high e =>
    rw [evalForm_factForm_high]
    have h := le_scaledHi (hbox e)
    linarith only [h]
  | ord i j =>
    rw [evalForm_factForm_ord]
    exact sub_nonneg.mpr (hord i j hf)
  | one =>
    rw [evalForm_factForm_one]
    norm_num

theorem termRow_nonneg (B : Box 28) (ord : List (Fin 28 × Fin 28)) (X : Config 3 8)
    (hbox : ∀ e, (B e).mem (qOf X e))
    (hord : ∀ (i j : Fin 28), (i, j) ∈ ord → qOf X j ≤ qOf X i)
    (t : Term) (ht : TermOk ord t) : 0 ≤ qeval (termRow B t) (zOf X) := by
  cases t with
  | pos f g w =>
    obtain ⟨hf, hg⟩ := ht
    have hrow : termRow B (.pos f g w) =
        fun a b => (w : ℤ) * (outer (factForm B f) (factForm B g)) a b := rfl
    rw [hrow, qeval_scale, qeval_outer]
    have h1 := factForm_nonneg B ord (qOf X) hbox hord f hf
    have h2 := factForm_nonneg B ord (qOf X) hbox hord g hg
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    exact mul_nonneg hw (mul_nonneg h1 h2)
  | square u w =>
    have hrow : termRow B (.square u w) =
        fun a b => (w : ℤ) * (outer u u) a b := rfl
    rw [hrow, qeval_scale, qeval_outer]
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    exact mul_nonneg hw (mul_self_nonneg _)
  | tensor v w =>
    have hrow : termRow B (.tensor v w) =
        fun a b => (w : ℤ) * tensorMatrix v a b := rfl
    rw [hrow, qeval_scale]
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    exact mul_nonneg hw (tensorMatrix_nonneg X v)
  | gram v w =>
    have hrow : termRow B (.gram v w) =
        fun a b => (w : ℤ) * outer (gramForm v) oneForm a b := rfl
    rw [hrow, qeval_scale, qeval_outer, evalForm_oneForm, mul_one]
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    exact mul_nonneg hw (gramForm_nonneg X v)
  | loc f v w =>
    have hf : FactOk ord f := ht
    have hrow : termRow B (.loc f v w) =
        fun a b => (w : ℤ) * outer (factForm B f) (gramForm v) a b := rfl
    rw [hrow, qeval_scale, qeval_outer]
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have h1 := factForm_nonneg B ord (qOf X) hbox hord f hf
    have h2 := gramForm_nonneg X v
    exact mul_nonneg hw (mul_nonneg h1 h2)

/-- Row sum of a list of terms. -/
def termsRow (B : Box 28) (ts : List Term) : Row :=
  ts.foldr (fun t acc => fun a b => termRow B t a b + acc a b) (fun _ _ => 0)

theorem qeval_termsRow (B : Box 28) (ts : List Term) (z : Fin 29 → ℝ) :
    qeval (termsRow B ts) z = (ts.map (fun t => qeval (termRow B t) z)).sum := by
  induction ts with
  | nil => simp [termsRow, qeval]
  | cons t ts ih =>
    have hstep : termsRow B (t :: ts) =
        fun a b => termRow B t a b + termsRow B ts a b := rfl
    rw [hstep, qeval_add, ih]
    simp

theorem termsRow_nonneg (B : Box 28) (ord : List (Fin 28 × Fin 28)) (X : Config 3 8)
    (hbox : ∀ e, (B e).mem (qOf X e))
    (hord : ∀ (i j : Fin 28), (i, j) ∈ ord → qOf X j ≤ qOf X i)
    (ts : List Term) (hok : ∀ t ∈ ts, TermOk ord t) :
    0 ≤ qeval (termsRow B ts) (zOf X) := by
  rw [qeval_termsRow]
  apply List.sum_nonneg
  intro r hr
  rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
  exact termRow_nonneg B ord X hbox hord t (hok t ht)

/-! ### Dual / Farkas leaf certificates -/

/-- Contents of a dual or Farkas leaf certificate. -/
structure DualCert where
  c : Fin 28 → ℤ
  x : Fin 28 → ℤ
  y : Fin 28 → ℤ
  v : ℤ
  cuts : Fin 28 → List ℤ
  terms : List Term

/-- Scalar certificate attached to edge `i`. -/
def dualScalar (d : DualCert) (i : Fin 28) : Scalar :=
  ⟨d.c i, d.x i, d.y i, Uconst, d.v⟩

/-- Boolean test that a fact is allowed by the order list. -/
def factOkBool (ord : List (Fin 28 × Fin 28)) : Fact → Bool
  | .ord i j => decide ((i, j) ∈ ord)
  | _ => true

theorem factOk_of_bool {ord : List (Fin 28 × Fin 28)} {f : Fact}
    (h : factOkBool ord f = true) : FactOk ord f := by
  cases f with
  | low e => trivial
  | high e => trivial
  | one => trivial
  | ord i j =>
    simp only [factOkBool, decide_eq_true_eq] at h
    exact h

/-- Boolean test that all facts of a term are allowed. -/
def termOkBool (ord : List (Fin 28 × Fin 28)) : Term → Bool
  | .pos f g _ => factOkBool ord f && factOkBool ord g
  | .square _ _ => true
  | .tensor _ _ => true
  | .gram _ _ => true
  | .loc f _ _ => factOkBool ord f

theorem termOk_of_bool {ord : List (Fin 28 × Fin 28)} {t : Term}
    (h : termOkBool ord t = true) : TermOk ord t := by
  cases t with
  | pos f g w =>
    simp only [termOkBool, Bool.and_eq_true] at h
    exact ⟨factOk_of_bool h.1, factOk_of_bool h.2⟩
  | square u w => trivial
  | tensor v w => trivial
  | gram v w => trivial
  | loc f v w => exact factOk_of_bool h

/-- Boolean checker for a dual / Farkas leaf. -/
def checkDual (ord : List (Fin 28 × Fin 28)) (B : Box 28) (d : DualCert) : Bool :=
  decide (0 < rowLower (fun a b => targetRow d.c d.x d.y a b - termsRow B d.terms a b)) &&
  (List.finRange 28).all (fun i =>
    passes (dualScalar d i) (scaledHi (B i)) (scaledLo (B i)) (d.cuts i)) &&
  d.terms.all (termOkBool ord)

/-- Soundness of a dual leaf certificate checked on the box `B`. -/
theorem dualCert_sound (B : Box 28) (ord : List (Fin 28 × Fin 28)) (X : Config 3 8)
    (hf : CollisionFree X) (hs : Stationary 8 X) (hE : energy 8 X ≤ U8)
    (hbox : ∀ e, (B e).mem (qOf X e))
    (hord : ∀ (i j : Fin 28), (i, j) ∈ ord → qOf X j ≤ qOf X i)
    (hD : ∀ e, qOf X e ≤ 9)
    (d : DualCert) (hcheck : checkDual ord B d = true) : False := by
  rw [checkDual, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  obtain ⟨⟨hlow, hcuts⟩, hterms⟩ := hcheck
  have hok : ∀ t ∈ d.terms, TermOk ord t := fun t ht =>
    termOk_of_bool (List.all_eq_true.mp hterms t ht)
  have hlow' : 0 < rowLower (fun a b => targetRow d.c d.x d.y a b - termsRow B d.terms a b) :=
    of_decide_eq_true hlow
  -- per-edge scalar inequalities
  have hscalar (i : Fin 28) :
      0 ≤ (d.c i : ℝ) + (d.x i : ℝ) * qOf X i + (d.y i : ℝ) * (qOf X i) ^ 2 +
        (Uconst : ℝ) * ljPair (qOf X i) + (d.v : ℝ) * tau (qOf X i) := by
    have hmem : (B i).mem (qOf X i) := hbox i
    have hpos : 0 < qOf X i := by
      have := zOf_pos X hf i.succ
      simpa [qOf, zOf_succ] using this
    have hinside : Inside (scaledLo (B i)) (scaledHi (B i)) (qOf X i) :=
      ⟨scaledLo_le hmem, le_scaledHi hmem⟩
    have hpass : passes (dualScalar d i) (scaledHi (B i)) (scaledLo (B i)) (d.cuts i) = true :=
      (List.all_eq_true.mp hcuts) i (List.mem_finRange i)
    have := passes_sound (d.cuts i) hpos hinside hpass
    simpa only [Scalar.val, dualScalar] using this
  -- sum the scalar inequalities
  have hsum_scalar :
      0 ≤ ∑ i : Fin 28, ((d.c i : ℝ) + (d.x i : ℝ) * qOf X i + (d.y i : ℝ) * (qOf X i) ^ 2) +
        (Uconst : ℝ) * (∑ i : Fin 28, ljPair (qOf X i)) +
        (d.v : ℝ) * (∑ i : Fin 28, tau (qOf X i)) := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hscalar i)
    have hrew : (∑ i : Fin 28,
        ((d.c i : ℝ) + (d.x i : ℝ) * qOf X i + (d.y i : ℝ) * (qOf X i) ^ 2 +
          (Uconst : ℝ) * ljPair (qOf X i) + (d.v : ℝ) * tau (qOf X i))) =
        (∑ i : Fin 28, ((d.c i : ℝ) + (d.x i : ℝ) * qOf X i + (d.y i : ℝ) * (qOf X i) ^ 2)) +
          (Uconst : ℝ) * (∑ i : Fin 28, ljPair (qOf X i)) +
          (d.v : ℝ) * (∑ i : Fin 28, tau (qOf X i)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rwa [hrew] at h
  rw [sum_qOf_ljPair, sum_qOf_tau_zero hs, mul_zero, add_zero] at hsum_scalar
  have hUpos : (0 : ℝ) < (Uconst : ℝ) := by unfold Uconst; norm_num
  have hEneg : (Uconst : ℝ) * energy 8 X ≤ -(K : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hE hUpos.le
    rw [show (Uconst : ℝ) * U8 = -(K : ℝ) by rw [K_eq_real]; ring] at h
    exact h
  have htarget_le : qeval (targetRow d.c d.x d.y) (zOf X) ≤ 0 := by
    rw [qeval_targetRow]
    linarith only [hsum_scalar, hEneg]
  have hterms_nonneg : 0 ≤ qeval (termsRow B d.terms) (zOf X) :=
    termsRow_nonneg B ord X hbox hord d.terms hok
  -- numerical row lower bound
  have hlow_sound := rowLower_sound X hf hD
    (fun a b => targetRow d.c d.x d.y a b - termsRow B d.terms a b)
  -- hlow_sound : (rowLower ... : ℝ) ≤ qeval (fun a b => target - terms) (zOf X)
  have hsub : qeval (fun a b => targetRow d.c d.x d.y a b - termsRow B d.terms a b) (zOf X) =
      qeval (targetRow d.c d.x d.y) (zOf X) - qeval (termsRow B d.terms) (zOf X) :=
    qeval_sub _ _ _
  have hpos : (0 : ℝ) < (rowLower (fun a b =>
      targetRow d.c d.x d.y a b - termsRow B d.terms a b) : ℝ) := by
    exact_mod_cast hlow'
  linarith only [hpos, hlow_sound, hsub, htarget_le, hterms_nonneg]

/-! ### Leaf certificates and tree soundness -/

/-- Leaf data attached to a tree leaf. -/
structure LeafCert where
  dual : Option DualCert := none
  order : Option (Fin 28 × Fin 28) := none

/-- Boolean checker for a leaf. -/
def checkLeaf (ord : List (Fin 28 × Fin 28)) (B : Box 28) (kind : LeafKind) (c : LeafCert) :
    Bool :=
  match kind with
  | .dual =>
    match c.dual with
    | some d => checkDual ord B d
    | none => false
  | .farkas =>
    match c.dual with
    | some d => checkDual ord B d
    | none => false
  | .order =>
    match c.order with
    | some (i, j) => decide ((i, j) ∈ ord) && decide (scaledHi (B i) < scaledLo (B j))
    | none => false
  | .quadratic => false
  | .interval => false

/-- Predicate excluded by a leaf: no configuration with the given data fits the box. -/
def LeafPred (ord : List (Fin 28 × Fin 28)) (q : Fin 28 → ℝ) : Prop :=
  ∀ (X : Config 3 8), qOf X = q → CollisionFree X → Stationary 8 X → energy 8 X ≤ U8 →
    (∀ (i j : Fin 28), (i, j) ∈ ord → q j ≤ q i) → (∀ e, q e ≤ 9) → False

/-- Every leaf accepted by `checkLeaf` is excluded on its whole box. -/
theorem checkLeaf_sound (ord : List (Fin 28 × Fin 28)) :
    LeafSound (checkLeaf ord) (LeafPred ord) := by
  intro B kind data hcheck q hqmem X hqX hf hs hE hOrd hD
  subst hqX
  -- helper to extract the dual certificate
  have hdual : ∀ d : DualCert, checkDual ord B d = true → False := by
    intro d hd
    exact dualCert_sound B ord X hf hs hE hqmem hOrd hD d hd
  -- helper to extract an order certificate
  have horder : ∀ (i j : Fin 28), (i, j) ∈ ord → scaledHi (B i) < scaledLo (B j) → False := by
    intro i j hij hlt
    have hi := le_scaledHi (hqmem i)
    have hj := scaledLo_le (hqmem j)
    have hlt' : (scaledHi (B i) : ℝ) < (scaledLo (B j) : ℝ) := by exact_mod_cast hlt
    have hle : qOf X j ≤ qOf X i := hOrd i j hij
    have : (scaleD : ℝ) * qOf X i < (scaleD : ℝ) * qOf X j := by
      linarith only [hi, hj, hlt']
    have hltq : qOf X i < qOf X j := by
      exact (mul_lt_mul_iff_of_pos_left scaleD_pos).mp this
    linarith only [hle, hltq]
  -- dispatch on the leaf kind
  cases kind with
  | dual =>
    simp only [checkLeaf] at hcheck
    cases h : data.dual with
    | none => simp [h] at hcheck
    | some d =>
      simp only [h] at hcheck
      exact hdual d hcheck
  | farkas =>
    simp only [checkLeaf] at hcheck
    cases h : data.dual with
    | none => simp [h] at hcheck
    | some d =>
      simp only [h] at hcheck
      exact hdual d hcheck
  | order =>
    simp only [checkLeaf] at hcheck
    cases h : data.order with
    | none => simp [h] at hcheck
    | some ij =>
      rcases ij with ⟨i, j⟩
      simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      exact horder i j hcheck.1 hcheck.2
  | quadratic => simp [checkLeaf] at hcheck
  | interval => simp [checkLeaf] at hcheck

/-! ### Root boxes -/

/-- The root box of a weak mask: outward-rounded intervals in `10⁻⁸` units. -/
def rootBox (m : ℕ) : Box 28 :=
  fun e =>
    if m.testBit e.val then
      ⟨195430577 / 100000000, 616379929 / 100000000, by norm_num⟩
    else
      ⟨81234169 / 100000000, 195430578 / 100000000, by norm_num⟩

theorem rootBox_mem (m : ℕ) (X : Config 3 8) (_hf : CollisionFree X)
    (hmask : HasMask X m)
    (hsep : ∀ i j : Fin 8, i ≠ j → (9013 / 10000 : ℝ) ^ 2 < sqDist X i j)
    (hdiam : ∀ i j : Fin 8, sqDist X i j < (24827 / 10000 : ℝ) ^ 2) :
    ∀ e : Fin 28, (rootBox m e).mem (qOf X e) := by
  intro e
  let i := (edgeAt e).1
  let j := (edgeAt e).2
  have hij : i ≠ j := ne_of_lt (edgeAt_lt e)
  have hd := hsep i j hij
  have hu := hdiam i j
  have hu' : sqDist X i j ≤ (616379929 : ℝ) / 100000000 := by
    have h : (24827 / 10000 : ℝ) ^ 2 = 616379929 / 100000000 := by norm_num
    linarith only [hu, h]
  have hiff := hmask e
  unfold rootBox qOf
  by_cases hbit : m.testBit e.val = true
  · have hweak : Weak X i j := (hiff).mpr hbit
    simp only [hbit, ↓reduceIte, QInterval.mem]
    have hlo := weak_bound hweak hd.le
    have hq1 : ((195430577 / 100000000 : ℚ) : ℝ) = (195430577 : ℝ) / 100000000 := by norm_num
    have hq2 : ((616379929 / 100000000 : ℚ) : ℝ) = (616379929 : ℝ) / 100000000 := by norm_num
    constructor
    · have hweakLo : (195430577 : ℝ) / 100000000 ≤ weakLo := by
        unfold weakLo; norm_num
      linarith only [hlo, hweakLo, hq1]
    · linarith only [hu', hq2]
  · have hnot : ¬ Weak X i j := by
      intro hw
      exact hbit ((hiff).mp hw)
    simp only [hbit, Bool.false_eq_true, ↓reduceIte, QInterval.mem]
    have hhi := strong_bound hnot
    have hq1 : ((81234169 / 100000000 : ℚ) : ℝ) = (81234169 : ℝ) / 100000000 := by norm_num
    have hq2 : ((195430578 / 100000000 : ℚ) : ℝ) = (195430578 : ℝ) / 100000000 := by norm_num
    constructor
    · have hsep' : (81234169 : ℝ) / 100000000 = (9013 / 10000 : ℝ) ^ 2 := by norm_num
      linarith only [hd, hsep', hq1]
    · have hstrongHi : strongHi ≤ (195430578 : ℝ) / 100000000 := by
        unfold strongHi; norm_num
      linarith only [hhi, hstrongHi, hq2]

/-- Tree-level exclusion: an accepted tree rooted at `rootBox m` excludes every
collision-free stationary sublevel configuration with weak mask `m`. -/
theorem tree_excludes (m : ℕ) (ord : List (Fin 28 × Fin 28))
    (t : Tree LeafCert (rootBox m)) (hcheck : checkTree (checkLeaf ord) t = true)
    (X : Config 3 8) (hf : CollisionFree X) (hs : Stationary 8 X) (hE : energy 8 X ≤ U8)
    (hmask : HasMask X m)
    (hsep : ∀ i j : Fin 8, i ≠ j → (9013 / 10000 : ℝ) ^ 2 < sqDist X i j)
    (hdiam : ∀ i j : Fin 8, sqDist X i j < (24827 / 10000 : ℝ) ^ 2)
    (hord : ∀ (i j : Fin 28), (i, j) ∈ ord → qOf X j ≤ qOf X i)
    (hD : ∀ e, qOf X e ≤ 9) : False := by
  have hmem := rootBox_mem m X hf hmask hsep hdiam
  have h := checkTree_sound (check := checkLeaf ord) (P := LeafPred ord)
    (checkLeaf_sound ord) hcheck (qOf X) hmem
  exact h X rfl hf hs hE hord hD

end FormalChemResearch.LJ8GlobalMin
