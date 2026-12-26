module

public import FormalChemResearch.CoupledCluster.Exterior.Invariants
public import FormalChemResearch.CoupledCluster.Exterior.Orbit
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix
namespace FormalChemResearch.CoupledCluster.Exterior.Lie
open Cartan Chart Certificates Reduction Orbit Invariants

noncomputable section
/-! ## Section 1: Pair indexing and the differential exterior square `dWedge2` -/

abbrev lo := Reduction.lo

abbrev hi := Reduction.hi

theorem lo_lt_hi : ∀ p : Fin 28, lo p < hi p := by decide +kernel

theorem lo_ne_hi (p : Fin 28) : lo p ≠ hi p := (lo_lt_hi p).ne

theorem wedge2_entry {R : Type} [CommRing R] (g : Mat8 R) (p q : Fin 28) :
    wedge2 g p q = g (lo p) (lo q) * g (hi p) (hi q) - g (lo p) (hi q) * g (hi p) (lo q) := rfl

theorem sum_pairs {S : Type} [CommRing S] (h2 : IsUnit (2 : S))
    (f : Fin 8 → Fin 8 → S) (hf : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ p : Fin 28, (f (lo p) (hi p) + f (hi p) (lo p)) := by
  let e (p : Fin 28) := (lo p, hi p)
  have hinj : Function.Injective e := by unfold Function.Injective; decide +kernel
  have hlt : ∀ p, lo p < hi p := lo_lt_hi
  have hall : ∀ i j, i < j → ∃ p, e p = (i, j) := by decide +kernel
  let F (i j : Fin 8) := if i < j then f i j + f j i else 0
  have h : (∑ p, (f (lo p) (hi p) + f (hi p) (lo p))) =
      ∑ p : Fin 8 × Fin 8, F p.1 p.2 := by
    apply Fintype.sum_of_injective e hinj
    · rintro ⟨i, j⟩ hn
      exact ite_eq_right fun hij => hn (hall i j hij)
    · intro p
      exact (ite_eq_left (hlt p)).symm
  rw [h, Fintype.sum_prod_type]
  have he (i j : Fin 8) : F i j + F j i = f i j + f j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [F, h, h.not_gt]
    · simp [F, hf]
    · simp [F, h, h.not_gt, add_comm]
  apply h2.mul_left_cancel
  rw [two_mul, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, he]

theorem twoUnitC : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)

def dWedge2 {R : Type} [CommRing R] (X : Mat8 R) : Matrix (Fin 28) (Fin 28) R :=
  .of fun p q =>
    X (lo p) (lo q) * (1 : Mat8 R) (hi p) (hi q) +
    X (hi p) (hi q) * (1 : Mat8 R) (lo p) (lo q) -
    X (lo p) (hi q) * (1 : Mat8 R) (hi p) (lo q) -
    X (hi p) (lo q) * (1 : Mat8 R) (lo p) (hi q)

theorem dWedge2_add {R : Type} [CommRing R] (X Y : Mat8 R) :
    dWedge2 (X + Y) = dWedge2 X + dWedge2 Y := by
  ext p q
  simp only [dWedge2, of_apply, Matrix.add_apply]
  ring

theorem dWedge2_sub {R : Type} [CommRing R] (X Y : Mat8 R) :
    dWedge2 (X - Y) = dWedge2 X - dWedge2 Y := by
  ext p q
  simp only [dWedge2, of_apply, Matrix.sub_apply]
  ring

theorem dWedge2_neg {R : Type} [CommRing R] (X : Mat8 R) :
    dWedge2 (-X) = -dWedge2 X := by
  ext p q
  simp only [dWedge2, of_apply, Matrix.neg_apply]
  ring

theorem dWedge2_smul {R : Type} [CommRing R] (c : R) (X : Mat8 R) :
    dWedge2 (c • X) = c • dWedge2 X := by
  ext p q
  simp only [dWedge2, of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem dWedge2_zero {R : Type} [CommRing R] : dWedge2 (0 : Mat8 R) = 0 := by
  ext p q
  simp [dWedge2]

theorem dWedge2_one {R : Type} [CommRing R] : dWedge2 (1 : Mat8 R) = (2 : R) • 1 := by
  have h : ∀ p q : Fin 28, ((lo p = lo q ∧ hi p = hi q) ↔ p = q) ∧
      ¬(lo p = hi q ∧ hi p = lo q) := by decide +kernel
  ext p q
  obtain ⟨h1, h2⟩ := h p q
  simp only [dWedge2, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp [lo_ne_hi p, (lo_ne_hi p).symm, one_add_one_eq_two]
  · have hnd : ¬(lo p = lo q ∧ hi p = hi q) := mt h1.mp hpq
    by_cases hll : lo p = lo q
    · have hhh : hi p ≠ hi q := fun hh => hnd ⟨hll, hh⟩
      have hhl : hi p ≠ lo q := fun hh => (lo_ne_hi p).symm (hh.trans hll.symm)
      simp [hpq, hll, hhh, hhl]
    · by_cases hhh : hi p = hi q
      · have hlh : lo p ≠ hi q := fun hh => (lo_ne_hi p) (hh.trans hhh.symm)
        simp [hpq, hll, hhh, hlh]
      · by_cases hlh : lo p = hi q
        · have hhl : hi p ≠ lo q := fun hh => h2 ⟨hlh, hh⟩
          simp [hpq, hhh, hlh, hhl]
        · simp [hpq, hll, hhh, hlh]

theorem dWedge2_transpose {R : Type} [CommRing R] (X : Mat8 R) :
    dWedge2 Xᵀ = (dWedge2 X)ᵀ := by
  ext p q
  simp only [dWedge2, transpose_apply, of_apply, Matrix.one_apply, eq_comm]
  ring

theorem dWedge2_diagonal {R : Type} [CommRing R] (h : Fin 8 → R) :
    dWedge2 (diagonal h) = diagonal (fun p : Fin 28 => h (lo p) + h (hi p)) := by
  have hlt : ∀ p q : Fin 28, ((lo p = lo q ∧ hi p = hi q) ↔ p = q) ∧
      ¬(lo p = hi q ∧ hi p = lo q) := by decide +kernel
  ext p q
  obtain ⟨h1, h2⟩ := hlt p q
  simp only [dWedge2, of_apply, diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp [lo_ne_hi p, (lo_ne_hi p).symm]
  · have hnd : ¬(lo p = lo q ∧ hi p = hi q) := mt h1.mp hpq
    by_cases hll : lo p = lo q
    · have hhh : hi p ≠ hi q := fun hh => hnd ⟨hll, hh⟩
      have hhl : hi p ≠ lo q := fun hh => (lo_ne_hi p).symm (hh.trans hll.symm)
      simp [hpq, hll, hhh, hhl]
    · by_cases hhh : hi p = hi q
      · have hlh : lo p ≠ hi q := fun hh => (lo_ne_hi p) (hh.trans hhh.symm)
        simp [hpq, hll, hhh, hlh]
      · by_cases hlh : lo p = hi q
        · have hhl : hi p ≠ lo q := fun hh => h2 ⟨hlh, hh⟩
          simp [hpq, hhh, hlh, hhl]
        · simp [hpq, hll, hhh, hlh]

theorem dWedge2_mul_entry (A B : Mat8 ℂ) (p q : Fin 28) :
    (dWedge2 A * dWedge2 B) p q =
      (A * B) (lo p) (lo q) * (1 : Mat8 ℂ) (hi p) (hi q) +
      (A * B) (hi p) (hi q) * (1 : Mat8 ℂ) (lo p) (lo q) -
      (A * B) (lo p) (hi q) * (1 : Mat8 ℂ) (hi p) (lo q) -
      (A * B) (hi p) (lo q) * (1 : Mat8 ℂ) (lo p) (hi q) +
      (A (lo p) (lo q) * B (hi p) (hi q) + A (hi p) (hi q) * B (lo p) (lo q) -
       A (lo p) (hi q) * B (hi p) (lo q) - A (hi p) (lo q) * B (lo p) (hi q)) := by
  let I : Mat8 ℂ := 1
  let g (i j : Fin 8) : ℂ :=
    (A (lo p) i * I (hi p) j + A (hi p) j * I (lo p) i) *
    (B i (lo q) * I j (hi q) + B j (hi q) * I i (lo q) -
     B i (hi q) * I j (lo q) - B j (lo q) * I i (hi q))
  have hdiag (i : Fin 8) : g i i = 0 := by simp only [g]; ring
  have hsum1 : (∑ i, ∑ j, g i j) = (dWedge2 A * dWedge2 B) p q := by
    rw [sum_pairs twoUnitC g hdiag, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [g, dWedge2, of_apply, I]
    ring
  rw [← hsum1]
  simp only [g, mul_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcollapse_gen (u v w z : Fin 8) :
      (∑ i : Fin 8, ∑ j : Fin 8, A u i * I v j * (B i w * I j z)) =
        (A * B) u w * I v z := by
    have : ∀ i : Fin 8, (∑ j : Fin 8, A u i * I v j * (B i w * I j z)) =
        A u i * B i w * I v z := by
      intro i
      rw [Finset.sum_eq_single v]
      · simp only [I, Matrix.one_apply, ite_true, mul_one]; ring
      · intro j _ hj; simp [I, Matrix.one_apply, hj.symm]
      · simp
    simp_rw [this, ← Finset.sum_mul, Matrix.mul_apply]
  have hcollapse_gen2 (u v w z : Fin 8) :
      (∑ i : Fin 8, ∑ j : Fin 8, A u j * I v i * (B j w * I i z)) =
        (A * B) u w * I v z := by
    rw [Finset.sum_comm]; exact hcollapse_gen u v w z
  have hcross1 (u v w z : Fin 8) :
      (∑ i : Fin 8, ∑ j : Fin 8, A u i * I v j * (B j w * I i z)) =
        A u z * B v w := by
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single v]
      · simp [I]
      · intro j _ hj; simp [I, hj.symm]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp [I, hi]
    · simp
  have hcross2 (u v w z : Fin 8) :
      (∑ i : Fin 8, ∑ j : Fin 8, A u j * I v i * (B i w * I j z)) =
        A u z * B v w := by
    rw [Finset.sum_comm]; exact hcross1 u v w z
  rw [hcollapse_gen, hcross1, hcollapse_gen, hcross1,
    hcross2, hcollapse_gen2, hcross2, hcollapse_gen2]
  ring

/-- `dWedge2` is a Lie algebra homomorphism from `M_8(C)` to `M_28(C)`. -/
theorem dWedge2_bracket (X Y : Mat8 ℂ) :
    dWedge2 (X * Y - Y * X) = dWedge2 X * dWedge2 Y - dWedge2 Y * dWedge2 X := by
  ext p q
  rw [Matrix.sub_apply, dWedge2_mul_entry, dWedge2_mul_entry]
  simp only [dWedge2, of_apply, Matrix.sub_apply]
  ring

theorem dWedge2_trace_mul (X Y : Mat8 ℂ) :
    Matrix.trace (dWedge2 X * dWedge2 Y) = 6 * Matrix.trace (X * Y) + X.trace * Y.trace := by
  have hmul_diag (p : Fin 28) :
      (dWedge2 X * dWedge2 Y) p p =
        (X * Y) (lo p) (lo p) + (X * Y) (hi p) (hi p) +
        (X (lo p) (lo p) * Y (hi p) (hi p) + X (hi p) (hi p) * Y (lo p) (lo p) -
         X (lo p) (hi p) * Y (hi p) (lo p) - X (hi p) (lo p) * Y (lo p) (hi p)) := by
    rw [dWedge2_mul_entry]
    have hne := lo_ne_hi p
    simp [hne, hne.symm]
  rw [Matrix.trace]
  simp only [Matrix.diag, hmul_diag]
  let f (a b : Fin 8) : ℂ :=
    if a = b then 0 else
      (X * Y) a a + X a a * Y b b - X a b * Y b a
  have hpair (p : Fin 28) :
      f (lo p) (hi p) + f (hi p) (lo p) =
        (X * Y) (lo p) (lo p) + (X * Y) (hi p) (hi p) +
        (X (lo p) (lo p) * Y (hi p) (hi p) + X (hi p) (hi p) * Y (lo p) (lo p) -
         X (lo p) (hi p) * Y (hi p) (lo p) - X (hi p) (lo p) * Y (lo p) (hi p)) := by
    have hne := lo_ne_hi p
    simp only [f, hne, hne.symm, ite_false]
    ring
  simp_rw [← hpair]
  rw [← sum_pairs twoUnitC f (fun i => by simp [f])]
  have hterm (a b : Fin 8) :
      f a b = ((X * Y) a a + X a a * Y b b - X a b * Y b a) -
        (if a = b then (X * Y) a a else 0) := by
    by_cases h : a = b
    · subst h; simp [f]
    · simp [f, h]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin 8, ∑ _b : Fin 8, (X * Y) a a) = 8 * Matrix.trace (X * Y) := by
    simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
  have h2 : (∑ a : Fin 8, ∑ b : Fin 8, X a a * Y b b) = X.trace * Y.trace := by
    rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rfl
  have h3 : (∑ a : Fin 8, ∑ b : Fin 8, X a b * Y b a) = Matrix.trace (X * Y) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h4 : (∑ a : Fin 8, ∑ b : Fin 8, if a = b then (X * Y) a a else 0) = Matrix.trace (X * Y) := by
    simp [Matrix.trace, Matrix.diag]
  rw [h1, h2, h3, h4]
  ring

/-! ## Section 2: Infinitesimal `sl_8(C)` action on `Λ^4 C^8` and positive weight convention -/

def sl8InfAct (X : Mat8 ℂ) (α : Z412Alpha) : Z412Alpha :=
  fun q =>
    X.trace * α q -
    epsilon ℂ q.rev * ((dWedge2 X)ᵀ * wedgeMatrix48 α + wedgeMatrix48 α * dWedge2 X)
      (bridgeSlot q.rev 0) (bridgeSlot q.rev 5)

theorem sl8InfAct_add_left (X Y : Mat8 ℂ) (α : Z412Alpha) :
    sl8InfAct (X + Y) α = sl8InfAct X α + sl8InfAct Y α := by
  funext q
  simp only [sl8InfAct, Matrix.trace_add, dWedge2_add, transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_apply, Pi.add_apply]
  ring

theorem sl8InfAct_sub_left (X Y : Mat8 ℂ) (α : Z412Alpha) :
    sl8InfAct (X - Y) α = sl8InfAct X α - sl8InfAct Y α := by
  funext q
  simp only [sl8InfAct, Matrix.trace_sub, dWedge2_sub, transpose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply, Pi.sub_apply]
  ring

theorem sl8InfAct_smul_left (c : ℂ) (X : Mat8 ℂ) (α : Z412Alpha) :
    sl8InfAct (c • X) α = c • sl8InfAct X α := by
  funext q
  simp only [sl8InfAct, Matrix.trace_smul, dWedge2_smul, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem wedgeMatrix48_add (α β : Z412Alpha) :
    wedgeMatrix48 (α + β) = wedgeMatrix48 α + wedgeMatrix48 β := wedgeLin.map_add α β

theorem wedgeMatrix48_sub (α β : Z412Alpha) :
    wedgeMatrix48 (α - β) = wedgeMatrix48 α - wedgeMatrix48 β := wedgeLin.map_sub α β

theorem wedgeMatrix48_smul (c : ℂ) (α : Z412Alpha) :
    wedgeMatrix48 (c • α) = c • wedgeMatrix48 α := wedgeLin.map_smul c α

theorem wedgeMatrix48_zero :
    wedgeMatrix48 (0 : Z412Alpha) = 0 := wedgeLin.map_zero

theorem sl8InfAct_add_right (X : Mat8 ℂ) (α β : Z412Alpha) :
    sl8InfAct X (α + β) = sl8InfAct X α + sl8InfAct X β := by
  have hw : wedgeMatrix48 (α + β) = wedgeMatrix48 α + wedgeMatrix48 β := wedgeLin.map_add α β
  funext q
  simp only [sl8InfAct, hw, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  ring

theorem sl8InfAct_smul_right (X : Mat8 ℂ) (c : ℂ) (α : Z412Alpha) :
    sl8InfAct X (c • α) = c • sl8InfAct X α := by
  have hw : wedgeMatrix48 (c • α) = c • wedgeMatrix48 α := wedgeLin.map_smul c α
  funext q
  simp only [sl8InfAct, hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem sl8InfAct_zero_left (α : Z412Alpha) : sl8InfAct 0 α = 0 := by
  funext q
  simp [sl8InfAct, dWedge2_zero]

theorem sl8InfAct_zero_right (X : Mat8 ℂ) : sl8InfAct X 0 = 0 := by
  have hw : wedgeMatrix48 (0 : Z412Alpha) = 0 := wedgeLin.map_zero
  funext q
  simp [sl8InfAct, hw]

theorem epsilon_rev {R : Type*} [CommRing R] (q : Fin 70) :
    epsilon R q.rev = epsilon R q := by
  have hc : ∀ q : Fin 70, complementNegative q.rev = complementNegative q := by decide +kernel
  simp [epsilon, hc]

theorem epsilon_sq {R : Type*} [CommRing R] (q : Fin 70) :
    epsilon R q * epsilon R q = 1 := by
  unfold epsilon
  split <;> simp

theorem pull_entry_self (α : Z412Alpha) (q : Fin 70) :
    epsilon ℂ q.rev * wedgeMatrix48 α (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) = α q := by
  have h := congrFun (sl8Wedge4Action_one α) q
  simpa only [sl8Wedge4Action, det_one, one_smul, inv_one, pull4, wedge2_one,
    transpose_one, Matrix.one_mul, Matrix.mul_one] using h

def quadDigits (q : Fin 70) : Fin 8 → Fin 8 :=
  Fin.append (bridgeRowDigit q) (bridgeRowDigit q.rev)

theorem sum_quad_add_rev {R : Type*} [AddCommMonoid R] (h : Fin 8 → R) (q : Fin 70) :
    (∑ i : Fin 4, h (bridgeRowDigit q i)) + (∑ i : Fin 4, h (bridgeRowDigit q.rev i)) =
      ∑ a : Fin 8, h a := by
  have hinj : ∀ q, Function.Injective (quadDigits q) := by
    unfold Function.Injective
    decide +kernel
  let e := Equiv.ofBijective (quadDigits q) (Finite.injective_iff_bijective.mp (hinj q))
  rw [← e.sum_comp h]
  change _ = ∑ i : Fin (4 + 4), h (quadDigits q i)
  simp only [Fin.sum_univ_add, quadDigits, Fin.append_left, Fin.append_right]

/-- **Positive weight convention** matching `action_diagonal`:
`sl8InfAct (diagonal h) α q = +(∑ i : Fin 4, h (bridgeRowDigit q i)) * α q`. -/
theorem sl8InfAct_diagonal (h : Fin 8 → ℂ) (α : Z412Alpha) (q : Fin 70) :
    sl8InfAct (diagonal h) α q = (∑ i : Fin 4, h (bridgeRowDigit q i)) * α q := by
  have hs : ∀ r, lo (bridgeSlot r 0) = bridgeRowDigit r 0 ∧
      hi (bridgeSlot r 0) = bridgeRowDigit r 1 ∧
      lo (bridgeSlot r 5) = bridgeRowDigit r 2 ∧
      hi (bridgeSlot r 5) = bridgeRowDigit r 3 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := hs q.rev
  rw [sl8InfAct, dWedge2_diagonal, diagonal_transpose, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.trace_diagonal]
  simp only [h1, h2, h3, h4]
  have hsum := sum_quad_add_rev h q
  have hrev : (h (bridgeRowDigit q.rev 0) + h (bridgeRowDigit q.rev 1)) +
      (h (bridgeRowDigit q.rev 2) + h (bridgeRowDigit q.rev 3)) =
      ∑ i : Fin 4, h (bridgeRowDigit q.rev i) := by
    rw [Fin.sum_univ_four]; ring
  have hpe := pull_entry_self α q
  calc
    (∑ a, h a) * α q -
        epsilon ℂ q.rev *
          ((h (bridgeRowDigit q.rev 0) + h (bridgeRowDigit q.rev 1)) *
              wedgeMatrix48 α (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) +
            wedgeMatrix48 α (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) *
              (h (bridgeRowDigit q.rev 2) + h (bridgeRowDigit q.rev 3)))
      = (∑ a, h a) * α q -
          ((h (bridgeRowDigit q.rev 0) + h (bridgeRowDigit q.rev 1)) +
           (h (bridgeRowDigit q.rev 2) + h (bridgeRowDigit q.rev 3))) *
            (epsilon ℂ q.rev * wedgeMatrix48 α (bridgeSlot q.rev 0) (bridgeSlot q.rev 5)) := by
        ring
    _ = (∑ a, h a - ∑ i : Fin 4, h (bridgeRowDigit q.rev i)) * α q := by
        rw [hrev, hpe]; ring
    _ = (∑ i : Fin 4, h (bridgeRowDigit q i)) * α q := by
        rw [← hsum]; ring

/-! ### Dual-number helpers for `wedgeMatrix48_sl8InfAct_traceless` and `dWedge2_conj` -/

abbrev DualC := TrivSqZeroExt ℂ ℂ

def frameC {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) : Matrix ι ι DualC :=
  1 + (TrivSqZeroExt.inr 1 : DualC) • (A.map (TrivSqZeroExt.inlHom ℂ ℂ))

theorem frameC_fst {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (frameC A).map TrivSqZeroExt.fst = 1 := by
  ext i j
  simp only [frameC, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, smul_eq_mul, TrivSqZeroExt.fst_inr, zero_mul,
    add_zero]
  split_ifs <;> simp

theorem frameC_snd {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (frameC A).map TrivSqZeroExt.snd = A := by
  ext i j
  simp only [frameC, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    TrivSqZeroExt.snd_add, smul_eq_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, op_smul_eq_smul, mul_zero]
  split_ifs <;> simp

theorem frameC_entry {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) (i j : ι) :
    (frameC A i j).fst = (1 : Matrix ι ι ℂ) i j ∧ (frameC A i j).snd = A i j :=
  ⟨congrFun (congrFun (frameC_fst A) i) j, congrFun (congrFun (frameC_snd A) i) j⟩

theorem wedge2_frameC (A : Mat8 ℂ) : wedge2 (frameC A) = frameC (dWedge2 A) := by
  ext p q
  · rw [wedge2_entry, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
      (frameC_entry A _ _).1, (frameC_entry A _ _).1, (frameC_entry A _ _).1,
      (frameC_entry A _ _).1, (frameC_entry (dWedge2 A) p q).1]
    exact congrFun (congrFun wedge2_one p) q
  · rw [wedge2_entry, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul,
      (frameC_entry A _ _).1, (frameC_entry A _ _).2, (frameC_entry A _ _).1,
      (frameC_entry A _ _).2, (frameC_entry A _ _).1, (frameC_entry A _ _).2,
      (frameC_entry A _ _).1, (frameC_entry A _ _).2, (frameC_entry (dWedge2 A) p q).2]
    simp only [dWedge2, of_apply, op_smul_eq_smul, smul_eq_mul]
    ring

theorem dualC_mul_snd {ι : Type} [Fintype ι] (A B : Matrix ι ι DualC) :
    (A * B).map TrivSqZeroExt.snd =
      A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  change TrivSqZeroExt.sndHom ℂ ℂ ((A * B) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (A i k * B k j).snd = _
  rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, mul_comm (B k j).fst]
  rfl

theorem dualC_mul_fst {ι : Type} [Fintype ι] (A B : Matrix ι ι DualC) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst :=
  Matrix.map_mul (f := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

theorem twoUnitDualC : IsUnit (2 : DualC) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have hf : (2 : DualC).fst = 2 := by
    rw [← one_add_one_eq_two, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, one_add_one_eq_two]
  rw [hf]
  exact twoUnitC

theorem wedgeMatrix48_sl8InfAct_traceless (X : Mat8 ℂ) (hX : X.trace = 0) (α : Z412Alpha) :
    wedgeMatrix48 (sl8InfAct X α) =
      -(dWedge2 X)ᵀ * wedgeMatrix48 α - wedgeMatrix48 α * dWedge2 X := by
  let αD : Fin 70 → DualC := TrivSqZeroExt.inlHom ℂ ℂ ∘ α
  have hW_fst : (wedgeMatrix48 αD).map TrivSqZeroExt.fst = wedgeMatrix48 α := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, Certificates.coefficient, αD, Function.comp_apply]
    split_ifs <;> simp
  have hW_snd : (wedgeMatrix48 αD).map TrivSqZeroExt.snd = 0 := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, Certificates.coefficient, αD, Function.comp_apply,
      Matrix.zero_apply]
    split_ifs <;> simp
  have hpull := wedge_pull4K twoUnitDualC (frameC (-X)) αD
  have hprod_snd : (((wedge2 (frameC (-X)))ᵀ * wedgeMatrix48 αD * wedge2 (frameC (-X))).map
      TrivSqZeroExt.snd) = -(dWedge2 X)ᵀ * wedgeMatrix48 α - wedgeMatrix48 α * dWedge2 X := by
    rw [wedge2_frameC, dualC_mul_snd, dualC_mul_fst, dualC_mul_snd, transpose_map, transpose_map,
      frameC_fst, frameC_snd, hW_fst, hW_snd, transpose_one, Matrix.one_mul, Matrix.mul_zero,
      zero_add, Matrix.mul_one, dWedge2_neg, transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
    abel
  have hpull_snd : TrivSqZeroExt.snd ∘ pull4 (frameC (-X)) αD = sl8InfAct X α := by
    funext q
    rw [Function.comp_apply, pull4, sl8InfAct, hX, zero_mul, zero_sub]
    have he (z : DualC) : (epsilon DualC q.rev * z).snd = epsilon ℂ q.rev * z.snd := by
      unfold epsilon
      split_ifs <;> simp
    rw [he]
    have hmap : (((wedge2 (frameC (-X)))ᵀ * wedgeMatrix48 αD * wedge2 (frameC (-X)))
        (bridgeSlot q.rev 0) (bridgeSlot q.rev 5)).snd =
        (((wedge2 (frameC (-X)))ᵀ * wedgeMatrix48 αD * wedge2 (frameC (-X))).map
          TrivSqZeroExt.snd) (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) := rfl
    rw [hmap, hprod_snd]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply]
    ring
  have hmap_snd : (wedgeMatrix48 (pull4 (frameC (-X)) αD)).map TrivSqZeroExt.snd =
      wedgeMatrix48 (sl8InfAct X α) := by
    rw [← hpull_snd]
    ext i j
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, Certificates.coefficient]
    split_ifs <;> simp
  rw [← hmap_snd]
  exact (congrArg (fun M : Matrix (Fin 28) (Fin 28) DualC => M.map TrivSqZeroExt.snd) hpull).trans
    hprod_snd

theorem wedge2_transvection_linear (a b : Fin 8) (c : ℂ) :
    wedge2 (transvection a b c) = 1 + c • dWedge2 (Matrix.single a b 1) := by
  have he (u v : Fin 8) : transvection a b c u v =
      (1 : Mat8 ℂ) u v + c * Matrix.single a b (1 : ℂ) u v := by
    simp [transvection, Matrix.single_apply]
  have hsingle_fac (u v : Fin 8) :
      Matrix.single a b (1 : ℂ) u v = (if a = u then 1 else 0) * (if b = v then 1 else 0) := by
    by_cases hu : a = u <;> by_cases hv : b = v <;> simp [hu, hv]
  have hrank (p q : Fin 28) :
      Matrix.single a b (1 : ℂ) (lo p) (lo q) * Matrix.single a b (1 : ℂ) (hi p) (hi q) -
      Matrix.single a b (1 : ℂ) (lo p) (hi q) * Matrix.single a b (1 : ℂ) (hi p) (lo q) = 0 := by
    simp only [hsingle_fac]; ring
  ext p q
  have h1 := congrFun (congrFun wedge2_one p) q
  simp only [wedge2_entry, he, Matrix.add_apply, Matrix.smul_apply, dWedge2, of_apply, smul_eq_mul]
  rw [← h1, wedge2_entry]
  linear_combination c ^ 2 * hrank p q

theorem contractMatrix48_sl8InfAct_single (a b : Fin 8) (hab : a ≠ b) (α : Z412Alpha) :
    contractMatrix48 (sl8InfAct (Matrix.single a b 1) α) =
      dWedge2 (Matrix.single a b 1) * contractMatrix48 α +
      contractMatrix48 α * (dWedge2 (Matrix.single a b 1))ᵀ := by
  let X : Mat8 ℂ := Matrix.single a b 1
  have hXtr : X.trace = 0 := trace_single_eq_of_ne a b 1 hab
  let g1 : Mat8 ℂ := transvection a b 1
  let g2 : Mat8 ℂ := transvection a b (-1)
  have hg1_det : g1.det = 1 := det_transvection_of_ne a b hab 1
  have hg2_det : g2.det = 1 := det_transvection_of_ne a b hab (-1)
  have hg1_inv : g1⁻¹ = g2 := Matrix.inv_eq_right_inv
    (by simp [g1, g2, transvection_mul_transvection_same _ _ hab, transvection_zero])
  have hg2_inv : g2⁻¹ = g1 := Matrix.inv_eq_right_inv
    (by simp [g1, g2, transvection_mul_transvection_same _ _ hab, transvection_zero])
  have hw1 : wedge2 g1 = 1 + dWedge2 X := by
    simpa [g1, X] using wedge2_transvection_linear a b 1
  have hw2 : wedge2 g2 = 1 - dWedge2 X := by
    simpa [g2, X, sub_eq_add_neg] using wedge2_transvection_linear a b (-1)
  have hdiff : sl8Wedge4Action g1 α - sl8Wedge4Action g2 α = (2 : ℂ) • sl8InfAct X α := by
    apply wedge_injective ℂ
    have hlin : wedgeMatrix48 (sl8Wedge4Action g1 α - sl8Wedge4Action g2 α) =
        wedgeMatrix48 (sl8Wedge4Action g1 α) - wedgeMatrix48 (sl8Wedge4Action g2 α) :=
      wedgeLin.map_sub _ _
    have hsm : wedgeMatrix48 ((2 : ℂ) • sl8InfAct X α) = (2 : ℂ) • wedgeMatrix48 (sl8InfAct X α) :=
      wedgeLin.map_smul _ _
    rw [hlin, hsm, wedgeMatrix48_sl8InfAct_traceless X hXtr]
    have ha1 : wedgeMatrix48 (sl8Wedge4Action g1 α) =
        (wedge2 g2)ᵀ * wedgeMatrix48 α * wedge2 g2 := by
      rw [sl8Wedge4Action, hg1_det, one_smul, hg1_inv, wedge_pull4]
    have ha2 : wedgeMatrix48 (sl8Wedge4Action g2 α) =
        (wedge2 g1)ᵀ * wedgeMatrix48 α * wedge2 g1 := by
      rw [sl8Wedge4Action, hg2_det, one_smul, hg2_inv, wedge_pull4]
    rw [ha1, ha2, hw1, hw2, transpose_sub, transpose_add, transpose_one, Matrix.neg_mul]
    ext p q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hclin (x y : Z412Alpha) : contractMatrix48 (x - y) = contractMatrix48 x - contractMatrix48 y := by
    have hd : dual4 (x - y) = dual4 x - dual4 y := by funext q; simp [dual4, mul_sub]
    rw [contractMatrix48, contractMatrix48, contractMatrix48, hd]
    exact wedgeLin.map_sub _ _
  have hcsmul (c : ℂ) (x : Z412Alpha) : contractMatrix48 (c • x) = c • contractMatrix48 x := by
    have hd : dual4 (c • x) = c • dual4 x := by funext q; simp [dual4, mul_left_comm]
    rw [contractMatrix48, contractMatrix48, hd]
    exact wedgeLin.map_smul _ _
  have hc := congrArg contractMatrix48 hdiff
  rw [hclin, hcsmul, contract_action g1 hg1_det, contract_action g2 hg2_det, hw1, hw2] at hc
  ext p q
  have hce := congrFun (congrFun hc p) q
  simp only [transpose_add, transpose_sub, transpose_one, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hce
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  dsimp only [X] at hce
  rw [Matrix.add_apply]
  linear_combination hce.symm

theorem contractMatrix48_sl8InfAct_diagonal (h : Fin 8 → ℂ) (hh : ∑ a, h a = 0)
    (α : Z412Alpha) :
    contractMatrix48 (sl8InfAct (diagonal h) α) =
      dWedge2 (diagonal h) * contractMatrix48 α +
      contractMatrix48 α * (dWedge2 (diagonal h))ᵀ := by
  have hdual : dual4 (sl8InfAct (diagonal h) α) = sl8InfAct (diagonal (-h)) (dual4 α) := by
    funext q
    rw [dual4, sl8InfAct_diagonal, sl8InfAct_diagonal, dual4]
    have hsum := sum_quad_add_rev h q
    rw [hh] at hsum
    have hneg : ∑ i : Fin 4, (-h) (bridgeRowDigit q i) = ∑ i : Fin 4, h (bridgeRowDigit q.rev i) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      linear_combination -hsum
    rw [hneg]; ring
  rw [contractMatrix48, hdual, wedgeMatrix48_sl8InfAct_traceless (diagonal (-h))
    (by simp [Matrix.trace_diagonal, Finset.sum_neg_distrib, hh])]
  have hdneg : dWedge2 (diagonal (-h)) = -dWedge2 (diagonal h) := by
    rw [show diagonal (-h) = -diagonal h from by ext i j; by_cases hij : i = j <;> simp [hij]]
    exact dWedge2_neg _
  rw [hdneg, transpose_neg, neg_neg, Matrix.mul_neg, sub_neg_eq_add, dWedge2_diagonal,
    diagonal_transpose]
  rfl


end
end FormalChemResearch.CoupledCluster.Exterior.Lie
