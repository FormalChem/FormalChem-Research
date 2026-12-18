import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412CasimirInvariants
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412OrbitDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde

/-! # The Z/2-graded Lie algebra e7 inside M_56(C), root system, and diagonalization

This module constructs the 133-dimensional Z/2-graded Lie subalgebra
`e7 = g0 ⊕ g1 ⊂ M_56(C)` with grading involution `θ = diag(I_28, -I_28)`,
proves exact Lie bracket closure, exact trace pairings, nondegeneracy, and the
positive diagonal weight convention matching `CCZ412CasimirInvariants.action_diagonal`.
It also defines the 126-root system of E7 with 7 simple roots and finite Weyl group
action on the 7-dimensional traceless Cartan subspace, and proves that diagonalizability
of `dWedge2 H` forces diagonalizability of `H` in `sl_8(C)`. -/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open Matrix
open W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates
open W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412CompleteIntersection
open W4_CoupledCluster.CCZ412AGReduction
open W4_CoupledCluster.CCZ412CasimirInvariants
open W4_CoupledCluster.CCZ412OrbitDimension

namespace W4_CoupledCluster.CCZ412E7Lie

noncomputable section

/-! ## Section 1: Pair indexing and the differential exterior square `dWedge2` -/

def lo (p : Fin 28) : Fin 8 :=
  Fin.ofNat 8 (0xd6c91b6d2491249200000 >>> (3 * p.val))

def hi (p : Fin 28) : Fin 8 :=
  Fin.ofNat 8 (0xff7d7eb3eb1fd635f58d1 >>> (3 * p.val))

theorem lo_lt_hi : ∀ p : Fin 28, lo p < hi p := by decide +kernel

theorem lo_ne_hi (p : Fin 28) : lo p ≠ hi p := (lo_lt_hi p).ne

theorem wedge2_entry {R : Type} [CommRing R] (g : Mat8 R) (p q : Fin 28) :
    wedge2 g p q = g (lo p) (lo q) * g (hi p) (hi q) - g (lo p) (hi q) * g (hi p) (lo q) := rfl

private theorem sum_pairs {S : Type} [CommRing S] (h2 : IsUnit (2 : S))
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

private theorem twoUnitC : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)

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

private theorem dWedge2_mul_entry (A B : Mat8 ℂ) (p q : Fin 28) :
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

private theorem wedgeMatrix48_add (α β : Z412Alpha) :
    wedgeMatrix48 (α + β) = wedgeMatrix48 α + wedgeMatrix48 β := wedgeLin.map_add α β

private theorem wedgeMatrix48_sub (α β : Z412Alpha) :
    wedgeMatrix48 (α - β) = wedgeMatrix48 α - wedgeMatrix48 β := wedgeLin.map_sub α β

private theorem wedgeMatrix48_smul (c : ℂ) (α : Z412Alpha) :
    wedgeMatrix48 (c • α) = c • wedgeMatrix48 α := wedgeLin.map_smul c α

private theorem wedgeMatrix48_zero :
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

private theorem pull_entry_self (α : Z412Alpha) (q : Fin 70) :
    epsilon ℂ q.rev * wedgeMatrix48 α (bridgeSlot q.rev 0) (bridgeSlot q.rev 5) = α q := by
  have h := congrFun (sl8Wedge4Action_one α) q
  simpa only [sl8Wedge4Action, det_one, one_smul, inv_one, pull4, wedge2_one,
    transpose_one, Matrix.one_mul, Matrix.mul_one] using h

private def quadDigits (q : Fin 70) : Fin 8 → Fin 8 :=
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

/-- **Positive weight convention** matching `CCZ412CasimirInvariants.action_diagonal`:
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

private abbrev DualC := TrivSqZeroExt ℂ ℂ

private def frameC {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) : Matrix ι ι DualC :=
  1 + (TrivSqZeroExt.inr 1 : DualC) • (A.map (TrivSqZeroExt.inlHom ℂ ℂ))

private theorem frameC_fst {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (frameC A).map TrivSqZeroExt.fst = 1 := by
  ext i j
  simp only [frameC, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, smul_eq_mul, TrivSqZeroExt.fst_inr, zero_mul,
    add_zero]
  split_ifs <;> simp

private theorem frameC_snd {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (frameC A).map TrivSqZeroExt.snd = A := by
  ext i j
  simp only [frameC, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    TrivSqZeroExt.snd_add, smul_eq_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, op_smul_eq_smul, mul_zero]
  split_ifs <;> simp

private theorem frameC_entry {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ) (i j : ι) :
    (frameC A i j).fst = (1 : Matrix ι ι ℂ) i j ∧ (frameC A i j).snd = A i j :=
  ⟨congrFun (congrFun (frameC_fst A) i) j, congrFun (congrFun (frameC_snd A) i) j⟩

private theorem wedge2_frameC (A : Mat8 ℂ) : wedge2 (frameC A) = frameC (dWedge2 A) := by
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

private theorem dualC_mul_snd {ι : Type} [Fintype ι] (A B : Matrix ι ι DualC) :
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

private theorem dualC_mul_fst {ι : Type} [Fintype ι] (A B : Matrix ι ι DualC) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst :=
  Matrix.map_mul (f := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

private theorem twoUnitDualC : IsUnit (2 : DualC) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  have hf : (2 : DualC).fst = 2 := by
    rw [← one_add_one_eq_two, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, one_add_one_eq_two]
  rw [hf]
  exact twoUnitC

private theorem wedgeMatrix48_sl8InfAct_traceless (X : Mat8 ℂ) (hX : X.trace = 0) (α : Z412Alpha) :
    wedgeMatrix48 (sl8InfAct X α) =
      -(dWedge2 X)ᵀ * wedgeMatrix48 α - wedgeMatrix48 α * dWedge2 X := by
  let αD : Fin 70 → DualC := TrivSqZeroExt.inlHom ℂ ℂ ∘ α
  have hW_fst : (wedgeMatrix48 αD).map TrivSqZeroExt.fst = wedgeMatrix48 α := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, coefficient, αD, Function.comp_apply]
    split_ifs <;> simp
  have hW_snd : (wedgeMatrix48 αD).map TrivSqZeroExt.snd = 0 := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, coefficient, αD, Function.comp_apply,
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
    simp only [wedgeMatrix48, of_apply, Matrix.map_apply, coefficient]
    split_ifs <;> simp
  rw [← hmap_snd]
  exact (congrArg (fun M : Matrix (Fin 28) (Fin 28) DualC => M.map TrivSqZeroExt.snd) hpull).trans
    hprod_snd

private theorem wedge2_transvection_linear (a b : Fin 8) (c : ℂ) :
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

private theorem contractMatrix48_sl8InfAct_single (a b : Fin 8) (hab : a ≠ b) (α : Z412Alpha) :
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

private theorem contractMatrix48_sl8InfAct_diagonal (h : Fin 8 → ℂ) (hh : ∑ a, h a = 0)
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

private theorem sl8_decomp (X : Mat8 ℂ) :
    X = diagonal (fun a => X a a) +
      ∑ a : Fin 8, ∑ b : Fin 8, if a = b then 0 else X a b • Matrix.single a b 1 := by
  ext i j
  simp only [Matrix.add_apply, diagonal_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    suffices (∑ a : Fin 8, ∑ b : Fin 8,
        (if a = b then (0 : Mat8 ℂ) else X a b • Matrix.single a b 1) i i) = 0 by
      rw [this, add_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab]
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      have hnot : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
      simp [hnot]
  · rw [ite_eq_right hij, zero_add, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hij]
      · intro b _ hbj
        by_cases hib : i = b
        · simp [hib]
        · rw [ite_eq_right hib]; simp [hbj]
      · simp
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a = b
      · simp [hab]
      · rw [ite_eq_right hab]; simp [hai]
    · simp

theorem contractMatrix48_sl8InfAct_traceless (X : Mat8 ℂ) (hX : X.trace = 0) (α : Z412Alpha) :
    contractMatrix48 (sl8InfAct X α) =
      dWedge2 X * contractMatrix48 α + contractMatrix48 α * (dWedge2 X)ᵀ := by
  have hdiag_tr : ∑ a : Fin 8, X a a = 0 := by simpa [Matrix.trace, Matrix.diag] using hX
  let Φ : Mat8 ℂ →ₗ[ℂ] Matrix (Fin 28) (Fin 28) ℂ :=
    { toFun := fun A =>
        contractMatrix48 (sl8InfAct A α) -
          (dWedge2 A * contractMatrix48 α + contractMatrix48 α * (dWedge2 A)ᵀ)
      map_add' := fun A B => by
        have hd : dual4 (sl8InfAct A α + sl8InfAct B α) =
            dual4 (sl8InfAct A α) + dual4 (sl8InfAct B α) := by
          funext q; simp [dual4, mul_add]
        rw [sl8InfAct_add_left, contractMatrix48, hd, wedgeMatrix48_add, ← contractMatrix48,
          ← contractMatrix48, dWedge2_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := fun c A => by
        have hd : dual4 (c • sl8InfAct A α) = c • dual4 (sl8InfAct A α) := by
          funext q; simp [dual4, mul_left_comm]
        rw [sl8InfAct_smul_left, contractMatrix48, hd, wedgeMatrix48_smul, ← contractMatrix48,
          dWedge2_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub]
        rfl }
  suffices h0 : Φ X = 0 from sub_eq_zero.mp h0
  rw [sl8_decomp X, map_add,
    show Φ (diagonal fun a => X a a) = 0 from
      sub_eq_zero.mpr (contractMatrix48_sl8InfAct_diagonal (fun a => X a a) hdiag_tr α),
    zero_add, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : a = b
  · rw [ite_eq_left hab, map_zero]
  · rw [ite_eq_right hab, map_smul,
      show Φ (Matrix.single a b 1) = 0 from
        sub_eq_zero.mpr (contractMatrix48_sl8InfAct_single a b hab α),
      smul_zero]

/-! ## Section 3: The 56×56 blocks, trace pairings, and Levi-Civita proof of `[g_1, g_1] = g_0` -/

def block56 (A B C D : Matrix (Fin 28) (Fin 28) ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv

theorem block56_add (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ) :
    block56 A1 B1 C1 D1 + block56 A2 B2 C2 D2 =
      block56 (A1 + A2) (B1 + B2) (C1 + C2) (D1 + D2) := by
  ext i j
  simp only [block56, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← Matrix.fromBlocks_add]

theorem block56_sub (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ) :
    block56 A1 B1 C1 D1 - block56 A2 B2 C2 D2 =
      block56 (A1 - A2) (B1 - B2) (C1 - C2) (D1 - D2) := by
  ext i j
  simp only [block56, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases (finSumFinEquiv (m := 28) (n := 28)).symm i <;>
    cases (finSumFinEquiv (m := 28) (n := 28)).symm j <;> simp

theorem block56_smul (c : ℂ) (A B C D : Matrix (Fin 28) (Fin 28) ℂ) :
    c • block56 A B C D = block56 (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  simp only [block56, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← Matrix.fromBlocks_smul]

theorem block56_zero : block56 0 0 0 0 = 0 := by
  simp [block56, Matrix.fromBlocks_zero]

theorem block56_one : block56 1 0 0 1 = 1 := by
  simp [block56, Matrix.fromBlocks_one]

theorem block56_mul (A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ) :
    block56 A1 B1 C1 D1 * block56 A2 B2 C2 D2 =
      block56 (A1 * A2 + B1 * C2) (A1 * B2 + B1 * D2)
              (C1 * A2 + D1 * C2) (C1 * B2 + D1 * D2) := by
  have h := (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv).map_mul
    (Matrix.fromBlocks A1 B1 C1 D1) (Matrix.fromBlocks A2 B2 C2 D2)
  rw [Matrix.fromBlocks_multiply] at h
  exact h.symm

theorem block56_trace (A B C D : Matrix (Fin 28) (Fin 28) ℂ) :
    Matrix.trace (block56 A B C D) = Matrix.trace A + Matrix.trace D := by
  simp only [Matrix.trace, Matrix.diag, block56, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun x => Matrix.fromBlocks A B C D x x),
    Fintype.sum_sum_type]
  simp

theorem block56_inj {A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 28) (Fin 28) ℂ}
    (h : block56 A1 B1 C1 D1 = block56 A2 B2 C2 D2) :
    A1 = A2 ∧ B1 = B2 ∧ C1 = C2 ∧ D1 = D2 := by
  unfold block56 at h
  have hf : Matrix.fromBlocks A1 B1 C1 D1 = Matrix.fromBlocks A2 B2 C2 D2 :=
    (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  exact Matrix.fromBlocks_inj.mp hf

def phi0 (X : Mat8 ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 (dWedge2 X) 0 0 (-(dWedge2 X)ᵀ)

def phi1 (α : Z412Alpha) : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 0 (contractMatrix48 α) (wedgeMatrix48 α) 0

def thetaMat : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 1 0 0 (-1)

def theta (M : Matrix (Fin 56) (Fin 56) ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  thetaMat * M * thetaMat

theorem phi0_add (X Y : Mat8 ℂ) : phi0 (X + Y) = phi0 X + phi0 Y := by
  simp only [phi0, dWedge2_add, transpose_add, neg_add_rev, block56_add, add_zero]
  congr 1; abel

theorem phi0_sub (X Y : Mat8 ℂ) : phi0 (X - Y) = phi0 X - phi0 Y := by
  simp only [phi0, dWedge2_sub, transpose_sub, neg_sub, block56_sub, sub_zero]
  congr 1; abel

theorem phi0_smul (c : ℂ) (X : Mat8 ℂ) : phi0 (c • X) = c • phi0 X := by
  simp [phi0, dWedge2_smul, block56_smul]

theorem phi0_zero : phi0 0 = 0 := by
  simp [phi0, dWedge2_zero, block56_zero]

theorem phi1_add (α β : Z412Alpha) : phi1 (α + β) = phi1 α + phi1 β := by
  have hc : contractMatrix48 (α + β) = contractMatrix48 α + contractMatrix48 β := by
    have hd : dual4 (α + β) = dual4 α + dual4 β := by funext q; simp [dual4, mul_add]
    rw [contractMatrix48, contractMatrix48, contractMatrix48, hd]; exact wedgeMatrix48_add _ _
  simp [phi1, hc, wedgeMatrix48_add, block56_add]

theorem phi1_sub (α β : Z412Alpha) : phi1 (α - β) = phi1 α - phi1 β := by
  have hc : contractMatrix48 (α - β) = contractMatrix48 α - contractMatrix48 β := by
    have hd : dual4 (α - β) = dual4 α - dual4 β := by funext q; simp [dual4, mul_sub]
    rw [contractMatrix48, contractMatrix48, contractMatrix48, hd]; exact wedgeMatrix48_sub _ _
  simp [phi1, hc, wedgeMatrix48_sub, block56_sub]

theorem phi1_smul (c : ℂ) (α : Z412Alpha) : phi1 (c • α) = c • phi1 α := by
  have hc : contractMatrix48 (c • α) = c • contractMatrix48 α := by
    have hd : dual4 (c • α) = c • dual4 α := by funext q; simp [dual4, mul_left_comm]
    rw [contractMatrix48, contractMatrix48, hd]; exact wedgeMatrix48_smul _ _
  simp [phi1, hc, wedgeMatrix48_smul, block56_smul]

theorem phi1_zero : phi1 0 = 0 := by
  have hc : contractMatrix48 (0 : Z412Alpha) = 0 := by
    have hd : dual4 (0 : Z412Alpha) = 0 := by funext q; simp [dual4]
    rw [contractMatrix48, hd]; exact wedgeMatrix48_zero
  simp [phi1, hc, wedgeMatrix48_zero, block56_zero]

theorem theta_phi0 (X : Mat8 ℂ) : theta (phi0 X) = phi0 X := by
  simp [theta, thetaMat, phi0, block56_mul]

theorem theta_phi1 (α : Z412Alpha) : theta (phi1 α) = -phi1 α := by
  rw [← neg_one_smul ℂ (phi1 α), phi1, block56_smul]
  simp [theta, thetaMat, block56_mul]

theorem theta_involutive (M : Matrix (Fin 56) (Fin 56) ℂ) : theta (theta M) = M := by
  have hsq : thetaMat * thetaMat = 1 := by simp [thetaMat, block56_mul, block56_one]
  calc
    theta (theta M) = (thetaMat * thetaMat) * M * (thetaMat * thetaMat) := by
      simp only [theta, Matrix.mul_assoc]
    _ = M := by rw [hsq, Matrix.one_mul, Matrix.mul_one]

theorem theta_mul (M N : Matrix (Fin 56) (Fin 56) ℂ) :
    theta (M * N) = theta M * theta N := by
  have hsq : thetaMat * thetaMat = 1 := by simp [thetaMat, block56_mul, block56_one]
  calc
    theta (M * N) = thetaMat * M * 1 * N * thetaMat := by
      simp only [theta, Matrix.mul_one, Matrix.mul_assoc]
    _ = thetaMat * M * (thetaMat * thetaMat) * N * thetaMat := by rw [hsq]
    _ = theta M * theta N := by simp only [theta, Matrix.mul_assoc]

theorem bracket_phi0_phi0 (X Y : Mat8 ℂ) :
    phi0 X * phi0 Y - phi0 Y * phi0 X = phi0 (X * Y - Y * X) := by
  simp only [phi0, block56_mul, block56_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    sub_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  congr 1
  · exact (dWedge2_bracket X Y).symm
  · rw [dWedge2_bracket X Y, transpose_sub, transpose_mul, transpose_mul]
    abel

theorem bracket_phi0_phi1 (X : Mat8 ℂ) (hX : X.trace = 0) (α : Z412Alpha) :
    phi0 X * phi1 α - phi1 α * phi0 X = phi1 (sl8InfAct X α) := by
  simp only [phi0, phi1, block56_mul, block56_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, sub_zero, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
  congr 1
  · exact (contractMatrix48_sl8InfAct_traceless X hX α).symm
  · rw [wedgeMatrix48_sl8InfAct_traceless X hX α]
    noncomm_ring

theorem trace_phi0_phi0 (X Y : Mat8 ℂ) (hX : X.trace = 0) (hY : Y.trace = 0) :
    Matrix.trace (phi0 X * phi0 Y) = 12 * Matrix.trace (X * Y) := by
  simp only [phi0, block56_mul, block56_trace, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [← transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm (dWedge2 Y),
    dWedge2_trace_mul, hX, hY]
  ring

theorem trace_phi1_phi1 (α β : Z412Alpha) :
    Matrix.trace (phi1 α * phi1 β) = 12 * ∑ q : Fin 70, epsilon ℂ q * α q * β q.rev := by
  simp only [phi1, block56_mul, block56_trace, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.trace_mul_comm (wedgeMatrix48 α) (contractMatrix48 β)]
  have hcw (x y : Z412Alpha) :
      Matrix.trace (contractMatrix48 x * wedgeMatrix48 y) =
        6 * ∑ q : Fin 70, epsilon ℂ q * x q * y q.rev := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    have hpair : (∑ p : Fin 28, ∑ q : Fin 28, contractMatrix48 x p q * wedgeMatrix48 y q p) =
        ∑ iu : Fin 70 × Fin 6,
          contractMatrix48 x (exteriorPair iu).1 (exteriorPair iu).2 *
          wedgeMatrix48 y (exteriorPair iu).2 (exteriorPair iu).1 := by
      symm
      rw [← Fintype.sum_prod_type']
      apply Fintype.sum_of_injective exteriorPair exteriorPair_injective
      · rintro ⟨p, q⟩ hnot
        have hw0 : wedgeCode p q = 0 := by
          by_contra hne
          obtain ⟨u, hu⟩ := wedgeCode_support p q hne
          exact hnot ⟨_, hu⟩
        rw [contractMatrix48, wedgeMatrix48_eq_bridgeWedge, bridgeWedge, of_apply, coefficient,
          ite_eq_left hw0, zero_mul]
      · intro iu; rfl
    rw [hpair, Fintype.sum_prod_type]
    have hslot (q : Fin 70) (u : Fin 6) :
        contractMatrix48 x (bridgeSlot q u) (bridgeSlot q u.rev) *
        wedgeMatrix48 y (bridgeSlot q u.rev) (bridgeSlot q u) =
        epsilon ℂ q * x q * y q.rev := by
      have hw_slot (z : Z412Alpha) :
          wedgeMatrix48 z (bridgeSlot q u) (bridgeSlot q u.rev) =
            oriented u (epsilon ℂ q * z q.rev) := by
        obtain ⟨hn, hi, hs⟩ := wedgeCode_pair q u
        rw [wedgeMatrix48_eq_bridgeWedge]
        simp only [bridgeWedge, of_apply, coefficient, ite_eq_right hn, hi, hs, epsilon, oriented]
        cases complementNegative q <;> by_cases h : u.val = 1 ∨ u.val = 4 <;> simp [h]
      have hsym : wedgeMatrix48 y (bridgeSlot q u.rev) (bridgeSlot q u) =
          wedgeMatrix48 y (bridgeSlot q u) (bridgeSlot q u.rev) :=
        congrFun (congrFun (wedge_symm y) (bridgeSlot q u)) (bridgeSlot q u.rev)
      rw [contractMatrix48, hsym, hw_slot (dual4 x), hw_slot y, dual4, Fin.rev_rev, epsilon_rev]
      have hsq := epsilon_sq (R := ℂ) q
      unfold oriented
      split_ifs <;> linear_combination (x q * y q.rev * epsilon ℂ q) * hsq
    simp only [exteriorPair, hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    norm_num
  have hsym : (∑ q : Fin 70, epsilon ℂ q * β q * α q.rev) =
      ∑ q : Fin 70, epsilon ℂ q * α q * β q.rev := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ Fin.rev_involutive)]
    refine Finset.sum_congr rfl fun q _ => ?_
    change epsilon ℂ q.rev * β q.rev * α q.rev.rev = _
    rw [epsilon_rev, Fin.rev_rev]; ring
  rw [hcw α β, hcw β α, hsym]
  ring

theorem trace_phi0_phi1 (X : Mat8 ℂ) (α : Z412Alpha) :
    Matrix.trace (phi0 X * phi1 α) = 0 := by
  simp [phi0, phi1, block56_mul, block56_trace]

theorem trace_phi1_phi0 (α : Z412Alpha) (X : Mat8 ℂ) :
    Matrix.trace (phi1 α * phi0 X) = 0 := by
  rw [Matrix.trace_mul_comm, trace_phi0_phi1]

def tracelessSingle (a b : Fin 8) : Mat8 ℂ :=
  Matrix.single a b 1 - if a = b then (1 / 8 : ℂ) • 1 else 0

theorem tracelessSingle_trace (a b : Fin 8) : (tracelessSingle a b).trace = 0 := by
  unfold tracelessSingle
  by_cases h : a = b
  · subst h
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  · simp [h]

def bracket11 (α β : Z412Alpha) : Mat8 ℂ :=
  .of fun a b =>
    ∑ q : Fin 70, epsilon ℂ q * sl8InfAct (tracelessSingle b a) α q * β q.rev

private def hasDigit (q : Fin 70) (a : Fin 8) : Bool :=
  bridgeRowDigit q 0 == a || bridgeRowDigit q 1 == a ||
  bridgeRowDigit q 2 == a || bridgeRowDigit q 3 == a

private theorem sl8InfAct_tracelessSingle_diag (a : Fin 8) (α : Z412Alpha) (q : Fin 70) :
    sl8InfAct (tracelessSingle a a) α q =
      (if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) * α q := by
  have hts : tracelessSingle a a = diagonal (fun i => (if i = a then (1 : ℂ) else 0) - 1 / 8) := by
    ext i j
    simp only [tracelessSingle, ite_true, Matrix.sub_apply, Matrix.single_apply,
      Matrix.smul_apply, Matrix.one_apply, diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hij : i = j
    · subst hij; by_cases hia : i = a <;> simp [hia, Ne.symm]
    · have : ¬(a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp [hij, this]
  rw [hts, sl8InfAct_diagonal, Fin.sum_univ_four]
  have hdist : ∀ q : Fin 70,
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 1 ∧ bridgeRowDigit q 0 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 1 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 1 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 2 ≠ bridgeRowDigit q 3 := by
    decide +kernel
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hdist q
  congr 1
  unfold hasDigit
  by_cases h0 : bridgeRowDigit q 0 = a
  · subst h0; simp [h01.symm, h02.symm, h03.symm]; ring
  · by_cases h1 : bridgeRowDigit q 1 = a
    · subst h1; simp [h01, h12.symm, h13.symm]; ring
    · by_cases h2 : bridgeRowDigit q 2 = a
      · subst h2; simp [h02, h12, h23.symm]; ring
      · by_cases h3 : bridgeRowDigit q 3 = a
        · subst h3; simp [h03, h13, h23]; ring
        · simp [h0, h1, h2, h3]; ring

private def sum8Z (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private theorem finset_sum8Z (f : Fin 8 → ℤ) : (∑ a : Fin 8, f a) = sum8Z f := by
  rw [Fin.sum_univ_eight]; rfl

private def sum7Z (f : Fin 7 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private theorem finset_sum7Z (f : Fin 7 → ℤ) : (∑ i : Fin 7, f i) = sum7Z f := by
  rw [Fin.sum_univ_seven]; rfl

theorem bracket11_trace (α β : Z412Alpha) : (bracket11 α β).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, bracket11, of_apply, sl8InfAct_tracelessSingle_diag]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hcount : ∀ q : Fin 70,
      sum8Z (fun a => if hasDigit q a then (1 : ℤ) else -1) = 0 := by decide +kernel
  have hQ : (∑ a : Fin 8, if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) = 0 := by
    have hZ : (∑ a : Fin 8, (if hasDigit q a then (1 : ℂ) else -1)) = 0 := by
      have h1 : (∑ a : Fin 8, if hasDigit q a then (1 : ℤ) else -1) = 0 := by
        rw [finset_sum8Z]; exact hcount q
      have := congrArg (Int.cast : ℤ → ℂ) h1
      simpa [apply_ite (Int.cast : ℤ → ℂ)] using this
    calc
      (∑ a : Fin 8, if hasDigit q a then (1 / 2 : ℂ) else -1 / 2)
        = (1 / 2 : ℂ) * ∑ a : Fin 8, (if hasDigit q a then (1 : ℂ) else -1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          cases hasDigit q a <;> simp [neg_div]
      _ = 0 := by rw [hZ, mul_zero]
  calc
    ∑ a : Fin 8, epsilon ℂ q * ((if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) * α q) * β q.rev
      = (∑ a : Fin 8, if hasDigit q a then (1 / 2 : ℂ) else -1 / 2) *
          (epsilon ℂ q * α q * β q.rev) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [hQ, zero_mul]

/-- Exact trace-extraction formula for `bracket11 α β` in terms of
`M = contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α`:
`6 * bracket11 α β a b = tr_28 (dWedge2 (tracelessSingle b a) * M)`. -/
private theorem six_mul_bracket11_eq_trace (α β : Z412Alpha) (a b : Fin 8) :
    6 * bracket11 α β a b =
      Matrix.trace (dWedge2 (tracelessSingle b a) *
        (contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α)) := by
  have hcyc_gen (A B C : Matrix (Fin 56) (Fin 56) ℂ) :
      Matrix.trace (A * (B * C - C * B)) = Matrix.trace ((A * B - B * A) * C) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
    apply congrArg (fun t : ℂ => Matrix.trace (A * (B * C)) - t)
    rw [Matrix.trace_mul_comm A (C * B), Matrix.mul_assoc,
      Matrix.trace_mul_comm C (B * A), Matrix.mul_assoc]
  have h2_gen (D M : Matrix (Fin 28) (Fin 28) ℂ) :
      Matrix.trace (block56 D 0 0 (-Dᵀ) * block56 M 0 0 (-Mᵀ)) = 2 * Matrix.trace (D * M) := by
    rw [block56_mul, block56_trace]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, ← transpose_mul, Matrix.trace_transpose]
    rw [Matrix.trace_mul_comm M D, two_mul]
  have hcomm_gen (C1 W1 C2 W2 : Matrix (Fin 28) (Fin 28) ℂ)
      (hC1 : C1ᵀ = C1) (hW1 : W1ᵀ = W1) (hC2 : C2ᵀ = C2) (hW2 : W2ᵀ = W2) :
      block56 0 C1 W1 0 * block56 0 C2 W2 0 - block56 0 C2 W2 0 * block56 0 C1 W1 0 =
        block56 (C1 * W2 - C2 * W1) 0 0 (-(C1 * W2 - C2 * W1)ᵀ) := by
    rw [block56_mul, block56_mul, block56_sub]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero,
      transpose_sub, transpose_mul, hC1, hW1, hC2, hW2, neg_sub]
  have h1 : Matrix.trace (phi0 (tracelessSingle b a) * (phi1 α * phi1 β - phi1 β * phi1 α)) =
      12 * bracket11 α β a b := by
    rw [hcyc_gen, bracket_phi0_phi1 _ (tracelessSingle_trace b a) α, trace_phi1_phi1,
      bracket11, Matrix.of_apply]
  have h2 : Matrix.trace (phi0 (tracelessSingle b a) * (phi1 α * phi1 β - phi1 β * phi1 α)) =
      2 * Matrix.trace (dWedge2 (tracelessSingle b a) *
        (contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α)) := by
    have hcs (x : Z412Alpha) : (contractMatrix48 x)ᵀ = contractMatrix48 x := wedge_symm (dual4 x)
    rw [phi0, phi1, phi1, hcomm_gen _ _ _ _ (hcs α) (wedge_symm α) (hcs β) (wedge_symm β), h2_gen]
  have h12 := h2.symm.trans h1
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [← mul_assoc, show (2 : ℂ) * 6 = 12 by norm_num]
  exact h12.symm

/-! ### Fast Levi-Civita proof of `dWedge2_bracket11` (zero large `decide +kernel` tables!) -/

private def pairIdx28 (i j : Fin 8) : Fin 28 :=
  Fin.ofNat 28 (i.val * (15 - i.val) / 2 + (j.val - i.val - 1))

private theorem lo_hi_pairIdx28 : ∀ i j : Fin 8, i < j →
    lo (pairIdx28 i j) = i ∧ hi (pairIdx28 i j) = j := by decide +kernel

private theorem pairIdx28_lo_hi : ∀ p : Fin 28, pairIdx28 (lo p) (hi p) = p := by decide +kernel

/-- Completely alternating 4-form `W4 α a b c d` extending `wedgeMatrix48 α`. -/
private def W4 (α : Z412Alpha) (a b c d : Fin 8) : ℂ :=
  let s1 : ℂ := if a < b then 1 else if b < a then -1 else 0
  let s2 : ℂ := if c < d then 1 else if d < c then -1 else 0
  let p := if a < b then pairIdx28 a b else pairIdx28 b a
  let q := if c < d then pairIdx28 c d else pairIdx28 d c
  s1 * s2 * wedgeMatrix48 α p q

private def C4 (α : Z412Alpha) (a b c d : Fin 8) : ℂ := W4 (dual4 α) a b c d

private theorem W4_pair (α : Z412Alpha) (p q : Fin 28) :
    W4 α (lo p) (hi p) (lo q) (hi q) = wedgeMatrix48 α p q := by
  simp [W4, lo_lt_hi p, lo_lt_hi q, pairIdx28_lo_hi]

private theorem C4_pair (α : Z412Alpha) (p q : Fin 28) :
    C4 α (lo p) (hi p) (lo q) (hi q) = contractMatrix48 α p q :=
  W4_pair (dual4 α) p q

private theorem W4_swap12 (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α b a c d = -W4 α a b c d := by
  dsimp only [W4]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [h, h.not_gt, ite_true, ite_false]; ring
  · simp
  · simp only [h, h.not_gt, ite_true, ite_false]; ring

private theorem W4_swap34 (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α a b d c = -W4 α a b c d := by
  dsimp only [W4]
  rcases lt_trichotomy c d with h | rfl | h
  · simp only [h, h.not_gt, ite_true, ite_false]; ring
  · simp
  · simp only [h, h.not_gt, ite_true, ite_false]; ring

private theorem W4_swap_pairs (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α c d a b = W4 α a b c d := by
  dsimp only [W4]
  have hsym := congrFun (congrFun (wedge_symm α)
    (if c < d then pairIdx28 c d else pairIdx28 d c))
    (if a < b then pairIdx28 a b else pairIdx28 b a)
  dsimp only [transpose_apply] at hsym
  rw [hsym]; ring

private theorem W4_swap23 (α : Z412Alpha) (a b c d : Fin 8) :
    W4 α a c b d = -W4 α a b c d := by
  -- Use `wedge_pair_sum` on `Pi.single p 1` / `form_middle` directly from `wedgeCode`!
  have hquad (q : Fin 70) :
      let e (u v : Fin 8) (s : Fin 28) : ℂ :=
        (if lo s = u ∧ hi s = v then 1 else 0) - (if lo s = v ∧ hi s = u then 1 else 0)
      (∑ u : Fin 6, oriented u (e a b (bridgeSlot q u) * e c d (bridgeSlot q u.rev))) =
        -(∑ u : Fin 6, oriented u (e a c (bridgeSlot q u) * e b d (bridgeSlot q u.rev))) := by
    intro e
    have h6 (f : Fin 6 → Fin 6 → ℂ) :
        (∑ u : Fin 6, oriented u (f u u.rev)) =
          f 0 5 - f 1 4 + f 2 3 + f 3 2 - f 4 1 + f 5 0 := by
      rw [show (∑ u : Fin 6, oriented u (f u u.rev)) = f 0 5 + (-f 1 4 + (f 2 3 + (f 3 2 +
          (-f 4 1 + (f 5 0 + 0))))) from by
        simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]; rfl]
      ring
    have hslots : ∀ q : Fin 70,
        lo (bridgeSlot q 0) = bridgeRowDigit q 0 ∧ hi (bridgeSlot q 0) = bridgeRowDigit q 1 ∧
        lo (bridgeSlot q 1) = bridgeRowDigit q 0 ∧ hi (bridgeSlot q 1) = bridgeRowDigit q 2 ∧
        lo (bridgeSlot q 2) = bridgeRowDigit q 0 ∧ hi (bridgeSlot q 2) = bridgeRowDigit q 3 ∧
        lo (bridgeSlot q 3) = bridgeRowDigit q 1 ∧ hi (bridgeSlot q 3) = bridgeRowDigit q 2 ∧
        lo (bridgeSlot q 4) = bridgeRowDigit q 1 ∧ hi (bridgeSlot q 4) = bridgeRowDigit q 3 ∧
        lo (bridgeSlot q 5) = bridgeRowDigit q 2 ∧ hi (bridgeSlot q 5) = bridgeRowDigit q 3 := by
      decide +kernel
    have he (x y : Fin 8) (s : Fin 28) :
        e x y s = (1 : Mat8 ℂ) (lo s) x * (1 : Mat8 ℂ) (hi s) y -
                  (1 : Mat8 ℂ) (lo s) y * (1 : Mat8 ℂ) (hi s) x := by
      simp only [e, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_and]
      congr 1 <;> (by_cases h1 : lo s = x <;> by_cases h2 : hi s = y <;>
        by_cases h3 : lo s = y <;> by_cases h4 : hi s = x <;> simp [h1, h2, h3, h4, eq_comm])
    obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h⟩ := hslots q
    rw [h6 (fun u v => e a b (bridgeSlot q u) * e c d (bridgeSlot q v)),
        h6 (fun u v => e a c (bridgeSlot q u) * e b d (bridgeSlot q v))]
    rw [he a b (bridgeSlot q 0), he c d (bridgeSlot q 5),
        he a b (bridgeSlot q 1), he c d (bridgeSlot q 4),
        he a b (bridgeSlot q 2), he c d (bridgeSlot q 3),
        he a b (bridgeSlot q 3), he c d (bridgeSlot q 2),
        he a b (bridgeSlot q 4), he c d (bridgeSlot q 1),
        he a b (bridgeSlot q 5), he c d (bridgeSlot q 0),
        he a c (bridgeSlot q 0), he b d (bridgeSlot q 5),
        he a c (bridgeSlot q 1), he b d (bridgeSlot q 4),
        he a c (bridgeSlot q 2), he b d (bridgeSlot q 3),
        he a c (bridgeSlot q 3), he b d (bridgeSlot q 2),
        he a c (bridgeSlot q 4), he b d (bridgeSlot q 1),
        he a c (bridgeSlot q 5), he b d (bridgeSlot q 0),
        h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h]
    ring
  have hW4_dot (x y z w : Fin 8) :
      let e (u v : Fin 8) (s : Fin 28) : ℂ :=
        (if lo s = u ∧ hi s = v then 1 else 0) - (if lo s = v ∧ hi s = u then 1 else 0)
      W4 α x y z w = dotProduct (e x y) (wedgeMatrix48 α *ᵥ e z w) := by
    intro e
    have he_single (u v : Fin 8) :
        e u v = (if u < v then (1 : ℂ) else if v < u then -1 else 0) •
          Pi.single (if u < v then pairIdx28 u v else pairIdx28 v u) 1 := by
      funext s
      simp only [e, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rcases lt_trichotomy u v with h | rfl | h
      · have hne : ¬(lo s = v ∧ hi s = u) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt h) (h1 ▸ h2 ▸ lo_lt_hi s)
        have hiff : (lo s = u ∧ hi s = v) ↔ s = pairIdx28 u v := by
          constructor
          · rintro ⟨rfl, rfl⟩; exact (pairIdx28_lo_hi s).symm
          · rintro rfl; exact lo_hi_pairIdx28 u v h
        simp [h, hne, hiff]
      · have hne : ¬(lo s = u ∧ hi s = u) := fun ⟨h1, h2⟩ => lo_ne_hi s (h1.trans h2.symm)
        simp [hne]
      · have hne : ¬(lo s = u ∧ hi s = v) := fun ⟨h1, h2⟩ =>
          not_lt.mpr (le_of_lt h) (h1 ▸ h2 ▸ lo_lt_hi s)
        have hiff : (lo s = v ∧ hi s = u) ↔ s = pairIdx28 v u := by
          constructor
          · rintro ⟨rfl, rfl⟩; exact (pairIdx28_lo_hi s).symm
          · rintro rfl; exact lo_hi_pairIdx28 v u h
        simp only [h, h.not_gt, hne, hiff, ite_true, ite_false, zero_sub]
        split_ifs <;> ring
    rw [he_single x y, he_single z w, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, smul_eq_mul, smul_eq_mul, W4]
    simp only [Matrix.col_apply]
    ring
  rw [hW4_dot a c b d, hW4_dot a b c d, wedge_pair_sum, wedge_pair_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_neg, hquad q, neg_neg]

private theorem W4_perm (α : Z412Alpha) (u : Fin 4 → Fin 8) (σ : Equiv.Perm (Fin 4)) :
    W4 α (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * W4 α (u 0) (u 1) (u 2) (u 3) := by
  have hswap (i j : Fin 4) (hij : i ≠ j) (v : Fin 4 → Fin 8) :
      W4 α (v (Equiv.swap i j 0)) (v (Equiv.swap i j 1)) (v (Equiv.swap i j 2)) (v (Equiv.swap i j 3)) =
        -W4 α (v 0) (v 1) (v 2) (v 3) := by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · simpa [Equiv.swap_apply_def] using W4_swap12 α (v 0) (v 1) (v 2) (v 3)
    · calc
        W4 α (v 2) (v 1) (v 0) (v 3) = -W4 α (v 1) (v 2) (v 0) (v 3) := W4_swap12 α _ _ _ _
        _ = W4 α (v 1) (v 0) (v 2) (v 3) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap12 α _ _ _ _
    · calc
        W4 α (v 3) (v 1) (v 2) (v 0) = -W4 α (v 3) (v 1) (v 0) (v 2) := W4_swap34 α _ _ _ _
        _ = -W4 α (v 0) (v 2) (v 3) (v 1) := by rw [W4_swap_pairs]
        _ = W4 α (v 0) (v 2) (v 1) (v 3) := by rw [W4_swap34, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap23 α _ _ _ _
    · simpa [Equiv.swap_apply_def] using W4_swap12 α (v 0) (v 1) (v 2) (v 3)
    · simpa [Equiv.swap_apply_def] using W4_swap23 α (v 0) (v 1) (v 2) (v 3)
    · calc
        W4 α (v 0) (v 3) (v 2) (v 1) = -W4 α (v 0) (v 3) (v 1) (v 2) := W4_swap34 α _ _ _ _
        _ = W4 α (v 0) (v 1) (v 3) (v 2) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap34 α _ _ _ _
    · calc
        W4 α (v 2) (v 1) (v 0) (v 3) = -W4 α (v 1) (v 2) (v 0) (v 3) := W4_swap12 α _ _ _ _
        _ = W4 α (v 1) (v 0) (v 2) (v 3) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap12 α _ _ _ _
    · simpa [Equiv.swap_apply_def] using W4_swap23 α (v 0) (v 1) (v 2) (v 3)
    · simpa [Equiv.swap_apply_def] using W4_swap34 α (v 0) (v 1) (v 2) (v 3)
    · calc
        W4 α (v 3) (v 1) (v 2) (v 0) = -W4 α (v 3) (v 1) (v 0) (v 2) := W4_swap34 α _ _ _ _
        _ = -W4 α (v 0) (v 2) (v 3) (v 1) := by rw [W4_swap_pairs]
        _ = W4 α (v 0) (v 2) (v 1) (v 3) := by rw [W4_swap34, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap23 α _ _ _ _
    · calc
        W4 α (v 0) (v 3) (v 2) (v 1) = -W4 α (v 0) (v 3) (v 1) (v 2) := W4_swap34 α _ _ _ _
        _ = W4 α (v 0) (v 1) (v 3) (v 2) := by rw [W4_swap23, neg_neg]
        _ = -W4 α (v 0) (v 1) (v 2) (v 3) := W4_swap34 α _ _ _ _
    · simpa [Equiv.swap_apply_def] using W4_swap34 α (v 0) (v 1) (v 2) (v 3)
  induction σ using Equiv.Perm.swap_induction_on generalizing u with
  | one => simp
  | swap_mul τ i j hij ih =>
    have h1 := ih (u ∘ Equiv.swap i j)
    have h2 := hswap i j hij u
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij, Units.val_mul, Int.cast_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1 ⊢
    rw [h1, h2]
    ring

private def sgn8 (f : Fin 8 → Fin 8) : ℂ :=
  if h : Function.Bijective f then ((Equiv.Perm.sign (Equiv.ofBijective f h) : ℤ) : ℂ) else 0

private theorem sgn8_comp_perm (f : Fin 8 → Fin 8) (τ : Equiv.Perm (Fin 8)) :
    sgn8 (f ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * sgn8 f := by
  unfold sgn8
  by_cases hf : Function.Bijective f
  · have hft : Function.Bijective (f ∘ τ) := hf.comp τ.bijective
    rw [dite_eq_left hft, dite_eq_left hf]
    have heq : Equiv.ofBijective (f ∘ τ) hft = τ.trans (Equiv.ofBijective f hf) := by
      ext i; rfl
    rw [heq]
    change ((Equiv.Perm.sign ((Equiv.ofBijective f hf) * τ) : ℤ) : ℂ) = _
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have hft : ¬Function.Bijective (f ∘ τ) := fun h => by
      have : f = (f ∘ τ) ∘ τ.symm := by funext i; simp
      exact hf (this ▸ h.comp τ.symm.bijective)
    rw [dite_eq_right hft, dite_eq_right hf, mul_zero]

private theorem vandermonde_eq_prod28 (f : Fin 8 → ℤ) :
    (∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
      ∏ p : Fin 28, (f (hi p) - f (lo p)) := by
  have h1 : (∏ i : Fin 8, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
      ∏ ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => ij.1 < ij.2), (f ij.2 - f ij.1) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    congr 1; ext j; simp
  rw [h1]
  symm
  refine Finset.prod_bij (fun p _ => (lo p, hi p)) ?_ ?_ ?_ ?_
  · intro p _; simp [lo_lt_hi p]
  · intro p1 _ p2 _ h
    obtain ⟨hlo, hhi⟩ := Prod.mk.inj h
    rw [← pairIdx28_lo_hi p1, ← pairIdx28_lo_hi p2, hlo, hhi]
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨pairIdx28 i j, Finset.mem_univ _, Prod.ext (lo_hi_pairIdx28 i j hij).1 (lo_hi_pairIdx28 i j hij).2⟩
  · intro _ _; rfl

private theorem perm_sign_eq_inv_prod (σ : Equiv.Perm (Fin 8)) :
    (Equiv.Perm.sign σ : ℤ) =
      ∏ p : Fin 28, if σ (lo p) < σ (hi p) then (1 : ℤ) else -1 := by
  let v0 : Fin 8 → ℤ := fun i => (i.val : ℤ)
  have hv_sub : Matrix.vandermonde (v0 ∘ σ) = (Matrix.vandermonde v0).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde]
  have hdet_eq : (Matrix.vandermonde (v0 ∘ σ)).det =
      (Equiv.Perm.sign σ : ℤ) * (Matrix.vandermonde v0).det := by
    rw [hv_sub, Matrix.det_permute]; rfl
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, vandermonde_eq_prod28, vandermonde_eq_prod28] at hdet_eq
  let imgPair (p : Fin 28) : Fin 28 :=
    if σ (lo p) < σ (hi p) then pairIdx28 (σ (lo p)) (σ (hi p))
    else pairIdx28 (σ (hi p)) (σ (lo p))
  have himg_lo_hi (p : Fin 28) :
      (σ (lo p) < σ (hi p) → lo (imgPair p) = σ (lo p) ∧ hi (imgPair p) = σ (hi p)) ∧
      (¬σ (lo p) < σ (hi p) → lo (imgPair p) = σ (hi p) ∧ hi (imgPair p) = σ (lo p)) := by
    constructor
    · intro hlt; simpa [imgPair, hlt] using lo_hi_pairIdx28 (σ (lo p)) (σ (hi p)) hlt
    · intro hnot
      have hgt : σ (hi p) < σ (lo p) :=
        lt_of_le_of_ne (not_lt.mp hnot) (fun h => lo_ne_hi p (σ.injective h.symm))
      simpa [imgPair, hnot] using lo_hi_pairIdx28 (σ (hi p)) (σ (lo p)) hgt
  have himg_bij : Function.Bijective imgPair := by
    apply Finite.injective_iff_bijective.mp
    intro p1 p2 heq
    have hset (p : Fin 28) : ({lo (imgPair p), hi (imgPair p)} : Set (Fin 8)) = {σ (lo p), σ (hi p)} := by
      by_cases h : σ (lo p) < σ (hi p)
      · rw [(himg_lo_hi p).1 h |>.1, (himg_lo_hi p).1 h |>.2]
      · rw [(himg_lo_hi p).2 h |>.1, (himg_lo_hi p).2 h |>.2, Set.pair_comm]
    have hset_eq : ({σ (lo p1), σ (hi p1)} : Set (Fin 8)) = {σ (lo p2), σ (hi p2)} := by
      rw [← hset p1, ← hset p2, heq]
    have hmem1 : σ (lo p1) = σ (lo p2) ∨ σ (lo p1) = σ (hi p2) := by
      have := Set.mem_insert (σ (lo p1)) {σ (hi p1)}; rw [hset_eq] at this; exact this
    have hmem2 : σ (hi p1) = σ (lo p2) ∨ σ (hi p1) = σ (hi p2) := by
      have := Set.mem_insert_of_mem (σ (lo p1)) (Set.mem_singleton (σ (hi p1))); rw [hset_eq] at this; exact this
    have h1 : lo p1 = lo p2 ∨ lo p1 = hi p2 := hmem1.imp (fun h => σ.injective h) (fun h => σ.injective h)
    have h2 : hi p1 = lo p2 ∨ hi p1 = hi p2 := hmem2.imp (fun h => σ.injective h) (fun h => σ.injective h)
    have hlt1 := lo_lt_hi p1
    have hlt2 := lo_lt_hi p2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (lo_ne_hi p1)
    · rw [← pairIdx28_lo_hi p1, ← pairIdx28_lo_hi p2, h1, h2]
    · exact absurd (lt_trans hlt1 (h2 ▸ hlt2)) (not_lt.mpr (le_of_eq h1.symm))
    · exact absurd (h1.trans h2.symm) (lo_ne_hi p1)
  have hfactor : (∏ p : Fin 28, (v0 (σ (hi p)) - v0 (σ (lo p)))) =
      (∏ p : Fin 28, if σ (lo p) < σ (hi p) then (1 : ℤ) else -1) *
        ∏ p : Fin 28, (v0 (hi p) - v0 (lo p)) := by
    have hrew : (∏ p : Fin 28, (v0 (hi p) - v0 (lo p))) =
        ∏ p : Fin 28, (v0 (hi (imgPair p)) - v0 (lo (imgPair p))) := by
      symm
      exact Equiv.prod_comp (Equiv.ofBijective imgPair himg_bij) (fun p => v0 (hi p) - v0 (lo p))
    rw [hrew, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hlt : σ (lo p) < σ (hi p)
    · rw [ite_eq_left hlt, one_mul, (himg_lo_hi p).1 hlt |>.1, (himg_lo_hi p).1 hlt |>.2]
    · rw [ite_eq_right hlt, (himg_lo_hi p).2 hlt |>.1, (himg_lo_hi p).2 hlt |>.2]; ring
  have hpos : (0 : ℤ) < ∏ p : Fin 28, (v0 (hi p) - v0 (lo p)) := by
    apply Finset.prod_pos
    intro p _
    have hlt : (lo p).val < (hi p).val := lo_lt_hi p
    change (0 : ℤ) < ((hi p).val : ℤ) - ((lo p).val : ℤ)
    omega
  apply mul_right_cancel₀ (ne_of_gt hpos)
  exact hdet_eq.symm.trans hfactor

private theorem sgn8_quadDigits (q : Fin 70) : sgn8 (quadDigits q) = epsilon ℂ q := by
  have hbij : ∀ q : Fin 70, Function.Bijective (quadDigits q) := fun q =>
    Finite.injective_iff_bijective.mp ((by unfold Function.Injective; decide +kernel :
      ∀ r : Fin 70, Function.Injective (quadDigits r)) q)
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective (quadDigits q) (hbij q)
  have hcheck : ∀ q : Fin 70,
      (List.ofFn fun p : Fin 28 =>
        if quadDigits q (lo p) < quadDigits q (hi p) then (1 : ℤ) else -1).prod = epsilon ℤ q := by
    decide +kernel
  have hZ : (Equiv.Perm.sign σ : ℤ) = epsilon ℤ q := by
    rw [perm_sign_eq_inv_prod σ, ← List.prod_ofFn]
    exact hcheck q
  rw [sgn8, dite_eq_left (hbij q)]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) = epsilon ℂ q
  rw [hZ]
  unfold epsilon; split <;> simp

private theorem bijective_append4 {a0 a1 a2 a3 b0 b1 b2 b3 : Fin 8}
    (h : ([a0, a1, a2, a3, b0, b1, b2, b3] : List (Fin 8)).Nodup) :
    Function.Bijective (Fin.append ![a0, a1, a2, a3] ![b0, b1, b2, b3]) := by
  apply Finite.injective_iff_bijective.mp
  let L : List (Fin 8) := [a0, a1, a2, a3, b0, b1, b2, b3]
  have hget (i : Fin 8) :
      Fin.append ![a0, a1, a2, a3] ![b0, b1, b2, b3] i = L.get ⟨i.val, by simp [L]⟩ := by
    fin_cases i <;> rfl
  intro i j hij
  rw [hget i, hget j, List.Nodup.get_inj_iff h] at hij
  exact Fin.ext (congrArg Fin.val hij)

/-- **Hodge duality on 8-tuples**: for any bijection `Fin.append u v : Fin 8 → Fin 8`,
`W4 β u = sgn8 (Fin.append u v) * C4 β v`. -/
private theorem W4_hodge_dual (β : Z412Alpha) (u v : Fin 4 → Fin 8)
    (hbij : Function.Bijective (Fin.append u v)) :
    W4 β (u 0) (u 1) (u 2) (u 3) =
      sgn8 (Fin.append u v) * C4 β (v 0) (v 1) (v 2) (v 3) := by
  let σu : Equiv.Perm (Fin 4) := Tuple.sort u
  let σv : Equiv.Perm (Fin 4) := Tuple.sort v
  have hu_inj : Function.Injective u := fun i j h => by
    have := hbij.1 (show Fin.append u v (Fin.castAdd 4 i) = Fin.append u v (Fin.castAdd 4 j) by
      simpa using h)
    exact Fin.castAdd_injective 4 4 this
  have hv_inj : Function.Injective v := fun i j h => by
    have := hbij.1 (show Fin.append u v (Fin.natAdd 4 i) = Fin.append u v (Fin.natAdd 4 j) by
      rw [Fin.append_right, Fin.append_right]; exact h)
    exact Fin.natAdd_injective 4 4 this
  have hu_strict : StrictMono (u ∘ σu) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hu_inj.comp σu.injective)
  have hv_strict : StrictMono (v ∘ σv) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv_inj.comp σv.injective)
  -- Identify `u ∘ σu` with `bridgeRowDigit q` for a unique `q : Fin 70`!
  let eu : Fin 4 ↪o Fin 8 := OrderEmbedding.ofStrictMono (u ∘ σu) hu_strict
  let q : Fin 70 := z412RowEquiv.symm (orderedQuad (RelEmbedding.refl _), orderedQuad eu)
  have hqu : u ∘ σu = bridgeRowDigit q := by
    have h1 : (z412RowEquiv q).2 = orderedQuad eu :=
      congrArg Prod.snd (z412RowEquiv.apply_symm_apply (orderedQuad (RelEmbedding.refl _), orderedQuad eu))
    have hrow : (z412RowEquiv q).2 = orderedQuad (rowEmbedding q) := rfl
    rw [hrow] at h1
    have h2 := congrArg (fun s => s.val.orderEmbOfFin s.property) h1
    rw [orderedQuad_order, orderedQuad_order] at h2
    funext k
    exact (DFunLike.congr_fun h2 k).symm
  have hqv : v ∘ σv = bridgeRowDigit q.rev := by
    have hdisj : ∀ i j : Fin 4, (u ∘ σu) i ≠ (v ∘ σv) j := fun i j h => by
      have := hbij.1 (show Fin.append u v (Fin.castAdd 4 (σu i)) =
          Fin.append u v (Fin.natAdd 4 (σv j)) by
        rw [Fin.append_left, Fin.append_right]; exact h)
      have : (Fin.castAdd 4 (σu i)).val = (Fin.natAdd 4 (σv j)).val := congrArg Fin.val this
      simp at this; omega
    have hquad_inj : ∀ r : Fin 70, Function.Injective (quadDigits r) := by
      unfold Function.Injective; decide +kernel
    have hset : Finset.univ.image (v ∘ σv) = Finset.univ.image (bridgeRowDigit q.rev) := by
      ext a
      have hcov : ∀ a : Fin 8, (∃ i : Fin 4, bridgeRowDigit q i = a) ∨
          (∃ j : Fin 4, bridgeRowDigit q.rev j = a) := by
        intro a
        obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.mp (hquad_inj q)).2 a
        revert hk
        refine Fin.addCases (m := 4) (n := 4) (fun i hk => Or.inl ⟨i, ?_⟩) (fun j hk => Or.inr ⟨j, ?_⟩) k
        · simpa [quadDigits] using hk
        · rw [quadDigits, Fin.append_right] at hk; exact hk
      have hdisj_q : ∀ i j : Fin 4, bridgeRowDigit q i ≠ bridgeRowDigit q.rev j := by
        intro i j h
        have := hquad_inj q (show quadDigits q (Fin.castAdd 4 i) = quadDigits q (Fin.natAdd 4 j) by
          rw [quadDigits, Fin.append_left, Fin.append_right]; exact h)
        have : (Fin.castAdd 4 i).val = (Fin.natAdd 4 j).val := congrArg Fin.val this
        simp at this; omega
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hcov ((v ∘ σv) j) with ⟨i, hi⟩ | ⟨k, hk⟩
        · rw [← hqu] at hi; exact (hdisj i j hi).elim
        · exact ⟨k, hk⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨idx, hidx⟩ := hbij.2 (bridgeRowDigit q.rev k)
        revert hidx
        refine Fin.addCases (m := 4) (n := 4) (fun i hidx => ?_) (fun j hidx => ?_) idx
        · rw [Fin.append_left] at hidx
          have : bridgeRowDigit q (σu.symm i) = bridgeRowDigit q.rev k := by
            rw [← hqu]; simpa using hidx
          exact (hdisj_q _ _ this).elim
        · rw [Fin.append_right] at hidx
          exact ⟨σv.symm j, by simpa using hidx⟩
    let ev : Fin 4 ↪o Fin 8 := OrderEmbedding.ofStrictMono (v ∘ σv) hv_strict
    have hq_emb : orderedQuad ev = orderedQuad (rowEmbedding q.rev) := by
      apply Subtype.ext
      ext a
      have ha := Finset.ext_iff.mp hset a
      simpa [orderedQuad, ev, rowEmbedding, OrderEmbedding.ofStrictMono] using ha
    have hord := congrArg (fun s => s.val.orderEmbOfFin s.property) hq_emb
    rw [orderedQuad_order, orderedQuad_order] at hord
    funext k
    exact DFunLike.congr_fun hord k
  -- Combine `σu` and `σv` into a permutation `τ : Equiv.Perm (Fin 8)`
  let τ : Equiv.Perm (Fin 8) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σu σv)).trans finSumFinEquiv
  have hτ_append : Fin.append u v ∘ τ = quadDigits q := by
    funext k
    refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun j => ?_) k
    · have h1 : τ (Fin.castAdd 4 i) = Fin.castAdd 4 (σu i) := by
        simp [τ, finSumFinEquiv]
      change Fin.append u v (τ (Fin.castAdd 4 i)) = quadDigits q (Fin.castAdd 4 i)
      rw [h1, Fin.append_left, quadDigits, Fin.append_left, ← hqu]; rfl
    · have h1 : τ (Fin.natAdd 4 j) = Fin.natAdd 4 (σv j) := by
        have hnat : Fin.natAdd 4 j = finSumFinEquiv (Sum.inr j) := by
          simp [finSumFinEquiv]
        have hnat2 : Fin.natAdd 4 (σv j) = finSumFinEquiv (Sum.inr (σv j)) := by
          simp [finSumFinEquiv]
        rw [hnat, hnat2]
        simp [τ]
      change Fin.append u v (τ (Fin.natAdd 4 j)) = quadDigits q (Fin.natAdd 4 j)
      rw [h1, Fin.append_right, quadDigits, Fin.append_right, ← hqv]; rfl
  have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ) =
      ((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ) := by
    have h1 : Equiv.Perm.sign τ = Equiv.Perm.sign (Equiv.sumCongr σu σv) :=
      Equiv.Perm.sign_symm_trans_trans (Equiv.sumCongr σu σv) finSumFinEquiv
    rw [h1, Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
  have hsu2 : ((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σu : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hsv2 : ((Equiv.Perm.sign σv : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hW_q : W4 β (bridgeRowDigit q 0) (bridgeRowDigit q 1) (bridgeRowDigit q 2) (bridgeRowDigit q 3) =
      epsilon ℂ q * β q.rev := by
    have hs : ∀ r : Fin 70, lo (bridgeSlot r 0) = bridgeRowDigit r 0 ∧
        hi (bridgeSlot r 0) = bridgeRowDigit r 1 ∧
        lo (bridgeSlot r 5) = bridgeRowDigit r 2 ∧
        hi (bridgeSlot r 5) = bridgeRowDigit r 3 := by decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := hs q
    rw [← h1, ← h2, ← h3, ← h4, W4_pair]
    have hpe := pull_entry_self β q.rev
    rw [Fin.rev_rev] at hpe
    have hsq := epsilon_sq (R := ℂ) q
    rw [← one_mul (wedgeMatrix48 β _ _), ← hsq, mul_assoc, hpe]
  have hC_q : C4 β (bridgeRowDigit q.rev 0) (bridgeRowDigit q.rev 1)
      (bridgeRowDigit q.rev 2) (bridgeRowDigit q.rev 3) = β q.rev := by
    have hs : ∀ r : Fin 70, lo (bridgeSlot r 0) = bridgeRowDigit r 0 ∧
        hi (bridgeSlot r 0) = bridgeRowDigit r 1 ∧
        lo (bridgeSlot r 5) = bridgeRowDigit r 2 ∧
        hi (bridgeSlot r 5) = bridgeRowDigit r 3 := by decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := hs q.rev
    rw [← h1, ← h2, ← h3, ← h4, C4_pair, contractMatrix48]
    have hpe := pull_entry_self (dual4 β) q
    rw [dual4] at hpe
    have hsq := epsilon_sq (R := ℂ) q.rev
    have hrev := epsilon_rev (R := ℂ) q
    rw [← one_mul (wedgeMatrix48 (dual4 β) _ _), ← hsq, mul_assoc, hpe, ← hrev, ← mul_assoc,
      hsq, one_mul]
  have hWu := W4_perm β u σu
  have hCv := W4_perm (dual4 β) v σv
  have hsgn := sgn8_comp_perm (Fin.append u v) τ
  rw [hτ_append, sgn8_quadDigits, hτ_sign] at hsgn
  change W4 β ((u ∘ σu) 0) ((u ∘ σu) 1) ((u ∘ σu) 2) ((u ∘ σu) 3) = _ at hWu
  change C4 β ((v ∘ σv) 0) ((v ∘ σv) 1) ((v ∘ σv) 2) ((v ∘ σv) 3) =
      ((Equiv.Perm.sign σv : ℤ) : ℂ) * C4 β (v 0) (v 1) (v 2) (v 3) at hCv
  rw [hqu, hW_q] at hWu
  rw [hqv, hC_q] at hCv
  have hW_val : W4 β (u 0) (u 1) (u 2) (u 3) =
      ((Equiv.Perm.sign σu : ℤ) : ℂ) * epsilon ℂ q * β q.rev := by
    calc
      W4 β (u 0) (u 1) (u 2) (u 3)
        = (((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σu : ℤ) : ℂ)) * W4 β (u 0) (u 1) (u 2) (u 3) := by
            rw [hsu2, one_mul]
      _ = ((Equiv.Perm.sign σu : ℤ) : ℂ) * (((Equiv.Perm.sign σu : ℤ) : ℂ) * W4 β (u 0) (u 1) (u 2) (u 3)) :=
            mul_assoc _ _ _
      _ = ((Equiv.Perm.sign σu : ℤ) : ℂ) * (epsilon ℂ q * β q.rev) := by rw [← hWu]
      _ = ((Equiv.Perm.sign σu : ℤ) : ℂ) * epsilon ℂ q * β q.rev := (mul_assoc _ _ _).symm
  rw [hW_val, hsgn, hCv]
  have hr : ((Equiv.Perm.sign σu : ℤ) : ℂ) *
      (((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ) * sgn8 (Fin.append u v)) *
      (((Equiv.Perm.sign σv : ℤ) : ℂ) * C4 β (v 0) (v 1) (v 2) (v 3)) =
      (((Equiv.Perm.sign σu : ℤ) : ℂ) * ((Equiv.Perm.sign σu : ℤ) : ℂ)) *
      (((Equiv.Perm.sign σv : ℤ) : ℂ) * ((Equiv.Perm.sign σv : ℤ) : ℂ)) *
      (sgn8 (Fin.append u v) * C4 β (v 0) (v 1) (v 2) (v 3)) := by ring
  rw [hr, hsu2, hsv2, one_mul, one_mul]
set_option maxHeartbeats 5000000 in
/-- Exact `[g_1, g_1] → g_0` closure identity on the upper-left `28 × 28` block. -/
theorem dWedge2_bracket11 (α β : Z412Alpha) :
    dWedge2 (bracket11 α β) =
      contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α := by
  let M : Matrix (Fin 28) (Fin 28) ℂ :=
    contractMatrix48 α * wedgeMatrix48 β - contractMatrix48 β * wedgeMatrix48 α
  -- Helper: `(C α * W β) p q = (1/2) * ∑ x, ∑ y, C4 α (lo p) (hi p) x y * W4 β x y (lo q) (hi q)`
  have hCW_sum (x y : Z412Alpha) (a b c d : Fin 8) (hab : a < b) (hcd : c < d) :
      (contractMatrix48 x * wedgeMatrix48 y) (pairIdx28 a b) (pairIdx28 c d) =
        (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8, C4 x a b u v * W4 y u v c d := by
    have hdiag (u : Fin 8) : C4 x a b u u * W4 y u u c d = 0 := by
      have : C4 x a b u u = 0 := by simp [C4, W4]
      rw [this, zero_mul]
    rw [sum_pairs twoUnitC (fun u v => C4 x a b u v * W4 y u v c d) hdiag, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hswap : C4 x a b (hi k) (lo k) * W4 y (hi k) (lo k) c d =
        C4 x a b (lo k) (hi k) * W4 y (lo k) (hi k) c d := by
      rw [C4, W4_swap34 (dual4 x), W4_swap12 y, ← C4]; ring
    rw [hswap, ← C4_pair x (pairIdx28 a b) k, ← W4_pair y k (pairIdx28 c d),
      (lo_hi_pairIdx28 a b hab).1, (lo_hi_pairIdx28 a b hab).2,
      (lo_hi_pairIdx28 c d hcd).1, (lo_hi_pairIdx28 c d hcd).2]
    ring
  -- Helper: alternating 4-entry `M4 a b c d := (1/2) ∑ u v, (C4 α a b u v * W4 β u v c d - C4 β a b u v * W4 α u v c d)`
  let M4 (a b c d : Fin 8) : ℂ :=
    (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8,
      (C4 α a b u v * W4 β u v c d - C4 β a b u v * W4 α u v c d)
  have hM_eq (p q : Fin 28) : M p q = M4 (lo p) (hi p) (lo q) (hi q) := by
    rw [← pairIdx28_lo_hi p, ← pairIdx28_lo_hi q]
    simp only [M, M4, Matrix.sub_apply, hCW_sum _ _ _ _ _ _ (lo_lt_hi p) (lo_lt_hi q),
      Finset.sum_sub_distrib, mul_sub]
    simp only [pairIdx28_lo_hi]
  have hM4_swap12 (a b c d : Fin 8) : M4 b a c d = -M4 a b c d := by
    dsimp only [M4]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [C4, C4, C4, C4, W4_swap12 (dual4 α) a b u v, W4_swap12 (dual4 β) a b u v]; ring
  have hM4_swap34 (a b c d : Fin 8) : M4 a b d c = -M4 a b c d := by
    dsimp only [M4]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg ((1 / 2 : ℂ) * ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [W4_swap34 β u v c d, W4_swap34 α u v c d]; ring
  have hW4_dup (y : Z412Alpha) (p q r s : Fin 8)
      (hd : p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s) : W4 y p q r s = 0 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [W4]
    · have h1 := W4_swap23 y p q p s
      rw [show W4 y p p q s = 0 by simp [W4]] at h1
      exact neg_eq_zero.mp h1.symm
    · have h1 := W4_swap34 y p q r p
      have h2 := W4_swap23 y p q p r
      have h0 : W4 y p p q r = 0 := by simp [W4]
      linear_combination h1 - h2 + h0
    · have h1 := W4_swap23 y p q q s
      apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
      linear_combination h1
    · have h2 := W4_swap23 y p q q r
      have h3 : W4 y p q q r = 0 := by
        apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num); linear_combination h2
      rw [W4_swap34, h3, neg_zero]
    · simp [W4]
  -- Core Levi-Civita identity: for any 4 distinct indices `a, b, c, d`, `M4 a b c d = 0`!
  have hM4_disjoint (a b c d : Fin 8)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
      M4 a b c d = 0 := by
    let S4 : Finset (Fin 8) := Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d
    have hzero_out (x y : Z412Alpha) (u v : Fin 8) (h : ¬(u ∈ S4 ∧ v ∈ S4 ∧ u ≠ v)) :
        C4 x a b u v * W4 y u v c d = 0 := by
      simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at h
      rcases h with (h | h | h | h) | (h | h | h | h) | h
      · rw [h, C4, hW4_dup _ a b a v (Or.inr (Or.inl rfl)), zero_mul]
      · rw [h, C4, hW4_dup _ a b b v (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), zero_mul]
      · rw [h, hW4_dup _ c v c d (Or.inr (Or.inl rfl)), mul_zero]
      · rw [h, hW4_dup _ d v c d (Or.inr (Or.inr (Or.inl rfl))), mul_zero]
      · rw [h, C4, hW4_dup _ a b u a (Or.inr (Or.inr (Or.inl rfl))), zero_mul]
      · rw [h, C4, hW4_dup _ a b u b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), zero_mul]
      · rw [h, hW4_dup _ u c c d (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mul_zero]
      · rw [h, hW4_dup _ u d c d (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), mul_zero]
      · rw [h, C4, hW4_dup _ a b v v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), zero_mul]
    -- Show `S4` has cardinality 4, so every distinct ordered pair `(u, v)` in `S4` has a unique
    -- complementary pair `(u', v')` (ordered `u' < v'` when `u < v`, or reversed when `u > v`).
    let P : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => uv.1 ∈ S4 ∧ uv.2 ∈ S4 ∧ uv.1 ≠ uv.2
    -- Define the involution `invP` on `P`: send `(u, v)` to `(u', v')` where `{u', v'} = S4 \ {u, v}`
    -- with `u' < v'` iff `u < v`.
    let compUV (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
      let rem := (List.finRange 8).filter fun x =>
        x != a && x != b && x != c && x != d && x != uv.1 && x != uv.2
      match rem with
      | [x, y] => if uv.1 < uv.2 then (x, y) else (y, x)
      | _ => uv
    have hcomp_prop : ∀ uv ∈ P,
        compUV uv ∈ P ∧ compUV (compUV uv) = uv ∧
        let u := uv.1; let v := uv.2; let u' := (compUV uv).1; let v' := (compUV uv).2
        Function.Bijective (Fin.append ![u, v, c, d] ![a, b, u', v']) ∧
        Function.Bijective (Fin.append ![u', v', c, d] ![a, b, u, v]) ∧
        sgn8 (Fin.append ![u, v, c, d] ![a, b, u', v']) =
          sgn8 (Fin.append ![u', v', c, d] ![a, b, u, v]) := by
      intro ⟨u, v⟩ huv
      simp only [P, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      obtain ⟨⟨hua, hub, huc, hud⟩, ⟨hva, hvb, hvc, hvd⟩, huv_ne⟩ := huv
      have hrem_card : ((Finset.univ : Finset (Fin 8)).filter fun x =>
          x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ u ∧ x ≠ v).card = 2 := by
        let T : Finset (Fin 8) := {a, b, c, d, u, v}
        have hTcard : T.card = 6 := by
          simp [T, hab, hac, had, hbc, hbd, hcd, hua.symm, hub.symm, huc.symm, hud.symm,
            hva.symm, hvb.symm, hvc.symm, hvd.symm, huv_ne]
        have hfilt : (Finset.univ.filter fun x : Fin 8 =>
            x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ u ∧ x ≠ v) = Finset.univ \ T := by
          ext x; simp [T]
        rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
      let remL := (List.finRange 8).filter fun x =>
        x != a && x != b && x != c && x != d && x != u && x != v
      have hrem_nodup : remL.Nodup := (List.nodup_finRange 8).filter _
      have hrem_len : remL.length = 2 := by
        have hto : remL.toFinset = (Finset.univ.filter fun x : Fin 8 =>
            x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ u ∧ x ≠ v) := by
          ext x; simp [remL, and_assoc]
        rw [← List.toFinset_card_of_nodup hrem_nodup, hto, hrem_card]
      obtain ⟨x, y, hrem_eq⟩ : ∃ x y : Fin 8, remL = [x, y] := by
        rcases remL with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hrem_len
        exact ⟨x, y, rfl⟩
      have hx_mem : x ∈ remL := by rw [hrem_eq]; simp
      have hy_mem : y ∈ remL := by rw [hrem_eq]; simp
      have hxy_ne : x ≠ y := by
        rw [hrem_eq, List.nodup_cons] at hrem_nodup
        exact fun h => hrem_nodup.1 (by simp [h])
      have hxy_lt : x < y := by
        have hsorted : remL.Pairwise (· < ·) :=
          (List.pairwise_lt_finRange 8).filter _
        rw [hrem_eq, List.pairwise_cons] at hsorted
        exact hsorted.1 y (by simp)
      simp only [remL, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        bne_iff_ne] at hx_mem hy_mem
      obtain ⟨⟨⟨⟨⟨hxa, hxb⟩, hxc⟩, hxd⟩, hxu⟩, hxv⟩ := hx_mem
      obtain ⟨⟨⟨⟨⟨hya, hyb⟩, hyc⟩, hyd⟩, hyu⟩, hyv⟩ := hy_mem
      have hcomp_val : compUV (u, v) = if u < v then (x, y) else (y, x) := by
        simp only [compUV]; change (match remL with | [x, y] => _ | _ => _) = _; rw [hrem_eq]
      let u' := (compUV (u, v)).1
      let v' := (compUV (u, v)).2
      have hu'_v'_pair : (u', v') = if u < v then (x, y) else (y, x) := hcomp_val
      have hu'_v'_set : ({u', v'} : Set (Fin 8)) = {x, y} := by
        by_cases hlt : u < v
        · rw [ite_eq_left hlt] at hu'_v'_pair
          obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]
        · rw [ite_eq_right hlt] at hu'_v'_pair
          obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact Set.pair_comm y x
      have hu'_ne_v' : u' ≠ v' := by
        by_cases hlt : u < v
        · rw [ite_eq_left hlt] at hu'_v'_pair
          obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact hxy_ne
        · rw [ite_eq_right hlt] at hu'_v'_pair
          obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact hxy_ne.symm
      have hu'_props : u' ≠ a ∧ u' ≠ b ∧ u' ≠ c ∧ u' ≠ d ∧ u' ≠ u ∧ u' ≠ v := by
        have : u' = x ∨ u' = y := by
          have := Set.mem_insert u' {v'}; rw [hu'_v'_set] at this; exact this
        rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      have hv'_props : v' ≠ a ∧ v' ≠ b ∧ v' ≠ c ∧ v' ≠ d ∧ v' ≠ u ∧ v' ≠ v := by
        have : v' = x ∨ v' = y := by
          have := Set.mem_insert_of_mem u' (Set.mem_singleton v'); rw [hu'_v'_set] at this; exact this
        rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      have hmemP' : compUV (u, v) ∈ P := by
        simp only [P, S4, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1⟩,
               ⟨hv'_props.1, hv'_props.2.1, hv'_props.2.2.1, hv'_props.2.2.2.1⟩, hu'_ne_v'⟩
      have hbij1 : Function.Bijective (Fin.append ![u, v, c, d] ![a, b, u', v']) := by
        apply bijective_append4
        simp [hab, hac, had, hbc, hbd, hcd, hua, hub, huc, hud, hva, hvb, hvc, hvd, huv_ne,
          hu'_ne_v', hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1,
          hu'_props.2.2.2.2.1, hu'_props.2.2.2.2.2, hv'_props.1, hv'_props.2.1, hv'_props.2.2.1,
          hv'_props.2.2.2.1, hv'_props.2.2.2.2.1, hv'_props.2.2.2.2.2, Ne.symm]
      -- The two 8-tuples differ by the even permutation `(0 6)(1 7)`!
      let τ : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 7
      have hτ_eq : Fin.append ![u, v, c, d] ![a, b, u', v'] ∘ τ =
          Fin.append ![u', v', c, d] ![a, b, u, v] := by
        funext i
        fin_cases i <;> rfl
      have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 6),
          Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 7)]
      have hbij2 : Function.Bijective (Fin.append ![u', v', c, d] ![a, b, u, v]) :=
        hτ_eq ▸ hbij1.comp τ.bijective
      have hsgn_eq : sgn8 (Fin.append ![u, v, c, d] ![a, b, u', v']) =
          sgn8 (Fin.append ![u', v', c, d] ![a, b, u, v]) := by
        rw [← hτ_eq, sgn8_comp_perm, hτ_sign, one_mul]
      have hinv : compUV (compUV (u, v)) = (u, v) := by
        let remL2 := (List.finRange 8).filter fun z =>
          z != a && z != b && z != c && z != d && z != u' && z != v'
        have hrem2_eq : remL2 = if u < v then [u, v] else [v, u] := by
          have hmem2 (z : Fin 8) : z ∈ remL2 ↔ z = u ∨ z = v := by
            simp only [remL2, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
              bne_iff_ne]
            constructor
            · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
              obtain ⟨k, hk⟩ := hbij1.2 z
              fin_cases k <;> simp only [Fin.append, Fin.addCases] at hk
              · exact Or.inl hk.symm
              · exact Or.inr hk.symm
              · exact (h3 hk.symm).elim
              · exact (h4 hk.symm).elim
              · exact (h1 hk.symm).elim
              · exact (h2 hk.symm).elim
              · exact (h5 hk.symm).elim
              · exact (h6 hk.symm).elim
            · rintro (rfl | rfl)
              · exact ⟨⟨⟨⟨⟨hua, hub⟩, huc⟩, hud⟩, hu'_props.2.2.2.2.1.symm⟩, hv'_props.2.2.2.2.1.symm⟩
              · exact ⟨⟨⟨⟨⟨hva, hvb⟩, hvc⟩, hvd⟩, hu'_props.2.2.2.2.2.symm⟩, hv'_props.2.2.2.2.2.symm⟩
          have hnodup2 : remL2.Nodup := (List.nodup_finRange 8).filter _
          have hsort2 : remL2.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
          have hto2 : remL2.toFinset = ({u, v} : Finset (Fin 8)) := by
            ext z; simp [hmem2]
          have hlen2 : remL2.length = 2 := by
            rw [← List.toFinset_card_of_nodup hnodup2, hto2, Finset.card_pair huv_ne]
          rcases hremL2 : remL2 with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩
          · simp [hremL2] at hlen2
          · simp [hremL2] at hlen2
          · rw [hremL2] at hsort2 hmem2
            have hp12 : p1 < p2 := (List.pairwise_cons.mp hsort2).1 p2 (by simp)
            have hp1 : p1 = u ∨ p1 = v := (hmem2 p1).mp (by simp)
            have hp2 : p2 = u ∨ p2 = v := (hmem2 p2).mp (by simp)
            split_ifs with hlt
            · rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega
            · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv_ne.symm
              rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega
          · simp [hremL2] at hlen2
        change compUV (u', v') = (u, v)
        have hu'v'_iff : u' < v' ↔ u < v := by
          by_cases hlt : u < v
          · rw [ite_eq_left hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; simp [hlt, hxy_lt]
          · rw [ite_eq_right hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]
            simp [hlt, not_lt.mpr (le_of_lt hxy_lt)]
        have hstep : compUV (u', v') =
            if u < v then (if u' < v' then (u, v) else (v, u))
            else (if u' < v' then (v, u) else (u, v)) := by
          dsimp only [compUV]
          have hrem2_def : List.filter
              (fun z => z != a && z != b && z != c && z != d && z != u' && z != v')
              (List.finRange 8) = if u < v then [u, v] else [v, u] := hrem2_eq
          rw [hrem2_def]
          split_ifs <;> rfl
        rw [hstep]
        by_cases hlt : u < v
        · simp [hlt, hu'v'_iff.mpr hlt]
        · simp [hlt, mt hu'v'_iff.mp hlt]
      exact ⟨hmemP', hinv, hbij1, hbij2, hsgn_eq⟩
    -- Now cancel the two sums via `compUV`!
    simp only [M4]
    rw [mul_eq_zero]
    right
    rw [← Fintype.sum_prod_type']
    have hfilt (f : Fin 8 × Fin 8 → ℂ) (hf : ∀ uv ∉ P, f uv = 0) :
        (∑ uv : Fin 8 × Fin 8, f uv) = ∑ uv ∈ P, f uv := by
      symm; exact Finset.sum_subset (Finset.subset_univ P) fun uv _ huv => hf uv huv
    rw [hfilt _ (fun uv huv => by
      have h1 := hzero_out α β uv.1 uv.2 (by simpa [P] using huv)
      have h2 := hzero_out β α uv.1 uv.2 (by simpa [P] using huv)
      rw [h1, h2, sub_self]), Finset.sum_sub_distrib, sub_eq_zero]
    refine Finset.sum_bij (fun uv _ => compUV uv) ?_ ?_ ?_ ?_
    · intro uv huv; exact (hcomp_prop uv huv).1
    · intro uv1 h1 uv2 h2 heq
      rw [← (hcomp_prop uv1 h1).2.1, ← (hcomp_prop uv2 h2).2.1, heq]
    · intro uv huv
      exact ⟨compUV uv, (hcomp_prop uv huv).1, (hcomp_prop uv huv).2.1⟩
    · intro uv huv
      obtain ⟨_, _, hbij1, hbij2, hsgn_eq⟩ := hcomp_prop uv huv
      have h1 := W4_hodge_dual β ![uv.1, uv.2, c, d] ![a, b, (compUV uv).1, (compUV uv).2] hbij1
      have h2 := W4_hodge_dual α ![(compUV uv).1, (compUV uv).2, c, d] ![a, b, uv.1, uv.2] hbij2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1 h2
      rw [h1, h2, hsgn_eq]
      ring
  -- Core Levi-Civita identity 2: for distinct `a, b, c, c'`, `M4 a c b c = M4 a c' b c'`!
  have hM4_overlap_indep (a b c c' : Fin 8)
      (hab : a ≠ b) (hac : a ≠ c) (hac' : a ≠ c') (hbc : b ≠ c) (hbc' : b ≠ c') (hcc' : c ≠ c') :
      M4 a c b c = M4 a c' b c' := by
    let term (x : Fin 8) (uv : Fin 8 × Fin 8) : ℂ :=
      C4 α a x uv.1 uv.2 * W4 β uv.1 uv.2 b x - C4 β a x uv.1 uv.2 * W4 α uv.1 uv.2 b x
    change (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8, term c (u, v) =
           (1 / 2 : ℂ) * ∑ u : Fin 8, ∑ v : Fin 8, term c' (u, v)
    refine congrArg ((1 / 2 : ℂ) * ·) ?_
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    -- Split `Fin 8 × Fin 8` into:
    -- G1(c): one of `u, v` is `c'` (and the other ∉ `{a, b, c, c'}`) -> matches G1(c') by swapping `c ↔ c'`!
    -- G2: both `u, v ∉ {a, b, c, c'}` and `u ≠ v` -> matches G2 by complement `(u, v) ↦ (u', v')` + swapping `α ↔ β`!
    -- Everything else is 0!
    let S4 : Finset (Fin 8) := Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c'
    let G1L : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => (uv.1 = c' ∧ uv.2 ∈ S4) ∨ (uv.2 = c' ∧ uv.1 ∈ S4)
    let G1R : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => (uv.1 = c ∧ uv.2 ∈ S4) ∨ (uv.2 = c ∧ uv.1 ∈ S4)
    let G2 : Finset (Fin 8 × Fin 8) :=
      Finset.univ.filter fun uv => uv.1 ∈ S4 ∧ uv.2 ∈ S4 ∧ uv.1 ≠ uv.2
    have hterm_zero (x y : Fin 8) (hxy : x ≠ y) (hax : a ≠ x) (hbx : b ≠ x) (uv : Fin 8 × Fin 8)
        (hnot : uv.1 = a ∨ uv.1 = b ∨ uv.1 = x ∨ uv.2 = a ∨ uv.2 = b ∨ uv.2 = x ∨ uv.1 = uv.2) :
        term x uv = 0 := by
      have h1 (z1 z2 : Z412Alpha) : C4 z1 a x uv.1 uv.2 * W4 z2 uv.1 uv.2 b x = 0 := by
        rcases hnot with h | h | h | h | h | h | h
        · rw [h, C4, hW4_dup _ a x a uv.2 (Or.inr (Or.inl rfl)), zero_mul]
        · rw [h, hW4_dup _ b uv.2 b x (Or.inr (Or.inl rfl)), mul_zero]
        · rw [h, C4, hW4_dup _ a x x uv.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), zero_mul]
        · rw [h, C4, hW4_dup _ a x uv.1 a (Or.inr (Or.inr (Or.inl rfl))), zero_mul]
        · rw [h, hW4_dup _ uv.1 b b x (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), mul_zero]
        · rw [h, C4, hW4_dup _ a x uv.1 x (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), zero_mul]
        · rw [h, C4, hW4_dup _ a x uv.2 uv.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), zero_mul]
      simp [term, h1]
    have hsplitL : (∑ uv : Fin 8 × Fin 8, term c uv) =
        (∑ uv ∈ G1L, term c uv) + (∑ uv ∈ G2, term c uv) := by
      rw [← Finset.sum_union (by
        rw [Finset.disjoint_filter]
        rintro ⟨u, v⟩ _ (⟨rfl, _⟩ | ⟨rfl, _⟩) ⟨h1, h2, _⟩ <;> simp [S4] at h1 h2)]
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨u, v⟩ _ hnot
      apply hterm_zero c c' hcc' hac hbc (u, v)
      by_contra hok
      push Not at hok
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok
      apply hnot
      rw [Finset.mem_union]
      by_cases hu : u = c'
      · exact Or.inl (by simp [G1L, S4, hu, h4, h5, h6, Ne.symm (hu ▸ h7)])
      · by_cases hv : v = c'
        · exact Or.inl (by simp [G1L, S4, hv, h1, h2, h3, hv ▸ h7])
        · exact Or.inr (by simp [G2, S4, h1, h2, h3, hu, h4, h5, h6, hv, h7])
    have hsplitR : (∑ uv : Fin 8 × Fin 8, term c' uv) =
        (∑ uv ∈ G1R, term c' uv) + (∑ uv ∈ G2, term c' uv) := by
      rw [← Finset.sum_union (by
        rw [Finset.disjoint_filter]
        rintro ⟨u, v⟩ _ (⟨rfl, _⟩ | ⟨rfl, _⟩) ⟨h1, h2, _⟩ <;> simp [S4] at h1 h2)]
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      rintro ⟨u, v⟩ _ hnot
      apply hterm_zero c' c hcc'.symm hac' hbc' (u, v)
      by_contra hok
      push Not at hok
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok
      apply hnot
      rw [Finset.mem_union]
      by_cases hu : u = c
      · exact Or.inl (by simp [G1R, S4, hu, h4, h5, h6, Ne.symm (hu ▸ h7)])
      · by_cases hv : v = c
        · exact Or.inl (by simp [G1R, S4, hv, h1, h2, h3, hv ▸ h7])
        · exact Or.inr (by simp [G2, S4, h1, h2, h3, hu, h4, h5, h6, hv, h7])
    rw [hsplitL, hsplitR]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Group 1: `∑ uv ∈ G1L, term c uv = ∑ uv ∈ G1R, term c' uv` by replacing `c' ↔ c`!
      let swapCC (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
        (Equiv.swap c c' uv.1, Equiv.swap c c' uv.2)
      refine Finset.sum_bij (fun uv _ => swapCC uv) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ huv
        simp only [G1L, G1R, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rcases huv with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩
        · exact Or.inl ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
        · exact Or.inr ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
      · intro uv1 _ uv2 _ h
        simp only [swapCC, Prod.mk.injEq] at h
        exact Prod.ext ((Equiv.swap c c').injective h.1) ((Equiv.swap c c').injective h.2)
      · rintro ⟨u, v⟩ huv
        refine ⟨swapCC (u, v), ?_, by simp [swapCC]⟩
        simp only [G1L, G1R, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rcases huv with ⟨rfl, h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3, h4⟩
        · exact Or.inl ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
        · exact Or.inr ⟨by simp [swapCC], by
            simp [swapCC, Equiv.swap_apply_of_ne_of_ne h3 h4, h1, h2, h3, h4]⟩
      · rintro ⟨u, v⟩ huv
        simp only [G1L, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        rcases huv with ⟨hu, _, _, h3, h4⟩ | ⟨hv, _, _, h3, h4⟩
        · rw [hu]
          simp only [swapCC, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4, term]
          have hpair (z1 z2 : Z412Alpha) :
              C4 z1 a c c' v * W4 z2 c' v b c = C4 z1 a c' c v * W4 z2 c v b c' := by
            have h1 : C4 z1 a c c' v = -C4 z1 a c' c v := by
              have hw := W4_swap23 (dual4 z1) a c c' v
              change C4 z1 a c' c v = -C4 z1 a c c' v at hw
              rw [hw, neg_neg]
            have h2 : W4 z2 c' v b c = -W4 z2 c v b c' := by
              have hp := W4_perm z2 ![c, v, b, c'] (Equiv.swap 0 3)
              have hs0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
              have hs1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
              have hs2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
              have hs3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
              rw [hs0, hs1, hs2, hs3] at hp
              simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
              exact hp
            rw [h1, h2]; ring
          rw [hpair α β, hpair β α]
        · rw [hv]
          simp only [swapCC, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4, term]
          have hpair (z1 z2 : Z412Alpha) :
              C4 z1 a c u c' * W4 z2 u c' b c = C4 z1 a c' u c * W4 z2 u c b c' := by
            have h1 : C4 z1 a c u c' = -C4 z1 a c' u c := by
              have hp := W4_perm (dual4 z1) ![a, c', u, c] (Equiv.swap 1 3)
              have hs0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
              have hs1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
              have hs2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
              have hs3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
              rw [hs0, hs1, hs2, hs3] at hp
              simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
              exact hp
            have h2 : W4 z2 u c' b c = -W4 z2 u c b c' := by
              have hp := W4_perm z2 ![u, c, b, c'] (Equiv.swap 1 3)
              have hs0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
              have hs1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
              have hs2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
              have hs3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
              rw [hs0, hs1, hs2, hs3] at hp
              simp only [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3),
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hp
              exact hp
            rw [h1, h2]; ring
          rw [hpair α β, hpair β α]
    · -- Group 2: `∑ uv ∈ G2, term c uv = ∑ uv ∈ G2, term c' uv` by complement `(u, v) ↦ (u', v')`!
      let compUV (uv : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
        let rem := (List.finRange 8).filter fun x =>
          x != a && x != b && x != c && x != c' && x != uv.1 && x != uv.2
        match rem with
        | [x, y] => if uv.1 < uv.2 then (x, y) else (y, x)
        | _ => uv
      have hcomp2 : ∀ uv ∈ G2,
          compUV uv ∈ G2 ∧ compUV (compUV uv) = uv ∧
          let u := uv.1; let v := uv.2; let u' := (compUV uv).1; let v' := (compUV uv).2
          Function.Bijective (Fin.append ![u, v, b, c] ![a, c', u', v']) ∧
          Function.Bijective (Fin.append ![u', v', b, c'] ![a, c, u, v]) ∧
          sgn8 (Fin.append ![u, v, b, c] ![a, c', u', v']) =
            -sgn8 (Fin.append ![u', v', b, c'] ![a, c, u, v]) := by
        intro ⟨u, v⟩ huv
        simp only [G2, S4, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        obtain ⟨⟨hua, hub, huc, huc'⟩, ⟨hva, hvb, hvc, hvc'⟩, huv_ne⟩ := huv
        have hrem_card : ((Finset.univ : Finset (Fin 8)).filter fun x =>
            x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c' ∧ x ≠ u ∧ x ≠ v).card = 2 := by
          let T : Finset (Fin 8) := {a, b, c, c', u, v}
          have hTcard : T.card = 6 := by
            simp [T, hab, hac, hac', hbc, hbc', hcc', hua.symm, hub.symm, huc.symm, huc'.symm,
              hva.symm, hvb.symm, hvc.symm, hvc'.symm, huv_ne]
          have hfilt : (Finset.univ.filter fun x : Fin 8 =>
              x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c' ∧ x ≠ u ∧ x ≠ v) = Finset.univ \ T := by
            ext x; simp [T]
          rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hTcard]
        let remL := (List.finRange 8).filter fun x =>
          x != a && x != b && x != c && x != c' && x != u && x != v
        have hrem_nodup : remL.Nodup := (List.nodup_finRange 8).filter _
        have hrem_len : remL.length = 2 := by
          have hto : remL.toFinset = (Finset.univ.filter fun x : Fin 8 =>
              x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ c' ∧ x ≠ u ∧ x ≠ v) := by
            ext x; simp [remL, and_assoc]
          rw [← List.toFinset_card_of_nodup hrem_nodup, hto, hrem_card]
        obtain ⟨x, y, hrem_eq⟩ : ∃ x y : Fin 8, remL = [x, y] := by
          rcases remL with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hrem_len
          exact ⟨x, y, rfl⟩
        have hx_mem : x ∈ remL := by rw [hrem_eq]; simp
        have hy_mem : y ∈ remL := by rw [hrem_eq]; simp
        have hxy_ne : x ≠ y := by
          rw [hrem_eq, List.nodup_cons] at hrem_nodup
          exact fun h => hrem_nodup.1 (by simp [h])
        have hxy_lt : x < y := by
          have hsorted : remL.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
          rw [hrem_eq, List.pairwise_cons] at hsorted
          exact hsorted.1 y (by simp)
        simp only [remL, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          bne_iff_ne] at hx_mem hy_mem
        obtain ⟨⟨⟨⟨⟨hxa, hxb⟩, hxc⟩, hxc'⟩, hxu⟩, hxv⟩ := hx_mem
        obtain ⟨⟨⟨⟨⟨hya, hyb⟩, hyc⟩, hyc'⟩, hyu⟩, hyv⟩ := hy_mem
        have hcomp_val : compUV (u, v) = if u < v then (x, y) else (y, x) := by
          simp only [compUV]; change (match remL with | [x, y] => _ | _ => _) = _; rw [hrem_eq]
        let u' := (compUV (u, v)).1
        let v' := (compUV (u, v)).2
        have hu'_v'_pair : (u', v') = if u < v then (x, y) else (y, x) := hcomp_val
        have hu'_v'_set : ({u', v'} : Set (Fin 8)) = {x, y} := by
          by_cases hlt : u < v
          · rw [ite_eq_left hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]
          · rw [ite_eq_right hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact Set.pair_comm y x
        have hu'_ne_v' : u' ≠ v' := by
          by_cases hlt : u < v
          · rw [ite_eq_left hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact hxy_ne
          · rw [ite_eq_right hlt] at hu'_v'_pair
            obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; exact hxy_ne.symm
        have hu'_props : u' ≠ a ∧ u' ≠ b ∧ u' ≠ c ∧ u' ≠ c' ∧ u' ≠ u ∧ u' ≠ v := by
          have : u' = x ∨ u' = y := by
            have := Set.mem_insert u' {v'}; rw [hu'_v'_set] at this; exact this
          rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
        have hv'_props : v' ≠ a ∧ v' ≠ b ∧ v' ≠ c ∧ v' ≠ c' ∧ v' ≠ u ∧ v' ≠ v := by
          have : v' = x ∨ v' = y := by
            have := Set.mem_insert_of_mem u' (Set.mem_singleton v'); rw [hu'_v'_set] at this; exact this
          rcases this with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
        have hmemG2' : compUV (u, v) ∈ G2 := by
          simp only [G2, S4, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1⟩,
                 ⟨hv'_props.1, hv'_props.2.1, hv'_props.2.2.1, hv'_props.2.2.2.1⟩, hu'_ne_v'⟩
        have hbij1 : Function.Bijective (Fin.append ![u, v, b, c] ![a, c', u', v']) := by
          apply bijective_append4
          simp [hab, hac, hac', hbc, hbc', hcc', hua, hub, huc, huc', hva, hvb, hvc, hvc', huv_ne,
            hu'_ne_v', hu'_props.1, hu'_props.2.1, hu'_props.2.2.1, hu'_props.2.2.2.1,
            hu'_props.2.2.2.2.1, hu'_props.2.2.2.2.2, hv'_props.1, hv'_props.2.1, hv'_props.2.2.1,
            hv'_props.2.2.2.1, hv'_props.2.2.2.2.1, hv'_props.2.2.2.2.2, Ne.symm]
        -- The two 8-tuples differ by the ODD permutation `(0 6)(1 7)(3 5)`!
        let τ : Equiv.Perm (Fin 8) := Equiv.swap 0 6 * Equiv.swap 1 7 * Equiv.swap 3 5
        have hτ_eq : Fin.append ![u, v, b, c] ![a, c', u', v'] ∘ τ =
            Fin.append ![u', v', b, c'] ![a, c, u, v] := by
          funext i; fin_cases i <;> rfl
        have hτ_sign : ((Equiv.Perm.sign τ : ℤ) : ℂ) = -1 := by
          simp [τ, Equiv.Perm.sign_mul,
            Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 6),
            Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 7),
            Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 5)]
        have hbij2 : Function.Bijective (Fin.append ![u', v', b, c'] ![a, c, u, v]) :=
          hτ_eq ▸ hbij1.comp τ.bijective
        have hsgn_eq : sgn8 (Fin.append ![u, v, b, c] ![a, c', u', v']) =
            -sgn8 (Fin.append ![u', v', b, c'] ![a, c, u, v]) := by
          rw [← hτ_eq, sgn8_comp_perm, hτ_sign]; ring
        have hinv : compUV (compUV (u, v)) = (u, v) := by
          let remL2 := (List.finRange 8).filter fun z =>
            z != a && z != b && z != c && z != c' && z != u' && z != v'
          have hrem2_eq : remL2 = if u < v then [u, v] else [v, u] := by
            have hmem2 (z : Fin 8) : z ∈ remL2 ↔ z = u ∨ z = v := by
              simp only [remL2, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
                bne_iff_ne]
              constructor
              · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
                obtain ⟨k, hk⟩ := hbij1.2 z
                fin_cases k <;> simp only [Fin.append, Fin.addCases] at hk
                · exact Or.inl hk.symm
                · exact Or.inr hk.symm
                · exact (h2 hk.symm).elim
                · exact (h3 hk.symm).elim
                · exact (h1 hk.symm).elim
                · exact (h4 hk.symm).elim
                · exact (h5 hk.symm).elim
                · exact (h6 hk.symm).elim
              · rintro (rfl | rfl)
                · exact ⟨⟨⟨⟨⟨hua, hub⟩, huc⟩, huc'⟩, hu'_props.2.2.2.2.1.symm⟩, hv'_props.2.2.2.2.1.symm⟩
                · exact ⟨⟨⟨⟨⟨hva, hvb⟩, hvc⟩, hvc'⟩, hu'_props.2.2.2.2.2.symm⟩, hv'_props.2.2.2.2.2.symm⟩
            have hnodup2 : remL2.Nodup := (List.nodup_finRange 8).filter _
            have hsort2 : remL2.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
            have hto2 : remL2.toFinset = ({u, v} : Finset (Fin 8)) := by ext z; simp [hmem2]
            have hlen2 : remL2.length = 2 := by
              rw [← List.toFinset_card_of_nodup hnodup2, hto2, Finset.card_pair huv_ne]
            rcases hremL2 : remL2 with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩
            · simp [hremL2] at hlen2
            · simp [hremL2] at hlen2
            · rw [hremL2] at hsort2 hmem2
              have hp12 : p1 < p2 := (List.pairwise_cons.mp hsort2).1 p2 (by simp)
              have hp1 : p1 = u ∨ p1 = v := (hmem2 p1).mp (by simp)
              have hp2 : p2 = u ∨ p2 = v := (hmem2 p2).mp (by simp)
              split_ifs with hlt
              · rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega
              · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv_ne.symm
                rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega
            · simp [hremL2] at hlen2
          change compUV (u', v') = (u, v)
          have hu'v'_iff : u' < v' ↔ u < v := by
            by_cases hlt : u < v
            · rw [ite_eq_left hlt] at hu'_v'_pair
              obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]; simp [hlt, hxy_lt]
            · rw [ite_eq_right hlt] at hu'_v'_pair
              obtain ⟨hu'e, hv'e⟩ := Prod.mk.inj hu'_v'_pair; rw [hu'e, hv'e]
              simp [hlt, not_lt.mpr (le_of_lt hxy_lt)]
          have hstep : compUV (u', v') =
              if u < v then (if u' < v' then (u, v) else (v, u))
              else (if u' < v' then (v, u) else (u, v)) := by
            dsimp only [compUV]
            have hrem2_def : List.filter
                (fun z => z != a && z != b && z != c && z != c' && z != u' && z != v')
                (List.finRange 8) = if u < v then [u, v] else [v, u] := hrem2_eq
            rw [hrem2_def]
            split_ifs <;> rfl
          rw [hstep]
          by_cases hlt : u < v
          · simp [hlt, hu'v'_iff.mpr hlt]
          · simp [hlt, mt hu'v'_iff.mp hlt]
        exact ⟨hmemG2', hinv, hbij1, hbij2, hsgn_eq⟩
      refine Finset.sum_bij (fun uv _ => compUV uv) ?_ ?_ ?_ ?_
      · intro uv huv; exact (hcomp2 uv huv).1
      · intro uv1 h1 uv2 h2 heq
        rw [← (hcomp2 uv1 h1).2.1, ← (hcomp2 uv2 h2).2.1, heq]
      · intro uv huv
        exact ⟨compUV uv, (hcomp2 uv huv).1, (hcomp2 uv huv).2.1⟩
      · intro uv huv
        obtain ⟨_, _, hbij1, hbij2, hsgn_eq⟩ := hcomp2 uv huv
        have h1β := W4_hodge_dual β ![uv.1, uv.2, b, c] ![a, c', (compUV uv).1, (compUV uv).2] hbij1
        have h1α := W4_hodge_dual α ![uv.1, uv.2, b, c] ![a, c', (compUV uv).1, (compUV uv).2] hbij1
        have h2α := W4_hodge_dual α ![(compUV uv).1, (compUV uv).2, b, c'] ![a, c, uv.1, uv.2] hbij2
        have h2β := W4_hodge_dual β ![(compUV uv).1, (compUV uv).2, b, c'] ![a, c, uv.1, uv.2] hbij2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1β h1α h2α h2β
        dsimp only [term]
        rw [h1β, h1α, h2α, h2β, hsgn_eq]
        ring
  -- Now finish `dWedge2 (bracket11 α β) p q = M p q` in all 3 cases!
  ext p q
  change dWedge2 (bracket11 α β) p q = M p q
  by_cases hpq : p = q
  · -- Case 1: p = q (direct diagonal check, only `Fin 28 × Fin 28`!)
    subst hpq
    have hd_rhs : dWedge2 (bracket11 α β) p p =
        bracket11 α β (lo p) (lo p) + bracket11 α β (hi p) (hi p) := by
      simp [dWedge2, Matrix.one_apply, lo_ne_hi p, (lo_ne_hi p).symm]
    rw [hd_rhs]
    have hdiag_form (a : Fin 8) : bracket11 α β a a =
        ∑ u : Fin 70, ((if hasDigit u a then (1 / 2 : ℂ) else -1 / 2) * epsilon ℂ u) *
          α u * β u.rev := by
      rw [bracket11, of_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [sl8InfAct_tracelessSingle_diag]; ring
    rw [hdiag_form, hdiag_form, ← Finset.sum_add_distrib]
    -- Compute `M p p` directly via `wedgeCode_pair` / `exteriorPair`!
    have hCW_diag (x y : Z412Alpha) :
        (contractMatrix48 x * wedgeMatrix48 y) p p =
          ∑ u ∈ Finset.univ.filter (fun u : Fin 70 => hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true),
            epsilon ℂ u * x u * y u.rev := by
      let S := Finset.univ.filter (fun u : Fin 70 => hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true)
      have hcw_term (k : Fin 28) :
          contractMatrix48 x p k * wedgeMatrix48 y k p =
            if wedgeCode p k = 0 then 0 else
              let r := (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev
              epsilon ℂ r * x r * y r.rev := by
        by_cases hw : wedgeCode p k = 0
        · rw [ite_eq_left hw, contractMatrix48, wedgeMatrix48_eq_bridgeWedge, bridgeWedge, of_apply,
            coefficient, ite_eq_left hw, zero_mul]
        · rw [ite_eq_right hw]
          obtain ⟨u, hu⟩ := wedgeCode_support p k hw
          set r := (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev
          have hpk : p = bridgeSlot r u ∧ k = bridgeSlot r u.rev := Prod.mk.inj hu.symm
          obtain ⟨hp, hk⟩ := hpk
          have hsym : wedgeMatrix48 y k p = wedgeMatrix48 y p k :=
            congrFun (congrFun (wedge_symm y) p) k
          have hw_slot (z : Z412Alpha) :
              wedgeMatrix48 z (bridgeSlot r u) (bridgeSlot r u.rev) =
                oriented u (epsilon ℂ r * z r.rev) := by
            obtain ⟨hn, hi, hs⟩ := wedgeCode_pair r u
            rw [wedgeMatrix48_eq_bridgeWedge]
            simp only [bridgeWedge, of_apply, coefficient, ite_eq_right hn, hi, hs, epsilon, oriented]
            cases complementNegative r <;> by_cases h : u.val = 1 ∨ u.val = 4 <;> simp [h]
          rw [contractMatrix48, hsym, hp, hk, hw_slot (dual4 x), hw_slot y, dual4, Fin.rev_rev]
          have hsq := epsilon_sq (R := ℂ) r
          have hrev := epsilon_rev (R := ℂ) r
          have hrev_val : Fin.ofNat 70 (wedgeCode p k % 128 - 1) = r.rev := (Fin.rev_rev _).symm
          dsimp only
          simp only [hrev_val, hrev, Fin.rev_rev]
          by_cases huo : u.val = 1 ∨ u.val = 4
          · simp only [oriented, huo, ite_true]
            have h1 : -(epsilon ℂ r * (epsilon ℂ r * x r)) * -(epsilon ℂ r * y r.rev) =
                (epsilon ℂ r * epsilon ℂ r) * (epsilon ℂ r * x r * y r.rev) := by ring
            rw [h1, hsq, one_mul]
          · simp only [oriented, huo, ite_false]
            have h1 : (epsilon ℂ r * (epsilon ℂ r * x r)) * (epsilon ℂ r * y r.rev) =
                (epsilon ℂ r * epsilon ℂ r) * (epsilon ℂ r * x r * y r.rev) := by ring
            rw [h1, hsq, one_mul]
      rw [Matrix.mul_apply]
      simp_rw [hcw_term]
      let K0 := Finset.univ.filter fun k : Fin 28 => wedgeCode p k ≠ 0
      rw [show (∑ k : Fin 28, if wedgeCode p k = 0 then (0 : ℂ) else
            epsilon ℂ (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
              x (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
              y (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev.rev) =
          ∑ k ∈ K0, epsilon ℂ (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
            x (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev *
            y (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev.rev by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hw : wedgeCode p k = 0 <;> simp [hw]]
      have hbi : (∀ k : Fin 28, wedgeCode p k ≠ 0 →
          hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (lo p) = true ∧
          hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (hi p) = true) := by
        have : ∀ p k : Fin 28, wedgeCode p k ≠ 0 →
            hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (lo p) = true ∧
            hasDigit (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev (hi p) = true := by decide +kernel
        exact this p
      have hsurj : ∀ u : Fin 70, hasDigit u (lo p) = true → hasDigit u (hi p) = true →
          ∃ s : Fin 6, bridgeSlot u s = p := by
        have : ∀ p : Fin 28, ∀ u : Fin 70, hasDigit u (lo p) = true → hasDigit u (hi p) = true →
            ∃ s : Fin 6, bridgeSlot u s = p := by decide +kernel
        exact this p
      refine Finset.sum_bij (fun k _ => (Fin.ofNat 70 (wedgeCode p k % 128 - 1)).rev) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbi k hk
      · intro k1 hk1 k2 hk2 heq
        simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        obtain ⟨u1, hu1⟩ := wedgeCode_support p k1 hk1
        obtain ⟨u2, hu2⟩ := wedgeCode_support p k2 hk2
        have hp1 : bridgeSlot (Fin.ofNat 70 (wedgeCode p k1 % 128 - 1)).rev u1 = p :=
          congrArg Prod.fst hu1
        have hp2 : bridgeSlot (Fin.ofNat 70 (wedgeCode p k2 % 128 - 1)).rev u2 = p :=
          congrArg Prod.fst hu2
        rw [heq] at hp1 hu1
        have hu12 : u1 = u2 := by
          have hi : ∀ r : Fin 70, ∀ a b : Fin 6, bridgeSlot r a = bridgeSlot r b → a = b := by
            decide +kernel
          exact hi _ u1 u2 (hp1.trans hp2.symm)
        rw [hu12] at hu1
        exact (congrArg Prod.snd hu1).symm.trans (congrArg Prod.snd hu2)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨s, hs⟩ := hsurj u hu.1 hu.2
        refine ⟨bridgeSlot u s.rev, ?_, ?_⟩
        · simp only [K0, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hs]
          exact (wedgeCode_pair u s).1
        · rw [← hs, (wedgeCode_pair u s).2.1, Fin.rev_rev]
      · intro k _; rfl
    simp only [M, Matrix.sub_apply, hCW_diag α β, hCW_diag β α]
    let S := Finset.univ.filter fun u : Fin 70 => hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true
    let T := Finset.univ.filter fun u : Fin 70 => hasDigit u (lo p) = false ∧ hasDigit u (hi p) = false
    have hrevT : (∑ u ∈ S, epsilon ℂ u * β u * α u.rev) = ∑ u ∈ T, epsilon ℂ u * α u * β u.rev := by
      have hcomp : ∀ u : Fin 70, ∀ a : Fin 8, hasDigit u.rev a = !hasDigit u a := by decide +kernel
      refine Finset.sum_bij (fun u _ => u.rev) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simp [hcomp, hu.1, hu.2]
      · intro _ _ _ _ h; exact Fin.rev_involutive.injective h
      · intro u hu
        refine ⟨u.rev, ?_, Fin.rev_rev u⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simp [hcomp, hu.1, hu.2]
      · intro u _; rw [epsilon_rev, Fin.rev_rev]; ring
    rw [hrevT]
    have hS : (∑ u ∈ S, epsilon ℂ u * α u * β u.rev) =
        ∑ u : Fin 70, if hasDigit u (lo p) = true ∧ hasDigit u (hi p) = true
          then epsilon ℂ u * α u * β u.rev else 0 := by rw [← Finset.sum_filter]
    have hT : (∑ u ∈ T, epsilon ℂ u * α u * β u.rev) =
        ∑ u : Fin 70, if hasDigit u (lo p) = false ∧ hasDigit u (hi p) = false
          then epsilon ℂ u * α u * β u.rev else 0 := by rw [← Finset.sum_filter]
    rw [hS, hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hasDigit u (lo p) <;> cases hasDigit u (hi p) <;> simp <;> ring
  · by_cases hov : lo p = lo q ∨ lo p = hi q ∨ hi p = lo q ∨ hi p = hi q
    · -- Case 2: `|p ∩ q| = 1`: use `six_mul_bracket11_eq_trace` + `hM4_overlap_indep`!
      have hex : ∃ (a b c : Fin 8) (sgn : ℂ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          dWedge2 (bracket11 α β) p q = sgn * bracket11 α β a b ∧
          M p q = sgn * M4 a c b c := by
        rcases hov with hll | hlh | hhl | hhh
        · have hab : hi p ≠ hi q := fun h => hpq (by
            rw [← pairIdx28_lo_hi p, ← pairIdx28_lo_hi q, hll, h])
          refine ⟨hi p, hi q, lo p, 1, hab, (lo_ne_hi p).symm, hll ▸ (lo_ne_hi q).symm, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h3 : hi p ≠ lo q := hll ▸ (lo_ne_hi p).symm
            simp [dWedge2, Matrix.one_apply, hll, hab, h2, h3]
          · rw [hM_eq, hll, hM4_swap12, hM4_swap34]; ring
        · have hab : hi p ≠ lo q := fun h => by
            have := lo_lt_hi p; have := lo_lt_hi q; omega
          refine ⟨hi p, lo q, lo p, -1, hab, (lo_ne_hi p).symm, hlh ▸ lo_ne_hi q, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h4 : hi p ≠ hi q := hlh ▸ (lo_ne_hi p).symm
            simp [dWedge2, Matrix.one_apply, hlh, hab, h2.symm, h4]
          · rw [hM_eq, hlh, hM4_swap12]; ring
        · have hab : lo p ≠ hi q := fun h => by
            have := lo_lt_hi p; have := lo_lt_hi q; omega
          refine ⟨lo p, hi q, hi p, -1, hab, lo_ne_hi p, hhl ▸ (lo_ne_hi q).symm, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h3 : lo p ≠ lo q := hhl ▸ lo_ne_hi p
            simp [dWedge2, Matrix.one_apply, hhl, hab, h2, h3]
          · rw [hM_eq, hhl, hM4_swap34]; ring
        · have hab : lo p ≠ lo q := fun h => hpq (by
            rw [← pairIdx28_lo_hi p, ← pairIdx28_lo_hi q, h, hhh])
          refine ⟨lo p, lo q, hi p, 1, hab, lo_ne_hi p, hhh ▸ lo_ne_hi q, ?_, ?_⟩
          · have h2 : lo q ≠ hi q := lo_ne_hi q
            have h3 : lo p ≠ hi q := hhh ▸ lo_ne_hi p
            simp [dWedge2, Matrix.one_apply, hhh, hab, h2.symm, h3]
          · rw [hM_eq, hhh]; ring
      obtain ⟨a, b, c, sgn, hab, hac, hbc, hd_eq, hM_eq'⟩ := hex
      rw [hd_eq, hM_eq']
      refine congrArg (sgn * ·) ?_
      -- Prove `bracket11 α β a b = M4 a c b c` using `six_mul_bracket11_eq_trace`!
      apply mul_left_cancel₀ (show (6 : ℂ) ≠ 0 by norm_num)
      rw [six_mul_bracket11_eq_trace α β a b]
      have hts : tracelessSingle b a = Matrix.single b a 1 := by simp [tracelessSingle, hab.symm]
      rw [hts, Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply]
      -- Compute `∑ r s : Fin 28, dWedge2 (single b a 1) r s * M s r = ∑ c' ∉ {a, b}, M4 a c' b c'`!
      have hsum_d : (∑ r : Fin 28, ∑ s : Fin 28, dWedge2 (Matrix.single b a (1 : ℂ)) r s * M s r) =
          ∑ c' ∈ Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b), M4 a c' b c' := by
        let F (r s : Fin 28) : ℂ := dWedge2 (Matrix.single b a (1 : ℂ)) r s * M s r
        have hF_eval (r s : Fin 28) :
            F r s =
              (if lo r = b ∧ lo s = a ∧ hi r = hi s then M4 a (hi r) b (hi r) else 0) +
              (if hi r = b ∧ hi s = a ∧ lo r = lo s then M4 a (lo r) b (lo r) else 0) +
              (if lo r = b ∧ hi s = a ∧ hi r = lo s then M4 a (hi r) b (hi r) else 0) +
              (if hi r = b ∧ lo s = a ∧ lo r = hi s then M4 a (lo r) b (lo r) else 0) := by
          simp only [F, dWedge2, of_apply, Matrix.single_apply, Matrix.one_apply, hM_eq]
          have hr := lo_ne_hi r; have hs := lo_ne_hi s
          by_cases h1 : b = lo r ∧ a = lo s ∧ hi r = hi s
          · obtain ⟨hb', ha', h3⟩ := h1
            have hrb : b ≠ hi s := h3 ▸ hb' ▸ hr
            have hsa : a ≠ hi s := ha' ▸ hs
            simp only [← hb', ← ha', h3, ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
              hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, add_zero,
              one_mul]
          · by_cases h2 : b = hi r ∧ a = hi s ∧ lo r = lo s
            · obtain ⟨hb', ha', h3⟩ := h2
              have hrb : lo s ≠ b := h3 ▸ hb' ▸ hr
              have hsa : lo s ≠ a := ha' ▸ hs
              rw [hM4_swap12, hM4_swap34, neg_neg]
              simp only [← hb', ← ha', h3, ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
                hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, add_zero, zero_add,
                one_mul]
            · by_cases h3 : b = lo r ∧ a = hi s ∧ hi r = lo s
              · obtain ⟨hb', ha', h3'⟩ := h3
                have hrb : b ≠ lo s := h3' ▸ hb' ▸ hr
                have hsa : lo s ≠ a := ha' ▸ hs
                rw [hM4_swap12]
                simp only [← hb', ← ha', h3', ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
                  hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, zero_sub,
                  add_zero, zero_add, neg_mul, one_mul, neg_neg]
              · by_cases h4 : b = hi r ∧ a = lo s ∧ lo r = hi s
                · obtain ⟨hb', ha', h3'⟩ := h4
                  have hrb : hi s ≠ b := h3' ▸ hb' ▸ hr
                  have hsa : a ≠ hi s := ha' ▸ hs
                  rw [hM4_swap34]
                  simp only [← hb', ← ha', h3', ite_true, ite_false, hab.symm, hrb, hrb.symm, hsa,
                    hsa.symm, false_and, and_false, and_self, mul_one, mul_zero, sub_zero, zero_sub,
                    add_zero, zero_add, neg_mul, one_mul, neg_neg]
                · have hc1 : (if b = lo r ∧ a = lo s then (1 : ℂ) else 0) * (if hi r = hi s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h1 ⟨ha.1, ha.2, hb⟩).elim | ring
                  have hc2 : (if b = hi r ∧ a = hi s then (1 : ℂ) else 0) * (if lo r = lo s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h2 ⟨ha.1, ha.2, hb⟩).elim | ring
                  have hc3 : (if b = lo r ∧ a = hi s then (1 : ℂ) else 0) * (if hi r = lo s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h3 ⟨ha.1, ha.2, hb⟩).elim | ring
                  have hc4 : (if b = hi r ∧ a = lo s then (1 : ℂ) else 0) * (if lo r = hi s then 1 else 0) = 0 := by
                    split_ifs with ha hb <;> first | exact (h4 ⟨ha.1, ha.2, hb⟩).elim | ring
                  rw [hc1, hc2, hc3, hc4]
                  have hn1 : ¬(lo r = b ∧ lo s = a ∧ hi r = hi s) := fun ⟨x, y, z⟩ => h1 ⟨x.symm, y.symm, z⟩
                  have hn2 : ¬(hi r = b ∧ hi s = a ∧ lo r = lo s) := fun ⟨x, y, z⟩ => h2 ⟨x.symm, y.symm, z⟩
                  have hn3 : ¬(lo r = b ∧ hi s = a ∧ hi r = lo s) := fun ⟨x, y, z⟩ => h3 ⟨x.symm, y.symm, z⟩
                  have hn4 : ¬(hi r = b ∧ lo s = a ∧ lo r = hi s) := fun ⟨x, y, z⟩ => h4 ⟨x.symm, y.symm, z⟩
                  simp [hn1, hn2, hn3, hn4]
        change (∑ r : Fin 28, ∑ s : Fin 28, F r s) = _
        rw [← Fintype.sum_prod_type']
        let pairOf (x : Fin 8) : Fin 28 × Fin 28 :=
          (if b < x then pairIdx28 b x else pairIdx28 x b,
           if a < x then pairIdx28 a x else pairIdx28 x a)
        let Sx : Finset (Fin 8) := Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b)
        have hpair_inj : Set.InjOn pairOf Sx := by
          intro x1 hx1 x2 hx2 heq
          simp only [Sx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          have h1 := congrArg Prod.fst heq
          have hset (x : Fin 8) (hxb : x ≠ b) :
              ({lo (pairOf x).1, hi (pairOf x).1} : Set (Fin 8)) = {b, x} := by
            simp only [pairOf]
            rcases lt_or_gt_of_ne hxb.symm with hlt | hgt
            · simp [hlt, (lo_hi_pairIdx28 b x hlt).1, (lo_hi_pairIdx28 b x hlt).2]
            · simp [not_lt.mpr (le_of_lt hgt), (lo_hi_pairIdx28 x b hgt).1,
                (lo_hi_pairIdx28 x b hgt).2, Set.pair_comm]
          have heqs : ({b, x1} : Set (Fin 8)) = {b, x2} := by
            rw [← hset x1 hx1.2, ← hset x2 hx2.2, h1]
          have hmem : x1 ∈ ({b, x2} : Set (Fin 8)) :=
            heqs ▸ Set.mem_insert_of_mem b (Set.mem_singleton x1)
          rcases hmem with rfl | rfl
          · exact (hx1.2 rfl).elim
          · rfl
        have hpair_val : ∀ x ∈ Sx, F (pairOf x).1 (pairOf x).2 = M4 a x b x := by
          intro x hx
          simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [hF_eval]
          rcases lt_or_gt_of_ne hx.2.symm with hb1 | hb2 <;>
            rcases lt_or_gt_of_ne hx.1.symm with ha1 | ha2
          · simp only [pairOf, ite_eq_left hb1, ite_eq_left ha1, (lo_hi_pairIdx28 b x hb1).1,
              (lo_hi_pairIdx28 b x hb1).2, (lo_hi_pairIdx28 a x ha1).1, (lo_hi_pairIdx28 a x ha1).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero]
          · simp only [pairOf, ite_eq_left hb1, ite_eq_right (not_lt.mpr (le_of_lt ha2)),
              (lo_hi_pairIdx28 b x hb1).1, (lo_hi_pairIdx28 b x hb1).2,
              (lo_hi_pairIdx28 x a ha2).1, (lo_hi_pairIdx28 x a ha2).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero, zero_add]
          · simp only [pairOf, ite_eq_right (not_lt.mpr (le_of_lt hb2)), ite_eq_left ha1,
              (lo_hi_pairIdx28 x b hb2).1, (lo_hi_pairIdx28 x b hb2).2,
              (lo_hi_pairIdx28 a x ha1).1, (lo_hi_pairIdx28 a x ha1).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero, zero_add]
          · simp only [pairOf, ite_eq_right (not_lt.mpr (le_of_lt hb2)),
              ite_eq_right (not_lt.mpr (le_of_lt ha2)),
              (lo_hi_pairIdx28 x b hb2).1, (lo_hi_pairIdx28 x b hb2).2,
              (lo_hi_pairIdx28 x a ha2).1, (lo_hi_pairIdx28 x a ha2).2,
              hx.1, hx.2, hx.2.symm, hab.symm, ite_true, ite_false, and_self,
              and_false, add_zero, zero_add]
        have hzero_out : ∀ rs : Fin 28 × Fin 28, rs ∉ Sx.image pairOf → F rs.1 rs.2 = 0 := by
          rintro ⟨r, s⟩ hnot
          rw [hF_eval]
          have h1 : ¬(lo r = b ∧ lo s = a ∧ hi r = hi s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨hi r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ (lo_ne_hi s).symm, hb' ▸ (lo_ne_hi r).symm⟩
            · have hbr : b < hi r := hb' ▸ lo_lt_hi r
              have har : a < hi r := heq ▸ ha' ▸ lo_lt_hi s
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_left hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_left har, ← ha', heq, pairIdx28_lo_hi]
          have h2 : ¬(hi r = b ∧ hi s = a ∧ lo r = lo s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨lo r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ lo_ne_hi s, hb' ▸ lo_ne_hi r⟩
            · have hbr : ¬b < lo r := not_lt.mpr (le_of_lt (hb' ▸ lo_lt_hi r))
              have har : ¬a < lo r := not_lt.mpr (le_of_lt (heq ▸ ha' ▸ lo_lt_hi s))
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_right hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_right har, ← ha', heq, pairIdx28_lo_hi]
          have h3 : ¬(lo r = b ∧ hi s = a ∧ hi r = lo s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨hi r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ lo_ne_hi s, hb' ▸ (lo_ne_hi r).symm⟩
            · have hbr : b < hi r := hb' ▸ lo_lt_hi r
              have har : ¬a < hi r := not_lt.mpr (le_of_lt (heq ▸ ha' ▸ lo_lt_hi s))
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_left hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_right har, ← ha', heq, pairIdx28_lo_hi]
          have h4 : ¬(hi r = b ∧ lo s = a ∧ lo r = hi s) := by
            rintro ⟨hb', ha', heq⟩
            apply hnot
            refine Finset.mem_image.mpr ⟨lo r, ?_, ?_⟩
            · simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heq ▸ ha' ▸ (lo_ne_hi s).symm, hb' ▸ lo_ne_hi r⟩
            · have hbr : ¬b < lo r := not_lt.mpr (le_of_lt (hb' ▸ lo_lt_hi r))
              have har : a < lo r := heq ▸ ha' ▸ lo_lt_hi s
              refine Prod.ext ?_ ?_
              · dsimp only [pairOf]; rw [ite_eq_right hbr, ← hb', pairIdx28_lo_hi]
              · dsimp only [pairOf]; rw [ite_eq_left har, ← ha', heq, pairIdx28_lo_hi]
          simp [h1, h2, h3, h4]
        calc
          (∑ rs : Fin 28 × Fin 28, F rs.1 rs.2) = ∑ rs ∈ Sx.image pairOf, F rs.1 rs.2 := by
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun rs _ hrs => hzero_out rs hrs
          _ = ∑ x ∈ Sx, F (pairOf x).1 (pairOf x).2 := Finset.sum_image hpair_inj
          _ = ∑ x ∈ Sx, M4 a x b x := Finset.sum_congr rfl hpair_val
      rw [hsum_d]
      have hcard6 : (Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b)).card = 6 := by
        have h : (Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b)) = Finset.univ \ {a, b} := by
          ext x; simp
        rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hab]
      have hconst : ∑ c' ∈ Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b), M4 a c' b c' =
          ∑ _c' ∈ Finset.univ.filter (fun x : Fin 8 => x ≠ a ∧ x ≠ b), M4 a c b c := by
        refine Finset.sum_congr rfl fun c' hc' => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
        by_cases hcc' : c = c'
        · rw [hcc']
        · exact (hM4_overlap_indep a b c c' hab hac hc'.1.symm hbc hc'.2.symm hcc').symm
      rw [hconst, Finset.sum_const, hcard6, nsmul_eq_mul]
      norm_num
    · -- Case 3: `p` and `q` disjoint -> `0 = 0` via `hM4_disjoint`!
      push Not at hov
      obtain ⟨h1, h2, h3, h4⟩ := hov
      rw [hM_eq, hM4_disjoint (lo p) (hi p) (lo q) (hi q) (lo_ne_hi p) h1 h2 h3 h4 (lo_ne_hi q)]
      simp [dWedge2, Matrix.one_apply, h1, h2, h3, h4]

theorem bracket_phi1_phi1 (α β : Z412Alpha) :
    phi1 α * phi1 β - phi1 β * phi1 α = phi0 (bracket11 α β) := by
  simp only [phi0, phi1, block56_mul, block56_sub, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, sub_zero]
  refine congrArg₂ (fun A D => block56 A 0 0 D) ?_ ?_
  · exact (dWedge2_bracket11 α β).symm
  · rw [dWedge2_bracket11 α β, transpose_sub, transpose_mul, transpose_mul,
      wedge_symm, wedge_symm]
    have hcs (x : Z412Alpha) : (contractMatrix48 x)ᵀ = contractMatrix48 x := wedge_symm (dual4 x)
    rw [hcs, hcs, neg_sub]

/-- The 133-dimensional Z/2-graded Lie subalgebra `e_7 ⊂ M_56(C)`. -/
def e7Subspace : Submodule ℂ (Matrix (Fin 56) (Fin 56) ℂ) where
  carrier := {M | ∃ (X : Mat8 ℂ) (α : Z412Alpha), X.trace = 0 ∧ M = phi0 X + phi1 α}
  zero_mem' := ⟨0, 0, Matrix.trace_zero _ _, by simp [phi0_zero, phi1_zero]⟩
  add_mem' := by
    rintro _ _ ⟨X, α, hX, rfl⟩ ⟨Y, β, hY, rfl⟩
    exact ⟨X + Y, α + β, by simp [Matrix.trace_add, hX, hY], by
      rw [phi0_add, phi1_add, add_add_add_comm]⟩
  smul_mem' := by
    rintro c _ ⟨X, α, hX, rfl⟩
    exact ⟨c • X, c • α, by simp [Matrix.trace_smul, hX], by rw [phi0_smul, phi1_smul, smul_add]⟩

theorem phi0_mem_e7 (X : Mat8 ℂ) (hX : X.trace = 0) : phi0 X ∈ e7Subspace :=
  ⟨X, 0, hX, by simp [phi1_zero]⟩

theorem phi1_mem_e7 (α : Z412Alpha) : phi1 α ∈ e7Subspace :=
  ⟨0, α, Matrix.trace_zero _ _, by simp [phi0_zero]⟩

theorem e7_bracket_mem {U V : Matrix (Fin 56) (Fin 56) ℂ}
    (hU : U ∈ e7Subspace) (hV : V ∈ e7Subspace) :
    U * V - V * U ∈ e7Subspace := by
  rcases hU with ⟨X, α, hX, rfl⟩
  rcases hV with ⟨Y, β, hY, rfl⟩
  have h : (phi0 X + phi1 α) * (phi0 Y + phi1 β) - (phi0 Y + phi1 β) * (phi0 X + phi1 α) =
      (phi0 X * phi0 Y - phi0 Y * phi0 X) +
      (phi0 X * phi1 β - phi1 β * phi0 X) -
      (phi0 Y * phi1 α - phi1 α * phi0 Y) +
      (phi1 α * phi1 β - phi1 β * phi1 α) := by
    generalize phi0 X = A; generalize phi1 α = B; generalize phi0 Y = C; generalize phi1 β = D
    noncomm_ring
  rw [h, bracket_phi0_phi0, bracket_phi0_phi1 X hX, bracket_phi0_phi1 Y hY, bracket_phi1_phi1]
  exact e7Subspace.add_mem
    (e7Subspace.sub_mem
      (e7Subspace.add_mem
        (phi0_mem_e7 _ (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]))
        (phi1_mem_e7 _))
      (phi1_mem_e7 _))
    (phi0_mem_e7 _ (bracket11_trace α β))

theorem e7_theta_mem {U : Matrix (Fin 56) (Fin 56) ℂ} (hU : U ∈ e7Subspace) :
    theta U ∈ e7Subspace := by
  rcases hU with ⟨X, α, hX, rfl⟩
  have hth_add (A B : Matrix (Fin 56) (Fin 56) ℂ) : theta (A + B) = theta A + theta B := by
    simp [theta, Matrix.mul_add, Matrix.add_mul]
  have h : theta (phi0 X + phi1 α) = phi0 X + phi1 (-α) := by
    rw [hth_add, theta_phi0, theta_phi1, show -α = (-1 : ℂ) • α from (neg_one_smul ℂ α).symm,
      phi1_smul, neg_one_smul]
  rw [h]
  exact ⟨X, -α, hX, rfl⟩

/-- Nondegeneracy of the 56×56 trace pairing `tr(U * V)` on `e_7`. -/
theorem e7_trace_nondegenerate {U : Matrix (Fin 56) (Fin 56) ℂ} (hU : U ∈ e7Subspace)
    (horth : ∀ V ∈ e7Subspace, Matrix.trace (U * V) = 0) : U = 0 := by
  rcases hU with ⟨X, α, hX, rfl⟩
  have hX0 : X = 0 := by
    ext a b
    have h1 := horth (phi0 (tracelessSingle b a)) (phi0_mem_e7 _ (tracelessSingle_trace b a))
    rw [Matrix.add_mul, Matrix.trace_add, trace_phi0_phi0 X _ hX (tracelessSingle_trace b a),
      trace_phi1_phi0, add_zero] at h1
    have htr : Matrix.trace (X * tracelessSingle b a) = X a b := by
      unfold tracelessSingle
      by_cases hab : b = a
      · subst hab
        rw [ite_eq_left rfl, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, hX, smul_zero, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
      · rw [ite_eq_right hab, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
    rw [htr] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  have hα0 : α = 0 := by
    funext q
    have h1 := horth (phi1 (Pi.single q.rev 1)) (phi1_mem_e7 _)
    rw [Matrix.add_mul, Matrix.trace_add, trace_phi0_phi1, zero_add, trace_phi1_phi1] at h1
    have hsum : (∑ r : Fin 70, epsilon ℂ r * α r * (Pi.single q.rev (1 : ℂ) : Z412Alpha) r.rev) =
        epsilon ℂ q * α q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq
        have hrev : r.rev ≠ q.rev := fun h => hrq (Fin.rev_involutive.injective h)
        simp [hrev]
      · simp
    rw [hsum] at h1
    have heps : epsilon ℂ q ≠ 0 := by unfold epsilon; split <;> norm_num
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).resolve_left heps
  rw [hX0, hα0, phi0_zero, phi1_zero, add_zero]

theorem phi0_injective_of_traceless {X Y : Mat8 ℂ} (hX : X.trace = 0) (hY : Y.trace = 0)
    (h : phi0 X = phi0 Y) : X = Y := by
  have h0 : phi0 (X - Y) = 0 := by rw [phi0_sub, h, sub_self]
  have htr : (X - Y).trace = 0 := by rw [Matrix.trace_sub, hX, hY, sub_self]
  have hsub : X - Y = 0 := by
    ext a b
    have h1 : Matrix.trace (phi0 (X - Y) * phi0 (tracelessSingle b a)) = 0 := by
      rw [h0, Matrix.zero_mul, Matrix.trace_zero]
    rw [trace_phi0_phi0 _ _ htr (tracelessSingle_trace b a)] at h1
    have htr2 : Matrix.trace ((X - Y) * tracelessSingle b a) = (X - Y) a b := by
      unfold tracelessSingle
      by_cases hab : b = a
      · subst hab
        rw [ite_eq_left rfl, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, htr, smul_zero, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
      · rw [ite_eq_right hab, sub_zero, Matrix.trace_mul_comm]
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single b]
        · simp [Matrix.mul_apply, Matrix.single_apply]
        · intro i _ hib; simp [Matrix.mul_apply, hib.symm]
        · simp
    rw [htr2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
  exact sub_eq_zero.mp hsub

theorem phi1_injective : Function.Injective phi1 := by
  intro α β h
  have h1 := (block56_inj h).2.2.1
  exact wedge_injective ℂ h1

theorem phi0_add_phi1_eq_zero {X : Mat8 ℂ} {α : Z412Alpha} (hX : X.trace = 0)
    (h : phi0 X + phi1 α = 0) : X = 0 ∧ α = 0 := by
  have hb : block56 (dWedge2 X) (contractMatrix48 α) (wedgeMatrix48 α) (-(dWedge2 X)ᵀ) =
      block56 0 0 0 0 := by
    simpa [phi0, phi1, block56_add, block56_zero] using h
  obtain ⟨_, _, h3, _⟩ := block56_inj hb
  have hα : α = 0 := wedge_injective ℂ (by simpa [wedgeMatrix48_zero] using h3)
  rw [hα, phi1_zero, add_zero] at h
  exact ⟨phi0_injective_of_traceless hX (Matrix.trace_zero _ _) (h.trans phi0_zero.symm), hα⟩

/-- Conjugation by `SL_8(C)` inside `GL_56(C)`. -/
def groupEmb56 (g : Mat8 ℂ) : Matrix (Fin 56) (Fin 56) ℂ :=
  block56 (wedge2 g) 0 0 (wedge2 g⁻¹)ᵀ

theorem groupEmb56_mul_inv (g : Mat8 ℂ) (hg : g.det = 1) :
    groupEmb56 g * groupEmb56 g⁻¹ = 1 := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hw1 : wedge2 g * wedge2 g⁻¹ = 1 := by
    rw [← wedge2_mul, Matrix.mul_nonsing_inv g hu, wedge2_one]
  have hinv_inv : (g⁻¹)⁻¹ = g := Matrix.nonsing_inv_nonsing_inv g hu
  simp only [groupEmb56, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hw1, hinv_inv, ← transpose_mul, transpose_one, block56_one]

theorem groupEmb56_inv_mul (g : Mat8 ℂ) (hg : g.det = 1) :
    groupEmb56 g⁻¹ * groupEmb56 g = 1 := by
  have hdet : g⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hg, Ring.inverse_one]
  simpa [Matrix.nonsing_inv_nonsing_inv g (hg ▸ isUnit_one)] using groupEmb56_mul_inv g⁻¹ hdet

/-- Exterior square vector `x ∧ y ∈ ℂ^28`. -/
def wedge2Vec (x y : Fin 8 → ℂ) : Fin 28 → ℂ :=
  fun p => x (lo p) * y (hi p) - x (hi p) * y (lo p)

theorem wedge2_mulVec_wedge2Vec (A : Mat8 ℂ) (x y : Fin 8 → ℂ) :
    wedge2 A *ᵥ wedge2Vec x y = wedge2Vec (A *ᵥ x) (A *ᵥ y) := by
  funext p
  rw [Matrix.mulVec, dotProduct]
  let f (i j : Fin 8) : ℂ := (A (lo p) i * A (hi p) j) * (x i * y j - x j * y i)
  have hdiag (i : Fin 8) : f i i = 0 := by simp [f]
  have hsum : (∑ i, ∑ j, f i j) = ∑ q : Fin 28, wedge2 A p q * wedge2Vec x y q := by
    rw [sum_pairs twoUnitC f hdiag]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [f, wedge2_entry, wedge2Vec]
    ring
  rw [← hsum]
  simp only [f, mul_sub, Finset.sum_sub_distrib, wedge2Vec, Matrix.mulVec, dotProduct]
  have h1 : (∑ i : Fin 8, ∑ j : Fin 8, A (lo p) i * A (hi p) j * (x i * y j)) =
      (∑ i : Fin 8, A (lo p) i * x i) * (∑ j : Fin 8, A (hi p) j * y j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, A (lo p) i * A (hi p) j * (x j * y i)) =
      (∑ j : Fin 8, A (hi p) j * x j) * (∑ i : Fin 8, A (lo p) i * y i) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]

theorem dWedge2_mulVec_wedge2Vec (H : Mat8 ℂ) (x y : Fin 8 → ℂ) :
    dWedge2 H *ᵥ wedge2Vec x y = wedge2Vec (H *ᵥ x) y + wedge2Vec x (H *ᵥ y) := by
  funext p
  rw [Matrix.mulVec, dotProduct]
  let f (i j : Fin 8) : ℂ :=
    (H (lo p) i * (1 : Mat8 ℂ) (hi p) j + H (hi p) j * (1 : Mat8 ℂ) (lo p) i) *
      (x i * y j - x j * y i)
  have hdiag (i : Fin 8) : f i i = 0 := by simp [f]
  have hsum : (∑ i, ∑ j, f i j) = ∑ q : Fin 28, dWedge2 H p q * wedge2Vec x y q := by
    rw [sum_pairs twoUnitC f hdiag]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [f, dWedge2, of_apply, wedge2Vec]
    ring
  rw [← hsum]
  simp only [f, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc1 (u v : Fin 8) (a b : Fin 8 → ℂ) :
      (∑ i : Fin 8, ∑ j : Fin 8, H u i * (1 : Mat8 ℂ) v j * (a i * b j)) =
        (H *ᵥ a) u * b v := by
    have hi (i : Fin 8) : (∑ j : Fin 8, H u i * (1 : Mat8 ℂ) v j * (a i * b j)) =
        (H u i * a i) * b v := by
      rw [Finset.sum_eq_single v]
      · simp; ring
      · intro j _ hj; simp [hj.symm]
      · simp
    simp_rw [hi, ← Finset.sum_mul, Matrix.mulVec, dotProduct]
  have hc2 (u v : Fin 8) (a b : Fin 8 → ℂ) :
      (∑ i : Fin 8, ∑ j : Fin 8, H u j * (1 : Mat8 ℂ) v i * (a i * b j)) =
        a v * (H *ᵥ b) u := by
    rw [Finset.sum_comm]
    have hj (j : Fin 8) : (∑ i : Fin 8, H u j * (1 : Mat8 ℂ) v i * (a i * b j)) =
        a v * (H u j * b j) := by
      rw [Finset.sum_eq_single v]
      · simp; ring
      · intro i _ hi; simp [hi.symm]
      · simp
    simp_rw [hj, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
  rw [hc1, hc2 (hi p) (lo p) x y]
  have h3 : (∑ i : Fin 8, ∑ j : Fin 8, H (lo p) i * (1 : Mat8 ℂ) (hi p) j * (x j * y i)) =
      (H *ᵥ y) (lo p) * x (hi p) := by
    rw [← hc1 (lo p) (hi p) y x]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h4 : (∑ i : Fin 8, ∑ j : Fin 8, H (hi p) j * (1 : Mat8 ℂ) (lo p) i * (x j * y i)) =
      y (lo p) * (H *ᵥ x) (hi p) := by
    rw [← hc2 (hi p) (lo p) y x]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h4]
  simp only [Pi.add_apply, wedge2Vec]
  ring

theorem dWedge2_conj (g : Mat8 ℂ) (hg : g.det = 1) (X : Mat8 ℂ) :
    wedge2 g * dWedge2 X * wedge2 g⁻¹ = dWedge2 (g * X * g⁻¹) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hgg : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hu
  have hbasis (q : Fin 28) :
      wedge2Vec (Pi.single (lo q) (1 : ℂ)) (Pi.single (hi q) 1) = Pi.single q 1 := by
    funext r
    simp only [wedge2Vec, Pi.single_apply]
    have hno : ¬(hi r = lo q ∧ lo r = hi q) := by
      rintro ⟨h1, h2⟩; have := lo_lt_hi r; have := lo_lt_hi q; omega
    by_cases hrq : r = q
    · subst hrq; simp [lo_ne_hi r, (lo_ne_hi r).symm]
    · have hne : ¬(lo r = lo q ∧ hi r = hi q) := fun ⟨h1, h2⟩ =>
        hrq (by rw [← pairIdx28_lo_hi r, ← pairIdx28_lo_hi q, h1, h2])
      split_ifs with h1 h2 h3 h4 <;> simp_all
  ext p q
  have hvec : (wedge2 g * dWedge2 X * wedge2 g⁻¹) *ᵥ Pi.single q 1 =
      dWedge2 (g * X * g⁻¹) *ᵥ Pi.single q 1 := by
    rw [← hbasis q, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      wedge2_mulVec_wedge2Vec, dWedge2_mulVec_wedge2Vec, Matrix.mulVec_add,
      wedge2_mulVec_wedge2Vec, wedge2_mulVec_wedge2Vec, dWedge2_mulVec_wedge2Vec]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hgg, Matrix.one_mulVec]
  have hp := congrFun hvec p
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hp

theorem groupEmb56_conj_phi0 (g : Mat8 ℂ) (hg : g.det = 1) (X : Mat8 ℂ) :
    groupEmb56 g * phi0 X * groupEmb56 g⁻¹ = phi0 (g * X * g⁻¹) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hinv : (g⁻¹)⁻¹ = g := Matrix.nonsing_inv_nonsing_inv g hu
  simp only [groupEmb56, phi0, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hinv, Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  refine congrArg₂ (fun A D => block56 A 0 0 D) ?_ ?_
  · exact dWedge2_conj g hg X
  · refine congrArg Neg.neg ?_
    rw [← dWedge2_conj g hg X, transpose_mul, transpose_mul, Matrix.mul_assoc]

theorem groupEmb56_conj_phi1 (g : Mat8 ℂ) (hg : g.det = 1) (α : Z412Alpha) :
    groupEmb56 g * phi1 α * groupEmb56 g⁻¹ = phi1 (sl8Wedge4Action g α) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have hinv : (g⁻¹)⁻¹ = g := Matrix.nonsing_inv_nonsing_inv g hu
  simp only [groupEmb56, phi1, block56_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    hinv]
  refine congrArg₂ (fun B C => block56 0 B C 0) ?_ ?_
  · exact (contract_action g hg α).symm
  · rw [sl8Wedge4Action, hg, one_smul, wedge_pull4]

/-- Nilpotency transfer from `W * C` and `C * W` to `phi1 α`. -/
theorem phi1_pow_two (α : Z412Alpha) :
    phi1 α ^ 2 = block56 (contractMatrix48 α * wedgeMatrix48 α) 0 0
      (wedgeMatrix48 α * contractMatrix48 α) := by
  rw [sq, phi1, block56_mul]
  simp

theorem block56_diag_pow (A D : Matrix (Fin 28) (Fin 28) ℂ) (n : ℕ) :
    (block56 A 0 0 D) ^ n = block56 (A ^ n) 0 0 (D ^ n) := by
  induction n with
  | zero => simp [block56_one]
  | succ n ih =>
    rw [pow_succ, ih, block56_mul, pow_succ, pow_succ]
    simp

theorem phi1_nilpotent_of_wc_cw (α : Z412Alpha)
    (hWC : (wedgeMatrix48 α * contractMatrix48 α) ^ 28 = 0)
    (hCW : (contractMatrix48 α * wedgeMatrix48 α) ^ 28 = 0) :
    phi1 α ^ 56 = 0 := by
  calc
    phi1 α ^ 56 = (phi1 α ^ 2) ^ 28 := by rw [← pow_mul]
    _ = block56 ((contractMatrix48 α * wedgeMatrix48 α) ^ 28) 0 0
          ((wedgeMatrix48 α * contractMatrix48 α) ^ 28) := by
        rw [phi1_pow_two, block56_diag_pow]
    _ = 0 := by rw [hCW, hWC, block56_zero]

/-! ## Section 5: The 126-root system of E7, 7 simple roots, Cartan matrix, and Weyl group W(E7) -/

abbrev CartanQ := {h : Fin 8 → ℚ // ∑ a : Fin 8, h a = 0}

def innerQ (u v : Fin 8 → ℚ) : ℚ := ∑ a : Fin 8, u a * v a

theorem innerQ_comm (u v : Fin 8 → ℚ) : innerQ u v = innerQ v u := by
  simp only [innerQ, mul_comm]

theorem innerQ_add_left (u v w : Fin 8 → ℚ) : innerQ (u + v) w = innerQ u w + innerQ v w := by
  simp only [innerQ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem innerQ_add_right (u v w : Fin 8 → ℚ) : innerQ u (v + w) = innerQ u v + innerQ u w := by
  simp only [innerQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem innerQ_smul_left (c : ℚ) (u v : Fin 8 → ℚ) : innerQ (c • u) v = c * innerQ u v := by
  simp only [innerQ, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem innerQ_smul_right (c : ℚ) (u v : Fin 8 → ℚ) : innerQ u (c • v) = c * innerQ u v := by
  rw [innerQ_comm, innerQ_smul_left, innerQ_comm]

theorem innerQ_neg_left (u v : Fin 8 → ℚ) : innerQ (-u) v = -innerQ u v := by
  simp only [innerQ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem innerQ_sub_left (u v w : Fin 8 → ℚ) : innerQ (u - v) w = innerQ u w - innerQ v w := by
  simp only [innerQ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem innerQ_sub_right (u v w : Fin 8 → ℚ) : innerQ u (v - w) = innerQ u v - innerQ u w := by
  simp only [innerQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- 56 roots of `g_0` (`e_i - e_j`, `i ≠ j`) and 70 roots of `g_1` (`r_q`), indexed by `E7RootIdx`. -/
inductive E7RootIdx : Type
  | g0 (a b : Fin 8) (h : a ≠ b)
  | g1 (q : Fin 70)
  deriving DecidableEq

private def offDiagPairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

private def e7RootIdxFinset : Finset E7RootIdx :=
  (offDiagPairs.attach.image fun p =>
      E7RootIdx.g0 p.1.1 p.1.2 (Finset.mem_filter.mp (show p.1 ∈ Finset.univ.filter (fun x : Fin 8 × Fin 8 => x.1 ≠ x.2) from p.2)).2) ∪
  (Finset.univ.image E7RootIdx.g1)

instance : Fintype E7RootIdx where
  elems := e7RootIdxFinset
  complete := by
    intro r
    cases r with
    | g0 a b hab =>
      unfold e7RootIdxFinset
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      exact ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, Finset.mem_attach _ _, rfl⟩
    | g1 q =>
      unfold e7RootIdxFinset
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩

theorem card_e7RootIdx : Fintype.card E7RootIdx = 126 := by
  change e7RootIdxFinset.card = 126
  rw [e7RootIdxFinset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun x y h => by
      cases x; cases y; simp only [E7RootIdx.g0.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))]
    rw [Finset.card_image_of_injective _ (fun x y h => by cases h; rfl)]
    rw [Finset.card_attach, Finset.card_univ, Fintype.card_fin]
    have h56 : offDiagPairs.card = 56 := by
      have hcomp : offDiagPairs = Finset.univ \ Finset.univ.image (fun a : Fin 8 => (a, a)) := by
        ext ⟨a, b⟩
        simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image]
        constructor
        · intro hab h; obtain ⟨c, hc⟩ := h; exact hab ((Prod.mk.inj hc).1.symm.trans (Prod.mk.inj hc).2)
        · intro h hab; subst hab; exact h ⟨a, rfl⟩
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _
        (fun a b h => (Prod.mk.inj h).1), Finset.card_univ, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    exact E7RootIdx.noConfusion h

/-- Scaled by 2 so all 126 root coordinates live in `ℤ^8` (`±2` for `g_0`, `±1` for `g_1`). -/
def rootVec2Z : E7RootIdx → Fin 8 → ℤ
  | .g0 a b _, i => (if i = a then 2 else 0) - (if i = b then 2 else 0)
  | .g1 q, i => if hasDigit q i then 1 else -1

def rootVec (r : E7RootIdx) (i : Fin 8) : ℚ := (rootVec2Z r i : ℚ) / 2

theorem rootVec_sum_zero (r : E7RootIdx) : ∑ a : Fin 8, rootVec r a = 0 := by
  have hZ : ∑ a : Fin 8, rootVec2Z r a = 0 := by
    cases r with
    | g0 a b hab =>
      simp [rootVec2Z, Finset.sum_sub_distrib]
    | g1 q =>
      have hc : ∀ q : Fin 70, sum8Z (fun a => if hasDigit q a then (1 : ℤ) else -1) = 0 := by
        decide +kernel
      rw [finset_sum8Z]; exact hc q
  simp only [rootVec, ← Finset.sum_div]
  have hQ : (∑ a : Fin 8, (rootVec2Z r a : ℚ)) = 0 := by exact_mod_cast hZ
  rw [hQ, zero_div]

theorem rootVec_norm_sq (r : E7RootIdx) : innerQ (rootVec r) (rootVec r) = 2 := by
  have hZ : ∑ a : Fin 8, rootVec2Z r a * rootVec2Z r a = 8 := by
    cases r with
    | g0 a b hab =>
      have h : ∀ a b : Fin 8, a ≠ b →
          sum8Z (fun i => ((if i = a then (2 : ℤ) else 0) - (if i = b then 2 else 0)) *
            ((if i = a then 2 else 0) - (if i = b then 2 else 0))) = 8 := by decide +kernel
      rw [finset_sum8Z]; exact h a b hab
    | g1 q =>
      simp only [rootVec2Z]
      have h1 (a : Fin 8) : (if hasDigit q a then (1 : ℤ) else -1) *
          (if hasDigit q a then 1 else -1) = 1 := by cases hasDigit q a <;> simp
      simp [h1]
  unfold innerQ rootVec
  have hQ : (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (rootVec2Z r a : ℚ)) = 8 := by exact_mod_cast hZ
  calc
    ∑ a : Fin 8, (rootVec2Z r a : ℚ) / 2 * ((rootVec2Z r a : ℚ) / 2)
      = (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (rootVec2Z r a : ℚ)) / 4 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = 8 / 4 := by rw [hQ]
    _ = 2 := by norm_num

theorem rootVec_g0_pairing (a b : Fin 8) (hab : a ≠ b) (h : Fin 8 → ℚ) :
    innerQ (rootVec (.g0 a b hab)) h = h a - h b := by
  simp only [innerQ, rootVec, rootVec2Z, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
    sub_div, sub_mul, Finset.sum_sub_distrib]
  have h1 (c : Fin 8) : (∑ i : Fin 8, (if i = c then (2 : ℚ) else 0) / 2 * h i) = h c := by
    rw [Finset.sum_eq_single c]
    · simp
    · intro i _ hic; simp [hic]
    · simp
  rw [h1 a, h1 b]

theorem rootVec_g1_pairing (q : Fin 70) (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) :
    innerQ (rootVec (.g1 q)) h = ∑ i : Fin 4, h (bridgeRowDigit q i) := by
  have hdist : ∀ q : Fin 70,
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 1 ∧ bridgeRowDigit q 0 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 0 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 1 ≠ bridgeRowDigit q 2 ∧
      bridgeRowDigit q 1 ≠ bridgeRowDigit q 3 ∧ bridgeRowDigit q 2 ≠ bridgeRowDigit q 3 := by
    decide +kernel
  have hhalf : (∑ a : Fin 8, (if hasDigit q a then (1 : ℚ) else 0) * h a) =
      ∑ i : Fin 4, h (bridgeRowDigit q i) := by
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hdist q
    rw [Fin.sum_univ_four]
    let S : Finset (Fin 8) :=
      {bridgeRowDigit q 0, bridgeRowDigit q 1, bridgeRowDigit q 2, bridgeRowDigit q 3}
    have hmem (a : Fin 8) : hasDigit q a = true ↔ a ∈ S := by
      simp only [hasDigit, S, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hfilt : (∑ a : Fin 8, (if hasDigit q a then (1 : ℚ) else 0) * h a) = ∑ a ∈ S, h a := by
      have heq : Finset.univ.filter (fun a : Fin 8 => hasDigit q a = true) = S := by
        ext a; simp [hmem]
      rw [← heq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases hasDigit q a <;> simp
    rw [hfilt]
    simp [S, h01, h02, h03, h12, h13, h23, add_assoc]
  unfold innerQ rootVec rootVec2Z
  have hterm (a : Fin 8) :
      ((if hasDigit q a then (1 : ℤ) else -1 : ℤ) : ℚ) / 2 * h a =
        (if hasDigit q a then (1 : ℚ) else 0) * h a - (1 / 2 : ℚ) * h a := by
    cases hasDigit q a <;> simp <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, hhalf, ← Finset.mul_sum, hh, mul_zero, sub_zero]

/-- The 7 simple roots of E7: `e_0 - e_1, ..., e_5 - e_6` and `(-1,-1,-1,-1,1,1,1,1)/2` (`r_{69}`). -/
def simpleRootIdx (i : Fin 7) : E7RootIdx :=
  match i.val with
  | 0 => .g0 0 1 (by decide)
  | 1 => .g0 1 2 (by decide)
  | 2 => .g0 2 3 (by decide)
  | 3 => .g0 3 4 (by decide)
  | 4 => .g0 4 5 (by decide)
  | 5 => .g0 5 6 (by decide)
  | _ => .g1 69

def simpleRoot (i : Fin 7) : Fin 8 → ℚ := rootVec (simpleRootIdx i)

theorem simpleRoot_6_digits : ∀ a : Fin 8, hasDigit 69 a = decide (4 ≤ a.val) := by decide +kernel

/-- The 7×7 E7 Cartan matrix `C_{ij} = ⟨α_i, α_j⟩`. -/
def e7CartanMatrix : Matrix (Fin 7) (Fin 7) ℤ :=
  .of fun i j => sum8Z (fun a => rootVec2Z (simpleRootIdx i) a * rootVec2Z (simpleRootIdx j) a) / 4

/-- `2 * C⁻¹` is an exact integer matrix (denominator LCM = 2). -/
def e7CartanInv2 : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![3, 4, 5, 6, 4, 2, 3],
    ![4, 8, 10, 12, 8, 4, 6],
    ![5, 10, 15, 18, 12, 6, 9],
    ![6, 12, 18, 24, 16, 8, 12],
    ![4, 8, 12, 16, 12, 6, 8],
    ![2, 4, 6, 8, 6, 4, 4],
    ![3, 6, 9, 12, 8, 4, 7]]

theorem e7CartanMatrix_mul_inv2 : e7CartanMatrix * e7CartanInv2 = (2 : ℤ) • 1 := by
  ext i j
  rw [Matrix.mul_apply, finset_sum7Z]
  revert i j
  decide +kernel

theorem e7CartanMatrix_det : e7CartanMatrix.det = 2 := by
  let L : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![1, 0, 0, 0, 0, 0, 0],
      ![1, 2, 0, 0, 0, 0, 0],
      ![1, 2, 3, 0, 0, 0, 0],
      ![1, 2, 3, 4, 0, 0, 0],
      ![1, 2, 3, 4, 5, 0, 0],
      ![1, 2, 3, 4, 5, 6, 0],
      ![3, 6, 9, 12, 8, 4, 7]]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![2, -1, 0, 0, 0, 0, 0],
      ![0, 3, -2, 0, 0, 0, 0],
      ![0, 0, 4, -3, 0, 0, 0],
      ![0, 0, 0, 5, -4, 0, -4],
      ![0, 0, 0, 0, 6, -5, -4],
      ![0, 0, 0, 0, 0, 7, -4],
      ![0, 0, 0, 0, 0, 0, 2]]
  have hLU : L * e7CartanMatrix = U := by
    ext i j
    rw [Matrix.mul_apply, finset_sum7Z]
    revert i j
    decide +kernel
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij; revert i j hij; decide +kernel
  have hU_tri : U.BlockTriangular id := by
    intro i j hij; revert i j hij; decide +kernel
  have hL_det : L.det = 5040 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_seven]; decide +kernel
  have hU_det : U.det = 10080 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_seven]; decide +kernel
  have hmul : L.det * e7CartanMatrix.det = U.det := by
    rw [← Matrix.det_mul, hLU]
  rw [hL_det, hU_det] at hmul
  omega

/-- Scaled fundamental coweights `4 * ω_i^∨ ∈ ℤ^8` (`scale = 4`). -/
def coweight4Z : Fin 7 → Fin 8 → ℤ :=
  ![![3, -1, -1, -1, -1, -1, -1, 3],
    ![2, 2, -2, -2, -2, -2, -2, 6],
    ![1, 1, 1, -3, -3, -3, -3, 9],
    ![0, 0, 0, 0, -4, -4, -4, 12],
    ![0, 0, 0, 0, 0, -4, -4, 8],
    ![0, 0, 0, 0, 0, 0, -4, 4],
    ![-1, -1, -1, -1, -1, -1, -1, 7]]

def coweight (i : Fin 7) (a : Fin 8) : ℚ := (coweight4Z i a : ℚ) / 4

theorem coweight_sum_zero (i : Fin 7) : ∑ a : Fin 8, coweight i a = 0 := by
  have hZ : ∀ i : Fin 7, sum8Z (coweight4Z i) = 0 := by decide +kernel
  simp only [coweight, ← Finset.sum_div]
  have h1 : (∑ a : Fin 8, coweight4Z i a) = 0 := by rw [finset_sum8Z]; exact hZ i
  have hQ : (∑ a : Fin 8, (coweight4Z i a : ℚ)) = 0 := by exact_mod_cast h1
  rw [hQ, zero_div]

theorem innerQ_simpleRoot_coweight (i j : Fin 7) :
    innerQ (simpleRoot i) (coweight j) = if i = j then 1 else 0 := by
  have hZ : ∀ i j : Fin 7,
      sum8Z (fun a => rootVec2Z (simpleRootIdx i) a * coweight4Z j a) =
        if i = j then 8 else 0 := by decide +kernel
  unfold innerQ simpleRoot rootVec coweight
  have h1 : (∑ a : Fin 8, rootVec2Z (simpleRootIdx i) a * coweight4Z j a) =
      if i = j then 8 else 0 := by rw [finset_sum8Z]; exact hZ i j
  have hQ : (∑ a : Fin 8, (rootVec2Z (simpleRootIdx i) a : ℚ) * (coweight4Z j a : ℚ)) =
      if i = j then 8 else 0 := by
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  calc
    ∑ a : Fin 8, (rootVec2Z (simpleRootIdx i) a : ℚ) / 2 * ((coweight4Z j a : ℚ) / 4)
      = (∑ a : Fin 8, (rootVec2Z (simpleRootIdx i) a : ℚ) * (coweight4Z j a : ℚ)) / 8 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
    _ = (if i = j then 8 else 0) / 8 := by rw [hQ]
    _ = if i = j then 1 else 0 := by split_ifs <;> norm_num

/-- Every traceless `h ∈ Q^8` is uniquely reconstructed from its 7 simple-root pairings
as `h = ∑ i, ⟨α_i, h⟩ • ω_i^∨`. -/
theorem cartan_eq_sum_coweights (h : Fin 8 → ℚ) (hh : ∑ a : Fin 8, h a = 0) :
    h = ∑ i : Fin 7, innerQ (simpleRoot i) h • coweight i := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hZ : ∀ a b : Fin 8,
      sum7Z (fun i => rootVec2Z (simpleRootIdx i) b * coweight4Z i a) =
        (if a = b then 8 else 0) - 1 := by decide +kernel
  calc
    h a = (8 * h a - ∑ b : Fin 8, h b) / 8 := by rw [hh, sub_zero]; ring
    _ = (∑ b : Fin 8, ((if a = b then (8 : ℚ) else 0) - 1) * h b) / 8 := by
        simp [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ b : Fin 8, (∑ i : Fin 7,
          (rootVec2Z (simpleRootIdx i) b : ℚ) * (coweight4Z i a : ℚ)) * h b) / 8 := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : (∑ i : Fin 7, rootVec2Z (simpleRootIdx i) b * coweight4Z i a) =
            (if a = b then 8 else 0) - 1 := by rw [finset_sum7Z]; exact hZ a b
        have hQ : (∑ i : Fin 7, (rootVec2Z (simpleRootIdx i) b : ℚ) * (coweight4Z i a : ℚ)) =
            (if a = b then (8 : ℚ) else 0) - 1 := by
          split_ifs at h1 ⊢ <;> exact_mod_cast h1
        rw [hQ]
    _ = ∑ i : Fin 7, innerQ (simpleRoot i) h * coweight i a := by
        simp_rw [Finset.sum_mul, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold innerQ simpleRoot rootVec coweight
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring

/-- Integer expansion coefficients of any E7 root in the 7 simple roots. -/
def rootSimpleCoeff (r : E7RootIdx) (i : Fin 7) : ℤ :=
  sum8Z (fun a => rootVec2Z r a * coweight4Z i a) / 8

theorem root_eq_sum_simpleRoots (r : E7RootIdx) :
    rootVec r = ∑ i : Fin 7, (rootSimpleCoeff r i : ℚ) • simpleRoot i := by
  have hdiv : ∀ r : E7RootIdx, ∀ i : Fin 7,
      8 ∣ sum8Z (fun a => rootVec2Z r a * coweight4Z i a) := by
    intro r i
    cases r with
    | g0 a b hab =>
      have h : ∀ (a b : Fin 8) (hab : a ≠ b) (i : Fin 7),
          8 ∣ sum8Z (fun k => rootVec2Z (.g0 a b hab) k * coweight4Z i k) := by
        decide +kernel
      exact h a b hab i
    | g1 q =>
      have h : ∀ q : Fin 70, ∀ i : Fin 7,
          8 ∣ sum8Z (fun k => rootVec2Z (.g1 q) k * coweight4Z i k) := by decide +kernel
      exact h q i
  have hpair (i : Fin 7) : innerQ (rootVec r) (coweight i) = (rootSimpleCoeff r i : ℚ) := by
    unfold innerQ rootVec coweight rootSimpleCoeff
    obtain ⟨m, hm⟩ := hdiv r i
    have hm' : (∑ a : Fin 8, rootVec2Z r a * coweight4Z i a) = 8 * m := by
      rw [finset_sum8Z]; exact hm
    have hQ : (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (coweight4Z i a : ℚ)) = 8 * (m : ℚ) := by
      exact_mod_cast hm'
    rw [hm, Int.mul_ediv_cancel_left m (by decide : (8 : ℤ) ≠ 0)]
    calc
      ∑ a : Fin 8, (rootVec2Z r a : ℚ) / 2 * ((coweight4Z i a : ℚ) / 4)
        = (∑ a : Fin 8, (rootVec2Z r a : ℚ) * (coweight4Z i a : ℚ)) / 8 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = (m : ℚ) := by rw [hQ]; ring
  have hZ : ∀ a b : Fin 8,
      sum7Z (fun i => coweight4Z i b * rootVec2Z (simpleRootIdx i) a) =
        (if a = b then 8 else 0) - 1 := by decide +kernel
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpair]
  calc
    rootVec r a = (8 * rootVec r a - ∑ b : Fin 8, rootVec r b) / 8 := by
      rw [rootVec_sum_zero, sub_zero]; ring
    _ = (∑ b : Fin 8, ((if a = b then (8 : ℚ) else 0) - 1) * rootVec r b) / 8 := by
      simp [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ b : Fin 8, (∑ i : Fin 7,
          (coweight4Z i b : ℚ) * (rootVec2Z (simpleRootIdx i) a : ℚ)) * rootVec r b) / 8 := by
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (∑ i : Fin 7, coweight4Z i b * rootVec2Z (simpleRootIdx i) a) =
          (if a = b then 8 else 0) - 1 := by rw [finset_sum7Z]; exact hZ a b
      have hQ : (∑ i : Fin 7, (coweight4Z i b : ℚ) * (rootVec2Z (simpleRootIdx i) a : ℚ)) =
          (if a = b then (8 : ℚ) else 0) - 1 := by
        split_ifs at h1 ⊢ <;> exact_mod_cast h1
      rw [hQ]
    _ = ∑ i : Fin 7, innerQ (rootVec r) (coweight i) * simpleRoot i a := by
      simp_rw [Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold innerQ simpleRoot rootVec coweight
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring

/-- Every E7 root has either all simple-root coefficients `≥ 0` or all `≤ 0`. -/
theorem rootSimpleCoeff_same_sign (r : E7RootIdx) :
    (∀ i : Fin 7, 0 ≤ rootSimpleCoeff r i) ∨ (∀ i : Fin 7, rootSimpleCoeff r i ≤ 0) := by
  cases r with
  | g0 a b hab =>
    have h : ∀ (a b : Fin 8) (hab : a ≠ b),
        (∀ i : Fin 7, 0 ≤ rootSimpleCoeff (.g0 a b hab) i) ∨
        (∀ i : Fin 7, rootSimpleCoeff (.g0 a b hab) i ≤ 0) := by
      decide +kernel
    exact h a b hab
  | g1 q =>
    have h : ∀ q : Fin 70,
        (∀ i : Fin 7, 0 ≤ rootSimpleCoeff (.g1 q) i) ∨
        (∀ i : Fin 7, rootSimpleCoeff (.g1 q) i ≤ 0) := by decide +kernel
    exact h q

theorem rootVec_injective : Function.Injective rootVec := by
  intro r1 r2 h
  have hZ : rootVec2Z r1 = rootVec2Z r2 := by
    funext a
    have ha := congrFun h a
    simp only [rootVec] at ha
    have h2 : (rootVec2Z r1 a : ℚ) = (rootVec2Z r2 a : ℚ) := by linarith
    exact_mod_cast h2
  cases r1 with
  | g0 a1 b1 h1 =>
    cases r2 with
    | g0 a2 b2 h2 =>
      have ha1 := congrFun hZ a1
      have hb1 := congrFun hZ b1
      simp only [rootVec2Z, ite_true, h1, h1.symm, ite_false, sub_zero, zero_sub] at ha1 hb1
      have ea : a1 = a2 := by by_contra hne; simp [hne] at ha1; split_ifs at ha1; omega
      subst ea
      have eb : b1 = b2 := by by_contra hne; simp [hne, h1.symm] at hb1
      subst eb; rfl
    | g1 q2 =>
      have ha1 := congrFun hZ a1
      simp only [rootVec2Z, ite_true, h1, ite_false, sub_zero] at ha1
      cases hhd : hasDigit q2 a1 <;> rw [hhd] at ha1 <;> norm_num at ha1
  | g1 q1 =>
    cases r2 with
    | g0 a2 b2 h2 =>
      have ha2 := congrFun hZ a2
      simp only [rootVec2Z, ite_true, h2, ite_false, sub_zero] at ha2
      cases hhd : hasDigit q1 a2 <;> rw [hhd] at ha2 <;> norm_num at ha2
    | g1 q2 =>
      have hq : ∀ q1 q2 : Fin 70, (∀ a : Fin 8, hasDigit q1 a = hasDigit q2 a) → q1 = q2 := by
        decide +kernel
      congr 1
      apply hq
      intro a
      have ha := congrFun hZ a
      simp only [rootVec2Z] at ha
      cases h1 : hasDigit q1 a <;> cases h2 : hasDigit q2 a <;> simp [h1, h2] at ha ⊢

theorem rootVec_ne_zero (r : E7RootIdx) : rootVec r ≠ 0 := by
  intro h
  have hn := rootVec_norm_sq r
  rw [h] at hn
  simp [innerQ] at hn

theorem neg_rootVec_mem (r : E7RootIdx) : ∃ r' : E7RootIdx, rootVec r' = -rootVec r := by
  cases r with
  | g0 a b hab =>
    refine ⟨.g0 b a hab.symm, ?_⟩
    funext i
    simp [rootVec, rootVec2Z]; ring
  | g1 q =>
    refine ⟨.g1 q.rev, ?_⟩
    have hcomp : ∀ q : Fin 70, ∀ a : Fin 8, hasDigit q.rev a = !hasDigit q a := by decide +kernel
    funext i
    simp only [rootVec, rootVec2Z, Pi.neg_apply, hcomp]
    cases hasDigit q i <;> simp <;> ring

/-! ### Simple reflections and the finite Weyl group `W(E_7)` -/

def simpleReflect (i : Fin 7) (v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  v - innerQ v (simpleRoot i) • simpleRoot i

theorem simpleReflect_linear (i : Fin 7) :
    ∃ L : (Fin 8 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ), ∀ v, L v = simpleReflect i v := by
  refine ⟨{
    toFun := simpleReflect i
    map_add' := fun u v => by
      funext a
      simp only [simpleReflect, innerQ_add_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    map_smul' := fun c v => by
      funext a
      simp only [simpleReflect, innerQ_smul_left, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        RingHom.id_apply]
      ring
  }, fun _ => rfl⟩

theorem simpleReflect_sum_zero (i : Fin 7) (v : Fin 8 → ℚ) (hv : ∑ a, v a = 0) :
    ∑ a, simpleReflect i v a = 0 := by
  simp only [simpleReflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hv, simpleRoot, rootVec_sum_zero, mul_zero, sub_self]

theorem simpleReflect_involutive (i : Fin 7) (v : Fin 8 → ℚ) :
    simpleReflect i (simpleReflect i v) = v := by
  have hn : innerQ (simpleRoot i) (simpleRoot i) = 2 := rootVec_norm_sq _
  funext a
  simp only [simpleReflect, innerQ_sub_left, innerQ_smul_left, hn, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem simpleReflect_innerQ (i : Fin 7) (u v : Fin 8 → ℚ) :
    innerQ (simpleReflect i u) (simpleReflect i v) = innerQ u v := by
  have hn : innerQ (simpleRoot i) (simpleRoot i) = 2 := rootVec_norm_sq _
  simp only [simpleReflect, innerQ_sub_left, innerQ_sub_right, innerQ_smul_left, innerQ_smul_right,
    innerQ_comm (simpleRoot i), hn]
  ring

/-- O(1) reconstruction of an `E7RootIdx` from its `2`-scaled integer root vector. -/
private def quadRank (a b c d : ℕ) : Fin 70 :=
  Fin.ofNat 70 ((70 - Nat.choose (8 - a) 4) +
    (Nat.choose (7 - a) 3 - Nat.choose (8 - b) 3) +
    (Nat.choose (7 - b) 2 - Nat.choose (8 - c) 2) + (d - c - 1))

private def vec2ZToRoot (v : Fin 8 → ℤ) : E7RootIdx :=
  let pos2 := (List.finRange 8).filter fun a => v a == 2
  let neg2 := (List.finRange 8).filter fun a => v a == -2
  match pos2, neg2 with
  | [a], [b] => if h : a ≠ b then .g0 a b h else .g1 0
  | _, _ =>
    let ones := (List.finRange 8).filter fun a => v a == 1
    match ones with
    | [a, b, c, d] => .g1 (quadRank a.val b.val c.val d.val)
    | _ => .g1 0

private def reflectRootVec2Z (i : Fin 7) (r : E7RootIdx) (a : Fin 8) : ℤ :=
  let m := sum8Z (fun k => rootVec2Z r k * rootVec2Z (simpleRootIdx i) k) / 4
  rootVec2Z r a - m * rootVec2Z (simpleRootIdx i) a

private def reflectRootIdx (i : Fin 7) (r : E7RootIdx) : E7RootIdx :=
  vec2ZToRoot (reflectRootVec2Z i r)

theorem simpleReflect_root_mem (i : Fin 7) (r : E7RootIdx) :
    ∃ r' : E7RootIdx, simpleReflect i (rootVec r) = rootVec r' := by
  have hcheck_g0 : ∀ (i : Fin 7) (a b : Fin 8) (hab : a ≠ b),
      4 ∣ sum8Z (fun k => rootVec2Z (.g0 a b hab) k * rootVec2Z (simpleRootIdx i) k) ∧
      ∀ c : Fin 8, reflectRootVec2Z i (.g0 a b hab) c =
        rootVec2Z (reflectRootIdx i (.g0 a b hab)) c := by
    decide +kernel
  have hcheck_g1 : ∀ i : Fin 7, ∀ q : Fin 70,
      4 ∣ sum8Z (fun k => rootVec2Z (.g1 q) k * rootVec2Z (simpleRootIdx i) k) ∧
      ∀ c : Fin 8, reflectRootVec2Z i (.g1 q) c =
        rootVec2Z (reflectRootIdx i (.g1 q)) c := by decide +kernel
  have hboth : 4 ∣ sum8Z (fun k => rootVec2Z r k * rootVec2Z (simpleRootIdx i) k) ∧
      ∀ c : Fin 8, reflectRootVec2Z i r c = rootVec2Z (reflectRootIdx i r) c := by
    cases r with
    | g0 a b hab => exact hcheck_g0 i a b hab
    | g1 q => exact hcheck_g1 i q
  obtain ⟨⟨m, hm⟩, heq⟩ := hboth
  refine ⟨reflectRootIdx i r, ?_⟩
  have hm' : (∑ k : Fin 8, rootVec2Z r k * rootVec2Z (simpleRootIdx i) k) = 4 * m := by
    rw [finset_sum8Z]; exact hm
  have hmQ : (∑ k : Fin 8, (rootVec2Z r k : ℚ) * (rootVec2Z (simpleRootIdx i) k : ℚ)) = 4 * (m : ℚ) := by
    exact_mod_cast hm'
  funext c
  have hc := heq c
  simp only [reflectRootVec2Z, hm, Int.mul_ediv_cancel_left m (by decide : (4 : ℤ) ≠ 0)] at hc
  have hcQ : (rootVec2Z r c : ℚ) - (m : ℚ) * (rootVec2Z (simpleRootIdx i) c : ℚ) =
      (rootVec2Z (reflectRootIdx i r) c : ℚ) := by exact_mod_cast hc
  simp only [simpleReflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simpleRoot, rootVec, innerQ]
  have hinner : (∑ k : Fin 8, (rootVec2Z r k : ℚ) / 2 * ((rootVec2Z (simpleRootIdx i) k : ℚ) / 2)) =
      (m : ℚ) := by
    calc
      ∑ k : Fin 8, (rootVec2Z r k : ℚ) / 2 * ((rootVec2Z (simpleRootIdx i) k : ℚ) / 2)
        = (∑ k : Fin 8, (rootVec2Z r k : ℚ) * (rootVec2Z (simpleRootIdx i) k : ℚ)) / 4 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (4 * (m : ℚ)) / 4 := by rw [hmQ]
      _ = (m : ℚ) := by ring
  rw [hinner]
  linarith

/-- An element of `W(E_7)` as a word in the 7 simple reflections, acting on `Fin 8 → ℚ`. -/
def weylAct (w : List (Fin 7)) (v : Fin 8 → ℚ) : Fin 8 → ℚ :=
  w.foldr simpleReflect v

theorem weylAct_nil (v : Fin 8 → ℚ) : weylAct [] v = v := rfl

theorem weylAct_cons (i : Fin 7) (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct (i :: w) v = simpleReflect i (weylAct w v) := rfl

theorem weylAct_append (w1 w2 : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct (w1 ++ w2) v = weylAct w1 (weylAct w2 v) := by
  induction w1 with
  | nil => rfl
  | cons i w1 ih => simp [weylAct_cons, ih]

theorem weylAct_reverse_left (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct w.reverse (weylAct w v) = v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, weylAct_append, weylAct_cons, weylAct_cons, weylAct_nil,
      simpleReflect_involutive, ih]

theorem weylAct_reverse_right (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct w (weylAct w.reverse v) = v := by
  simpa using weylAct_reverse_left w.reverse v

theorem weylAct_sum_zero (w : List (Fin 7)) (v : Fin 8 → ℚ) (hv : ∑ a, v a = 0) :
    ∑ a, weylAct w v a = 0 := by
  induction w with
  | nil => exact hv
  | cons i w ih => exact simpleReflect_sum_zero i _ ih

theorem weylAct_innerQ (w : List (Fin 7)) (u v : Fin 8 → ℚ) :
    innerQ (weylAct w u) (weylAct w v) = innerQ u v := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [weylAct_cons, weylAct_cons, simpleReflect_innerQ, ih]

theorem weylAct_innerQ_adj (w : List (Fin 7)) (u v : Fin 8 → ℚ) :
    innerQ u (weylAct w v) = innerQ (weylAct w.reverse u) v := by
  rw [← weylAct_innerQ w.reverse, weylAct_reverse_left]

theorem weylAct_add (w : List (Fin 7)) (u v : Fin 8 → ℚ) :
    weylAct w (u + v) = weylAct w u + weylAct w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨L, hL⟩ := simpleReflect_linear i
    rw [weylAct_cons, weylAct_cons, weylAct_cons, ih, ← hL, ← hL, ← hL, map_add]

theorem weylAct_neg (w : List (Fin 7)) (v : Fin 8 → ℚ) :
    weylAct w (-v) = -weylAct w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨L, hL⟩ := simpleReflect_linear i
    rw [weylAct_cons, weylAct_cons, ih, ← hL, ← hL, map_neg]

theorem weylAct_root_mem (w : List (Fin 7)) (r : E7RootIdx) :
    ∃ r' : E7RootIdx, weylAct w (rootVec r) = rootVec r' := by
  induction w with
  | nil => exact ⟨r, rfl⟩
  | cons i w ih =>
    obtain ⟨r1, hr1⟩ := ih
    rw [weylAct_cons, hr1]
    exact simpleReflect_root_mem i r1

/-- Permutation induced by `weylAct w` on the 126 roots `E7RootIdx`. -/
def weylRootPerm (w : List (Fin 7)) (r : E7RootIdx) : E7RootIdx :=
  (weylAct_root_mem w r).choose

theorem rootVec_weylRootPerm (w : List (Fin 7)) (r : E7RootIdx) :
    rootVec (weylRootPerm w r) = weylAct w (rootVec r) :=
  (weylAct_root_mem w r).choose_spec.symm

/-- `W(E_7)` has finitely many distinct actions on traceless `Fin 8 → ℚ`, because
each action is uniquely determined by its permutation of the 7 simple roots inside the
finite 126-element set `E7RootIdx`. -/
theorem weyl_orbit_finite (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0) :
    Set.Finite {v : Fin 8 → ℚ | ∃ w : List (Fin 7), weylAct w h = v} := by
  let φ : (Fin 7 → E7RootIdx) → (Fin 8 → ℚ) :=
    fun f => ∑ i : Fin 7, innerQ (rootVec (f i)) h • coweight i
  have hsub : {v : Fin 8 → ℚ | ∃ w : List (Fin 7), weylAct w h = v} ⊆ Set.range φ := by
    rintro v ⟨w, rfl⟩
    refine ⟨fun i => weylRootPerm w.reverse (simpleRootIdx i), ?_⟩
    rw [cartan_eq_sum_coweights (weylAct w h) (weylAct_sum_zero w h hh)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [rootVec_weylRootPerm, ← weylAct_innerQ_adj]
    rfl
  exact (Set.finite_range φ).subset hsub

/-- Weyl vector `ρ = ∑ i, ω_i^∨`, satisfying `⟨α_i, ρ⟩ = 1` for all `i : Fin 7`. -/
def weylRho : Fin 8 → ℚ := ∑ i : Fin 7, coweight i

theorem innerQ_simpleRoot_weylRho (i : Fin 7) : innerQ (simpleRoot i) weylRho = 1 := by
  have hlin (s : Finset (Fin 7)) :
      innerQ (simpleRoot i) (∑ j ∈ s, coweight j) =
        ∑ j ∈ s, innerQ (simpleRoot i) (coweight j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [innerQ]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, innerQ_add_right, ih]
  rw [weylRho, hlin]
  simp [innerQ_simpleRoot_coweight]

/-- Every `h ∈ t` can be conjugated by `w ∈ W(E_7)` into the E7-dominant chamber
`∀ i : Fin 7, ⟨α_i, w(h)⟩ ≥ 0`. -/
theorem exists_weyl_dominant (h : Fin 8 → ℚ) (hh : ∑ a, h a = 0) :
    ∃ w : List (Fin 7), ∀ i : Fin 7, 0 ≤ innerQ (simpleRoot i) (weylAct w h) := by
  let Orb : Set (Fin 8 → ℚ) := {v | ∃ w : List (Fin 7), weylAct w h = v}
  have hfin : Orb.Finite := weyl_orbit_finite h hh
  have hne : (hfin.toFinset).Nonempty := ⟨h, hfin.mem_toFinset.mpr ⟨[], rfl⟩⟩
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image hfin.toFinset (fun u => innerQ u weylRho) hne
  obtain ⟨w, rfl⟩ := hfin.mem_toFinset.mp hv_mem
  refine ⟨w, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem' : weylAct (i :: w) h ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨i :: w, rfl⟩
  have hle := hv_max (weylAct (i :: w) h) hmem'
  rw [weylAct_cons, simpleReflect, innerQ_sub_left, innerQ_smul_left, innerQ_comm _ weylRho,
    innerQ_comm (weylAct w h), innerQ_simpleRoot_weylRho, mul_one] at hle
  linarith

/-! ## Section 6: Diagonalizability transfer `sl8_diag_of_dWedge2_diag` -/

theorem wedge2Vec_add_left (x1 x2 y : Fin 8 → ℂ) :
    wedge2Vec (x1 + x2) y = wedge2Vec x1 y + wedge2Vec x2 y := by
  funext p; simp only [wedge2Vec, Pi.add_apply]; ring

theorem wedge2Vec_add_right (x y1 y2 : Fin 8 → ℂ) :
    wedge2Vec x (y1 + y2) = wedge2Vec x y1 + wedge2Vec x y2 := by
  funext p; simp only [wedge2Vec, Pi.add_apply]; ring

theorem wedge2Vec_sub_right (x y1 y2 : Fin 8 → ℂ) :
    wedge2Vec x (y1 - y2) = wedge2Vec x y1 - wedge2Vec x y2 := by
  funext p; simp only [wedge2Vec, Pi.sub_apply]; ring

theorem wedge2Vec_smul_left (c : ℂ) (x y : Fin 8 → ℂ) :
    wedge2Vec (c • x) y = c • wedge2Vec x y := by
  funext p; simp only [wedge2Vec, Pi.smul_apply, smul_eq_mul]; ring

theorem wedge2Vec_smul_right (c : ℂ) (x y : Fin 8 → ℂ) :
    wedge2Vec x (c • y) = c • wedge2Vec x y := by
  funext p; simp only [wedge2Vec, Pi.smul_apply, smul_eq_mul]; ring

theorem wedge2Vec_self (x : Fin 8 → ℂ) : wedge2Vec x x = 0 := by
  funext p; simp only [wedge2Vec, Pi.zero_apply]; ring

theorem wedge2Vec_swap (x y : Fin 8 → ℂ) : wedge2Vec y x = -wedge2Vec x y := by
  funext p; simp only [wedge2Vec, Pi.neg_apply]; ring

theorem wedge2Vec_ne_zero_of_not_mem_span {x y : Fin 8 → ℂ} (hx : x ≠ 0)
    (hy : ∀ c : ℂ, y ≠ c • x) : wedge2Vec x y ≠ 0 := by
  intro h0
  have hex : ∃ a : Fin 8, x a ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨a, ha⟩ := hex
  apply hy (y a / x a)
  funext b
  simp only [Pi.smul_apply, smul_eq_mul]
  have hab : x a * y b - x b * y a = 0 := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hexp : ∀ a b : Fin 8, a < b → ∃ p : Fin 28, lo p = a ∧ hi p = b := by decide +kernel
      obtain ⟨p, h1, h2⟩ := hexp a b hlt
      have hp := congrFun h0 p
      simpa [wedge2Vec, h1, h2] using hp
    · ring
    · have hexp : ∀ a b : Fin 8, a < b → ∃ p : Fin 28, lo p = a ∧ hi p = b := by decide +kernel
      obtain ⟨p, h1, h2⟩ := hexp b a hgt
      have hp := congrFun h0 p
      simp only [wedge2Vec, h1, h2, Pi.zero_apply] at hp
      linear_combination -hp
  field_simp [ha]
  linear_combination hab

/-- Over `ℂ`, an endomorphism of a finite-dimensional space is diagonalizable (eigenspaces span `⊤`)
if and only if it has no height-2 generalized eigenvectors (`ker((f - λ)^2) = ker(f - λ)`). -/
theorem iSup_eigenspace_eq_top_of_ker_sq_eq_ker {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V)
    (h : ∀ μ : ℂ, ∀ v : V, ((f - μ • (1 : Module.End ℂ V)) ^ 2) v = 0 →
      (f - μ • (1 : Module.End ℂ V)) v = 0) :
    ⨆ μ : ℂ, f.eigenspace μ = ⊤ := by
  rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
  apply le_antisymm
  · exact iSup_mono fun μ => Module.End.eigenspace_le_maxGenEigenspace (f := f)
  · refine iSup_le fun μ => ?_
    refine le_trans ?_ (le_iSup f.eigenspace μ)
    intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    have hred : ∀ n : ℕ, ((f - μ • (1 : Module.End ℂ V)) ^ n) v = 0 →
        (f - μ • (1 : Module.End ℂ V)) v = 0 := by
      intro n
      induction n with
      | zero =>
        intro h0
        simp only [pow_zero, one_apply_eq_self] at h0
        rw [h0, map_zero]
      | succ n ih =>
        cases n with
        | zero => simp
        | succ m =>
          intro hmn
          apply ih
          have h2 : ((f - μ • (1 : Module.End ℂ V)) ^ 2)
              (((f - μ • (1 : Module.End ℂ V)) ^ m) v) = 0 := by
            rw [← mul_apply_eq_comp, ← pow_add, show 2 + m = m + 1 + 1 by omega]
            exact hmn
          have h1 := h μ _ h2
          rw [← mul_apply_eq_comp, ← pow_succ'] at h1
          exact h1
    rw [Module.End.mem_eigenspace_iff]
    have h0 := hred k (by simpa [Algebra.algebraMap_eq_smul_one] using hk)
    simpa [LinearMap.sub_apply, sub_eq_zero] using h0

theorem ker_sq_eq_ker_of_iSup_eigenspace_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (htop : ⨆ μ : ℂ, f.eigenspace μ = ⊤) :
    ∀ μ : ℂ, ∀ v : V, ((f - μ • (1 : Module.End ℂ V)) ^ 2) v = 0 →
      (f - μ • (1 : Module.End ℂ V)) v = 0 := by
  intro μ v hv
  have hmem : v ∈ ⨆ lam : ℂ, f.eigenspace lam := htop ▸ Submodule.mem_top
  obtain ⟨m, hm, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  have happ (k : ℕ) (lam : ℂ) (x : V) (hx : x ∈ f.eigenspace lam) :
      ((f - μ • (1 : Module.End ℂ V)) ^ k) x = (lam - μ) ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
        Module.End.mem_eigenspace_iff.mp hx, LinearMap.smul_apply, one_apply_eq_self,
        ← sub_smul, smul_smul, pow_succ]
  have hsum_k (k : ℕ) :
      ((f - μ • (1 : Module.End ℂ V)) ^ k) (m.sum fun _ x => x) =
        m.sum fun lam x => (lam - μ) ^ k • x := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun lam _ => happ k lam (m lam) (hm lam)
  rw [hsum_k 2] at hv
  have hsum1 := hsum_k 1
  rw [pow_one] at hsum1
  rw [hsum1]
  have hind := f.eigenspaces_iSupIndep
  have hcomp : ∀ lam : ℂ, (lam - μ) ^ 2 • m lam = 0 := by
    intro lam
    have hsum_all : (lam - μ) ^ 2 • m lam +
        ∑ l ∈ m.support.erase lam, (l - μ) ^ 2 • m l = 0 := by
      by_cases hmem_s : lam ∈ m.support
      · rw [← hv, Finsupp.sum]
        exact Finset.add_sum_erase m.support (fun l => (l - μ) ^ 2 • m l) hmem_s
      · rw [Finsupp.notMem_support_iff.mp hmem_s, smul_zero, zero_add,
          Finset.erase_eq_of_notMem hmem_s, ← hv, Finsupp.sum]
    have hmem1 : (lam - μ) ^ 2 • m lam ∈ f.eigenspace lam :=
      Submodule.smul_mem _ _ (hm lam)
    have hmem2 : ∑ l ∈ m.support.erase lam, (l - μ) ^ 2 • m l ∈
        ⨆ l ∈ ({lam}ᶜ : Set ℂ), f.eigenspace l := by
      refine Submodule.sum_mem _ fun l hl => ?_
      have hne : l ≠ lam := Finset.ne_of_mem_erase hl
      exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hne (Submodule.smul_mem _ _ (hm l)))
    have hdisj : Disjoint (f.eigenspace lam) (⨆ l ∈ ({lam}ᶜ : Set ℂ), f.eigenspace l) :=
      hind.disjoint_biSup (show lam ∉ ({lam}ᶜ : Set ℂ) by simp)
    have hneg : (lam - μ) ^ 2 • m lam = -(∑ l ∈ m.support.erase lam, (l - μ) ^ 2 • m l) :=
      eq_neg_of_add_eq_zero_left hsum_all
    have hboth : (lam - μ) ^ 2 • m lam ∈ f.eigenspace lam ⊓ ⨆ l ∈ ({lam}ᶜ : Set ℂ), f.eigenspace l :=
      ⟨hmem1, hneg ▸ Submodule.neg_mem _ hmem2⟩
    rw [hdisj.eq_bot] at hboth
    exact hboth
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun lam _ => ?_
  have h2 := hcomp lam
  rcases smul_eq_zero.mp h2 with hsq | hm0
  · rw [pow_one, sq_eq_zero_iff.mp hsq, zero_smul]
  · rw [hm0, smul_zero]

/-- **Jordan-block contradiction**: if `dWedge2 H` is diagonalizable over `ℂ`, then `H`
itself has no height-2 generalized eigenvectors and is therefore diagonalizable over `ℂ`. -/
theorem sl8_eigenspaces_span_top_of_dWedge2_diag (H : Mat8 ℂ)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤) :
    ⨆ μ : ℂ, Module.End.eigenspace H.mulVecLin μ = ⊤ := by
  have hd_ker := ker_sq_eq_ker_of_iSup_eigenspace_eq_top (dWedge2 H).mulVecLin hdiag
  apply iSup_eigenspace_eq_top_of_ker_sq_eq_ker H.mulVecLin
  intro lam w hw
  by_contra hv_ne
  set v : Fin 8 → ℂ := (H.mulVecLin - lam • (1 : Module.End ℂ (Fin 8 → ℂ))) w
  have hHv : H *ᵥ v = lam • v := by
    have h0 : (H.mulVecLin - lam • (1 : Module.End ℂ (Fin 8 → ℂ))) v = 0 := by
      simpa [sq, v] using hw
    simpa [LinearMap.sub_apply, sub_eq_zero] using h0
  have hHw : H *ᵥ w = lam • w + v := by
    have : H *ᵥ w - lam • w = v := rfl
    exact eq_add_of_sub_eq' this
  let W : Submodule ℂ (Fin 8 → ℂ) := Submodule.span ℂ {v, w}
  have hvW : v ∈ W := Submodule.subset_span (Set.mem_insert v {w})
  have hwW : w ∈ W := Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton w))
  have hW_inv : ∀ x ∈ W, H.mulVecLin x ∈ W := by
    intro x hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun y1 y2 _ _ h1 h2 => by rw [map_add]; exact W.add_mem h1 h2)
      (fun c y _ hy => by rw [map_smul]; exact W.smul_mem c hy) hx
    rcases hy with hy1 | hy2
    · rw [hy1]; change H *ᵥ v ∈ W; rw [hHv]; exact W.smul_mem lam hvW
    · rw [Set.mem_singleton_iff.mp hy2]; change H *ᵥ w ∈ W; rw [hHw]
      exact W.add_mem (W.smul_mem lam hwW) hvW
  have hW_finrank : Module.finrank ℂ W ≤ 2 := by
    classical
    have hcard : ({v, w} : Set (Fin 8 → ℂ)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    exact (finrank_span_le_card ({v, w} : Set (Fin 8 → ℂ))).trans hcard
  have hQ_nontriv : Nontrivial ((Fin 8 → ℂ) ⧸ W) := by
    rw [← Module.finrank_pos_iff (R := ℂ)]
    have hadd := Submodule.finrank_quotient_add_finrank W
    have h8 : Module.finrank ℂ (Fin 8 → ℂ) = 8 := Module.finrank_fin_fun ℂ
    omega
  let Hbar : Module.End ℂ ((Fin 8 → ℂ) ⧸ W) :=
    Submodule.mapQ W W H.mulVecLin (fun x hx => hW_inv x hx)
  obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue Hbar
  obtain ⟨ubar, hubar_eig⟩ := hmu.exists_hasEigenvector
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W ubar
  have hu_notW : u ∉ W := fun huW => hubar_eig.2 ((Submodule.Quotient.mk_eq_zero W).mpr huW)
  have hHu_sub : H *ᵥ u - mu • u ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero W]
    have h1 : Hbar (Submodule.Quotient.mk u) = mu • Submodule.Quotient.mk u :=
      Module.End.mem_eigenspace_iff.mp hubar_eig.1
    change Submodule.Quotient.mk (H *ᵥ u - mu • u) = 0
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero]
    exact h1
  have hmem_span2 {z : Fin 8 → ℂ} (hz : z ∈ W) : ∃ a b : ℂ, z = a • v + b • w := by
    rw [Submodule.mem_span_pair] at hz
    obtain ⟨a, b, hab⟩ := hz
    exact ⟨a, b, hab.symm⟩
  obtain ⟨a, b, hHu_eq⟩ := hmem_span2 hHu_sub
  have hHu : H *ᵥ u = mu • u + a • v + b • w := by
    calc
      H *ᵥ u = mu • u + (H *ᵥ u - mu • u) := by abel
      _ = mu • u + (a • v + b • w) := by rw [hHu_eq]
      _ = mu • u + a • v + b • w := by abel
  have hT (c : ℂ) (x y : Fin 8 → ℂ) :
      ((dWedge2 H).mulVecLin - c • (1 : Module.End ℂ (Fin 28 → ℂ))) (wedge2Vec x y) =
        wedge2Vec (H *ᵥ x) y + wedge2Vec x (H *ᵥ y) - c • wedge2Vec x y := by
    simp [LinearMap.sub_apply, dWedge2_mulVec_wedge2Vec]
  by_cases hml : mu = lam
  · subst hml
    have hTvw : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
        (wedge2Vec v w) = 0 := by
      rw [hT, hHv, hHw, wedge2Vec_smul_left, wedge2Vec_add_right, wedge2Vec_smul_right,
        wedge2Vec_self, add_zero, ← add_smul, two_mul, sub_self]
    have hvw_ne : wedge2Vec v w ≠ 0 := by
      apply wedge2Vec_ne_zero_of_not_mem_span hv_ne
      intro c hc
      have : H *ᵥ w = mu • w := by rw [hc, Matrix.mulVec_smul, hHv, smul_comm]
      rw [hHw] at this
      exact hv_ne (by linear_combination this)
    by_cases hb0 : b = 0
    · have hTvu : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
          (wedge2Vec v u) = 0 := by
        rw [hT, hHv, hHu, hb0, zero_smul, add_zero, wedge2Vec_smul_left, wedge2Vec_add_right,
          wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_self, smul_zero, add_zero,
          ← add_smul, two_mul, sub_self]
      have hTwu : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
          (wedge2Vec w u) = wedge2Vec v (u - a • w) := by
        rw [hT, hHw, hHu, hb0, zero_smul, add_zero, wedge2Vec_add_left, wedge2Vec_smul_left,
          wedge2Vec_add_right, wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_sub_right,
          wedge2Vec_smul_right, wedge2Vec_swap v w, smul_neg]
        ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hsq0 : (((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ))) ^ 2)
          (wedge2Vec w u) = 0 := by
        rw [sq, mul_apply_eq_comp, hTwu, wedge2Vec_sub_right, wedge2Vec_smul_right,
          map_sub, map_smul, hTvu, hTvw, smul_zero, sub_self]
      have h10 := hd_ker (2 * mu) (wedge2Vec w u) hsq0
      rw [hTwu] at h10
      apply wedge2Vec_ne_zero_of_not_mem_span hv_ne (y := u - a • w)
      · intro c hc
        apply hu_notW
        have : u = c • v + a • w := by linear_combination hc
        rw [this]
        exact W.add_mem (W.smul_mem c hvW) (W.smul_mem a hwW)
      · exact h10
    · have hTvu : ((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
          (wedge2Vec v u) = b • wedge2Vec v w := by
        rw [hT, hHv, hHu, wedge2Vec_smul_left, wedge2Vec_add_right, wedge2Vec_add_right,
          wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_smul_right, wedge2Vec_self,
          smul_zero, add_zero]
        ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsq0 : (((dWedge2 H).mulVecLin - (2 * mu) • (1 : Module.End ℂ (Fin 28 → ℂ))) ^ 2)
          (wedge2Vec v u) = 0 := by
        rw [sq, mul_apply_eq_comp, hTvu, map_smul, hTvw, smul_zero]
      have h10 := hd_ker (2 * mu) (wedge2Vec v u) hsq0
      rw [hTvu] at h10
      exact (smul_eq_zero.mp h10).elim hb0 hvw_ne
  · have hdiff : lam - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm hml)
    let c1 : ℂ := (a * (lam - mu) - b) / (lam - mu) ^ 2
    let c2 : ℂ := b / (lam - mu)
    let u' : Fin 8 → ℂ := u - (c1 • v + c2 • w)
    have hHu' : H *ᵥ u' = mu • u' := by
      simp only [u', Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hHu, hHv, hHw]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c1, c2]
      field_simp [hdiff]
      ring
    have hTvu' : ((dWedge2 H).mulVecLin - (lam + mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
        (wedge2Vec v u') = 0 := by
      rw [hT, hHv, hHu', wedge2Vec_smul_left, wedge2Vec_smul_right, ← add_smul, sub_self]
    have hTwu' : ((dWedge2 H).mulVecLin - (lam + mu) • (1 : Module.End ℂ (Fin 28 → ℂ)))
        (wedge2Vec w u') = wedge2Vec v u' := by
      rw [hT, hHw, hHu', wedge2Vec_add_left, wedge2Vec_smul_left, wedge2Vec_smul_right]
      ext p; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq0 : (((dWedge2 H).mulVecLin - (lam + mu) • (1 : Module.End ℂ (Fin 28 → ℂ))) ^ 2)
        (wedge2Vec w u') = 0 := by
      rw [sq, mul_apply_eq_comp, hTwu', hTvu']
    have h10 := hd_ker (lam + mu) (wedge2Vec w u') hsq0
    rw [hTwu'] at h10
    apply wedge2Vec_ne_zero_of_not_mem_span hv_ne (y := u')
    · intro c hc
      apply hu_notW
      have : u = (c + c1) • v + c2 • w := by
        calc
          u = u' + (c1 • v + c2 • w) := by simp [u']
          _ = c • v + (c1 • v + c2 • w) := by rw [hc]
          _ = (c + c1) • v + c2 • w := by rw [add_smul]; abel
      rw [this]
      exact W.add_mem (W.smul_mem _ hvW) (W.smul_mem _ hwW)
    · exact h10

/-- Extract an `SL_8(C)`-conjugating matrix from a spanning set of eigenvectors. -/
theorem sl8_diag_of_dWedge2_diag (H : Mat8 ℂ) (hHtr : H.trace = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤) :
    ∃ (g : Mat8 ℂ) (d : Fin 8 → ℂ),
      g.det = 1 ∧ (∑ a, d a = 0) ∧ g * H * g⁻¹ = diagonal d := by
  have htop := sl8_eigenspaces_span_top_of_dWedge2_diag H hdiag
  let S : Set (Fin 8 → ℂ) := ⋃ μ : ℂ, (Module.End.eigenspace H.mulVecLin μ : Set (Fin 8 → ℂ))
  have hSspan : Submodule.span ℂ S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa [Submodule.span_coe_eq_restrictScalars] using htop
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent ℂ S
  have hBtop : Submodule.span ℂ B = ⊤ := by rw [hBspan, hSspan]
  let b : Module.Basis B ℂ (Fin 8 → ℂ) :=
    Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact le_of_eq hBtop.symm)
  have hBfin : Finite B := Module.Finite.finite_basis b
  let _ : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = 8 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun ℂ] at h1
    exact h1.symm
  let e : Fin 8 ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let v : Fin 8 → (Fin 8 → ℂ) := fun j => (e j).1
  have hv_eig : ∀ j : Fin 8, ∃ μ : ℂ, H *ᵥ v j = μ • v j := by
    intro j
    have hmem : v j ∈ S := hBS (e j).2
    rw [Set.mem_iUnion] at hmem
    obtain ⟨μ, hμ⟩ := hmem
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp hμ⟩
  choose d hd using hv_eig
  let P : Mat8 ℂ := Matrix.of fun i j => v j i
  have hP_li : LinearIndependent ℂ P.col := by
    have hcol : P.col = fun j => b (e j) := by
      funext j i; simp [P, Matrix.col_apply, v, b]
    rw [hcol]
    exact b.linearIndependent.comp e e.injective
  have hP_unit : IsUnit P := (Matrix.linearIndependent_col_iff_isUnit (A := P)).mp hP_li
  have hP_det : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero
  let Q : Mat8 ℂ := P * diagonal (fun j => if j = 0 then P.det⁻¹ else 1)
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hprod : (∏ j : Fin 8, if j = 0 then P.det⁻¹ else (1 : ℂ)) = P.det⁻¹ := by
      rw [Finset.prod_eq_single 0]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [hprod, mul_inv_cancel₀ hP_det]
  have hHQ : H * Q = Q * diagonal d := by
    have hHP : H * P = P * diagonal d := by
      ext i j
      rw [Matrix.mul_diagonal]
      have := congrFun (hd j) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, mul_comm (d j)] using this
    calc
      H * Q = (H * P) * diagonal (fun j => if j = 0 then P.det⁻¹ else 1) := by
        simp only [Q, Matrix.mul_assoc]
      _ = P * diagonal d * diagonal (fun j => if j = 0 then P.det⁻¹ else 1) := by rw [hHP]
      _ = Q * diagonal d := by
        simp only [Q, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 2; ext j; ring
  let g : Mat8 ℂ := Q⁻¹
  have hg_det : g.det = 1 := by rw [Matrix.det_nonsing_inv, hQ_det, Ring.inverse_one]
  have hginv : g⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q (hQ_det ▸ isUnit_one)
  have hconj : g * H * g⁻¹ = diagonal d := by
    rw [hginv, Matrix.mul_assoc, hHQ, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul Q (hQ_det ▸ isUnit_one), Matrix.one_mul]
  have hd_sum : ∑ a, d a = 0 := by
    have htr := congrArg Matrix.trace hconj
    rw [Matrix.trace_diagonal, Matrix.trace_mul_cycle, hginv,
      Matrix.mul_nonsing_inv Q (hQ_det ▸ isUnit_one), Matrix.one_mul, hHtr] at htr
    exact htr.symm
  exact ⟨g, d, hg_det, hd_sum, hconj⟩

/-- Signed permutation matrix in `SL_8(C)` sorting rational diagonal entries in descending order. -/
theorem sl8_diag_descending_rat (H : Mat8 ℂ) (hHtr : H.trace = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (dWedge2 H).mulVecLin μ = ⊤)
    (hrat : ∀ μ : ℂ, Module.End.HasEigenvalue (dWedge2 H).mulVecLin μ → ∃ k : ℤ, μ = (k : ℂ)) :
    ∃ (g : Mat8 ℂ) (h : Fin 8 → ℚ),
      g.det = 1 ∧ (∑ a, h a = 0) ∧ (∀ a b : Fin 8, a ≤ b → h b ≤ h a) ∧
      g * H * g⁻¹ = diagonal (fun a => (h a : ℂ)) := by
  obtain ⟨g0, d, hg0_det, hd_sum, hconj0⟩ := sl8_diag_of_dWedge2_diag H hHtr hdiag
  have hpair_int (a b : Fin 8) (hab : a < b) : ∃ k : ℤ, d a + d b = (k : ℂ) := by
    have hexp : ∀ a b : Fin 8, a < b → ∃ p : Fin 28, lo p = a ∧ hi p = b := by decide +kernel
    obtain ⟨p, h1, h2⟩ := hexp a b hab
    let v0 : Fin 28 → ℂ := Pi.single p 1
    let v : Fin 28 → ℂ := wedge2 g0⁻¹ *ᵥ v0
    have hv_ne : v ≠ 0 := by
      intro hz
      have hw : wedge2 g0 * wedge2 g0⁻¹ = 1 := by
        rw [← wedge2_mul, Matrix.mul_nonsing_inv g0 (hg0_det ▸ isUnit_one), wedge2_one]
      have h1' : v0 = 0 := by
        calc
          v0 = (1 : Matrix (Fin 28) (Fin 28) ℂ) *ᵥ v0 := (Matrix.one_mulVec v0).symm
          _ = wedge2 g0 *ᵥ (wedge2 g0⁻¹ *ᵥ v0) := by rw [← hw, Matrix.mulVec_mulVec]
          _ = 0 := by change wedge2 g0 *ᵥ v = 0; rw [hz, Matrix.mulVec_zero]
      have := congrFun h1' p
      simp [v0] at this
    have heig : (dWedge2 H).mulVecLin v = (d a + d b) • v := by
      have hdw := dWedge2_conj g0 hg0_det H
      rw [hconj0, dWedge2_diagonal] at hdw
      have hdw' : dWedge2 H * wedge2 g0⁻¹ = wedge2 g0⁻¹ * diagonal (fun q => d (lo q) + d (hi q)) := by
        have hw : wedge2 g0⁻¹ * wedge2 g0 = 1 := by
          rw [← wedge2_mul, Matrix.nonsing_inv_mul g0 (hg0_det ▸ isUnit_one), wedge2_one]
        calc
          dWedge2 H * wedge2 g0⁻¹ = (wedge2 g0⁻¹ * wedge2 g0) * (dWedge2 H * wedge2 g0⁻¹) := by
            rw [hw, Matrix.one_mul]
          _ = wedge2 g0⁻¹ * (wedge2 g0 * dWedge2 H * wedge2 g0⁻¹) := by simp only [Matrix.mul_assoc]
          _ = wedge2 g0⁻¹ * diagonal (fun q => d (lo q) + d (hi q)) := by rw [hdw]
      have hv0 : (diagonal fun q => d (lo q) + d (hi q)) *ᵥ v0 = (d a + d b) • v0 := by
        funext i
        rw [Matrix.mulVec_diagonal]
        simp only [v0, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = p
        · subst hi; simp [h1, h2]
        · simp [hi]
      change dWedge2 H *ᵥ (wedge2 g0⁻¹ *ᵥ v0) = (d a + d b) • (wedge2 g0⁻¹ *ᵥ v0)
      rw [Matrix.mulVec_mulVec, hdw', ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_smul]
    have hhas : Module.End.HasEigenvalue (dWedge2 H).mulVecLin (d a + d b) :=
      Module.End.hasEigenvalue_iff.mpr (by
        intro hbot
        have hmem : v ∈ Module.End.eigenspace (dWedge2 H).mulVecLin (d a + d b) :=
          Module.End.mem_eigenspace_iff.mpr heig
        rw [hbot] at hmem
        exact hv_ne hmem)
    exact hrat _ hhas
  have hd_rat : ∀ a : Fin 8, ∃ q : ℚ, d a = (q : ℂ) := by
    intro a
    have hpair (x y : Fin 8) (hxy : x ≠ y) : ∃ k : ℤ, d x + d y = (k : ℂ) := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact hpair_int x y hlt
      · obtain ⟨k, hk⟩ := hpair_int y x hgt
        exact ⟨k, by rw [add_comm, hk]⟩
    have hex : ∃ b c : Fin 8, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
      have : ∀ a : Fin 8, ∃ b c : Fin 8, b ≠ a ∧ c ≠ a ∧ b ≠ c := by decide +kernel
      exact this a
    obtain ⟨b, c, hba, hca, hbc⟩ := hex
    obtain ⟨k1, hk1⟩ := hpair a b hba.symm
    obtain ⟨k2, hk2⟩ := hpair a c hca.symm
    obtain ⟨k3, hk3⟩ := hpair b c hbc
    refine ⟨((k1 + k2 - k3 : ℤ) : ℚ) / 2, ?_⟩
    push_cast
    linear_combination (hk1 + hk2 - hk3) / 2
  choose h0 hh0 using hd_rat
  have hh0_sum : ∑ a : Fin 8, h0 a = 0 := by
    have : ((∑ a : Fin 8, h0 a : ℚ) : ℂ) = 0 := by
      push_cast; simp_rw [← hh0]; exact hd_sum
    exact_mod_cast this
  let σ : Equiv.Perm (Fin 8) := Tuple.sort (fun a => OrderDual.toDual (h0 a))
  let h : Fin 8 → ℚ := h0 ∘ σ
  have hh_anti : ∀ a b : Fin 8, a ≤ b → h b ≤ h a := by
    intro a b hab
    exact Tuple.monotone_sort (fun x => OrderDual.toDual (h0 x)) hab
  have hh_sum : ∑ a : Fin 8, h a = 0 := by
    change ∑ a : Fin 8, h0 (σ a) = 0
    rw [Equiv.sum_comp σ h0]; exact hh0_sum
  let Pσ : Mat8 ℂ := (1 : Mat8 ℂ).submatrix σ id
  have hPσ_det : Pσ.det = (Equiv.Perm.sign σ : ℂ) := by
    dsimp only [Pσ]; rw [Matrix.det_permute, Matrix.det_one, mul_one]
  let sgn : ℂ := (Equiv.Perm.sign σ : ℂ)
  have hsgn_sq : sgn * sgn = 1 := by
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let Dsgn : Mat8 ℂ := diagonal (fun a => if a = 0 then sgn else 1)
  have hDsgn_det : Dsgn.det = sgn := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  let S : Mat8 ℂ := Dsgn * Pσ
  have hS_det : S.det = 1 := by rw [Matrix.det_mul, hDsgn_det, hPσ_det]; exact hsgn_sq
  have hS_conj : S * diagonal d * S⁻¹ = diagonal (fun a => (h a : ℂ)) := by
    let Qσ : Mat8 ℂ := (1 : Mat8 ℂ).submatrix σ.symm id
    have hP_inv : Pσ⁻¹ = Qσ := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp only [Pσ, Qσ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hD_inv : Dsgn⁻¹ = Dsgn := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; by_cases ha : a = 0 <;> simp [ha, hsgn_sq]
      · simp [hab]
    have hS_inv : S⁻¹ = Qσ * Dsgn := by
      rw [Matrix.mul_inv_rev, hP_inv, hD_inv]
    rw [hS_inv]
    have hP_diag : Pσ * diagonal d * Qσ = diagonal (d ∘ σ) := by
      ext i j
      simp only [Pσ, Qσ, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    calc
      Dsgn * Pσ * diagonal d * (Qσ * Dsgn)
        = Dsgn * (Pσ * diagonal d * Qσ) * Dsgn := by
          simp only [Matrix.mul_assoc]
      _ = Dsgn * diagonal (d ∘ σ) * Dsgn := by rw [hP_diag]
      _ = diagonal (fun a => (h a : ℂ)) := by
          simp only [Dsgn, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            by_cases hi : i = 0
            · subst hi; simp [h, hh0]; linear_combination (h0 (σ 0) : ℂ) * hsgn_sq
            · simp [hi, h, hh0]
          · simp [hij]
  refine ⟨S * g0, h, by rw [Matrix.det_mul, hS_det, hg0_det, mul_one], hh_sum, hh_anti, ?_⟩
  rw [Matrix.mul_inv_rev]
  calc
    S * g0 * H * (g0⁻¹ * S⁻¹) = S * (g0 * H * g0⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S * diagonal d * S⁻¹ := by rw [hconj0]
    _ = diagonal (fun a => (h a : ℂ)) := hS_conj

end

end W4_CoupledCluster.CCZ412E7Lie
