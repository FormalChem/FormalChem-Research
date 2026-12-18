import Conjectures.CoupledCluster.CCN2Integrals
import Conjectures.CoupledCluster.CCN2ERI0
import Conjectures.CoupledCluster.CCN2ERI1
import Conjectures.CoupledCluster.CCN2ERI2
import Conjectures.CoupledCluster.CCN2ERI3
import Conjectures.CoupledCluster.CCN2ERI4
import Conjectures.CoupledCluster.CCN2ERI5
import Conjectures.CoupledCluster.CCN2ERI6

set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
# Assembled First-Principles N2 STO-3G AO & D2h SAO Two-Electron Integrals

Combines the 24 constant 1-center AO ERIs (`CCN2ERI0`) and 175 2-center AO ERIs across
shards `CCN2ERI1..6` into full 2-subinterval degree-7 envelopes for:
- All 10,000 AO ERIs `n2AOERI R a b c d` (uniform error `≤ 10⁻¹⁰` on both subintervals);
- All 10,000 D2h SAO ERIs `n2SAOERI R i j k l` (uniform error `≤ 2×10⁻⁹ ≤ 10⁻⁸` on both
  subintervals), together with `ContDiff ℝ 1`, 8-fold permutation symmetry, D2h selection rule
  vanishing, `(x ↔ y)` reflection symmetry, and exact symmetry-reduced counts.
-/

namespace W4_CoupledCluster.CCN2ERIData

open CCH4PolyEnvelope (IntInterval)
open CCBeH2Integrals (PolyEnv K)
open CCBeH2Integrals.Packed (TM I D)
open CCBeH2Integrals.Bank (unpack zeroEnv)
open CCN2Integrals

noncomputable section

-- ============================================================================
-- 3. First-Principles AO ERI Symmetries & Full 10,000-Quartet LUT Reduction
-- ============================================================================

namespace AOSym
open Atom

private theorem polyR_ext {a b : PolyR}
    (h0 : a.r0 = b.r0) (h1 : a.r1 = b.r1) (h2 : a.r2 = b.r2)
    (h3 : a.r3 = b.r3) (h4 : a.r4 = b.r4) : a = b := by
  cases a; cases b; congr

private theorem polyU_ext {a b : PolyU}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; congr

private theorem polyR_add_comm (a b : PolyR) : a.add b = b.add a := by
  apply polyR_ext <;> simp [PolyR.add, add_comm]

private theorem polyR_add_assoc (a b c : PolyR) : (a.add b).add c = a.add (b.add c) := by
  apply polyR_ext <;> simp [PolyR.add, add_assoc]

private theorem polyR_mul_comm (a b : PolyR) : a.mul b = b.mul a := by
  apply polyR_ext <;> simp [PolyR.mul] <;> ring

private theorem polyR_mul_assoc (a b c : PolyR) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply polyR_ext <;> simp [PolyR.mul] <;> ring

private theorem polyR_zero_mul (a : PolyR) : PolyR.zero.mul a = PolyR.zero := by
  apply polyR_ext <;> simp [PolyR.mul, PolyR.zero]

private theorem polyR_mul_zero (a : PolyR) : a.mul PolyR.zero = PolyR.zero := by
  apply polyR_ext <;> simp [PolyR.mul, PolyR.zero]

private theorem polyR_add_zero (a : PolyR) : a.add PolyR.zero = a := by
  apply polyR_ext <;> simp [PolyR.add, PolyR.zero]

private theorem polyR_zero_add (a : PolyR) : PolyR.zero.add a = a := by
  apply polyR_ext <;> simp [PolyR.add, PolyR.zero]

private theorem polyU_add_comm (a b : PolyU) : a.add b = b.add a := by
  apply polyU_ext <;> exact polyR_add_comm _ _

private theorem polyU_add_assoc (a b c : PolyU) : (a.add b).add c = a.add (b.add c) := by
  apply polyU_ext <;> exact polyR_add_assoc _ _ _

private theorem polyR_mul_add (a b c : PolyR) : a.mul (b.add c) = (a.mul b).add (a.mul c) := by
  apply polyR_ext <;> simp only [PolyR.mul, PolyR.add] <;> ring

private theorem polyR_add_mul (a b c : PolyR) : (a.add b).mul c = (a.mul c).add (b.mul c) := by
  apply polyR_ext <;> simp only [PolyR.mul, PolyR.add] <;> ring

local instance : Std.Commutative PolyR.add := ⟨polyR_add_comm⟩
local instance : Std.Associative PolyR.add := ⟨polyR_add_assoc⟩
local instance : Std.Commutative PolyR.mul := ⟨polyR_mul_comm⟩
local instance : Std.Associative PolyR.mul := ⟨polyR_mul_assoc⟩

private theorem polyU_mul_comm (a b : PolyU) : a.mul b = b.mul a := by
  apply polyU_ext <;> simp only [PolyU.mul] <;> ac_rfl

private theorem polyU_mul_assoc (a b c : PolyU) : (a.mul b).mul c = a.mul (b.mul c) := by
  apply polyU_ext <;> simp only [PolyU.mul, polyR_mul_add, polyR_add_mul] <;> ac_rfl

private theorem polyU_zero_mul (a : PolyU) : PolyU.zero.mul a = PolyU.zero := by
  apply polyU_ext <;> simp [PolyU.mul, PolyU.zero, polyR_zero_mul, polyR_add_zero]

private theorem polyU_mul_zero (a : PolyU) : a.mul PolyU.zero = PolyU.zero := by
  rw [polyU_mul_comm]; exact polyU_zero_mul a

private theorem polyU_add_zero (a : PolyU) : a.add PolyU.zero = a := by
  apply polyU_ext <;> exact polyR_add_zero _

private theorem polyU_zero_add (a : PolyU) : PolyU.zero.add a = a := by
  apply polyU_ext <;> exact polyR_zero_add _

private def polyR_neg (a : PolyR) : PolyR := ⟨-a.r0, -a.r1, -a.r2, -a.r3, -a.r4⟩

private def polyU_neg (a : PolyU) : PolyU :=
  ⟨polyR_neg a.c0, polyR_neg a.c1, polyR_neg a.c2, polyR_neg a.c3, polyR_neg a.c4⟩

private theorem polyR_neg_add (a b : PolyR) :
    polyR_neg (a.add b) = (polyR_neg a).add (polyR_neg b) := by
  apply polyR_ext <;> simp [polyR_neg, PolyR.add] <;> ring

private theorem polyR_neg_mul_left (a b : PolyR) :
    (polyR_neg a).mul b = polyR_neg (a.mul b) := by
  apply polyR_ext <;> simp [polyR_neg, PolyR.mul] <;> ring

private theorem polyR_neg_mul_right (a b : PolyR) :
    a.mul (polyR_neg b) = polyR_neg (a.mul b) := by
  rw [polyR_mul_comm, polyR_neg_mul_left, polyR_mul_comm]

private theorem polyR_neg_mul_neg (a b : PolyR) :
    (polyR_neg a).mul (polyR_neg b) = a.mul b := by
  apply polyR_ext <;> simp [polyR_neg, PolyR.mul]

private theorem polyR_neg_neg (a : PolyR) : polyR_neg (polyR_neg a) = a := by
  apply polyR_ext <;> simp [polyR_neg]

private theorem polyU_neg_neg (a : PolyU) : polyU_neg (polyU_neg a) = a := by
  apply polyU_ext <;> exact polyR_neg_neg _

private theorem polyU_neg_add (a b : PolyU) :
    polyU_neg (a.add b) = (polyU_neg a).add (polyU_neg b) := by
  apply polyU_ext <;> exact polyR_neg_add _ _

private theorem polyU_neg_mul_left (a b : PolyU) :
    (polyU_neg a).mul b = polyU_neg (a.mul b) := by
  apply polyU_ext <;> simp only [polyU_neg, PolyU.mul, polyR_neg_add, polyR_neg_mul_left]

private theorem polyU_neg_mul_right (a b : PolyU) :
    a.mul (polyU_neg b) = polyU_neg (a.mul b) := by
  rw [polyU_mul_comm, polyU_neg_mul_left, polyU_mul_comm]

private theorem polyU_neg_mul_neg (a b : PolyU) :
    (polyU_neg a).mul (polyU_neg b) = a.mul b := by
  apply polyU_ext <;> simp only [polyU_neg, PolyU.mul, polyR_neg_mul_neg]

private theorem polyR_evalF_zero (R : ℝ) : PolyR.zero.evalF.val R = 0 := by
  simp [PolyR.evalF_val, PolyR.zero]

private theorem polyU_evalBoys_zero (cT : ℚ) (R : ℝ) : (PolyU.zero.evalBoys cT).val R = 0 := by
  simp [PolyU.evalBoys, PolyU.zero, PolyR.isZero]

private theorem polyR_evalF_neg (p : PolyR) (R : ℝ) :
    (polyR_neg p).evalF.val R = -(p.evalF.val R) := by
  simp only [PolyR.evalF_val, polyR_neg, Rat.cast_neg]
  ring

private theorem polyU_evalBoys_val (P : PolyU) (cT : ℚ) (R : ℝ) :
    (P.evalBoys cT).val R =
      P.c0.evalF.val R * (F.auxC (some 0) cT).val R +
      P.c1.evalF.val R * (F.auxC (some 1) cT).val R +
      P.c2.evalF.val R * (F.auxC (some 2) cT).val R +
      P.c3.evalF.val R * (F.auxC (some 3) cT).val R +
      P.c4.evalF.val R * (F.auxC (some 4) cT).val R := by
  unfold PolyU.evalBoys
  have hz : ∀ p : PolyR, p.isZero = true → p.evalF.val R = 0 := by
    intro p hp
    have : p = PolyR.zero := by simpa [PolyR.isZero] using hp
    subst this; exact polyR_evalF_zero R
  split_ifs <;> simp_all [F.add_val, F.mul_val, F.rat_val]

private theorem polyU_evalBoys_neg (P : PolyU) (cT : ℚ) (R : ℝ) :
    ((polyU_neg P).evalBoys cT).val R = -((P.evalBoys cT).val R) := by
  rw [polyU_evalBoys_val, polyU_evalBoys_val]
  simp only [polyU_neg, polyR_evalF_neg]
  ring

local instance : Std.Commutative PolyU.add := ⟨polyU_add_comm⟩
local instance : Std.Associative PolyU.add := ⟨polyU_add_assoc⟩
local instance : Std.Commutative PolyU.mul := ⟨polyU_mul_comm⟩
local instance : Std.Associative PolyU.mul := ⟨polyU_mul_assoc⟩

private theorem wickLegs_swap_head {b : Bool} (m0 m1 : PolyU) (tail : List (Bool × PolyU))
    (ht : tail.length ≤ 2) (s11 s22 s12 : PolyU) :
    wickLegs ((b, m0) :: (b, m1) :: tail) s11 s22 s12 =
    wickLegs ((b, m1) :: (b, m0) :: tail) s11 s22 s12 := by
  cases tail with
  | nil =>
    simp only [wickLegs]; ac_rfl
  | cons x t1 =>
    cases t1 with
    | nil =>
      rcases x with ⟨b2, m2⟩
      simp only [wickLegs]; ac_rfl
    | cons y t2 =>
      cases t2 with
      | nil =>
        rcases x with ⟨b2, m2⟩; rcases y with ⟨b3, m3⟩
        simp only [wickLegs]; ac_rfl
      | cons _ _ => simp at ht

private theorem wickLegs_swap_tail {b : Bool} (head : List (Bool × PolyU))
    (hh : head.length ≤ 2) (m0 m1 : PolyU) (s11 s22 s12 : PolyU) :
    wickLegs (head ++ [(b, m0), (b, m1)]) s11 s22 s12 =
    wickLegs (head ++ [(b, m1), (b, m0)]) s11 s22 s12 := by
  cases head with
  | nil =>
    simp only [List.nil_append, wickLegs]; ac_rfl
  | cons x h1 =>
    cases h1 with
    | nil =>
      rcases x with ⟨b0, a0⟩
      simp only [List.cons_append, List.nil_append, wickLegs]; ac_rfl
    | cons y h2 =>
      cases h2 with
      | nil =>
        rcases x with ⟨b0, a0⟩; rcases y with ⟨b1, a1⟩
        simp only [List.cons_append, List.nil_append, wickLegs]; ac_rfl
      | cons _ _ => simp at hh

private theorem eriPoly_swap12 (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) :
    eriPoly xb xa xc xd p q pb pa qc qd pq = eriPoly xa xb xc xd p q pa pb qc qd pq := by
  unfold eriPoly
  dsimp only
  have hnx : (if xb = 1 then 1 else 0) + (if xa = 1 then 1 else 0) =
      (if xa = 1 then 1 else 0) + (if xb = 1 then 1 else 0) := add_comm _ _
  have hny : (if xb = 2 then 1 else 0) + (if xa = 2 then 1 else 0) =
      (if xa = 2 then 1 else 0) + (if xb = 2 then 1 else 0) := add_comm _ _
  rw [hnx, hny]
  congr 1
  by_cases ha : xa = 3 <;> by_cases hb : xb = 3
  · simp only [ha, hb, ite_true, List.nil_append, List.cons_append]
    set s11 := PolyU.ofLinU (1 / (2 * p)) (-(p * q / (p + q) / p / (2 * p)))
    set s22 := PolyU.ofLinU (1 / (2 * q)) (-(p * q / (p + q) / q / (2 * q)))
    set s12 := PolyU.ofLinU 0 (p * q / (p + q) / (2 * p * q))
    set wp := p * q / (p + q) / p * pq
    set wq := -(p * q / (p + q) / q * pq)
    set t1 : List (Bool × PolyU) := if xc = 3 then [(true, PolyU.ofLinUR qc wq)] else []
    set t2 : List (Bool × PolyU) := if xd = 3 then t1 ++ [(true, PolyU.ofLinUR qd wq)] else t1
    have htl : t2.length ≤ 2 := by
      dsimp only [t2, t1]; split_ifs <;> simp
    have h1 : (if xd = 3 then (if xc = 3 then [(false, PolyU.ofLinUR pb wp), (false, PolyU.ofLinUR pa wp),
        (true, PolyU.ofLinUR qc wq)] else [(false, PolyU.ofLinUR pb wp), (false, PolyU.ofLinUR pa wp)]) ++
        [(true, PolyU.ofLinUR qd wq)] else if xc = 3 then [(false, PolyU.ofLinUR pb wp),
        (false, PolyU.ofLinUR pa wp), (true, PolyU.ofLinUR qc wq)] else [(false, PolyU.ofLinUR pb wp),
        (false, PolyU.ofLinUR pa wp)]) = (false, PolyU.ofLinUR pb wp) :: (false, PolyU.ofLinUR pa wp) :: t2 := by
      dsimp only [t2, t1]; split_ifs <;> rfl
    have h2 : (if xd = 3 then (if xc = 3 then [(false, PolyU.ofLinUR pa wp), (false, PolyU.ofLinUR pb wp),
        (true, PolyU.ofLinUR qc wq)] else [(false, PolyU.ofLinUR pa wp), (false, PolyU.ofLinUR pb wp)]) ++
        [(true, PolyU.ofLinUR qd wq)] else if xc = 3 then [(false, PolyU.ofLinUR pa wp),
        (false, PolyU.ofLinUR pb wp), (true, PolyU.ofLinUR qc wq)] else [(false, PolyU.ofLinUR pa wp),
        (false, PolyU.ofLinUR pb wp)]) = (false, PolyU.ofLinUR pa wp) :: (false, PolyU.ofLinUR pb wp) :: t2 := by
      dsimp only [t2, t1]; split_ifs <;> rfl
    rw [h1, h2]
    exact wickLegs_swap_head _ _ t2 htl s11 s22 s12
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

private theorem eriPoly_swap34 (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) :
    eriPoly xa xb xd xc p q pa pb qd qc pq = eriPoly xa xb xc xd p q pa pb qc qd pq := by
  unfold eriPoly
  dsimp only
  have hnx : (if xd = 1 then 1 else 0) + (if xc = 1 then 1 else 0) =
      (if xc = 1 then 1 else 0) + (if xd = 1 then 1 else 0) := add_comm _ _
  have hny : (if xd = 2 then 1 else 0) + (if xc = 2 then 1 else 0) =
      (if xc = 2 then 1 else 0) + (if xd = 2 then 1 else 0) := add_comm _ _
  rw [hnx, hny]
  congr 1
  by_cases hc : xc = 3 <;> by_cases hd : xd = 3
  · simp only [hc, hd, ite_true, List.append_assoc, List.cons_append, List.nil_append]
    set wp := p * q / (p + q) / p * pq
    set h0 : List (Bool × PolyU) := if xa = 3 then [(false, PolyU.ofLinUR pa wp)] else []
    set h1 : List (Bool × PolyU) := if xb = 3 then h0 ++ [(false, PolyU.ofLinUR pb wp)] else h0
    have hhl : h1.length ≤ 2 := by
      dsimp only [h1, h0]; split_ifs <;> simp
    exact wickLegs_swap_tail h1 hhl _ _ _ _ _
  · simp [hc, hd]
  · simp [hc, hd]
  · simp [hc, hd]

private theorem wickZero_swap (n1 n2 : ℕ) (s11 s22 s12 : PolyU) :
    wickZero n2 n1 s22 s11 s12 = wickZero n1 n2 s11 s22 s12 := by
  match n1, n2 with
  | 0, 0 | 2, 0 | 0, 2 | 1, 1 => rfl
  | 2, 2 => simp only [wickZero, polyU_mul_comm s22 s11]
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => rfl
  | n1 + 3, _ => simp [wickZero]
  | _, n2 + 3 =>
    cases n1 with
    | zero => simp [wickZero]
    | succ k => cases k with
      | zero => simp [wickZero]
      | succ k' => cases k' <;> simp [wickZero]

private theorem wickLegs_swap1234_cases
    (a0 a1 b0 b1 : Bool) (pa pb qc qd : PolyU) (s11 s22 s12 : PolyU) :
    let hA : List (Bool × PolyU) := (if a0 then [(false, pa)] else []) ++ (if a1 then [(false, pb)] else [])
    let hB : List (Bool × PolyU) := (if b0 then [(true, qc)] else []) ++ (if b1 then [(true, qd)] else [])
    let hA' : List (Bool × PolyU) := (if a0 then [(true, pa)] else []) ++ (if a1 then [(true, pb)] else [])
    let hB' : List (Bool × PolyU) := (if b0 then [(false, qc)] else []) ++ (if b1 then [(false, qd)] else [])
    wickLegs (hB' ++ hA') s22 s11 s12 = wickLegs (hA ++ hB) s11 s22 s12 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, List.nil_append,
      List.cons_append, wickLegs, and_self, and_false, false_and]
  all_goals ac_rfl

private theorem eriPoly_swap1234 (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) :
    eriPoly xc xd xa xb q p qc qd pa pb (-pq) = eriPoly xa xb xc xd p q pa pb qc qd pq := by
  unfold eriPoly
  dsimp only
  have hrho : q * p / (q + p) = p * q / (p + q) := by ring
  have hwp : p * q / (p + q) / q * -pq = -(p * q / (p + q) / q * pq) := by ring
  have hwq : -(p * q / (p + q) / p * -pq) = p * q / (p + q) / p * pq := by ring
  have hs12 : p * q / (p + q) / (2 * q * p) = p * q / (p + q) / (2 * p * q) := by ring
  rw [hrho, hwp, hwq, hs12]
  congr 1
  · congr 1
    · exact wickZero_swap _ _ _ _ _
    · exact wickZero_swap _ _ _ _ _
  · have hl1 : ∀ (c1 c2 c3 c4 : Bool) (m1 m2 m3 m4 : PolyU),
        (if c4 then (if c3 then (if c2 then (if c1 then [(false, m1)] else []) ++ [(false, m2)]
          else if c1 then [(false, m1)] else []) ++ [(true, m3)]
          else if c2 then (if c1 then [(false, m1)] else []) ++ [(false, m2)]
          else if c1 then [(false, m1)] else []) ++ [(true, m4)]
         else if c3 then (if c2 then (if c1 then [(false, m1)] else []) ++ [(false, m2)]
          else if c1 then [(false, m1)] else []) ++ [(true, m3)]
         else if c2 then (if c1 then [(false, m1)] else []) ++ [(false, m2)]
         else if c1 then [(false, m1)] else []) =
        ((if c1 then [(false, m1)] else []) ++ (if c2 then [(false, m2)] else [])) ++
        ((if c3 then [(true, m3)] else []) ++ (if c4 then [(true, m4)] else [])) := by
      intro c1 c2 c3 c4 m1 m2 m3 m4
      cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
    have hL := hl1 (decide (xc = 3)) (decide (xd = 3)) (decide (xa = 3)) (decide (xb = 3))
      (PolyU.ofLinUR qc (-(p * q / (p + q) / q * pq)))
      (PolyU.ofLinUR qd (-(p * q / (p + q) / q * pq)))
      (PolyU.ofLinUR pa (p * q / (p + q) / p * pq))
      (PolyU.ofLinUR pb (p * q / (p + q) / p * pq))
    have hR := hl1 (decide (xa = 3)) (decide (xb = 3)) (decide (xc = 3)) (decide (xd = 3))
      (PolyU.ofLinUR pa (p * q / (p + q) / p * pq))
      (PolyU.ofLinUR pb (p * q / (p + q) / p * pq))
      (PolyU.ofLinUR qc (-(p * q / (p + q) / q * pq)))
      (PolyU.ofLinUR qd (-(p * q / (p + q) / q * pq)))
    simp only [decide_eq_true_eq] at hL hR
    rw [hL, hR]
    simpa only [decide_eq_true_eq] using wickLegs_swap1234_cases (decide (xa = 3)) (decide (xb = 3))
      (decide (xc = 3)) (decide (xd = 3)) _ _ _ _ _ _ _

private theorem eriPoly_swapXY (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) :
    let sw (x : ℕ) := if x = 1 then 2 else if x = 2 then 1 else x
    eriPoly (sw xa) (sw xb) (sw xc) (sw xd) p q pa pb qc qd pq =
    eriPoly xa xb xc xd p q pa pb qc qd pq := by
  dsimp only
  unfold eriPoly
  have hsw1 (x : ℕ) : (if (if x = 1 then 2 else if x = 2 then 1 else x) = 1 then 1 else 0) =
      (if x = 2 then 1 else 0) := by split_ifs <;> omega
  have hsw2 (x : ℕ) : (if (if x = 1 then 2 else if x = 2 then 1 else x) = 2 then 1 else 0) =
      (if x = 1 then 1 else 0) := by split_ifs <;> omega
  have hsw3 (x : ℕ) : ((if x = 1 then 2 else if x = 2 then 1 else x) = 3) ↔ (x = 3) := by
    split_ifs <;> omega
  simp only [hsw1, hsw2, hsw3]
  congr 1
  exact polyU_mul_comm _ _

private theorem wickLegs_neg_legs (l : List (Bool × PolyU)) (hl : l.length ≤ 4) (s11 s22 s12 : PolyU) :
    wickLegs (l.map fun x => (x.1, polyU_neg x.2)) s11 s22 s12 =
      if l.length % 2 = 0 then wickLegs l s11 s22 s12 else polyU_neg (wickLegs l s11 s22 s12) := by
  rcases l with _ | ⟨⟨b0, m0⟩, _ | ⟨⟨b1, m1⟩, _ | ⟨⟨b2, m2⟩, _ | ⟨⟨b3, m3⟩, _ | _⟩⟩⟩⟩
  · rfl
  · rfl
  · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMod, ite_true, wickLegs, polyU_neg_mul_neg]
  · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
      show 3 % 2 ≠ 0 by decide, ite_false, wickLegs, polyU_neg_mul_left,
      polyU_neg_mul_right, polyU_neg_add, polyU_neg_neg]
  · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceMod, ite_true, wickLegs, polyU_neg_mul_neg]
  · simp at hl; omega

private theorem ofLinUR_neg (q0 q1 : ℚ) :
    PolyU.ofLinUR (-q0) (-q1) = polyU_neg (PolyU.ofLinUR q0 q1) := by
  apply polyU_ext <;> apply polyR_ext <;> simp [PolyU.ofLinUR, PolyR.linR, PolyR.zero, polyU_neg, polyR_neg]

private theorem wickLegs_neg_if (c1 c2 c3 c4 : Bool) (m1 m2 m3 m4 s11 s22 s12 : PolyU) :
    let build (x1 x2 x3 x4 : Bool × PolyU) : List (Bool × PolyU) :=
      let l0 := if c1 then [x1] else []
      let l1 := if c2 then l0 ++ [x2] else l0
      let l2 := if c3 then l1 ++ [x3] else l1
      if c4 then l2 ++ [x4] else l2
    let nz := (if c1 then 1 else 0) + (if c2 then 1 else 0) +
              (if c3 then 1 else 0) + (if c4 then 1 else 0)
    wickLegs (build (false, polyU_neg m1) (false, polyU_neg m2)
      (true, polyU_neg m3) (true, polyU_neg m4)) s11 s22 s12 =
      if nz % 2 = 0 then wickLegs (build (false, m1) (false, m2) (true, m3) (true, m4)) s11 s22 s12
      else polyU_neg (wickLegs (build (false, m1) (false, m2) (true, m3) (true, m4)) s11 s22 s12) := by
  intro build nz
  let f : Bool × PolyU → Bool × PolyU := fun x => (x.1, polyU_neg x.2)
  have hm : build (false, polyU_neg m1) (false, polyU_neg m2)
      (true, polyU_neg m3) (true, polyU_neg m4) =
      (build (false, m1) (false, m2) (true, m3) (true, m4)).map f := by
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  have hl : (build (false, m1) (false, m2) (true, m3) (true, m4)).length = nz := by
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  have hle : (build (false, m1) (false, m2) (true, m3) (true, m4)).length ≤ 4 := by
    rw [hl]; dsimp only [nz]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
  rw [hm, wickLegs_neg_legs _ hle, hl]

private theorem eriPoly_neg (xa xb xc xd : ℕ) (p q pa pb qc qd pq : ℚ) :
    let nz := (if xa = 3 then 1 else 0) + (if xb = 3 then 1 else 0) +
              (if xc = 3 then 1 else 0) + (if xd = 3 then 1 else 0)
    eriPoly xa xb xc xd p q (-pa) (-pb) (-qc) (-qd) (-pq) =
      if nz % 2 = 0 then eriPoly xa xb xc xd p q pa pb qc qd pq
      else polyU_neg (eriPoly xa xb xc xd p q pa pb qc qd pq) := by
  dsimp only
  unfold eriPoly
  dsimp only
  have hwp : p * q / (p + q) / p * -pq = -(p * q / (p + q) / p * pq) := by ring
  have hwq : -(p * q / (p + q) / q * -pq) = -(-(p * q / (p + q) / q * pq)) := by ring
  rw [hwp, hwq, ofLinUR_neg, ofLinUR_neg, ofLinUR_neg, ofLinUR_neg]
  have hw := wickLegs_neg_if (decide (xa = 3)) (decide (xb = 3)) (decide (xc = 3)) (decide (xd = 3))
    (PolyU.ofLinUR pa (p * q / (p + q) / p * pq))
    (PolyU.ofLinUR pb (p * q / (p + q) / p * pq))
    (PolyU.ofLinUR qc (-(p * q / (p + q) / q * pq)))
    (PolyU.ofLinUR qd (-(p * q / (p + q) / q * pq)))
    (PolyU.ofLinU (1 / (2 * p)) (-(p * q / (p + q) / p / (2 * p))))
    (PolyU.ofLinU (1 / (2 * q)) (-(p * q / (p + q) / q / (2 * q))))
    (PolyU.ofLinU 0 (p * q / (p + q) / (2 * p * q)))
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  by_cases he : (((if xa = 3 then 1 else 0) + (if xb = 3 then 1 else 0) +
      (if xc = 3 then 1 else 0) + (if xd = 3 then 1 else 0)) % 2) = 0
  · simp only [he, ite_true]
  · simp only [he, ite_false]
    exact polyU_neg_mul_right _ _

private theorem eriPoly_odd_x {xa xb xc xd : ℕ}
    (hx : ((if xa = 1 then 1 else 0) + (if xb = 1 then 1 else 0) +
           (if xc = 1 then 1 else 0) + (if xd = 1 then 1 else 0)) % 2 = 1)
    (p q pa pb qc qd pq : ℚ) :
    eriPoly xa xb xc xd p q pa pb qc qd pq = PolyU.zero := by
  unfold eriPoly
  dsimp only
  have hwx : wickZero ((if xa = 1 then 1 else 0) + (if xb = 1 then 1 else 0))
      ((if xc = 1 then 1 else 0) + (if xd = 1 then 1 else 0))
      (PolyU.ofLinU (1 / (2 * p)) (-(p * q / (p + q) / p / (2 * p))))
      (PolyU.ofLinU (1 / (2 * q)) (-(p * q / (p + q) / q / (2 * q))))
      (PolyU.ofLinU 0 (p * q / (p + q) / (2 * p * q))) = PolyU.zero := by
    by_cases h1 : xa = 1 <;> by_cases h2 : xb = 1 <;> by_cases h3 : xc = 1 <;> by_cases h4 : xd = 1 <;>
      simp_all [wickZero]
  rw [hwx, polyU_zero_mul, polyU_zero_mul]

private theorem eriPoly_odd_y {xa xb xc xd : ℕ}
    (hy : ((if xa = 2 then 1 else 0) + (if xb = 2 then 1 else 0) +
           (if xc = 2 then 1 else 0) + (if xd = 2 then 1 else 0)) % 2 = 1)
    (p q pa pb qc qd pq : ℚ) :
    eriPoly xa xb xc xd p q pa pb qc qd pq = PolyU.zero := by
  unfold eriPoly
  dsimp only
  have hwy : wickZero ((if xa = 2 then 1 else 0) + (if xb = 2 then 1 else 0))
      ((if xc = 2 then 1 else 0) + (if xd = 2 then 1 else 0))
      (PolyU.ofLinU (1 / (2 * p)) (-(p * q / (p + q) / p / (2 * p))))
      (PolyU.ofLinU (1 / (2 * q)) (-(p * q / (p + q) / q / (2 * q))))
      (PolyU.ofLinU 0 (p * q / (p + q) / (2 * p * q))) = PolyU.zero := by
    by_cases h1 : xa = 2 <;> by_cases h2 : xb = 2 <;> by_cases h3 : xc = 2 <;> by_cases h4 : xd = 2 <;>
      simp_all [wickZero]
  rw [hwy, polyU_mul_zero, polyU_zero_mul]

private theorem eriPoly_zero_odd_z {xa xb xc xd : ℕ}
    (hz : ((if xa = 3 then 1 else 0) + (if xb = 3 then 1 else 0) +
           (if xc = 3 then 1 else 0) + (if xd = 3 then 1 else 0)) % 2 = 1)
    (p q : ℚ) :
    eriPoly xa xb xc xd p q 0 0 0 0 0 = PolyU.zero := by
  have h := eriPoly_neg xa xb xc xd p q 0 0 0 0 0
  have hodd : ¬ (((if xa = 3 then 1 else 0) + (if xb = 3 then 1 else 0) +
      (if xc = 3 then 1 else 0) + (if xd = 3 then 1 else 0)) % 2 = 0) := by omega
  simp only [neg_zero, hodd, ite_false] at h
  have hneg_r : ∀ r : PolyR, r = polyR_neg r → r = PolyR.zero := by
    rintro ⟨r0, r1, r2, r3, r4⟩ hr
    simp only [polyR_neg, PolyR.mk.injEq] at hr
    simp only [PolyR.zero, PolyR.mk.injEq]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hneg_self : ∀ P : PolyU, P = polyU_neg P → P = PolyU.zero := by
    rintro ⟨c0, c1, c2, c3, c4⟩ hP
    simp only [polyU_neg, PolyU.mk.injEq] at hP
    simp only [PolyU.zero, PolyU.mk.injEq]
    exact ⟨hneg_r _ hP.1, hneg_r _ hP.2.1, hneg_r _ hP.2.2.1, hneg_r _ hP.2.2.2.1, hneg_r _ hP.2.2.2.2⟩
  exact hneg_self _ h

-- Keep the four primitive sums symbolic across the permutation arguments.
private theorem total_val_sum (f : Prim → F) (R : ℝ) :
    (F.total f).val R = ∑ i : Prim, (f i).val R := by
  simp [F.total_val, Fin.sum_univ_succ, add_assoc]

private theorem sum_rotate (f : Prim → Prim → Prim → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  have hs (i : Prim) : (∑ j, ∑ k, f i j k) = ∑ k, ∑ j, f i j k := Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]

private theorem primERI_swap12 (a b c d : AO) (i j k l : Prim) (R : ℝ) :
    (primERI b a c d j i k l).val R = (primERI a b c d i j k l).val R := by
  unfold primERI
  have hK := pairK_symm (shell b) (shell a) j i
  have hp : exponent (shell b) j + exponent (shell a) i =
      exponent (shell a) i + exponent (shell b) j := add_comm _ _
  have hmu : exponent (shell b) j * exponent (shell a) i /
      (exponent (shell b) j + exponent (shell a) i) * (site b - site a) ^ 2 =
      exponent (shell a) i * exponent (shell b) j /
      (exponent (shell a) i + exponent (shell b) j) * (site a - site b) ^ 2 := by ring
  have hzp : (exponent (shell b) j * site b + exponent (shell a) i * site a) /
      (exponent (shell b) j + exponent (shell a) i) =
      (exponent (shell a) i * site a + exponent (shell b) j * site b) /
      (exponent (shell a) i + exponent (shell b) j) := by ring
  have hmulK (x y : K) : (x * y).val = x.val * y.val := rfl
  simp only [F.mul_val, F.const_val, F.auxC_val, hmulK]
  rw [hK, hmu, hzp, hp, eriPoly_swap12]

private theorem primERI_swap34 (a b c d : AO) (i j k l : Prim) (R : ℝ) :
    (primERI a b d c i j l k).val R = (primERI a b c d i j k l).val R := by
  unfold primERI
  have hK := pairK_symm (shell d) (shell c) l k
  have hq : exponent (shell d) l + exponent (shell c) k =
      exponent (shell c) k + exponent (shell d) l := add_comm _ _
  have hmu : exponent (shell d) l * exponent (shell c) k /
      (exponent (shell d) l + exponent (shell c) k) * (site d - site c) ^ 2 =
      exponent (shell c) k * exponent (shell d) l /
      (exponent (shell c) k + exponent (shell d) l) * (site c - site d) ^ 2 := by ring
  have hzq : (exponent (shell d) l * site d + exponent (shell c) k * site c) /
      (exponent (shell d) l + exponent (shell c) k) =
      (exponent (shell c) k * site c + exponent (shell d) l * site d) /
      (exponent (shell c) k + exponent (shell d) l) := by ring
  have hmulK (x y : K) : (x * y).val = x.val * y.val := rfl
  simp only [F.mul_val, F.const_val, F.auxC_val, hmulK]
  rw [hK, hmu, hzq, hq, eriPoly_swap34]

private theorem primERI_swap1234 (a b c d : AO) (i j k l : Prim) (R : ℝ) :
    (primERI c d a b k l i j).val R = (primERI a b c d i j k l).val R := by
  unfold primERI
  dsimp only
  set p := exponent (shell a) i + exponent (shell b) j
  set q := exponent (shell c) k + exponent (shell d) l
  set zp := (exponent (shell a) i * site a + exponent (shell b) j * site b) / p
  set zq := (exponent (shell c) k * site c + exponent (shell d) l * site d) / q
  have hrho : q * p / (q + p) = p * q / (p + q) := by ring
  have hcExp : exponent (shell c) k * exponent (shell d) l / q * (site c - site d) ^ 2 +
      exponent (shell a) i * exponent (shell b) j / p * (site a - site b) ^ 2 =
      exponent (shell a) i * exponent (shell b) j / p * (site a - site b) ^ 2 +
      exponent (shell c) k * exponent (shell d) l / q * (site c - site d) ^ 2 := add_comm _ _
  have hcT : p * q / (p + q) * (zp - zq) ^ 2 = p * q / (p + q) * (zq - zp) ^ 2 := by ring
  have hpq : zp - zq = -(zq - zp) := by ring
  have hmulK (x y : K) : (x * y).val = x.val * y.val := rfl
  simp only [F.mul_val, F.const_val, F.auxC_val, hmulK]
  rw [hrho, hcExp, hcT, hpq, eriPoly_swap1234]
  ring

theorem n2AOERI_swap12 (R : ℝ) (a b c d : AO) : n2AOERI R b a c d = n2AOERI R a b c d := by
  unfold n2AOERI Atom.two
  simp only [total_val_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact primERI_swap12 a b c d i j k l R

theorem n2AOERI_swap34 (R : ℝ) (a b c d : AO) : n2AOERI R a b d c = n2AOERI R a b c d := by
  unfold n2AOERI Atom.two
  simp only [total_val_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  exact primERI_swap34 a b c d i j k l R

theorem n2AOERI_swap1234 (R : ℝ) (a b c d : AO) : n2AOERI R c d a b = n2AOERI R a b c d := by
  unfold n2AOERI Atom.two
  simp only [total_val_sum]
  rw [sum_rotate]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_rotate]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  exact primERI_swap1234 a b c d i j k l R

theorem n2AOERI_sort4 (R : ℝ) (a b c d : AO) :
    let q := Sym.sort4 a b c d
    n2AOERI R q.1.1 q.1.2 q.2.1 q.2.2 = n2AOERI R a b c d := by
  dsimp only [Sym.sort4, Sym.sort2]
  have h12 : ∀ x y u v : AO, n2AOERI R (min x y) (max x y) u v = n2AOERI R x y u v := by
    intro x y u v
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, n2AOERI_swap12]
  have h34 : ∀ x y u v : AO, n2AOERI R x y (min u v) (max u v) = n2AOERI R x y u v := by
    intro x y u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, n2AOERI_swap34]
  by_cases hc :
      10 * (min a b).val + (max a b).val ≤ 10 * (min c d).val + (max c d).val
  · simp only [hc, ite_true]; rw [h12, h34]
  · simp only [hc, ite_false]; rw [n2AOERI_swap1234, h12, h34]

private theorem shell_swapXYAO (a : AO) : shell (Sym.swapXYAO a) = shell a := by
  fin_cases a <;> rfl

private theorem site_swapXYAO (a : AO) : site (Sym.swapXYAO a) = site a := by
  fin_cases a <;> rfl

private theorem axis_swapXYAO (a : AO) :
    axis (Sym.swapXYAO a) =
      if axis a = 1 then 2 else if axis a = 2 then 1 else axis a := by
  fin_cases a <;> rfl

theorem n2AOERI_swapXY (R : ℝ) (a b c d : AO) :
    n2AOERI R (Sym.swapXYAO a) (Sym.swapXYAO b) (Sym.swapXYAO c) (Sym.swapXYAO d) =
      n2AOERI R a b c d := by
  unfold n2AOERI Atom.two
  simp only [total_val_sum]
  have hp (i j k l : Prim) :
      (primERI (Sym.swapXYAO a) (Sym.swapXYAO b) (Sym.swapXYAO c) (Sym.swapXYAO d) i j k l).val R =
      (primERI a b c d i j k l).val R := by
    unfold primERI
    dsimp only
    rw [shell_swapXYAO, shell_swapXYAO, shell_swapXYAO, shell_swapXYAO,
      site_swapXYAO, site_swapXYAO, site_swapXYAO, site_swapXYAO,
      axis_swapXYAO, axis_swapXYAO, axis_swapXYAO, axis_swapXYAO]
    rw [eriPoly_swapXY]
  simp only [hp]

private theorem shell_invAO' (a : AO) : shell (invAO a) = shell a := by
  fin_cases a <;> rfl

private theorem axis_invAO' (a : AO) : axis (invAO a) = axis a := by
  fin_cases a <;> rfl

private theorem site_invAO' (a : AO) : site (invAO a) = -site a := by
  fin_cases a <;> norm_num [site, invAO]

def invSignBool (a b c d : AO) : Bool :=
  (((if axis a = 3 then 1 else 0) + (if axis b = 3 then 1 else 0) +
    (if axis c = 3 then 1 else 0) + (if axis d = 3 then 1 else 0)) % 2) == 0

theorem n2AOERI_inv (R : ℝ) (a b c d : AO) :
    n2AOERI R (invAO a) (invAO b) (invAO c) (invAO d) =
      (if invSignBool a b c d then 1 else -1) * n2AOERI R a b c d := by
  unfold n2AOERI Atom.two
  have hp (i j k l : Prim) :
      (primERI (invAO a) (invAO b) (invAO c) (invAO d) i j k l).val R =
        (if invSignBool a b c d then 1 else -1) * (primERI a b c d i j k l).val R := by
    unfold primERI
    dsimp only
    rw [shell_invAO', shell_invAO', shell_invAO', shell_invAO',
      axis_invAO', axis_invAO', axis_invAO', axis_invAO',
      site_invAO', site_invAO', site_invAO', site_invAO']
    set p := exponent (shell a) i + exponent (shell b) j
    set q := exponent (shell c) k + exponent (shell d) l
    have hsq1 : (-site a - -site b) ^ 2 = (site a - site b) ^ 2 := by ring
    have hsq2 : (-site c - -site d) ^ 2 = (site c - site d) ^ 2 := by ring
    have hzp : (exponent (shell a) i * -site a + exponent (shell b) j * -site b) / p =
        -((exponent (shell a) i * site a + exponent (shell b) j * site b) / p) := by ring
    have hzq : (exponent (shell c) k * -site c + exponent (shell d) l * -site d) / q =
        -((exponent (shell c) k * site c + exponent (shell d) l * site d) / q) := by ring
    rw [hsq1, hsq2, hzp, hzq]
    set zp := (exponent (shell a) i * site a + exponent (shell b) j * site b) / p
    set zq := (exponent (shell c) k * site c + exponent (shell d) l * site d) / q
    have hsq3 : (-zq - -zp) ^ 2 = (zq - zp) ^ 2 := by ring
    have hpa : -zp - -site a = -(zp - site a) := by ring
    have hpb : -zp - -site b = -(zp - site b) := by ring
    have hqc : -zq - -site c = -(zq - site c) := by ring
    have hqd : -zq - -site d = -(zq - site d) := by ring
    have hpq : -zq - -zp = -(zq - zp) := by ring
    rw [hsq3, hpa, hpb, hqc, hqd, hpq, eriPoly_neg]
    by_cases he : (((if axis a = 3 then 1 else 0) + (if axis b = 3 then 1 else 0) +
        (if axis c = 3 then 1 else 0) + (if axis d = 3 then 1 else 0)) % 2) = 0
    · simp only [invSignBool, beq_iff_eq, he, ite_true, one_mul]
    · simp only [invSignBool, beq_iff_eq, he, ite_false, F.mul_val, polyU_evalBoys_neg]; ring
  simp only [total_val_sum, hp, Finset.mul_sum]

theorem n2AOERI_odd_x (R : ℝ) {a b c d : AO}
    (hx : ((if axis a = 1 then 1 else 0) + (if axis b = 1 then 1 else 0) +
           (if axis c = 1 then 1 else 0) + (if axis d = 1 then 1 else 0)) % 2 = 1) :
    n2AOERI R a b c d = 0 := by
  unfold n2AOERI Atom.two
  have hp (i j k l : Prim) : (primERI a b c d i j k l).val R = 0 := by
    unfold primERI
    dsimp only
    rw [eriPoly_odd_x hx]
    simp [F.mul_val, polyU_evalBoys_zero]
  simp only [total_val_sum, hp, Finset.sum_const_zero]

theorem n2AOERI_odd_y (R : ℝ) {a b c d : AO}
    (hy : ((if axis a = 2 then 1 else 0) + (if axis b = 2 then 1 else 0) +
           (if axis c = 2 then 1 else 0) + (if axis d = 2 then 1 else 0)) % 2 = 1) :
    n2AOERI R a b c d = 0 := by
  unfold n2AOERI Atom.two
  have hp (i j k l : Prim) : (primERI a b c d i j k l).val R = 0 := by
    unfold primERI
    dsimp only
    rw [eriPoly_odd_y hy]
    simp [F.mul_val, polyU_evalBoys_zero]
  simp only [total_val_sum, hp, Finset.sum_const_zero]

theorem n2AOERI_oneCenter_odd_z (R : ℝ) {a b c d : AO}
    (hs : site a = site b ∧ site a = site c ∧ site a = site d)
    (hz : ((if axis a = 3 then 1 else 0) + (if axis b = 3 then 1 else 0) +
           (if axis c = 3 then 1 else 0) + (if axis d = 3 then 1 else 0)) % 2 = 1) :
    n2AOERI R a b c d = 0 := by
  unfold n2AOERI Atom.two
  have hexp_pos : ∀ s : Shell, ∀ i : Prim, 0 < exponent s i := by decide +kernel
  have hp (i j k l : Prim) : (primERI a b c d i j k l).val R = 0 := by
    unfold primERI
    dsimp only
    obtain ⟨hab, hac, had⟩ := hs
    have hp_ne : exponent (shell a) i + exponent (shell b) j ≠ 0 := by
      have h1 := hexp_pos (shell a) i; have h2 := hexp_pos (shell b) j; linarith
    have hq_ne : exponent (shell c) k + exponent (shell d) l ≠ 0 := by
      have h1 := hexp_pos (shell c) k; have h2 := hexp_pos (shell d) l; linarith
    have hzp : (exponent (shell a) i * site a + exponent (shell b) j * site b) /
        (exponent (shell a) i + exponent (shell b) j) = site a := by
      rw [← hab]; field_simp [hp_ne]
    have hzq : (exponent (shell c) k * site c + exponent (shell d) l * site d) /
        (exponent (shell c) k + exponent (shell d) l) = site a := by
      rw [← hac, ← had]; field_simp [hq_ne]
    rw [hzp, hzq, ← hab, ← hac, ← had, sub_self, eriPoly_zero_odd_z hz]
    simp [F.mul_val, polyU_evalBoys_zero]
  simp only [total_val_sum, hp, Finset.sum_const_zero]

-- ============================================================================
-- 4. Packed 10,000-Entry AO LUT Decoder & Verified Soundness (`n2AOERI_eq_lut`)
-- ============================================================================

def lutCode (a b c d : AO) : ℕ :=
  (aoLut >>> (9 * (((a.val * 10 + b.val) * 10 + c.val) * 10 + d.val))) &&& 511

def lutIdx (a b c d : AO) : Fin 199 :=
  Fin.ofNat 199 (((lutCode a b c d) &&& 255) - 1)

def lutSign (a b c d : AO) : ℤ :=
  if lutCode a b c d = 0 then 0
  else if lutCode a b c d < 256 then 1
  else -1

def applySym (doInv doXY : Bool) (a : AO) : AO :=
  let a1 := if doInv then invAO a else a
  if doXY then Sym.swapXYAO a1 else a1

def checkLutEntry (a b c d : AO) : Bool :=
  let code := lutCode a b c d
  let nx := (if axis a = 1 then 1 else 0) + (if axis b = 1 then 1 else 0) +
            (if axis c = 1 then 1 else 0) + (if axis d = 1 then 1 else 0)
  let ny := (if axis a = 2 then 1 else 0) + (if axis b = 2 then 1 else 0) +
            (if axis c = 2 then 1 else 0) + (if axis d = 2 then 1 else 0)
  let nz := (if axis a = 3 then 1 else 0) + (if axis b = 3 then 1 else 0) +
            (if axis c = 3 then 1 else 0) + (if axis d = 3 then 1 else 0)
  if code = 0 then
    decide (nx % 2 = 1) ||
    decide (ny % 2 = 1) ||
    decide (site a = site b ∧ site a = site c ∧ site a = site d ∧ nz % 2 = 1) ||
    (decide (Sym.sort4 (invAO a) (invAO b) (invAO c) (invAO d) = Sym.sort4 a b c d) &&
      !(invSignBool a b c d))
  else
    let raw := code &&& 255
    let wantPos := decide (code < 256)
    decide (1 ≤ raw ∧ raw ≤ 199) &&
      let rep := aoRep (Fin.ofNat 199 (raw - 1))
      ([false, true]).any fun doInv =>
        ([false, true]).any fun doXY =>
          decide (Sym.sort4 (applySym doInv doXY a) (applySym doInv doXY b)
            (applySym doInv doXY c) (applySym doInv doXY d) = rep) &&
          decide ((if doInv then invSignBool a b c d else true) = wantPos)

set_option maxHeartbeats 10000000 in
theorem lut_valid : ∀ a b c d : AO, checkLutEntry a b c d = true := by
  intro a
  fin_cases a <;> decide +kernel

private theorem n2AOERI_applySym (R : ℝ) (doInv doXY : Bool) (a b c d : AO) :
    n2AOERI R (applySym doInv doXY a) (applySym doInv doXY b)
      (applySym doInv doXY c) (applySym doInv doXY d) =
      (if (if doInv then invSignBool a b c d else true) then 1 else -1) * n2AOERI R a b c d := by
  cases doInv <;> cases doXY
  · simp [applySym]
  · simp [applySym, n2AOERI_swapXY]
  · simp [applySym, n2AOERI_inv]
  · simp [applySym, n2AOERI_swapXY, n2AOERI_inv]

theorem n2AOERI_eq_zero_of_lutCode_zero (R : ℝ) {a b c d : AO}
    (h0 : lutCode a b c d = 0) : n2AOERI R a b c d = 0 := by
  have hv := lut_valid a b c d
  unfold checkLutEntry at hv
  simp only [h0, ite_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hv
  rcases hv with ((hx | hy) | h1c) | ⟨hsort, hneg⟩
  · exact n2AOERI_odd_x R hx
  · exact n2AOERI_odd_y R hy
  · exact n2AOERI_oneCenter_odd_z R ⟨h1c.1, h1c.2.1, h1c.2.2.1⟩ h1c.2.2.2
  · have h1 := n2AOERI_sort4 R (invAO a) (invAO b) (invAO c) (invAO d)
    have h2 := n2AOERI_sort4 R a b c d
    rw [hsort] at h1
    have h3 : n2AOERI R (invAO a) (invAO b) (invAO c) (invAO d) = n2AOERI R a b c d := by
      linarith
    rw [n2AOERI_inv, hneg] at h3
    simp only [Bool.false_eq_true, ite_false] at h3
    linarith

theorem n2AOERI_eq_lut (R : ℝ) (a b c d : AO) :
    let r := aoRep (lutIdx a b c d)
    n2AOERI R a b c d = (lutSign a b c d : ℝ) * n2AOERI R r.1.1 r.1.2 r.2.1 r.2.2 := by
  dsimp only
  by_cases h0 : lutCode a b c d = 0
  · rw [n2AOERI_eq_zero_of_lutCode_zero R h0]
    simp [lutSign, h0]
  · have hv := lut_valid a b c d
    unfold checkLutEntry at hv
    simp only [h0, ite_false, Bool.and_eq_true, List.any_eq_true, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hv
    obtain ⟨_, doInv, _, doXY, _, hsort, hsgn⟩ := hv
    have hrep := n2AOERI_sort4 R (applySym doInv doXY a) (applySym doInv doXY b)
      (applySym doInv doXY c) (applySym doInv doXY d)
    dsimp only at hrep
    rw [hsort] at hrep
    rw [n2AOERI_applySym] at hrep
    change n2AOERI R (aoRep (lutIdx a b c d)).1.1 (aoRep (lutIdx a b c d)).1.2
        (aoRep (lutIdx a b c d)).2.1 (aoRep (lutIdx a b c d)).2.2 = _ at hrep
    unfold lutSign
    simp only [h0, ite_false]
    by_cases hlt : lutCode a b c d < 256
    · have ht : (if doInv = true then invSignBool a b c d else true) = true := by
        rw [hsgn, decide_eq_true hlt]
      rw [ht] at hrep
      simp only [hlt, ite_true, Int.cast_one, one_mul] at hrep ⊢
      exact hrep.symm
    · have hf : (if doInv = true then invSignBool a b c d else true) = false := by
        rw [hsgn, decide_eq_false hlt]
      rw [hf] at hrep
      simp only [hlt, ite_false, Int.cast_neg, Int.cast_one, Bool.false_eq_true] at hrep ⊢
      linarith

end AOSym

end
end W4_CoupledCluster.CCN2ERIData

namespace W4_CoupledCluster.CCN2AllERIs

open CCBeH2Integrals (PolyEnv)
open CCBeH2Integrals.Packed (TM D)
open CCN2Integrals
open CCN2ERIData

noncomputable section

-- ============================================================================
-- 1. Coverage of All 199 Symmetry-Unique AO ERIs
-- ============================================================================

theorem aoRep_covered : ∀ idx : Fin 199,
    idx ∈ FastERI.oneCenterIdxs ∨
    idx ∈ CCN2ERI1.idxs ∨ idx ∈ CCN2ERI2.idxs ∨ idx ∈ CCN2ERI3.idxs ∨
    idx ∈ CCN2ERI4.idxs ∨ idx ∈ CCN2ERI5.idxs ∨ idx ∈ CCN2ERI6.idxs := by
  decide +kernel

theorem all_ao_eri_ok (s : SubInt) (idx : Fin 199) : FastERI.aoEriCheck s idx = true := by
  rcases aoRep_covered idx with h | h | h | h | h | h | h
  · exact CCN2ERI0.oneCenter_ok s h
  · exact CCN2ERI1.shard_ok s h
  · exact CCN2ERI2.shard_ok s h
  · exact CCN2ERI3.shard_ok s h
  · exact CCN2ERI4.shard_ok s h
  · exact CCN2ERI5.shard_ok s h
  · exact CCN2ERI6.shard_ok s h

theorem aoRep_env_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (idx : Fin 199) :
    let r := aoRep idx
    (aoEriEnv s idx).coeff.length ≤ 8 ∧
    |n2AOERI R r.1.1 r.1.2 r.2.1 r.2.2 - evalSub s (aoEriEnv s idx) R| ≤ 1 / 10000000000 := by
  dsimp only
  have h := polyEnv_soundTol hR
    ((Atom.two (aoRep idx).1.1 (aoRep idx).1.2 (aoRep idx).2.1 (aoRep idx).2.2).valid s hR)
    (all_ao_eri_ok s idx)
  exact ⟨h.1, h.2.trans epsAO_div_D⟩

-- ============================================================================
-- 2. Degree-7 Polynomial List Algebra & Full 10,000-Quartet AO ERI Envelope
-- ============================================================================

def polyScale (c : ℤ) (u : List ℤ) : List ℤ :=
  if c = 0 then [] else u.map (c * ·)

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a + b) :: polyAdd u v

theorem polyScale_length (c : ℤ) (u : List ℤ) : (polyScale c u).length ≤ u.length := by
  unfold polyScale; split_ifs <;> simp

theorem polyAdd_length (u v : List ℤ) : (polyAdd u v).length ≤ max u.length v.length := by
  induction u generalizing v with
  | nil => simp [polyAdd]
  | cons a u ih =>
    cases v with
    | nil => simp [polyAdd]
    | cons b v =>
      simp only [polyAdd, List.length_cons]
      have h := ih v
      omega

theorem value_polyScale (x : ℝ) (c : ℤ) (u : List ℤ) :
    TM.value x (polyScale c u) = (c : ℝ) * TM.value x u := by
  unfold polyScale
  split_ifs with hc
  · subst hc; simp [TM.value]
  · induction u with
    | nil => simp [TM.value]
    | cons a u ih =>
      simp only [List.map_cons, TM.value, ih, Int.cast_mul]
      ring

theorem value_polyAdd (x : ℝ) (u v : List ℤ) :
    TM.value x (polyAdd u v) = TM.value x u + TM.value x v := by
  induction u generalizing v with
  | nil => simp [polyAdd, TM.value]
  | cons a u ih =>
    cases v with
    | nil => simp [polyAdd, TM.value]
    | cons b v =>
      simp only [polyAdd, TM.value, ih, Int.cast_add]
      ring

def aoEriCoeff (s : SubInt) (a b c d : AO) : List ℤ :=
  polyScale (AOSym.lutSign a b c d) (aoEriEnv s (AOSym.lutIdx a b c d)).coeff

def aoEriEval (s : SubInt) (a b c d : AO) (R : ℝ) : ℝ :=
  TM.value (coordSub s R) (aoEriCoeff s a b c d) / (D : ℝ)

theorem aoEriCoeff_length (s : SubInt) (a b c d : AO) :
    (aoEriCoeff s a b c d).length ≤ 8 := by
  have h1 := polyScale_length (AOSym.lutSign a b c d) (aoEriEnv s (AOSym.lutIdx a b c d)).coeff
  have h0 : (2052 / 1000 : ℝ) ∈ subNeighborhood 0 := by
    simp [subNeighborhood, CCN2Integrals.subCenterQ, CCN2Integrals.subHalfQ]
  have h1' : (2348 / 1000 : ℝ) ∈ subNeighborhood 1 := by
    simp [subNeighborhood, CCN2Integrals.subCenterQ, CCN2Integrals.subHalfQ]
  have h2 : (aoEriEnv s (AOSym.lutIdx a b c d)).coeff.length ≤ 8 := by
    fin_cases s
    · exact (aoRep_env_sound h0 (AOSym.lutIdx a b c d)).1
    · exact (aoRep_env_sound h1' (AOSym.lutIdx a b c d)).1
  exact h1.trans h2

theorem n2AOERI_env_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (a b c d : AO) :
    (aoEriCoeff s a b c d).length ≤ 8 ∧
    |n2AOERI R a b c d - aoEriEval s a b c d R| ≤ 1 / 10000000000 := by
  refine ⟨aoEriCoeff_length s a b c d, ?_⟩
  rw [AOSym.n2AOERI_eq_lut R a b c d]
  unfold aoEriEval aoEriCoeff
  rw [value_polyScale, mul_div_assoc, ← mul_sub, abs_mul]
  have hsgn : |(AOSym.lutSign a b c d : ℝ)| ≤ 1 := by
    unfold AOSym.lutSign
    split_ifs <;> norm_num
  have hrep := (aoRep_env_sound hR (AOSym.lutIdx a b c d)).2
  unfold evalSub at hrep
  calc |(AOSym.lutSign a b c d : ℝ)| *
        |n2AOERI R (aoRep (AOSym.lutIdx a b c d)).1.1 (aoRep (AOSym.lutIdx a b c d)).1.2
          (aoRep (AOSym.lutIdx a b c d)).2.1 (aoRep (AOSym.lutIdx a b c d)).2.2 -
        TM.value (coordSub s R) (aoEriEnv s (AOSym.lutIdx a b c d)).coeff / (D : ℝ)|
      ≤ 1 * (1 / 10000000000) :=
        mul_le_mul hsgn hrep (abs_nonneg _) zero_le_one
    _ = 1 / 10000000000 := one_mul _

-- ============================================================================
-- 3. Full D2h SAO ERI Symmetries (8-Fold, D2h Selection Rule, x ↔ y)
-- ============================================================================

theorem n2SAOERI_smoothOn : ContDiffOn ℝ 1 n2SAOERI n2Neighborhood :=
  n2SAOERI_smooth.contDiffOn

theorem n2SAOERI_swap12 (R : ℝ) (i j k l : AO) :
    n2SAOERI R j i k l = n2SAOERI R i j k l := by
  rw [n2SAOERI_eq_contraction, n2SAOERI_eq_contraction, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [AOSym.n2AOERI_swap12]; ring

theorem n2SAOERI_swap34 (R : ℝ) (i j k l : AO) :
    n2SAOERI R i j l k = n2SAOERI R i j k l := by
  rw [n2SAOERI_eq_contraction, n2SAOERI_eq_contraction]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [AOSym.n2AOERI_swap34]; ring

theorem n2SAOERI_swap1234 (R : ℝ) (i j k l : AO) :
    n2SAOERI R k l i j = n2SAOERI R i j k l := by
  rw [n2SAOERI_eq_contraction, n2SAOERI_eq_contraction]
  let e : (AO × AO) × (AO × AO) ≃ (AO × AO) × (AO × AO) :=
    ⟨fun x => (x.2, x.1), fun x => (x.2, x.1), fun _ => rfl, fun _ => rfl⟩
  have h1 : ∀ f : AO → AO → AO → AO → ℝ,
      ∑ a : AO, ∑ b : AO, ∑ c : AO, ∑ d : AO, f a b c d =
      ∑ x : (AO × AO) × (AO × AO), f x.1.1 x.1.2 x.2.1 x.2.2 := by
    intro f
    simp only [Fintype.sum_prod_type]
  rw [h1, h1]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [AOSym.n2AOERI_swap1234]; ring

private theorem swapXYAO_invol : ∀ a : AO, Sym.swapXYAO (Sym.swapXYAO a) = a := by decide

private theorem saoMat_swapXY (a i : AO) :
    Sym.saoMat (Sym.swapXYAO a) (Sym.swapXYSAO i) = Sym.saoMat a i := by
  fin_cases a <;> fin_cases i <;> rfl

theorem n2SAOERI_swapXY (R : ℝ) (i j k l : AO) :
    n2SAOERI R (Sym.swapXYSAO i) (Sym.swapXYSAO j) (Sym.swapXYSAO k) (Sym.swapXYSAO l) =
      n2SAOERI R i j k l := by
  rw [n2SAOERI_eq_contraction, n2SAOERI_eq_contraction]
  let sw : AO ≃ AO := ⟨Sym.swapXYAO, Sym.swapXYAO, swapXYAO_invol, swapXYAO_invol⟩
  symm
  refine Fintype.sum_equiv sw _ _ fun a => Fintype.sum_equiv sw _ _ fun b =>
    Fintype.sum_equiv sw _ _ fun c => Fintype.sum_equiv sw _ _ fun d => ?_
  dsimp only [sw, Equiv.coe_fn_mk]
  rw [saoMat_swapXY, saoMat_swapXY, saoMat_swapXY, saoMat_swapXY, AOSym.n2AOERI_swapXY]

private def saoXPar (i : AO) : ℕ := if i = 6 ∨ i = 9 then 1 else 0
private def saoYPar (i : AO) : ℕ := if i = 7 ∨ i = 8 then 1 else 0
private def saoZPar (i : AO) : ℕ := if i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 then 1 else 0

private theorem sao_not_allowed_parity :
    ∀ i j k l : AO, Sym.saoAllowed i j k l = false →
      (saoXPar i + saoXPar j + saoXPar k + saoXPar l) % 2 = 1 ∨
      (saoYPar i + saoYPar j + saoYPar k + saoYPar l) % 2 = 1 ∨
      (saoZPar i + saoZPar j + saoZPar k + saoZPar l) % 2 = 1 := by
  decide +kernel

private theorem saoMat_axis_x (a i : AO) (h : Sym.saoMat a i ≠ 0) :
    (if Atom.axis a = 1 then 1 else 0) = saoXPar i := by
  fin_cases a <;> fin_cases i <;> simp_all [Sym.saoMat, Sym.saoDef, Atom.axis, saoXPar]

private theorem saoMat_axis_y (a i : AO) (h : Sym.saoMat a i ≠ 0) :
    (if Atom.axis a = 2 then 1 else 0) = saoYPar i := by
  fin_cases a <;> fin_cases i <;> simp_all [Sym.saoMat, Sym.saoDef, Atom.axis, saoYPar]

private theorem saoMat_invAO (a i : AO) :
    Sym.saoMat (invAO a) i = (if saoZPar i = 0 then (1 : ℝ) else -1) * invSign a * Sym.saoMat a i := by
  fin_cases a <;> fin_cases i <;>
    simp [Sym.saoMat, Sym.saoDef, invAO, invSign, Atom.axis, saoZPar]

private theorem invAO_invol : ∀ a : AO, invAO (invAO a) = a := by decide

private theorem invSign_prod_eq (a b c d : AO) :
    invSign a * invSign b * invSign c * invSign d =
      if AOSym.invSignBool a b c d then 1 else -1 := by
  have hax : ∀ x : AO, Atom.axis x = 3 ∨ Atom.axis x ≠ 3 := fun x => eq_or_ne _ _
  rcases hax a with ha | ha <;> rcases hax b with hb | hb <;>
    rcases hax c with hc | hc <;> rcases hax d with hd | hd <;>
    simp [invSign, AOSym.invSignBool, ha, hb, hc, hd]

theorem n2SAOERI_eq_zero_of_not_allowed (R : ℝ) {i j k l : AO}
    (h : Sym.saoAllowed i j k l = false) : n2SAOERI R i j k l = 0 := by
  rcases sao_not_allowed_parity i j k l h with hx | hy | hz
  · rw [n2SAOERI_eq_contraction]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases h0 : Sym.saoMat a i = 0 ∨ Sym.saoMat b j = 0 ∨ Sym.saoMat c k = 0 ∨ Sym.saoMat d l = 0
    · rcases h0 with h1 | h1 | h1 | h1 <;> simp [h1]
    · push Not at h0
      have hxa := saoMat_axis_x a i h0.1
      have hxb := saoMat_axis_x b j h0.2.1
      have hxc := saoMat_axis_x c k h0.2.2.1
      have hxd := saoMat_axis_x d l h0.2.2.2
      rw [AOSym.n2AOERI_odd_x R (by omega), mul_zero]
  · rw [n2SAOERI_eq_contraction]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    by_cases h0 : Sym.saoMat a i = 0 ∨ Sym.saoMat b j = 0 ∨ Sym.saoMat c k = 0 ∨ Sym.saoMat d l = 0
    · rcases h0 with h1 | h1 | h1 | h1 <;> simp [h1]
    · push Not at h0
      have hya := saoMat_axis_y a i h0.1
      have hyb := saoMat_axis_y b j h0.2.1
      have hyc := saoMat_axis_y c k h0.2.2.1
      have hyd := saoMat_axis_y d l h0.2.2.2
      rw [AOSym.n2AOERI_odd_y R (by omega), mul_zero]
  · have hneg : n2SAOERI R i j k l = -n2SAOERI R i j k l := by
      conv_lhs => rw [n2SAOERI_eq_contraction]
      let iv : AO ≃ AO := ⟨invAO, invAO, invAO_invol, invAO_invol⟩
      have hre : ∑ a : AO, ∑ b : AO, ∑ c : AO, ∑ d : AO,
            Sym.saoMat a i * Sym.saoMat b j * Sym.saoMat c k * Sym.saoMat d l * n2AOERI R a b c d =
          ∑ a : AO, ∑ b : AO, ∑ c : AO, ∑ d : AO,
            Sym.saoMat (invAO a) i * Sym.saoMat (invAO b) j * Sym.saoMat (invAO c) k *
              Sym.saoMat (invAO d) l * n2AOERI R (invAO a) (invAO b) (invAO c) (invAO d) :=
        by
          symm
          exact Fintype.sum_equiv iv _ _ fun a => Fintype.sum_equiv iv _ _ fun b =>
            Fintype.sum_equiv iv _ _ fun c => Fintype.sum_equiv iv _ _ fun d => rfl
      rw [hre, n2SAOERI_eq_contraction, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [saoMat_invAO, saoMat_invAO, saoMat_invAO, saoMat_invAO, AOSym.n2AOERI_inv]
      have hzprod : (if saoZPar i = 0 then (1 : ℝ) else -1) *
          (if saoZPar j = 0 then 1 else -1) * (if saoZPar k = 0 then 1 else -1) *
          (if saoZPar l = 0 then 1 else -1) = -1 := by
        have h01 : ∀ x : AO, saoZPar x = 0 ∨ saoZPar x = 1 := fun x => by
          unfold saoZPar; split_ifs <;> simp
        rcases h01 i with hi | hi <;> rcases h01 j with hj | hj <;>
          rcases h01 k with hk | hk <;> rcases h01 l with hl | hl <;>
          simp_all
      have hinvsq : (invSign a * invSign b * invSign c * invSign d) *
          (if AOSym.invSignBool a b c d then (1 : ℝ) else -1) = 1 := by
        rw [invSign_prod_eq]; split_ifs <;> norm_num
      calc ((if saoZPar i = 0 then (1 : ℝ) else -1) * invSign a * Sym.saoMat a i) *
            ((if saoZPar j = 0 then 1 else -1) * invSign b * Sym.saoMat b j) *
            ((if saoZPar k = 0 then 1 else -1) * invSign c * Sym.saoMat c k) *
            ((if saoZPar l = 0 then 1 else -1) * invSign d * Sym.saoMat d l) *
            ((if AOSym.invSignBool a b c d then 1 else -1) * n2AOERI R a b c d)
          = ((if saoZPar i = 0 then (1 : ℝ) else -1) * (if saoZPar j = 0 then 1 else -1) *
              (if saoZPar k = 0 then 1 else -1) * (if saoZPar l = 0 then 1 else -1)) *
            ((invSign a * invSign b * invSign c * invSign d) *
              (if AOSym.invSignBool a b c d then 1 else -1)) *
            (Sym.saoMat a i * Sym.saoMat b j * Sym.saoMat c k * Sym.saoMat d l *
              n2AOERI R a b c d) := by ring
        _ = (-1) * 1 * (Sym.saoMat a i * Sym.saoMat b j * Sym.saoMat c k * Sym.saoMat d l *
              n2AOERI R a b c d) := by rw [hzprod, hinvsq]
        _ = -(Sym.saoMat a i * Sym.saoMat b j * Sym.saoMat c k * Sym.saoMat d l *
              n2AOERI R a b c d) := by ring
    linarith

-- ============================================================================
-- 4. Assembled 2-Subinterval Degree-7 Envelopes for All 10,000 D2h SAO ERIs
-- ============================================================================

def selectPoly (i : AO) (f : AO → List ℤ) : List ℤ :=
  let d := Sym.saoDef i
  polyAdd (f d.1) (polyScale (if d.2.2 then 1 else -1) (f d.2.1))

theorem selectPoly_length (i : AO) (f : AO → List ℤ) (hf : ∀ a, (f a).length ≤ 8) :
    (selectPoly i f).length ≤ 8 := by
  unfold selectPoly
  have h1 := polyAdd_length (f (Sym.saoDef i).1)
    (polyScale (if (Sym.saoDef i).2.2 then 1 else -1) (f (Sym.saoDef i).2.1))
  have h2 := polyScale_length (if (Sym.saoDef i).2.2 then 1 else -1) (f (Sym.saoDef i).2.1)
  have ha := hf (Sym.saoDef i).1
  have hb := hf (Sym.saoDef i).2.1
  exact h1.trans (max_le ha (h2.trans hb))

theorem selectPoly_val (x : ℝ) (i : AO) (f : AO → List ℤ) :
    TM.value x (selectPoly i f) =
      TM.value x (f (Sym.saoDef i).1) +
        (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * TM.value x (f (Sym.saoDef i).2.1) := by
  unfold selectPoly
  rw [value_polyAdd, value_polyScale]
  cases (Sym.saoDef i).2.2 <;> simp

def saoEriCoeff (s : SubInt) (i j k l : AO) : List ℤ :=
  if Sym.saoAllowed i j k l then
    selectPoly i fun a => selectPoly j fun b => selectPoly k fun c => selectPoly l fun d =>
      aoEriCoeff s a b c d
  else []

def saoEriEval (s : SubInt) (i j k l : AO) (R : ℝ) : ℝ :=
  TM.value (coordSub s R) (saoEriCoeff s i j k l) / (D : ℝ)

private theorem select_real_expand (i : AO) (g : AO → ℝ) :
    ∑ a : AO, Sym.saoMat a i * g a =
      g (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * g (Sym.saoDef i).2.1 := by
  fin_cases i <;> simp [Sym.saoMat, Sym.saoDef, Fin.sum_univ_succ]

private theorem select_err_bound {i : AO} {f g : AO → ℝ} {ε : ℝ}
    (h : ∀ a : AO, |f a - g a| ≤ ε) :
    |(f (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * f (Sym.saoDef i).2.1) -
     (g (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * g (Sym.saoDef i).2.1)| ≤
      2 * ε := by
  have heq : (f (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * f (Sym.saoDef i).2.1) -
      (g (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * g (Sym.saoDef i).2.1) =
      (f (Sym.saoDef i).1 - g (Sym.saoDef i).1) +
        (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * (f (Sym.saoDef i).2.1 - g (Sym.saoDef i).2.1) := by
    ring
  rw [heq]
  have hsgn : |(if (Sym.saoDef i).2.2 then (1 : ℝ) else -1)| = 1 := by
    cases (Sym.saoDef i).2.2 <;> norm_num
  calc |(f (Sym.saoDef i).1 - g (Sym.saoDef i).1) +
        (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * (f (Sym.saoDef i).2.1 - g (Sym.saoDef i).2.1)|
      ≤ |f (Sym.saoDef i).1 - g (Sym.saoDef i).1| +
          |(if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * (f (Sym.saoDef i).2.1 - g (Sym.saoDef i).2.1)| :=
        abs_add_le _ _
    _ = |f (Sym.saoDef i).1 - g (Sym.saoDef i).1| + |f (Sym.saoDef i).2.1 - g (Sym.saoDef i).2.1| := by
        rw [abs_mul, hsgn, one_mul]
    _ ≤ ε + ε := add_le_add (h _) (h _)
    _ = 2 * ε := by ring

attribute [local irreducible] Atom.two aoEriCoeff in
theorem n2SAOERI_env_sound {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j k l : AO) :
    (saoEriCoeff s i j k l).length ≤ 8 ∧
    |n2SAOERI R i j k l - saoEriEval s i j k l R| ≤ 2 / 1000000000 := by
  by_cases ha : Sym.saoAllowed i j k l = true
  · have hlen : (saoEriCoeff s i j k l).length ≤ 8 := by
      unfold saoEriCoeff; simp only [ha, ite_true]
      exact selectPoly_length i _ fun a => selectPoly_length j _ fun b =>
        selectPoly_length k _ fun c => selectPoly_length l _ fun d => aoEriCoeff_length s a b c d
    refine ⟨hlen, ?_⟩
    -- Expand both n2SAOERI and saoEriEval as 4-nested binary sums
    have hL : n2SAOERI R i j k l =
        (let f4 a b c := n2AOERI R a b c (Sym.saoDef l).1 +
            (if (Sym.saoDef l).2.2 then (1 : ℝ) else -1) * n2AOERI R a b c (Sym.saoDef l).2.1
         let f3 a b := f4 a b (Sym.saoDef k).1 +
            (if (Sym.saoDef k).2.2 then (1 : ℝ) else -1) * f4 a b (Sym.saoDef k).2.1
         let f2 a := f3 a (Sym.saoDef j).1 +
            (if (Sym.saoDef j).2.2 then (1 : ℝ) else -1) * f3 a (Sym.saoDef j).2.1
         f2 (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * f2 (Sym.saoDef i).2.1) := by
      unfold n2SAOERI Sym.saoERIF
      dsimp only
      simp only [Sym.select_val, select_real_expand]
      rfl
    have hR' : saoEriEval s i j k l R =
        (let g4 a b c := aoEriEval s a b c (Sym.saoDef l).1 R +
            (if (Sym.saoDef l).2.2 then (1 : ℝ) else -1) * aoEriEval s a b c (Sym.saoDef l).2.1 R
         let g3 a b := g4 a b (Sym.saoDef k).1 +
            (if (Sym.saoDef k).2.2 then (1 : ℝ) else -1) * g4 a b (Sym.saoDef k).2.1
         let g2 a := g3 a (Sym.saoDef j).1 +
            (if (Sym.saoDef j).2.2 then (1 : ℝ) else -1) * g3 a (Sym.saoDef j).2.1
         g2 (Sym.saoDef i).1 + (if (Sym.saoDef i).2.2 then (1 : ℝ) else -1) * g2 (Sym.saoDef i).2.1) := by
      unfold saoEriEval saoEriCoeff aoEriEval
      simp only [ha, ite_true, selectPoly_val, add_div, mul_div_assoc]
    rw [hL, hR']
    have h4 (a b c : AO) :
        |(n2AOERI R a b c (Sym.saoDef l).1 +
            (if (Sym.saoDef l).2.2 then (1 : ℝ) else -1) * n2AOERI R a b c (Sym.saoDef l).2.1) -
         (aoEriEval s a b c (Sym.saoDef l).1 R +
            (if (Sym.saoDef l).2.2 then (1 : ℝ) else -1) * aoEriEval s a b c (Sym.saoDef l).2.1 R)| ≤
          2 * (1 / 10000000000) :=
      select_err_bound (i := l) (f := n2AOERI R a b c) (g := fun d => aoEriEval s a b c d R)
        fun d => (n2AOERI_env_sound hR a b c d).2
    have h3 (a b : AO) := select_err_bound (i := k) fun c => h4 a b c
    have h2 (a : AO) := select_err_bound (i := j) fun b => h3 a b
    have h1 := select_err_bound (i := i) fun a => h2 a
    exact h1.trans (by norm_num)
  · have hf : Sym.saoAllowed i j k l = false := Bool.eq_false_iff.mpr ha
    refine ⟨by simp [saoEriCoeff, hf], ?_⟩
    rw [n2SAOERI_eq_zero_of_not_allowed R hf]
    simp only [saoEriEval, saoEriCoeff, hf, Bool.false_eq_true, ite_false, TM.value, zero_div,
      sub_zero, abs_zero]
    norm_num

theorem n2SAOERI_env_sound_1e8 {s : SubInt} {R : ℝ} (hR : R ∈ subNeighborhood s) (i j k l : AO) :
    (saoEriCoeff s i j k l).length ≤ 8 ∧
    |n2SAOERI R i j k l - saoEriEval s i j k l R| ≤ 1 / 100000000 := by
  have h := n2SAOERI_env_sound hR i j k l
  exact ⟨h.1, h.2.trans (by norm_num)⟩

-- ============================================================================
-- 5. Verified Exact Symmetry Counts
-- ============================================================================

private def lePair (a b c d : AO) : Bool :=
  decide (10 * a.val + b.val ≤ 10 * c.val + d.val)

private def leQuartet (p q : Sym.Quartet) : Bool :=
  let x := (10 * p.1.1.val + p.1.2.val) * 100 + (10 * p.2.1.val + p.2.2.val)
  let y := (10 * q.1.1.val + q.1.2.val) * 100 + (10 * q.2.1.val + q.2.2.val)
  decide (x ≤ y)

def saoPairNonzeroCount : ℕ :=
  ((List.finRange 10).flatMap fun i =>
    (List.finRange 10).filterMap fun j =>
      if i ≤ j ∧ Sym.irrep i = Sym.irrep j then some (i, j) else none).length

def saoPairUniqueCount : ℕ :=
  ((List.finRange 10).flatMap fun i =>
    (List.finRange 10).filterMap fun j =>
      if i ≤ j ∧ Sym.irrep i = Sym.irrep j ∧
          lePair i j (min (Sym.swapXYSAO i) (Sym.swapXYSAO j))
            (max (Sym.swapXYSAO i) (Sym.swapXYSAO j)) = true
      then some (i, j) else none).length

def saoEriNonzeroCount : ℕ :=
  ((List.finRange 10).flatMap fun i =>
    (List.finRange 10).flatMap fun j =>
      (List.finRange 10).flatMap fun k =>
        (List.finRange 10).filterMap fun l =>
          if i ≤ j ∧ k ≤ l ∧ lePair i j k l = true ∧ Sym.saoAllowed i j k l = true
          then some ((i, j), (k, l)) else none).length

def saoEriUniqueCount : ℕ :=
  ((List.finRange 10).flatMap fun i =>
    (List.finRange 10).flatMap fun j =>
      (List.finRange 10).flatMap fun k =>
        (List.finRange 10).filterMap fun l =>
          if i ≤ j ∧ k ≤ l ∧ lePair i j k l = true ∧ Sym.saoAllowed i j k l = true ∧
              leQuartet ((i, j), (k, l))
                (Sym.sort4 (Sym.swapXYSAO i) (Sym.swapXYSAO j)
                  (Sym.swapXYSAO k) (Sym.swapXYSAO l)) = true
          then some ((i, j), (k, l)) else none).length

set_option maxHeartbeats 10000000 in
theorem n2_integral_counts_ok :
    saoPairNonzeroCount = 16 ∧
    saoPairUniqueCount = 14 ∧
    FastERI.oneCenterIdxs.length = 24 ∧
    (CCN2ERI1.idxs.length + CCN2ERI2.idxs.length + CCN2ERI3.idxs.length +
      CCN2ERI4.idxs.length + CCN2ERI5.idxs.length + CCN2ERI6.idxs.length) = 175 ∧
    saoEriNonzeroCount = 292 ∧
    saoEriUniqueCount = 211 := by
  decide +kernel

end
end W4_CoupledCluster.CCN2AllERIs
