module

public import FormalChemResearch.CoupledCluster.SD.Singles

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable {d v p q k : ℕ} {R : Type*} [CommRing R]

theorem invCount_swap {n : ℕ} {I J : Finset (Fin n)} (h : Disjoint I J) :
    invCount I J + invCount J I = I.card * J.card := by
  simp only [invCount, FormalChemResearch.CoupledCluster.inversions, Finset.card_filter]
  rw [Finset.sum_comm (s := J) (t := I), ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ I, ∑ _j ∈ J, 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun e => Finset.disjoint_left.mp h hi (e.symm ▸ hj)
      rcases lt_or_gt_of_ne hij with e | e <;> simp [e, e.not_gt]
    _ = _ := by simp

theorem crossing_sign (a : Exc d v p) (b : Exc d v q)
    (h₁ : Disjoint a.1.val b.1.val) (h₂ : Disjoint a.2.val b.2.val) :
    (-1 : R)^crossings a b = (-1 : R)^crossings b a := by
  have e : crossings a b + crossings b a = 2 * (p*q) := by
    unfold crossings
    rw [add_add_add_comm, invCount_swap h₁, invCount_swap h₂, a.1.property, a.2.property,
      b.1.property, b.2.property, two_mul]
  have h : (-1 : R)^crossings a b * (-1 : R)^crossings b a = 1 := by
    rw [← pow_add, e, pow_mul]; simp
  calc
    _ = (-1 : R)^crossings a b * ((-1 : R)^crossings b a * (-1 : R)^crossings b a) := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    _ = _ := by rw [← mul_assoc, h, one_mul]

abbrev Part (z : Exc d v k) (p : ℕ) := Subtype fun a : Exc d v p => inside a z

def partSwap (hk : k = p+q) (z : Exc d v k) : Part z p ≃ Part z q where
  toFun := fun a => ⟨rest a.1 z a.2 hk, Finset.sdiff_subset, Finset.sdiff_subset⟩
  invFun := fun b => ⟨rest b.1 z b.2 (hk.trans (add_comm _ _)), Finset.sdiff_subset,
    Finset.sdiff_subset⟩
  left_inv a := Subtype.ext (Prod.ext (Subtype.ext (Finset.sdiff_sdiff_eq_self a.property.1))
    (Subtype.ext (Finset.sdiff_sdiff_eq_self a.property.2)))
  right_inv a := Subtype.ext (Prod.ext (Subtype.ext (Finset.sdiff_sdiff_eq_self a.property.1))
    (Subtype.ext (Finset.sdiff_sdiff_eq_self a.property.2)))

theorem wedge_eq_sum (hk : k = p+q) (A : Exc d v p → R) (B : Exc d v q → R)
    (z : Exc d v k) :
    wedge hk A B z = ∑ a : Part z p,
      (-1 : R)^crossings a.val (partSwap hk z a).val * (A a.val * B (partSwap hk z a).val) := by
  rw [wedge, ← Fintype.sum_subtype_add_sum_subtype (fun a : Exc d v p => inside a z)]
  conv_rhs => rw [← add_zero (∑ a : Part z p, _)]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [dite_eq_left a.property]
    rfl
  · apply Finset.sum_eq_zero
    intro a _
    rw [dite_eq_right a.property]

theorem wedge_comm (hk : k = p+q) (A : Exc d v p → R) (B : Exc d v q → R)
    (z : Exc d v k) :
    wedge hk A B z = wedge (hk.trans (add_comm _ _)) B A z := by
  rw [wedge_eq_sum, wedge_eq_sum]
  refine Fintype.sum_equiv (partSwap hk z) _ _ fun a => ?_
  have he : partSwap (hk.trans (add_comm _ _)) z (partSwap hk z a) = a :=
    (partSwap hk z).symm_apply_apply a
  rw [he, crossing_sign a.val (partSwap hk z a).val Finset.disjoint_sdiff Finset.disjoint_sdiff,
    mul_comm (A a.val)]

variable (K : Type*) [Field K]

def dividedSquare (b : Exc d v 2) : Poly K d v :=
  C (2⁻¹ : K) * wedge (p := 1) rfl (S K) (S K) b

def centered (b : Exc d v 2) : Poly K d v :=
  C (3⁻¹ : K) * dividedSquare K b - D K b

variable [CharZero K]

theorem exterior_two (b : Exc d v 2) :
    exterior K d v 2 b = dividedSquare K b - D K b := by
  have h : wedge (show 2 = 2+0 from rfl) (D K) (exterior K d v 0) b = D K b := by
    unfold wedge
    rw [Finset.sum_eq_single b]
    · rw [dite_eq_left ((inside_self_iff _ _).mpr rfl)]
      simp [crossings, invCount, complement, CoupledCluster.inversions, rest, exterior]
    · intro a _ he
      rw [dite_eq_right (mt (inside_self_iff a b).mp he)]
    · simp
  have hs : exterior K d v 1 = S K := by funext; rw [exterior]
  rw [exterior, h, hs, dividedSquare, Nat.cast_zero, zero_add, mul_sub,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0), map_one, one_mul]

theorem exterior_three (z : Exc d v 3) :
    exterior K d v 3 z = wedge rfl (S K) (centered K) z := by
  have hs : exterior K d v 1 = S K := by funext; rw [exterior]
  rw [exterior, hs, wedge_comm (show 1+2 = 2+1 from rfl) (D K), Nat.cast_one,
    show (1:K)+2 = 3 by norm_num]
  unfold wedge
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · rename_i h
    have hb : exterior K d v (1+1) (rest a z h (show 3 = 1+(1+1) from rfl)) =
        dividedSquare K (rest a z h (show 3 = 1+2 from rfl)) - D K (rest a z h rfl) :=
      exterior_two K _
    rw [hb, centered]
    have he : C (3 : K)⁻¹ * (3 : Poly K d v) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (C : K →+* Poly K d v) (inv_mul_cancel₀ (by norm_num : (3:K) ≠ 0))
    rw [map_ofNat]
    linear_combination -(-1 : Poly K d v)^crossings a (rest a z (by assumption) (show 3 = 1+2 from rfl)) *
      S K a * D K (rest a z (by assumption) (show 3 = 1+2 from rfl)) * he
  · simp

end FormalChemResearch.CCSD
