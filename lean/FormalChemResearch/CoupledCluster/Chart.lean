module

public import FormalChemResearch.CoupledCluster.Dimension
public import Mathlib.Data.Set.PowersetCard

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open MvPolynomial

abbrev Exc (d v k : ℕ) := Set.powersetCard (Fin d) k × Set.powersetCard (Fin v) k
abbrev Var (d v : ℕ) := Exc d v 1 ⊕ Exc d v 2
abbrev Poly (d v : ℕ) (K : Type*) [Field K] := MvPolynomial (Var d v) K

theorem card_exc (d v k : ℕ) : Fintype.card (Exc d v k) = d.choose k * v.choose k := by
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Set.powersetCard.card, Set.powersetCard.card]
  simp

def inversions {n : ℕ} (a b : Finset (Fin n)) : ℕ :=
  ∑ i ∈ a, (b.filter (· < i)).card

variable {d v p q k : ℕ} {R : Type*} [CommRing R]

def merge (a : Exc d v p) (b : Exc d v q) (z : Exc d v k) : Prop :=
  a.1.val ∪ b.1.val = z.1.val ∧ a.2.val ∪ b.2.val = z.2.val ∧
  Disjoint a.1.val b.1.val ∧ Disjoint a.2.val b.2.val

def wedge (A : Exc d v p → R) (B : Exc d v q → R) (z : Exc d v k) : R := by
  classical
  exact ∑ a, ∑ b, if merge a b z then
    (-1 : R)^(inversions a.1.val b.1.val + inversions a.2.val b.2.val) * A a * B b else 0

theorem wedge_mem (I : Ideal R) (A : Exc d v p → R) (B : Exc d v q → R)
    (h : (∀ a, A a ∈ I) ∨ (∀ b, B b ∈ I)) (z : Exc d v k) : wedge A B z ∈ I := by
  classical
  unfold wedge
  refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
  split
  · rcases h with h | h
    · exact I.mul_mem_right _ (I.mul_mem_left _ (h a))
    · exact I.mul_mem_left _ (h b)
  · exact I.zero_mem

variable {K : Type*} [Field K]

def single (a : Exc d v 1) : Poly d v K := X (.inl a)
def double (a : Exc d v 2) : Poly d v K := X (.inr a)

def coefficient : (k : ℕ) → Exc d v k → Poly d v K
  | 0, _ => 1
  | 1, z => single z
  | 2, z => C (2 : K)⁻¹ * wedge single single z - double z
  | k+3, z => C ((k : K)+3)⁻¹ * (wedge single (coefficient (k+2)) z -
      2 * wedge double (coefficient (k+1)) z)

def equations (d v : ℕ) (K : Type*) [Field K] : Ideal (Poly d v K) :=
  Ideal.span {f | ∃ k, 3 ≤ k ∧ k ≤ d ∧ ∃ z : Exc d v k, f = coefficient k z}

def slice (d v : ℕ) (K : Type*) [Field K] : Exc d v 1 ⊕ Exc d v 4 → Poly d v K :=
  Sum.elim single (coefficient 4)

theorem slice_origin (i : Exc d v 1 ⊕ Exc d v 4) :
    slice d v K i ∈ idealOfVars (Var d v) K := by
  have h : ∀ a : Exc d v 1, single a ∈ idealOfVars (Var d v) K :=
    fun a => Ideal.subset_span ⟨Sum.inl a, rfl⟩
  have g : ∀ a : Exc d v 2, double a ∈ idealOfVars (Var d v) K :=
    fun a => Ideal.subset_span ⟨Sum.inr a, rfl⟩
  cases i with
  | inl i => exact h i
  | inr i =>
    change coefficient (K := K) 4 i ∈ idealOfVars (Var d v) K
    rw [coefficient]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (wedge_mem _ _ _ (.inl h) _)
      (Ideal.mul_mem_left _ _ (wedge_mem _ _ _ (.inl g) _)))

theorem slice_inclusion : equations d v K ≤ Ideal.span (Set.range (slice d v K)) := by
  let I := Ideal.span (Set.range (slice d v K))
  have h : ∀ a : Exc d v 1, single a ∈ I :=
    fun a => Ideal.subset_span ⟨.inl a, rfl⟩
  have all : ∀ k ≥ 3, ∀ z : Exc d v k, coefficient k z ∈ I := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk z
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      by_cases hm : m = 1
      · subst m
        exact Ideal.subset_span ⟨.inr z, rfl⟩
      rw [coefficient]
      refine I.mul_mem_left _ (I.sub_mem (wedge_mem _ _ _ (.inl h) _)
        (I.mul_mem_left _ (wedge_mem _ _ _ (.inr ?_) _)))
      by_cases hz : m = 0
      · subst m
        exact h
      exact ih (m+1) (by omega) (by omega)
  apply Ideal.span_le.mpr
  rintro _ ⟨k, hk, _, z, rfl⟩
  exact all k hk z

theorem slice_bound (d v : ℕ) (K : Type*) [Field K] :
    ((d*v + d.choose 2 * v.choose 2 : ℕ) : WithBot ℕ∞) ≤
      reducedDim (equations d v K) + ↑(d*v + d.choose 4 * v.choose 4 : ℕ) := by
  have h := dim_lower (slice d v K) slice_origin _ slice_inclusion
  rw [Fintype.card_sum, Fintype.card_sum, card_exc, card_exc, card_exc,
    Nat.choose_one_right, Nat.choose_one_right] at h
  exact h

end FormalChemResearch.CoupledCluster
