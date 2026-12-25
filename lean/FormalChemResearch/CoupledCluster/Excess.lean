module

public import FormalChemResearch.CoupledCluster.Chart
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace FormalChemResearch.CoupledCluster

def four (d n : ℕ) : Prop := (d = 3 ∧ 6 ≤ n ∧ n ≤ 8) ∨ (d = 4 ∧ n = 8)

def variableCount (d v : ℕ) := d*v + d.choose 2 * v.choose 2

def count (d v : ℕ) := ∑ i ∈ Finset.range (d-2), d.choose (i+3) * v.choose (i+3)

theorem triples_dominate {d v : ℕ} (hd : 3 ≤ d) (hv : d ≤ v) (hne : ¬four d (d+v)) :
    d*v < d.choose 3 * v.choose 3 := by
  unfold four at hne
  have ratio : 9 < (d-1).choose 2 * (v-1).choose 2 := by
    rcases (show (d = 3 ∧ 6 ≤ v) ∨ (4 ≤ d ∧ 5 ≤ v) by omega) with h | h
    · exact lt_of_lt_of_le (by decide : 9 < Nat.choose 2 2 * Nat.choose 5 2)
        (Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega)))
    · exact lt_of_lt_of_le (by decide : 9 < Nat.choose 3 2 * Nat.choose 4 2)
        (Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega)))
  have id (n : ℕ) (hn : 0 < n) : n * (n-1).choose 2 = n.choose 3 * 3 := by
    simpa only [Nat.sub_add_cancel hn] using Nat.add_one_mul_choose_eq (n-1) 2
  have h := Nat.mul_lt_mul_of_pos_left ratio (show 0 < d*v from Nat.mul_pos (by omega) (by omega))
  rw [show d*v*((d-1).choose 2 * (v-1).choose 2) =
      d*(d-1).choose 2 * (v*(v-1).choose 2) by ring, id d (by omega), id v (by omega)] at h
  linarith

theorem triples_quads {d v : ℕ} (hd : 3 ≤ d) :
    d.choose 3 * v.choose 3 + d.choose 4 * v.choose 4 ≤ count d v := by
  by_cases h : d = 3
  · subst d
    simp [count]
  have e : Finset.range 2 ⊆ Finset.range (d-2) := Finset.range_mono (by omega)
  unfold count
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  simp [Finset.sum_range_succ]

theorem ccsd_strict_excess (K : Type*) [Field K] {d n : ℕ}
    (hd : 3 ≤ d) (hn : 2*d ≤ n) (hne : ¬four d n) :
    (variableCount d (n-d) : WithBot ℕ∞) <
      reducedDim (equations d (n-d) K) + count d (n-d) := by
  let v := n-d
  have ht := triples_dominate (v := v) hd (by unfold v; omega)
    (by rw [show d+v = n by unfold v; omega]; exact hne)
  have hc : d*v + d.choose 4 * v.choose 4 + 1 ≤ count d v :=
    by have := triples_quads (v := v) hd; omega
  have h := slice_bound d v K
  calc
    _ < ((variableCount d v : ℕ) : WithBot ℕ∞) + 1 := by
      change (variableCount d v : WithBot ℕ∞) < _
      exact_mod_cast Nat.lt_succ_self (variableCount d v)
    _ ≤ _ := by
      refine (add_le_add_left h 1).trans ?_
      rw [add_assoc]
      exact add_le_add_right (by exact_mod_cast hc) _

theorem ccsd_necessary (K : Type*) [Field K] {d n : ℕ}
    (hd : 3 ≤ d) (hn : 2*d ≤ n)
    (h : reducedDim (equations d (n-d) K) + count d (n-d) = variableCount d (n-d)) :
    four d n := by
  by_contra he
  exact (ccsd_strict_excess K hd hn he).ne h.symm

theorem z511_count : variableCount 5 6 = 180 ∧ count 5 6 = 281 := by
  simp [variableCount, count, Finset.sum_range_succ]
  decide

end FormalChemResearch.CoupledCluster
