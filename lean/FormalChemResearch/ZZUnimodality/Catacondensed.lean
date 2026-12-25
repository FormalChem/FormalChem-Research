module

public import FormalChemResearch.ZZUnimodality.BlockGraph
public import FormalChemResearch.ZZUnimodality.Geometry

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Polynomial

/-- No new rise after the first strict descent. -/
theorem unimodal_of_no_reascent (p : ℕ[X])
    (h : ∀ i j : ℕ, i < j → p.coeff (i+1) < p.coeff i →
      p.coeff (j+1) ≤ p.coeff j) : Unimodal p := by
  by_cases hd : ∃ i, p.coeff (i+1) < p.coeff i
  · refine ⟨Nat.find hd, fun i hi => le_of_not_gt (Nat.find_min hd hi), ?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl | hl
    · exact (Nat.find_spec hd).le
    · exact h _ _ hl (Nat.find_spec hd)
  · push Not at hd
    refine ⟨p.natDegree+1,fun i _ => hd i, fun j hj => ?_⟩
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

def NoValley (p : ℕ[X]) (i : ℕ) : Prop :=
  p.coeff i < p.coeff (i+1) ∨ p.coeff (i+2) < p.coeff (i+1)

theorem unimodal_of_window (p : ℕ[X]) (lo hi : ℕ)
    (up : ∀ i < lo, p.coeff i ≤ p.coeff (i+1))
    (down : ∀ j ≥ hi, p.coeff (j+1) ≤ p.coeff j)
    (inside : ∀ i, lo ≤ i → i+1 < hi → NoValley p i) : Unimodal p := by
  apply unimodal_of_no_reascent
  intro i j hij hi'
  by_cases hj : hi ≤ j
  · exact down j hj
  have hl : lo ≤ i := le_of_not_gt fun h => hi'.not_ge (up i h)
  suffices h : ∀ n ≥ i, n ≤ j → p.coeff (n+1) < p.coeff n from (h j hij.le le_rfl).le
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hi'
  | succ n hn ih =>
    intro hnj
    exact (inside n (hl.trans hn) (by omega)).resolve_left (ih (by omega)).not_gt

def shiftedCoeff (p : ℕ[X]) (k : ℕ) : ℝ := (p.comp (X+1)).coeff k

theorem binomial_transform (p : ℕ[X]) (k : ℕ) :
    shiftedCoeff p k = ∑ j ∈ p.support, (p.coeff j : ℝ) * j.choose k := by
  simp [shiftedCoeff, comp_eq_sum_left, Polynomial.sum,
    coeff_X_add_one_pow]

/-- A strict minorant with nonnegative weighted sum rules out a valley. -/
theorem noValley_of_minorant (p : ℕ[X]) (i : ℕ) (A B : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (f : ℕ → ℝ) (hp : p ≠ 0)
    (hm : 0 ≤ ∑ j ∈ p.support, (p.coeff j : ℝ)*f j)
    (hg : ∀ j ∈ p.support, f j <
      A*((j.choose (i+1):ℝ) - j.choose i) + B*((j.choose (i+1):ℝ) - j.choose (i+2))) :
    NoValley (p.comp (X+1)) i := by
  have h : 0 < A*(shiftedCoeff p (i+1) - shiftedCoeff p i) +
      B*(shiftedCoeff p (i+1) - shiftedCoeff p (i+2)) := by
    simp only [binomial_transform, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply lt_of_le_of_lt hm
    apply Finset.sum_lt_sum_of_nonempty (support_nonempty.mpr hp)
    intro j hj
    have hpos : 0 < (p.coeff j:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (mem_support_iff.mp hj)
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left (hg j hj) hpos) (by ring)
  by_contra hn
  unfold NoValley at hn
  push Not at hn
  have h1 : shiftedCoeff p (i+1) ≤ shiftedCoeff p i := by
    unfold shiftedCoeff
    exact_mod_cast hn.1
  have h2 : shiftedCoeff p (i+1) ≤ shiftedCoeff p (i+2) := by
    unfold shiftedCoeff
    exact_mod_cast hn.2
  exact h.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h1))
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr h2)))

end FormalChemResearch.ZZ
