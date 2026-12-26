module

public import FormalChemResearch.ZZUnimodality.Catacondensed
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Polynomial

def gap (k v j : ℝ) := 1 + 2*k*v + k*(v-1)^2*(j-k+1) - (j-k*(1+v))^2

theorem choose_step (j i : ℕ) :
    (j.choose (i+1):ℝ)*(i+1) = (j.choose i:ℝ)*(j-i:ℝ) := by
  by_cases h : i ≤ j
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq j i
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < i+1), Nat.choose_eq_zero_of_lt (by omega : j < i)]
    simp

theorem gap_identity (j i : ℕ) (v : ℝ) :
    (j.choose i:ℝ)*gap (i+1) v j =
      (i+1:ℝ)^2*v^2*((j.choose (i+1):ℝ)-j.choose i) +
      (i+1:ℝ)*(i+2)*((j.choose (i+1):ℝ)-j.choose (i+2)) := by
  have h := choose_step j (i+1)
  push_cast at h
  unfold gap
  linear_combination ((j:ℝ)-i-1 - (i+1)*v^2 - (i+2)) * choose_step j i +
    (i+1:ℝ)*h

theorem noValley_of_gap (p : ℕ[X]) (i : ℕ) (v G M : ℝ) (w : ℕ → ℝ)
    (hp : p ≠ 0) (hg : 0 ≤ G)
    (hv : (∑ j ∈ p.support, (p.coeff j:ℝ)*w j*((j:ℝ)-(i+1)*(1+v))^2) ≤
      (∑ j ∈ p.support, (p.coeff j:ℝ)*w j)*M)
    (hm : ∀ j ∈ p.support, w j*G*(M-((j:ℝ)-(i+1)*(1+v))^2) <
      (j.choose i:ℝ)*gap (i+1) v j) :
    NoValley (p.comp (X+1)) i := by
  apply noValley_of_minorant p i ((i+1:ℝ)^2*v^2) ((i+1:ℝ)*(i+2))
    (by positivity) (by positivity)
    (fun j => w j*G*(M-((j:ℝ)-(i+1)*(1+v))^2)) hp
  · have h := mul_nonneg hg (sub_nonneg.mpr hv)
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum] at h
    exact h.trans_eq (Finset.sum_congr rfl fun _ _ => by ring)
  · intro j hj
    rw [← gap_identity]
    exact hm j hj

end FormalChemResearch.ZZ
