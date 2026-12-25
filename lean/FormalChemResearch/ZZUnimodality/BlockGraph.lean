module

public import FormalChemResearch.ZZUnimodality.ClarCover
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Polynomial
open scoped Classical

def Unimodal (p : ℕ[X]) : Prop :=
  ∃ m : ℕ, (∀ i < m, p.coeff i ≤ p.coeff (i+1)) ∧
    ∀ i ≥ m, p.coeff (i+1) ≤ p.coeff i

def LogConcave (p : ℕ[X]) : Prop :=
  ∀ i, p.coeff i * p.coeff (i+2) ≤ p.coeff (i+1)^2

theorem right_half (p : ℕ[X]) {k : ℕ} (h : p.natDegree ≤ 2*k+1) :
    (p.comp (X+1)).coeff (k+1) ≤ (p.comp (X+1)).coeff k := by
  simp only [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_one_pow, Nat.cast_id]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans h
  apply Nat.mul_le_mul_left
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

variable {V : Type} [Fintype V] [DecidableEq V]

def independentSets (G : SimpleGraph V) :=
  Finset.univ.filter fun S : Finset V => (S : Set V).Pairwise fun a b => ¬G.Adj a b

def independencePoly (G : SimpleGraph V) : ℕ[X] :=
  ∑ S ∈ independentSets G, X ^ S.card

theorem shifted_right_half {H : System} (G : SimpleGraph V)
    (h : zzPoly H = (independencePoly G).comp (X+1))
    {k : ℕ} (hk : (zzPoly H).natDegree ≤ 2*k+1) :
    (zzPoly H).coeff (k+1) ≤ (zzPoly H).coeff k := by
  rw [h] at hk ⊢
  apply right_half
  simpa [natDegree_comp] using hk

/-- A branch records the full polynomial and the polynomial with its root
clique deleted. The angular vertex and its straight extensions form a clique. -/
structure Branch where
  full : ℕ[X]
  deleted : ℕ[X]

def join (children : List Branch) (L : ℕ) : Branch :=
  let f := (children.map Branch.full).prod
  let g := (children.map Branch.deleted).prod
  ⟨f + X*g + C L*X*f, f⟩

theorem acene_shift (n : ℕ) :
    (join [] n).full.comp (X+1) = C (n+2) + C (n+1)*X := by
  simp [join, add_comp, mul_comp]
  ring

theorem acene_unimodal (n : ℕ) : Unimodal ((join [] n).full.comp (X+1)) := by
  rw [acene_shift]
  refine ⟨0, by simp, fun i _ => ?_⟩
  cases i with
  | zero => simp
  | succ j =>
    rw [coeff_add, coeff_C, coeff_C_mul_X]
    simp

end FormalChemResearch.ZZ
