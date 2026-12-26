module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster
open MvPolynomial

variable {σ ι : Type*} {K : Type*} [Field K]

private theorem height_vars (s : Finset σ) :
    (s.card : ℕ∞) ≤ (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.coe_insert]
    have := span_X_image_isPrime (R := K) (s : Set σ)
    have := span_X_image_isPrime (R := K) (insert i (s : Set σ))
    refine (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime ?_)
    refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono (Set.subset_insert _ _))) ?_
    intro h
    have hm := h (Ideal.subset_span (Set.mem_image_of_mem X
      (Set.mem_insert i (s : Set σ))))
    rw [span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at hm
    simp [hi] at hm

def reducedDim (I : Ideal (MvPolynomial σ K)) := ringKrullDim (MvPolynomial σ K ⧸ I.radical)

theorem dim_lower [Fintype σ] [Fintype ι] (f : ι → MvPolynomial σ K)
    (hf : ∀ i, f i ∈ idealOfVars σ K) (I : Ideal (MvPolynomial σ K))
    (h : I ≤ Ideal.span (Set.range f)) :
    (Fintype.card σ : WithBot ℕ∞) ≤ reducedDim I + Fintype.card ι := by
  have := isPrime_idealOfVars σ K
  have hh := height_vars (K := K) (Finset.univ : Finset σ)
  rw [Finset.card_univ, Finset.coe_univ, Set.image_univ] at hh
  have hn := Ideal.height_le_ringKrullDim_quotient_add_encard (p := idealOfVars σ K)
    (Set.range f) (Set.range_subset_iff.mpr hf)
  have hc : (Set.range f).encard ≤ Fintype.card ι := by
    rw [← Set.image_univ]
    simpa using Set.encard_image_le (f := f) (s := Set.univ)
  have hm : ringKrullDim (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) ≤ reducedDim I := by
    unfold reducedDim
    rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]
    exact Order.krullDim_le_of_strictMono (Set.inclusion
      (PrimeSpectrum.zeroLocus_anti_mono_ideal h)) (fun _ _ hlt => hlt)
  refine le_trans ?_ (hn.trans (add_le_add hm ?_))
  · exact_mod_cast hh
  · exact_mod_cast hc

end FormalChemResearch.CoupledCluster
