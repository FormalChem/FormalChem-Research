module

public import FormalChemResearch.CoupledCluster.Excess

public section
namespace FormalChemResearch.CoupledCluster
open MvPolynomial PrimeSpectrum

theorem excess_component {σ K : Type*} [Field K] (I : Ideal (MvPolynomial σ K))
    (a b : ℕ) (h : (a : WithBot ℕ∞) < reducedDim I + b) :
    ∃ p ∈ I.minimalPrimes, (a : WithBot ℕ∞) < reducedDim p + b := by
  unfold reducedDim at h
  rw [ringKrullDim_quotient, zeroLocus_radical] at h
  have hp : Nonempty (zeroLocus (I : Set (MvPolynomial σ K))) := by
    by_contra! he
    simp [Order.krullDim_eq_iSup_height] at h
  rw [Order.krullDim_eq_iSup_coheight_of_nonempty, ← WithBot.coe_natCast,
    ← WithBot.coe_natCast, ← WithBot.coe_add, ENat.iSup_add,
    WithBot.coe_lt_coe, lt_iSup_iff] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨p, hmin, hle⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ x.val.asIdeal from x.prop)
  refine ⟨p, hmin, ?_⟩
  unfold reducedDim
  rw [ringKrullDim_quotient, zeroLocus_radical]
  have hy : (Order.coheight x : WithBot ℕ∞) ≤ Order.krullDim (zeroLocus (p : Set (MvPolynomial σ K))) := by
    rw [Order.coheight_eq_krullDim_Ici]
    let f : Set.Ici x → zeroLocus (p : Set (MvPolynomial σ K)) :=
      fun t => ⟨t.val.val, hle.trans (show x.val.asIdeal ≤ t.val.val.asIdeal from t.prop)⟩
    exact Order.krullDim_le_of_strictMono f (fun _ _ hlt => hlt)
  exact lt_of_lt_of_le (by exact_mod_cast hx) (add_le_add_left hy _)

theorem ccsd_excess_component (K : Type*) [Field K] {d n : ℕ}
    (hd : 3 ≤ d) (hn : 2*d ≤ n) (hne : ¬four d n) :
    ∃ p ∈ (equations d (n-d) K).minimalPrimes,
      (variableCount d (n-d) : WithBot ℕ∞) < reducedDim p + count d (n-d) :=
  excess_component _ _ _ (ccsd_strict_excess K hd hn hne)

end FormalChemResearch.CoupledCluster
