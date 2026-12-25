module

public import FormalChemResearch.CoupledCluster.SD.Singles
public import FormalChemResearch.CoupledCluster.SD.Dimension

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable {d v : ℕ}

def ciPairs : Finset (ℕ × ℕ) := insert (3,3) {(3,4), (3,5), (4,4)}

/-- Expected codimension for the specified CCSD equations. Addition avoids
truncation of negative expected dimensions by natural-number subtraction. -/
def IsCompleteIntersection {K : Type*} [Field K] (Z : Set (Var d v → K)) : Prop :=
  Eq (krullDim Z + ccsdEqs d v) (ccsdVars d v)

theorem triples_dominate (hd : 3 ≤ d) (hv : d ≤ v) (h : (d,v) ∉ ciPairs) :
    d*v < d.choose 3 * v.choose 3 := by
  simp only [ciPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  by_cases he : d = 3
  · subst d
    have hv6 : 6 ≤ v := by omega
    have hb : 3*v < v.choose 3 := by
      induction v, hv6 using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have hh : 15 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
        rw [show 3 = Nat.succ 2 from rfl, Nat.choose_succ_succ, show Nat.succ 2 = 3 from rfl]
        omega
    simpa using hb
  · have hd4 : 4 ≤ d := by omega
    have hv5 : 5 ≤ v := by omega
    have hh : d ≤ d.choose 3 := by
      clear hv h he
      induction d, hd4 using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have : 6 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
        rw [show 3 = Nat.succ 2 from rfl, Nat.choose_succ_succ, show Nat.succ 2 = 3 from rfl]
        omega
    have hj : v < v.choose 3 := by
      clear hv h
      induction v, hv5 using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have : 10 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
        rw [show 3 = Nat.succ 2 from rfl, Nat.choose_succ_succ, show Nat.succ 2 = 3 from rfl]
        omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < d))
      (Nat.mul_le_mul_right _ hh)

theorem triples_quads_le (hd : 3 ≤ d) (hv : d ≤ v) :
    d.choose 3 * v.choose 3 + d.choose 4 * v.choose 4 ≤ ccsdEqs d v := by
  by_cases he : d = 3
  · subst d
    simp [ccsdEqs, min_eq_left hv]
  · have hs : ({3,4} : Finset ℕ) ⊆ Finset.Icc 3 (min d v) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      omega
    simpa [ccsdEqs] using
      (Finset.sum_le_sum_of_subset (f := fun k => d.choose k * v.choose k) hs)

variable (K : Type*) [Field K]

theorem ccsd_not_ci_of_eqs_gt_vars (h : ccsdVars d v < ccsdEqs d v) :
    ¬ IsCompleteIntersection (ccsdZeroLocus K d v) := by
  unfold IsCompleteIntersection
  omega

theorem ccsd_krull_lower [IsAlgClosed K] (d v : ℕ) :
    ccsdVars d v ≤ krullDim (ccsdZeroLocus K d v) + ccsdEqs d v := by
  have h := krullDim_zeroLocus_lower (ccsdEquations K d v)
    ((mem_ccsdZeroLocus K _).mp (zero_mem K d v))
  rw [card_eqIndex, card_var] at h
  exact h

def restrictedEquations (d v : ℕ) : Exc d v 1 ⊕ Exc d v 4 → Poly K d v :=
  fun i => Sum.elim (S K) (wedge rfl (D K) (D K)) i

theorem restricted_eq (d v : ℕ) :
    zeroLocus K (Ideal.span (Set.range (restrictedEquations K d v))) = ccdZeroLocus K d v := by
  ext x
  rw [zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval, Sum.forall,
    restrictedEquations, Sum.elim_inl, Sum.elim_inr, S, eval_X, map_wedge]
  have h : eval x ∘ D K = x ∘ Sum.inr := by ext; simp [D]
  rw [h]
  rfl

variable [CharZero K]

theorem krullDim_param {ι τ : Type} [Fintype ι] [Fintype τ]
    (f : ι → MvPolynomial τ K) (g : τ → ι) (hg : ∀ i, f (g i) = X i) :
    krullDim (Set.range (fun y : τ → K => fun i => eval y (f i))) = Fintype.card τ := by
  let F := aeval (R := K) f
  have hs : Function.Surjective F := by
    have h : F.comp (rename g) = AlgHom.id K (MvPolynomial τ K) := by
      ext i
      simp [F, hg]
    exact fun p => ⟨rename g p, DFunLike.congr_fun h p⟩
  have he : vanishingIdeal K (Set.range (fun y : τ → K => fun i => eval y (f i))) =
      RingHom.ker F := by
    ext p
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker, MvPolynomial.funext_iff]
    simp only [Set.forall_mem_range, map_zero, F, ← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
  unfold krullDim
  rw [he, ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]
  simp

theorem singles_off_dim (d v : ℕ) :
    krullDim (singlesOff K d v) = d.choose 2 * v.choose 2 := by
  let f : Var d v → MvPolynomial (Exc d v 2) K := Sum.elim (fun _ => 0) X
  have he : singlesOff K d v = Set.range (fun y => fun i => eval y (f i)) := by
    ext x
    constructor
    · intro hx
      refine ⟨x ∘ Sum.inr, ?_⟩
      funext i
      cases i with
      | inl a => simpa [f] using (hx a).symm
      | inr a => simp [f]
    · rintro ⟨y,rfl⟩ a
      simp [f]
  rw [he, krullDim_param K f Sum.inr (fun _ => rfl), card_exc]

theorem singles_off_three_dim (v : ℕ) :
    krullDim (singlesOff K 3 v ∩ ccsdZeroLocus K 3 v) = 3 * v.choose 2 := by
  rw [Set.inter_eq_left.mpr (singles_off_three K v), singles_off_dim]
  rfl

variable [IsAlgClosed K]

theorem singles_off_lower (d v : ℕ) :
    ccsdVars d v ≤ krullDim (singlesOff K d v ∩ ccsdZeroLocus K d v) +
      (d*v + d.choose 4 * v.choose 4) := by
  have h := krullDim_zeroLocus_lower (restrictedEquations K d v) (by
    rintro (a | a)
    · simp [restrictedEquations, S]
    · simp only [restrictedEquations, Sum.elim_inr, map_wedge]
      simp [wedge, D])
  rw [card_var, Fintype.card_sum, card_exc, card_exc, Nat.choose_one_right,
    Nat.choose_one_right, restricted_eq] at h
  rwa [ccsd_singles_off_eq_ccd]

omit [CharZero K] in
theorem ccsd_excess_of_singles_off
    (h : ccsdVars d v - ccsdEqs d v < krullDim (singlesOff K d v ∩ ccsdZeroLocus K d v)) :
    ¬ IsCompleteIntersection (ccsdZeroLocus K d v) ∧
      ∃ P ∈ (ccsdIdeal K d v).minimalPrimes,
        ccsdVars d v - ccsdEqs d v < krullDim (zeroLocus K P) := by
  have hs : ccsdVars d v - ccsdEqs d v < krullDim (ccsdZeroLocus K d v) :=
    h.trans_le (krullDim_mono Set.inter_subset_right)
  exact ⟨by unfold IsCompleteIntersection; omega, exists_excess_component _ _ hs⟩

theorem ccsd_not_ci_outside_four (hd : 3 ≤ d) (hv : d ≤ v) (h : (d,v) ∉ ciPairs) :
    ¬ IsCompleteIntersection (ccsdZeroLocus K d v) := by
  by_cases hr : ccsdVars d v < ccsdEqs d v
  · exact ccsd_not_ci_of_eqs_gt_vars K hr
  · apply (ccsd_excess_of_singles_off K _).1
    have := singles_off_lower K d v
    have := triples_dominate hd hv h
    have := triples_quads_le hd hv
    omega

end FormalChemResearch.CCSD
