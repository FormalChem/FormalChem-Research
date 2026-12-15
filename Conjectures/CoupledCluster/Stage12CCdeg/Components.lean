import Conjectures.CoupledCluster.Stage11CCSD.Complete

/-! Components are represented by their prime vanishing ideals. -/
noncomputable section
open MvPolynomial

namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD

variable {K : Type} [Field K] [IsAlgClosed K] {d v : ℕ}

/-- On each component the maximal singles rank occurs on a dense open. -/
theorem component_rank (P : Ideal (Poly K d v)) (hp : P ∈ (ccsdIdeal K d v).minimalPrimes) :
    ∃ r ≤ d, vanishingIdeal K (rankStratum K d v r) ≤ P ∧
      krullDim (zeroLocus K P) ≤ krullDim (rankStratum K d v r) := by
  classical
  have hP := hp.1.1
  have hnon : (zeroLocus K P).Nonempty := by
    by_contra! hn
    exact hP.ne_top (by rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P,
      hn, vanishingIdeal_empty])
  let rankS (x : Var d v → K) := (singleMatrix (x ∘ Sum.inl)).rank
  have hb (x) : rankS x ≤ d := by
    simpa [Occ, Fintype.card_finset_len, rankS] using
      (singleMatrix (x ∘ Sum.inl)).rank_le_card_height
  let T := rankS '' zeroLocus K P
  have ht : T.Finite := (Set.finite_Iic d).subset (by rintro _ ⟨x,_,rfl⟩; exact hb x)
  obtain ⟨r,⟨x,hx,rfl⟩,hm⟩ := Set.exists_max_image T id ht (hnon.image rankS)
  obtain ⟨p,hp'⟩ := Pivot.exists_of_rank (singleMatrix (x ∘ Sum.inl)) rfl
  have hi : vanishingIdeal K (rankStratum K d v (rankS x)) ≤ P := by
    intro f hf
    have hn : sMinor K p ∉ P := fun h => hp' (by rw [← eval_sMinor (K := K)]; exact hx _ h)
    have h : sMinor K p * f ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
      intro y hy
      rw [map_mul, eval_sMinor]
      by_cases hz : (p.block (singleMatrix (y ∘ Sum.inl))).det = 0
      · rw [hz, zero_mul]
      have hr : rankS y = rankS x :=
        le_antisymm (hm _ ⟨y,hy,rfl⟩) (p.rank_le _ hz)
      rw [hf y ⟨zeroLocus_anti_mono hp.1.2 hy,hr⟩, mul_zero]
    exact (hP.mem_or_mem h).resolve_left hn
  refine ⟨_,hb x,hi,?_⟩
  rw [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hi)).trans
    ((krullDim_le_iff _ _).mp le_rfl)

private theorem strict_dimension {ι : Type} [Fintype ι] (P : Ideal (MvPolynomial ι K))
    (hP : P.IsPrime) (T : Set (ι → K)) (h : P < vanishingIdeal K T) (n : ℕ)
    (h₁ : krullDim (zeroLocus K P) ≤ n + 1) (h₂ : krullDim T = n + 1) : False := by
  obtain ⟨f,hf,hf'⟩ := IsConcreteLE.exists_of_lt h
  have hz := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le)
    (Ideal.Quotient.factor_surjective h.le) (r := Ideal.Quotient.mk P f)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hf'))
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hf)
  rw [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at h₁
  have h₃ : krullDim T ≤ n := by
    rw [krullDim_le_iff]
    have he := hz.trans h₁
    rw [Nat.cast_succ] at he
    generalize ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K T) = a at he ⊢
    cases a with
    | bot => exact bot_le
    | coe a =>
      rw [← WithBot.coe_one, ← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_add,
        WithBot.coe_le_coe] at he
      rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
      enat_to_nat
      omega
  omega

variable [CharZero K]

theorem ccsd_33_irreducible (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (vanishingIdeal K (ccsdZeroLocus K 3 3)).IsPrime := by
  have hp := ccsd_33_geometrically_irreducible K
  rwa [ccsdZeroLocus, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]

theorem three_irreducible (v : ℕ) (hv : v = 4 ∨ v = 5)
    (ht : (vanishingIdeal K (rankStratum K 3 v 3)).IsPrime) :
    (vanishingIdeal K (ccsdZeroLocus K 3 v)).IsPrime := by
  have hc : IsCompleteIntersection (ccsdZeroLocus K 3 v) := by
    rcases hv with rfl|rfl
    · exact ccsd_34_complete_intersection K
    · exact ccsd_35_complete_intersection K
  have htop : vanishingIdeal K (rankStratum K 3 v 3) ≤ (ccsdIdeal K 3 v).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    apply le_sInf
    intro P hp
    obtain ⟨r,hr,hi,hd⟩ := component_rank P hp
    rw [ccsd_equidimensional hc P hp] at hd
    have h := hd.trans (three_stratum_upper K v r)
    have he : r = 3 := by
      rcases hv with rfl|rfl <;> interval_cases r <;> first | rfl | (revert h; decide)
    exact he ▸ hi
  rw [ccsdZeroLocus, vanishingIdeal_zeroLocus_eq_radical]
  have hle : ccsdIdeal K 3 v ≤ vanishingIdeal K (rankStratum K 3 v 3) :=
    fun _ hp _ hx => hx.1 _ hp
  rwa [le_antisymm ((Ideal.radical_mono hle).trans_eq ht.radical) htop]

theorem component44 (P : Ideal (Poly K 4 4)) (hp : P ∈ (ccsdIdeal K 4 4).minimalPrimes) :
    ∃ r, (r = 0 ∨ r = 4) ∧ vanishingIdeal K (rankStratum K 4 4 r) ≤ P := by
  obtain ⟨r,hr,hi,h⟩ := component_rank P hp
  rw [ccsd_44_equidimensional P hp] at h
  have he : krullDim (rankStratum K 4 4 r) = 35 :=
    le_antisymm ((krullDim_mono (show rankStratum K 4 4 r ⊆ ccsdZeroLocus K 4 4 from
      fun _ hx => hx.1)).trans (ccsd_44_dimension K).le) h
  exact ⟨r,(ccsd_44_top_strata K hr).mp he,hi⟩

def stratumIdeal44 (K : Type) [Field K] (r : ℕ) := vanishingIdeal K (rankStratum K 4 4 r)

theorem distinct44 (K : Type) [Field K] [CharZero K] :
    stratumIdeal44 K 0 ≠ stratumIdeal44 K 4 := by
  obtain ⟨x,hx⟩ := stratum4_nonempty K (show 4 ≤ 4 by decide)
  obtain ⟨p,hp⟩ := Pivot.exists_of_rank _ hx.2
  have hz : sMinor K p ∈ stratumIdeal44 K 0 := by
    intro y hy
    rw [eval_sMinor]
    by_contra hn
    have h := p.rank_le _ hn
    rw [hy.2] at h
    omega
  intro he
  rw [he] at hz
  exact hp (by rw [← eval_sMinor (K := K)]; exact hz x hx)

theorem two_components_of_prime (h0 : (stratumIdeal44 K 0).IsPrime)
    (h4 : (stratumIdeal44 K 4).IsPrime) :
    (ccsdIdeal K 4 4).minimalPrimes = {stratumIdeal44 K 0, stratumIdeal44 K 4} ∧
    stratumIdeal44 K 0 ≠ stratumIdeal44 K 4 := by
  have hle (r : ℕ) : ccsdIdeal K 4 4 ≤ stratumIdeal44 K r := fun _ h _ hx => hx.1 _ h
  have hm (r : ℕ) (hr : r = 0 ∨ r = 4) (hp : (stratumIdeal44 K r).IsPrime) :
      stratumIdeal44 K r ∈ (ccsdIdeal K 4 4).minimalPrimes := by
    obtain ⟨P,hP,h⟩ := Ideal.exists_minimalPrimes_le (hle r)
    rcases h.eq_or_lt with he|hl
    · exact he ▸ hP
    · exact (strict_dimension P hP.1.1 _ hl 34 (ccsd_44_equidimensional P hP).le
        ((ccsd_44_top_strata K (by omega)).mpr hr)).elim
  refine ⟨Set.Subset.antisymm ?_ (Set.insert_subset (hm 0 (.inl rfl) h0)
    (Set.singleton_subset_iff.mpr (hm 4 (.inr rfl) h4))), distinct44 K⟩
  intro P hP
  obtain ⟨r,hr,hi⟩ := component44 P hP
  have hp : (stratumIdeal44 K r).IsPrime := by rcases hr with rfl|rfl <;> assumption
  have he : P = stratumIdeal44 K r := le_antisymm (hP.2 ⟨hp,hle r⟩ hi) hi
  rw [he]
  rcases hr with rfl|rfl <;> simp

end W4_CoupledCluster.Stage12CCdeg
