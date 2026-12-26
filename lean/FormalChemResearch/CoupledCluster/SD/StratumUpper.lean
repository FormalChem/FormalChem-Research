module

public import FormalChemResearch.CoupledCluster.SD.Components
public import FormalChemResearch.CoupledCluster.SD.Pivot

@[expose] public section


noncomputable section
open MvPolynomial Matrix

namespace FormalChemResearch.CCSD

variable {K ι : Type} [Field K] [Fintype ι]

theorem krull_upper_specialization (S : Set (ι → K)) (n : ℕ)
    (h : ∀ (L : Type) [Field L] [Algebra K L] (x : ι → L),
      IntermediateField.adjoin K (Set.range x) = ⊤ →
      (∀ p ∈ vanishingIdeal K S, aeval x p = 0) →
      ∀ y ∈ S, (∀ p : MvPolynomial ι K, aeval x p = 0 → aeval y p = 0) →
        Algebra.trdeg K L ≤ (n : Cardinal)) :
    krullDim S ≤ n := by
  rw [krullDim_le_iff]
  apply quotientDim_le_of_primes
  intro Q hQ hQ'
  obtain ⟨P,hp',hPQ⟩ := Ideal.exists_minimalPrimes_le hQ'
  have hp : P.IsPrime := hp'.1.1
  obtain ⟨g,hg,hiso⟩ := isolate_component _ P hp'
  obtain ⟨y,hy,hgy⟩ : ∃ y ∈ S, aeval y g ≠ 0 := by
    by_contra! hn; exact hg (hp'.1.2 hn)
  have hpy : P ≤ vanishingIdeal K {y} := by
    have hm : vanishingIdeal K {y} = RingHom.ker (aeval (R := K) y) := by
      ext a; rw [mem_vanishingIdeal_singleton_iff,RingHom.mem_ker]
    apply hiso _ (by rw [hm]; exact RingHom.ker_isPrime _)
      (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hy))
    rwa [mem_vanishingIdeal_singleton_iff]
  have hdq : ringKrullDim (MvPolynomial ι K ⧸ Q) ≤ ringKrullDim (MvPolynomial ι K ⧸ P) := by
    rw [ringKrullDim_quotient,ringKrullDim_quotient]
    exact Order.krullDim_le_of_strictMono
      (fun p => ⟨p.val, show P ≤ p.val.asIdeal from hPQ.trans p.property⟩) (fun _ _ hlt => hlt)
  apply hdq.trans
  let A := MvPolynomial ι K ⧸ P
  let L := FractionRing A
  let u := Ideal.Quotient.mkₐ K P
  let v := IsScalarTower.toAlgHom K A L
  let x := (v.comp u) ∘ X
  have he : aeval (R := K) x = v.comp u := (aeval_unique _).symm
  have hx : IntermediateField.adjoin K (Set.range x) = ⊤ := by
    have hu (a : A) : algebraMap A L a ∈ Algebra.adjoin K (Set.range x) := by
      rw [Algebra.adjoin_range_eq_range_aeval, he]
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨p,rfl⟩
    apply top_unique
    intro z _
    obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective A z
    exact IntermediateField.mem_adjoin_iff_div.mpr ⟨_,hu a,_,hu b,hab.symm⟩
  have hk (p : MvPolynomial ι K) : aeval x p = 0 ↔ p ∈ P := by
    have hinj : Function.Injective v := IsFractionRing.injective A L
    rw [he,AlgHom.comp_apply,← map_zero v,hinj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hl := h L x hx (fun p h => (hk p).mpr (hp'.1.2 h)) y hy
    (fun p h => (mem_vanishingIdeal_singleton_iff _ _).mp (hpy ((hk p).mp h)))
  obtain ⟨s,hd,ht⟩ := fg_domain_krullDim_and_trdeg K A
  have hb := (trdeg_le_of_injective v (IsFractionRing.injective A L)).trans hl
  rw [ht] at hb
  rw [hd]
  exact_mod_cast hb

variable {d v r : ℕ}

def rankStratum (K : Type) [Field K] (d v r : ℕ) :=
  {x | x ∈ ccsdZeroLocus K d v ∧ Matrix.rank (singleMatrix (x ∘ Sum.inl)) = r}

def sMinor (K : Type) [Field K] (p : Pivot (Occ d 1) (Occ v 1) r) : Poly K d v :=
  (p.block (singleMatrix (CCSD.S K))).det

theorem eval_sMinor {F : Type} [Field F] [Algebra K F] (x : Var d v → F)
    (p : Pivot (Occ d 1) (Occ v 1) r) :
    aeval x (sMinor K p) = (p.block (singleMatrix (x ∘ Sum.inl))).det := by
  rw [sMinor,← AlgHom.coe_toRingHom,RingHom.map_det]
  congr 1
  ext i j
  simp [Pivot.block,singleMatrix,CCSD.S]

theorem rank_specializes {F : Type} [Field F] [Algebra K F] (x : Var d v → F)
    (hv : ∀ p ∈ vanishingIdeal K (rankStratum K d v r), aeval x p = 0)
    (y : Var d v → K) (hy : y ∈ rankStratum K d v r)
    (hs : ∀ p : Poly K d v, aeval x p = 0 → aeval y p = 0) :
    (singleMatrix (x ∘ Sum.inl)).rank = r := by
  apply le_antisymm
  · let M := singleMatrix (x ∘ Sum.inl)
    obtain ⟨q,hq⟩ := Pivot.exists_of_rank M rfl
    by_contra! hn
    apply hq
    rw [← eval_sMinor (K := K) x q]
    apply hv
    intro z hz
    rw [eval_sMinor]
    by_contra h
    exact hn.not_ge ((q.rank_le _ h).trans hz.2.le)
  · obtain ⟨p,hp⟩ := Pivot.exists_of_rank _ hy.2
    apply p.rank_le
    rw [← eval_sMinor (K := K)]
    exact fun h => hp (by rw [← eval_sMinor (K := K)]; exact hs _ h)

theorem stratum_upper (K : Type) [Field K] (d v r n : ℕ)
    (h : ∀ (F : Type) [Field F] [Algebra K F] (x : Var d v → F),
      IntermediateField.adjoin K (Set.range x) = ⊤ →
      (∀ p ∈ ccsdIdeal K d v, aeval x p = 0) →
      (singleMatrix (x ∘ Sum.inl)).rank = r → Algebra.trdeg K F ≤ (n : Cardinal)) :
    krullDim (rankStratum K d v r) ≤ n := by
  apply krull_upper_specialization
  intro F _ _ x hx hv y hy hs
  exact h F x hx (fun p hp => hv p (fun _ hz => hz.1 p hp)) (rank_specializes x hv y hy hs)

theorem three_stratum_upper (K : Type) [Field K] [CharZero K] (v r : ℕ) :
    krullDim (rankStratum K 3 v r) ≤ stratumBound3 v r := by
  apply stratum_upper
  intro F _ _ x hx hp hr
  obtain ⟨hS,hY,_⟩ := trdeg_ccsd hx hp
  rw [← trdeg_add_eq K (IntermediateField.adjoin K (Set.range (x ∘ Sum.inl)))]
  refine (add_le_add hS hY).trans ?_
  rw [← Nat.cast_add,hr]
  have hk := kernel_three_bound (x ∘ Sum.inl)
  rw [hr] at hk
  have he : r*v + (3-r)*r + Module.finrank F (multiplySingle (x ∘ Sum.inl)).ker ≤
      stratumBound3 v r := by unfold stratumBound3; omega
  exact_mod_cast he

theorem four_stratum_upper (K : Type) [Field K] [CharZero K] (r : ℕ) :
    krullDim (rankStratum K 4 4 r) ≤ stratumBound4 r := by
  apply stratum_upper
  intro F _ _ x hx hp hr
  rw [← hr]
  exact generic_44_bound K x hx hp

end FormalChemResearch.CCSD
