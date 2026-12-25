module

public import FormalChemResearch.CoupledCluster.SD.Classification

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

variable {K ι : Type} [Field K] [Fintype ι]

theorem point_height_ge (x : ι → K) :
    Fintype.card ι ≤ (vanishingIdeal K {x}).height := by
  let e : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
    AlgEquiv.ofAlgHom (aeval fun i => X i + C (x i)) (aeval fun i => X i - C (x i))
      (by ext i; simp) (by ext i; simp)
  have ha : (aeval (R := K) (0 : ι → K)).comp e.toAlgHom = aeval x := by
    ext i; simp [e]
  have he : vanishingIdeal K {x} = Ideal.comap e.toRingEquiv (vanishingIdeal K ({0} : Set (ι → K))) := by
    ext p
    rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff,
      ← ha]
    rfl
  rw [he, RingEquiv.height_comap]
  exact origin_height_ge K ι

theorem isolate_component {R : Type} [CommRing R] [IsNoetherianRing R] (J P : Ideal R)
    (hp : P ∈ J.minimalPrimes) :
    ∃ g ∉ P, ∀ Q : Ideal R, Q.IsPrime → J ≤ Q → g ∉ Q → P ≤ Q := by
  classical
  have : P.IsPrime := hp.1.1
  let T := J.minimalPrimes \ {P}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset
    (fun _ h => h.1)
  let := hT.fintype
  have h (Q : T) : ∃ a ∈ Q.val, a ∉ P := by
    by_contra! hn
    have hle : Q.val ≤ P := hn
    exact Q.property.2 (show Q.val = P from le_antisymm hle (hp.2 Q.property.1.1 hle))
  choose a ha haP using h
  refine ⟨∏ Q, a Q, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    exact fun ⟨Q,_,hQ⟩ => haP Q hQ
  · intro Q hQ hJ hg
    obtain ⟨U,hU,hUQ⟩ := Ideal.exists_minimalPrimes_le hJ
    by_cases he : U = P
    · exact he ▸ hUQ
    let i : T := ⟨U,hU,he⟩
    exact (hg (hUQ (U.mem_of_dvd (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ha i)))).elim

variable [IsAlgClosed K]

theorem local_height_bound {τ : Type} [Fintype τ] (f : τ → MvPolynomial ι K)
    (P : Ideal (MvPolynomial ι K)) (x : ι → K) (g : MvPolynomial ι K) (m : ℕ)
    (hJM : Ideal.span (Set.range f) ≤ vanishingIdeal K {x}) (hgx : aeval x g ≠ 0)
    (hiso : ∀ Q : Ideal (MvPolynomial ι K), Q.IsPrime →
      Ideal.span (Set.range f) ≤ Q → g ∉ Q → P ≤ Q)
    (hb : ringKrullDim (MvPolynomial ι K ⧸ P) ≤ (m : WithBot ℕ∞)) :
    Fintype.card ι ≤ m + Fintype.card τ := by
  classical
  let R := MvPolynomial ι K
  let J := Ideal.span (Set.range f)
  let M := vanishingIdeal K {x}
  have hM : M.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x,rfl⟩
  let L := Localization.AtPrime M
  let u := algebraMap R L
  have hpre : Ideal.comap u (IsLocalRing.maximalIdeal L) = M :=
    IsLocalization.AtPrime.under_maximalIdeal L M
  have hloc : ringKrullDim (L ⧸ J.map u) ≤ ringKrullDim (R ⧸ P) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient]
    have hl (q : PrimeSpectrum.zeroLocus (J.map u : Set L)) :
        P ≤ q.val.asIdeal.comap u := by
      apply hiso _ (Ideal.IsPrime.comap u) (Ideal.map_le_iff_le_comap.mp q.property)
      intro h
      have hh := Ideal.comap_mono (f := u) (IsLocalRing.le_maximalIdeal_of_isPrime q.val.asIdeal) h
      rw [hpre] at hh
      exact hgx ((mem_vanishingIdeal_singleton_iff _ _).mp hh)
    apply Order.krullDim_le_of_strictMono (fun q => ⟨PrimeSpectrum.comap u q.val, hl q⟩)
    intro p q hpq
    refine lt_of_le_not_ge (Ideal.comap_mono (show p.val.asIdeal ≤ q.val.asIdeal from hpq.le)) ?_
    intro hge
    apply hpq.not_ge
    exact (IsLocalization.orderEmbedding M.primeCompl L).le_iff_le.mp hge
  let t : Finset L := Finset.univ.image (fun i => u (f i))
  have hJmap : J.map u = Ideal.span (t : Set L) := by
    unfold J t
    rw [Ideal.map_span, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  have ht : (t : Set L) ⊆ Ring.jacobson L := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← Ideal.span_le, ← hJmap,
      Ideal.map_le_iff_le_comap, hpre]
    exact hJM
  have hd := ringKrullDim_le_ringKrullDim_quotient_add_card t ht
  rw [← hJmap, IsLocalization.AtPrime.ringKrullDim_eq_height M L] at hd
  have hc : t.card ≤ Fintype.card τ := Finset.card_image_le.trans (by simp)
  have he : (Fintype.card ι : WithBot ℕ∞) ≤
      (m : WithBot ℕ∞) + Fintype.card τ := by
    rw [← WithBot.coe_natCast]
    exact (WithBot.coe_le_coe.mpr (point_height_ge x)).trans
      (hd.trans (add_le_add (hloc.trans hb) (by exact_mod_cast hc)))
  exact_mod_cast he

theorem component_dim_lower {τ : Type} [Fintype τ] (f : τ → MvPolynomial ι K)
    (P : Ideal (MvPolynomial ι K)) (hp : P ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    Fintype.card ι ≤ krullDim (zeroLocus K P) + Fintype.card τ := by
  classical
  let J := Ideal.span (Set.range f)
  have : P.IsPrime := hp.1.1
  obtain ⟨g,hg,hiso⟩ := isolate_component J P hp
  obtain ⟨x,hx,hgx⟩ : ∃ x ∈ zeroLocus K P, aeval x g ≠ 0 := by
    by_contra! hn
    exact hg (by rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
                 exact hn)
  let M := vanishingIdeal K {x}
  have hPM : P ≤ M := by
    intro a ha
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr (hx a ha)
  apply local_height_bound f P x g _ (hp.1.2.trans hPM) hgx hiso
  have hb := (krullDim_le_iff (zeroLocus K P) _).mp le_rfl
  rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hb

theorem patch_lower {τ : Type} [Fintype τ] (f : τ → MvPolynomial ι K)
    (S : Set (ι → K)) (x : ι → K) (g : MvPolynomial ι K)
    (hx : ∀ i, eval x (f i) = 0) (hg : eval x g ≠ 0)
    (hu : ∀ y : ι → K, (∀ i, eval y (f i) = 0) → eval y g ≠ 0 → y ∈ S) :
    Fintype.card ι ≤ krullDim S + Fintype.card τ := by
  refine local_height_bound f (vanishingIdeal K S) x g _ ?_ (by rwa [aeval_eq_eval]) ?_
    ((krullDim_le_iff S _).mp le_rfl)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f i ∈ vanishingIdeal K {x}
    rw [mem_vanishingIdeal_singleton_iff,aeval_eq_eval,hx]
  · intro Q hQ hJ hgQ a ha
    have h : g * a ∈ Q := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) Q]
      intro y hy
      rw [map_mul]
      by_cases he : eval y g = 0
      · rw [aeval_eq_eval,he,zero_mul]
      · have hh (i) : eval y (f i) = 0 := by
          rw [← aeval_eq_eval]
          exact hy _ (hJ (Ideal.subset_span (Set.mem_range_self i)))
        rw [ha y (hu y hh he),mul_zero]
    exact (hQ.mem_or_mem h).resolve_left hgQ

theorem ccsd_equidimensional {d v : ℕ}
    (h : IsCompleteIntersection (ccsdZeroLocus K d v)) (P : Ideal (Poly K d v))
    (hp : P ∈ (ccsdIdeal K d v).minimalPrimes) :
    krullDim (zeroLocus K P) = ccsdVars d v - ccsdEqs d v := by
  have he := component_dim_lower (ccsdEquations K d v) P hp
  rw [card_eqIndex,card_var] at he
  have hu : krullDim (zeroLocus K P) ≤ krullDim (ccsdZeroLocus K d v) :=
    krullDim_mono (zeroLocus_anti_mono hp.1.2)
  unfold IsCompleteIntersection at h
  omega

theorem ccsd_44_equidimensional [CharZero K] (P : Ideal (Poly K 4 4))
    (hp : P ∈ (ccsdIdeal K 4 4).minimalPrimes) : krullDim (zeroLocus K P) = 35 :=
  (ccsd_equidimensional (ccsd_44_complete_intersection K) P hp).trans (by decide)

end FormalChemResearch.CCSD
