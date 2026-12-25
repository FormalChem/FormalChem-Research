module

public import FormalChemResearch.CoupledCluster.SD.Dimension

@[expose] public section


noncomputable section
open MvPolynomial

namespace FormalChemResearch.CCSD

theorem ringKrullDim_eq_of_isIntegral_inj (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    refine iSup_le fun l => ?_
    obtain ⟨P, _, hp, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal S) (by rw [Ideal.under_bot]; exact bot_le)
    let : P.LiesOver l.head.asIdeal := ⟨he.symm⟩
    obtain ⟨L, hL, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (le_of_eq (congrArg Nat.cast hL.symm))
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro p q h
    exact Ideal.IsIntegral.under_lt_under (R := R) (show p.asIdeal < q.asIdeal from h)

private theorem norm_dim {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {s : ℕ} (g : MvPolynomial (Fin s) K →ₐ[K] A) (hg : Function.Injective g)
    (hf : g.Finite) : ringKrullDim A = (s : WithBot ℕ∞) := by
  let := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial (Fin s) K) A := hf
  rw [← ringKrullDim_eq_of_isIntegral_inj (MvPolynomial (Fin s) K) A hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin]

theorem fg_domain_krullDim_and_trdeg (K A : Type) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] :
    ∃ s : ℕ, ringKrullDim A = (s : WithBot ℕ∞) ∧ Algebra.trdeg K A = (s : Cardinal) := by
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg K A
  refine ⟨s, norm_dim g hg hf, ?_⟩
  let := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial (Fin s) K) A := hf
  let : FaithfulSMul (MvPolynomial (Fin s) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  let : IsScalarTower K (MvPolynomial (Fin s) K) A :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  rw [← trdeg_add_eq K (MvPolynomial (Fin s) K), trdeg_eq_zero (A := A), add_zero,
    MvPolynomial.trdeg_of_isDomain]
  simp

variable {K F ι : Type} [Field K] [Field F] [Algebra K F]

theorem algebraic_of_generates (x : ι → F)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) F := by
  let A := Algebra.adjoin K (Set.range x)
  let : IsFractionRing A F := IsFractionRing.of_field _ _ fun z => by
    have h : z ∈ IntermediateField.adjoin K (Set.range x) := hx.symm ▸ IntermediateField.mem_top
    obtain ⟨a,ha,b,hb,e⟩ := IntermediateField.mem_adjoin_iff_div.mp h
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,e⟩
  exact IsLocalization.isAlgebraic F (nonZeroDivisors A)

theorem trdeg_of_generates [Fintype ι] (x : ι → F)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Algebra.trdeg K F ≤ (Fintype.card ι : Cardinal) := by
  have := algebraic_of_generates x hx
  rw [← Cardinal.mk_fintype]
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range x)).trans Cardinal.mk_range_le

theorem trdeg_adjoin_bound [Fintype ι] (K : Type) [Field K] [Algebra K F] (x : ι → F) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ (Fintype.card ι : Cardinal) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let y : ι → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  apply trdeg_of_generates y
  let L := IntermediateField.adjoin K (Set.range y)
  have h : E ≤ L.map E.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨y i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i), rfl⟩
  apply top_unique
  intro a _
  obtain ⟨b,hb,e⟩ := h a.property
  exact (show b = a from Subtype.ext e) ▸ hb

theorem krull_upper_of_generic [Fintype ι] (I : Ideal (MvPolynomial ι K)) (n : ℕ)
    (h : ∀ (L : Type) [Field L] [Algebra K L] (x : ι → L),
      IntermediateField.adjoin K (Set.range x) = ⊤ →
      (∀ p ∈ I, aeval x p = 0) → Algebra.trdeg K L ≤ (n : Cardinal)) :
    krullDim (zeroLocus K I) ≤ n := by
  rw [krullDim_le_iff]
  apply quotientDim_le_of_primes
  intro P hp hP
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
  have hz : ∀ p ∈ I, aeval x p = 0 := by
    intro p hpi
    rw [he, AlgHom.comp_apply, show u p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (hP (show p ∈ vanishingIdeal K (zeroLocus K I) from fun _ hy => hy p hpi)), map_zero]
  obtain ⟨s,hd,ht⟩ := fg_domain_krullDim_and_trdeg K A
  have hl := (trdeg_le_of_injective v (IsFractionRing.injective A L)).trans (h L x hx hz)
  rw [ht] at hl
  rw [hd]
  exact_mod_cast hl

theorem trdeg_matrix [Fintype ι] {τ : Type} [Fintype τ] (K : Type) [Field K] [Algebra K F]
    (M : Matrix ι τ F) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Function.uncurry M))) ≤
      ((M.rank * Fintype.card τ + (Fintype.card ι - M.rank) * M.rank : ℕ) : Cardinal) := by
  classical
  obtain ⟨κ, a, ha, he, hi⟩ := exists_linearIndependent' F M.row
  let := Fintype.ofInjective a ha
  have hk : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← he]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let J := { i : ι // i ∉ Set.range a }
  have hJ : Fintype.card J = Fintype.card ι - M.rank := by
    rw [Fintype.card_subtype_compl, ← hk]
    exact congrArg (Fintype.card ι - ·) (Fintype.card_congr (Equiv.ofInjective a ha)).symm
  have hrep (i : J) : ∃ c : κ → F, ∑ t, c t • (M.row ∘ a) t = M.row i.val := by
    rw [← Submodule.mem_span_range_iff_exists_fun, he]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using hrep
  let g : (κ × τ) ⊕ (J × κ) → F :=
    Sum.elim (fun t => M (a t.1) t.2) (fun t => c t.1 t.2)
  let E := IntermediateField.adjoin K (Set.range g)
  have h : IntermediateField.adjoin K (Set.range (Function.uncurry M)) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    change M i j ∈ E
    have hmem (u) : g u ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
    by_cases hm : i ∈ Set.range a
    · obtain ⟨t,rfl⟩ := hm
      exact hmem (.inl (t,j))
    · let l : J := ⟨i,hm⟩
      have e := congrFun (hc l) j
      rw [Finset.sum_apply] at e
      change (∑ t, c l t * M (a t) j) = M i j at e
      rw [← e]
      exact E.sum_mem fun t _ => E.mul_mem (hmem (.inr (l,t))) (hmem (.inl (t,j)))
  have hb := trdeg_adjoin_bound K g
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hJ, hk] at hb
  exact (trdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective).trans hb

end FormalChemResearch.CCSD
