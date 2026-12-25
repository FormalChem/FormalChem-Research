module

public import FormalChemResearch.CoupledCluster.Incidence.Fibre

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Cone
noncomputable section
variable {n m : ℕ}
private theorem norm_dim {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {s : ℕ} (g : MvPolynomial (Fin s) K →ₐ[K] A) (hg : Function.Injective g)
    (hf : g.Finite) : ringKrullDim A = (s : WithBot ℕ∞) := by
  let := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial (Fin s) K) A := hf
  rw [← ringKrullDim_eq_of_isIntegral_inj (MvPolynomial (Fin s) K) A hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin]

theorem ringKrullDim_quotient_radical {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ I.radical) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

open IsLocalRing

/-! ## The special fibre -/

/-- The contraction of the closed point to a normalization has s shifted generators.
Every prime over these in the local ring contracts to the same maximal ideal of B. -/
private theorem local_relative_dim {B L : Type} [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] [Nontrivial B] [CommRing L] [IsLocalRing L]
    [IsNoetherianRing L] (u : B →+* L) (N : Ideal B) [N.IsMaximal]
    (hu : (maximalIdeal L).comap u = N) :
    ringKrullDim L ≤ ringKrullDim (L ⧸ N.map u) + ringKrullDim B := by
  classical
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℂ B
  let := g.toRingHom.toAlgebra
  let : Module.Finite (Ordered.Poly s) B := hf
  let J := (N.under (Ordered.Poly s)).map g.toRingHom
  have hj : J ≤ N := Ideal.map_le_iff_le_comap.mpr le_rfl
  have he : (J.map u).radical = (N.map u).radical := by
    apply le_antisymm (Ideal.radical_mono (Ideal.map_mono hj))
    rw [Ideal.radical_eq_sInf (J.map u)]
    apply le_sInf
    rintro P ⟨hP,hp⟩
    have h1 : P.comap u ≤ N := hu ▸ Ideal.comap_mono (IsLocalRing.le_maximalIdeal_of_isPrime P)
    have h2 : N.under (Ordered.Poly s) ≤ (P.comap u).under (Ordered.Poly s) :=
      Ideal.map_le_iff_le_comap.mp (Ideal.map_le_iff_le_comap.mp hP)
    have h3 := (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Ordered.Poly s) N).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) h2
    have h4 : (P.comap u).IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under
      (R := Ordered.Poly s) _ (h3 ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal N)
    have h5 : P.comap u = N := h4.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h1
    exact (Ideal.radical_mono (Ideal.map_le_iff_le_comap.mpr h5.ge)).trans hp.radical.le
  obtain ⟨x,hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Ordered.Poly s) N)
  let a (i : Fin s) := u (g (X i - C (x i)))
  let t := Finset.univ.image a
  have hspan : J.map u = Ideal.span (t : Set L) := by
    unfold J
    rw [hx, point_ideal_eq, Ideal.map_span, Ideal.map_span, ← Set.range_comp,
      ← Set.range_comp, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  have ht : (t : Set L) ⊆ Ring.jacobson L := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← Ideal.span_le, ← hspan,
      Ideal.map_le_iff_le_comap, hu]
    exact hj
  have hc : t.card ≤ s := Finset.card_image_le.trans (by simp)
  apply (ringKrullDim_le_ringKrullDim_quotient_add_card t ht).trans
  rw [← hspan, ringKrullDim_quotient_radical, he, ← ringKrullDim_quotient_radical,
    norm_dim g hg hf]
  exact add_le_add le_rfl (by exact_mod_cast hc)

private theorem local_quot_dim {A : Type} [CommRing A] (q : Ordered.Poly n →+* A)
    (hq : Function.Surjective q) (M : Ideal A) [M.IsPrime]
    {L : Type} [CommRing L] [Algebra A L] [IsLocalization.AtPrime L M]
    (I : Ideal (Ordered.Poly n)) (J : Ideal L)
    (h : I ≤ J.comap ((algebraMap A L).comp q)) :
    ringKrullDim (L ⧸ J) ≤ ringKrullDim (Ordered.Poly n ⧸ I) := by
  let v := (algebraMap A L).comp q
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  apply Order.krullDim_le_of_strictMono
    (fun p => ⟨PrimeSpectrum.comap v p.val, h.trans (Ideal.comap_mono p.property)⟩)
  intro p r hpr
  refine lt_of_le_not_ge (Ideal.comap_mono (show p.val.asIdeal ≤ r.val.asIdeal from hpr.le)) ?_
  intro hrs
  apply hpr.not_ge
  have hl : (r.val.asIdeal.under A).comap q ≤ (p.val.asIdeal.under A).comap q := hrs
  have hh := Ideal.map_mono (f := q) hl
  rw [Ideal.map_comap_of_surjective q hq, Ideal.map_comap_of_surjective q hq] at hh
  exact (IsLocalization.orderEmbedding M.primeCompl L).le_iff_le.mp hh

private theorem cone_aux (P : Ideal (Ordered.Poly n)) [P.IsPrime]
    (h0 : (0 : Point n) ∈ zeroLocus ℂ P) (f : Fin m → Ordered.Poly n) (hf : polyMap f 0 = 0)
    (L : Type) [CommRing L] [Algebra (Ordered.Poly n ⧸ P) L] [IsLocalRing L] [IsNoetherianRing L]
    [IsLocalization.AtPrime L (pointIdeal P 0 h0)] :
    krullDim (zeroLocus ℂ P) ≤ krullDim (polyMap f '' zeroLocus ℂ P) +
      krullDim (zeroLocus ℂ P ∩ polyMap f ⁻¹' {0}) := by
  let S := zeroLocus ℂ P
  let T := polyMap f '' S
  have ht : (0 : Point m) ∈ T := ⟨0,h0,hf⟩
  let A := Ordered.Poly n ⧸ P
  let M := pointIdeal P 0 h0
  let q := Ideal.Quotient.mk P
  let v := (algebraMap A L).comp q
  let Q := vanishingIdeal ℂ T
  let B := Ordered.Poly m ⧸ Q
  let N := pointIdeal Q 0 (zeroLocus_vanishingIdeal_le T ht)
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (by
    intro e
    have h : (1 : Ordered.Poly m) ∈ Q := by rw [e]; trivial
    simpa using h 0 ht)
  let u : B →+* L := Ideal.Quotient.lift Q (v.comp (aeval f).toRingHom) (by
    intro b hb
    have hb' : aeval f b ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
      intro x hx
      rw [eval_comp]
      exact hb _ ⟨x,hx,rfl⟩
    change algebraMap A L (Ideal.Quotient.mk P (aeval f b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb',map_zero])
  have hu : (maximalIdeal L).comap u = N := by
    ext b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change q (aeval f b) ∈ (maximalIdeal L).under A ↔ aeval (0 : Point m) b = 0
    rw [IsLocalization.AtPrime.under_maximalIdeal L M]
    change aeval (0 : Point n) (aeval f b) = 0 ↔ _
    rw [eval_comp,hf]
  let I := P ⊔ Ideal.span (Set.range f)
  have hI : I ≤ (N.map u).comap v := by
    apply sup_le
    · intro a ha
      change algebraMap A L (Ideal.Quotient.mk P a) ∈ N.map u
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
      exact Ideal.zero_mem _
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hi : Ideal.Quotient.mk Q (X i) ∈ N := by
        change aeval (0 : Point m) (X i : Ordered.Poly m) = 0
        rw [aeval_X]; rfl
      have hv := Ideal.mem_map_of_mem u hi
      change v (aeval f (X i)) ∈ N.map u at hv
      rwa [aeval_X] at hv
  have hl : zeroLocus ℂ I ⊆ S ∩ polyMap f ⁻¹' {0} := by
    intro x hx
    refine ⟨zeroLocus_anti_mono (show P ≤ I from le_sup_left) hx, ?_⟩
    exact funext fun i => hx _ (show f i ∈ I from
      (show Ideal.span (Set.range f) ≤ I from le_sup_right) (Ideal.subset_span ⟨i,rfl⟩))
  have hd : ringKrullDim (Ordered.Poly n ⧸ I) ≤ (krullDim (S ∩ polyMap f ⁻¹' {0}) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact (krullDim_le_iff _ _).mp (krullDim_mono hl)
  rw [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,
    ← height_eq_ringKrullDim_of_isMaximal_of_fg_domain_complex M,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height M L, Nat.cast_add, add_comm]
  have hq := local_quot_dim q Ideal.Quotient.mk_surjective M I (N.map u) hI
  exact (local_relative_dim u N hu).trans (add_le_add (hq.trans hd) (dim_coord ⟨0,ht⟩).le)

theorem krullDim_cone_le_image_add_zero_fiber (P : Ideal (Ordered.Poly n)) [P.IsPrime]
    (h0 : (0 : Point n) ∈ zeroLocus ℂ P) (f : Fin m → Ordered.Poly n) (hf : polyMap f 0 = 0) :
    krullDim (zeroLocus ℂ P) ≤ krullDim (polyMap f '' zeroLocus ℂ P) +
      krullDim (zeroLocus ℂ P ∩ polyMap f ⁻¹' {0}) := by
  exact cone_aux P h0 f hf (Localization.AtPrime (pointIdeal P 0 h0))

end
end FormalChemResearch.CoupledCluster.Exterior.Cone
