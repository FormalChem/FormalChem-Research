import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412CoordBridge
import Mathlib.RingTheory.IntegralClosure.GoingDown

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open MvPolynomial
open W4_CoupledCluster.CCZ412CoordBridge

namespace W4_CoupledCluster.CCZ412KrullTools

noncomputable section

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Point (n : ℕ) := Fin n → ℂ
abbrev Coord {n : ℕ} (S : Set (Point n)) := Poly n ⧸ vanishingIdeal ℂ S

/-! ## Normalization and the height at a complex point -/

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

def translate {n : ℕ} (x : Point n) : Poly n ≃ₐ[ℂ] Poly n :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (x i)) (aeval fun i => X i - C (x i))
    (by ext i; simp) (by ext i; simp)

theorem point_ideal_eq {n : ℕ} (x : Point n) :
    vanishingIdeal ℂ {x} = Ideal.span (Set.range (fun i => X i - C (x i) : Fin n → Poly n)) := by
  have e : vanishingIdeal ℂ {x} =
      Ideal.map (translate x).symm.toRingEquiv (vanishingIdeal ℂ ({0} : Set (Point n))) := by
    rw [← Ideal.comap_symm]
    have ha : (aeval (R := ℂ) (0 : Point n)).comp (translate x).toAlgHom = aeval x := by
      ext i
      simp [translate]
    ext f
    rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff,
      ← ha]
    rfl
  rw [e, origin_ideal_eq, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  change aeval (fun j => X j - C (x j) : Fin n → Poly n) (X i) = _
  rw [aeval_X]

private theorem point_height {n : ℕ} (x : Point n) :
    n ≤ (vanishingIdeal ℂ {x}).height := by
  have he : vanishingIdeal ℂ {x} =
      Ideal.comap (translate x).toRingEquiv (vanishingIdeal ℂ ({0} : Set (Point n))) := by
    rw [← Ideal.map_symm, origin_ideal_eq, Ideal.map_span, ← Set.range_comp, point_ideal_eq]
    congr 2
    funext i
    change _ = aeval (fun j => X j - C (x j) : Fin n → Poly n) (X i)
    rw [aeval_X]
  rw [he, RingEquiv.height_comap]
  exact origin_height_ge n

theorem height_eq_ringKrullDim_of_isMaximal_of_fg_domain_complex
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  refine le_antisymm Ideal.height_le_ringKrullDim_of_isPrime ?_
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  rw [norm_dim g hg hf, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  let := g.toRingHom.toAlgebra
  let : Module.Finite (Poly s) A := hf
  let : FaithfulSMul (Poly s) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  obtain ⟨x,hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Poly s) m)
  obtain ⟨l,hl,hlen⟩ := (m.under (Poly s)).exists_ltSeries_length_eq_height
  let : m.LiesOver l.last.asIdeal := ⟨by rw [hl]⟩
  obtain ⟨L,hL,he,_⟩ := Ideal.exists_ltSeries_of_hasGoingDown l m
  apply (point_height x).trans
  rw [← hx, ← hlen, ← hL]
  have h := Order.length_le_height_last (p := L)
  rw [← PrimeSpectrum.height_eq_orderHeight, he] at h
  exact h

theorem ringDim_mono {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (f : A →ₐ[ℂ] B)
    (hf : Function.Injective f) : ringKrullDim A ≤ ringKrullDim B := by
  nontriviality A
  obtain ⟨s,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let h := f.comp g
  have hh : Function.Injective h := hf.comp hg
  obtain ⟨q,hq,he⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime (f := h.toRingHom)
    (⊥ : Ideal (Poly s))).mp (by
      rw [Ideal.map_bot]
      exact (RingHom.injective_iff_ker_eq_bot h.toRingHom).mp hh)
  let u := (Ideal.Quotient.mkₐ ℂ q).comp h
  have hu : Function.Injective u := by
    apply (RingHom.injective_iff_ker_eq_bot u.toRingHom).mpr
    rw [← he]
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨t,hd,ht⟩ := fg_domain_krullDim_and_trdeg ℂ (B ⧸ q)
  have hst := trdeg_le_of_injective u hu
  rw [MvPolynomial.trdeg_of_isDomain, ht] at hst
  have hs : s ≤ t := by simpa using hst
  apply le_trans _ (ringKrullDim_quotient_le q)
  rw [norm_dim g hg hfin, hd]
  exact_mod_cast hs

variable {n m k d : ℕ}

/-! ## Polynomial images and cylinders -/

def polyMap (f : Fin m → Poly n) (x : Point n) : Point m := fun i => aeval x (f i)

theorem eval_comp (f : Fin m → Poly n) (x : Point n) (a : Poly m) :
    aeval x (aeval f a) = aeval (polyMap f x) a := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

def coordMap (S : Set (Point n)) (f : Fin m → Poly n) :
    Poly m →ₐ[ℂ] Coord S := (Ideal.Quotient.mkₐ ℂ _).comp (aeval f)

theorem ker_coordMap (S : Set (Point n)) (f : Fin m → Poly n) :
    RingHom.ker (coordMap S f) = vanishingIdeal ℂ (polyMap f '' S) := by
  ext a
  change Ideal.Quotient.mk _ (aeval f a) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  simp only [Set.forall_mem_image, eval_comp]

theorem krullDim_poly_image_le (S : Set (Point n)) (f : Fin m → Poly n) :
    krullDim m (polyMap f '' S) ≤ krullDim n S := by
  rw [krullDim_le_iff, ← ker_coordMap]
  let h := coordMap S f
  let u := Ideal.Quotient.liftₐ (RingHom.ker h) h (fun _ ha => ha)
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun he => Ideal.Quotient.eq_zero_iff_mem.mpr he
  exact (ringDim_mono u hu).trans ((krullDim_le_iff S _).mp le_rfl)

theorem krullDim_empty (n : ℕ) : krullDim n ∅ = 0 := by
  have h : Subsingleton (Coord (∅ : Set (Point n))) :=
    Ideal.Quotient.subsingleton_iff.mpr (by ext; simp [mem_vanishingIdeal_iff])
  apply Nat.eq_zero_of_le_zero
  rw [krullDim_le_iff, ringKrullDim_eq_bot_of_subsingleton]
  exact bot_le

theorem krullDim_cover {ι : Type} [Finite ι] {S : Set (Point n)} (T : ι → Set (Point n))
    (hc : ∀ x ∈ S, ∃ i, x ∈ T i) (hb : ∀ i, krullDim n (T i) ≤ d) : krullDim n S ≤ d := by
  classical
  let := Fintype.ofFinite ι
  have aux (t : Finset ι) : krullDim n (⋃ i ∈ t, T i) ≤ d := by
    induction t using Finset.induction_on with
    | empty => simp [krullDim_empty]
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact krullDim_union_le (hb i) ih
  apply (krullDim_mono n _).trans (aux Finset.univ)
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem linear_polys (L : Point n →ₗ[ℂ] Point m) : ∃ f : Fin m → Poly n, polyMap f = L := by
  refine ⟨fun i => ∑ j, C (L.toMatrix' i j) * X j, ?_⟩
  funext x i
  rw [← LinearMap.toMatrix'_mulVec]
  simp [polyMap, Matrix.mulVec, dotProduct]

theorem krullDim_poly_image_subspace_le (V : Submodule ℂ (Point n)) (f : Fin m → Poly n) :
    krullDim m (polyMap f '' (V : Set (Point n))) ≤ Module.finrank ℂ V := by
  let e := (Module.finBasis ℂ V).equivFun.symm
  obtain ⟨g,hg⟩ := linear_polys (V.subtype.comp e.toLinearMap)
  apply (krullDim_poly_image_le _ _).trans
  apply le_trans _ (krullDim_le_ambient _ (Set.univ : Set (Point (Module.finrank ℂ V))))
  apply le_trans _ (krullDim_poly_image_le _ g)
  apply krullDim_mono
  intro x hx
  exact ⟨e.symm ⟨x,hx⟩, Set.mem_univ _, by rw [hg]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem dim_coord {S : Set (Point n)} (h : S.Nonempty) :
    ringKrullDim (Coord S) = (krullDim n S : WithBot ℕ∞) := by
  obtain ⟨x,hx⟩ := h
  have : Nontrivial (Coord S) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro he
    have hp : (1 : Poly n) ∈ vanishingIdeal ℂ S := by rw [he]; trivial
    simpa using hp x hx)
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℂ (Coord S)
  rw [norm_dim g hg hf]
  congr 1
  apply le_antisymm
  · have hle : ringKrullDim (Coord S) ≤ (krullDim n S : WithBot ℕ∞) :=
      (krullDim_le_iff S _).mp le_rfl
    rw [norm_dim g hg hf] at hle
    exact_mod_cast hle
  · exact (krullDim_le_iff _ _).mpr (norm_dim g hg hf).le

def cylinder (S : Set (Point n)) (d : ℕ) : Set (Point (n+d)) :=
  {z | ∃ x ∈ S, ∃ y : Point d, Fin.append x y = z}

def evalAt {S : Set (Point n)} (x : Point n) (hx : x ∈ S) : Coord S →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun _ h => h x hx)

theorem cylinder_dim {S : Set (Point n)} (h : S.Nonempty) (d : ℕ) :
    krullDim (n+d) (cylinder S d) = krullDim n S + d := by
  let q := Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S)
  let F : Poly (n+d) →ₐ[ℂ] MvPolynomial (Fin d) (Coord S) :=
    aeval (Fin.append (fun i => C (q (X i))) X)
  have hs : Function.Surjective F := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ a
      refine ⟨rename (Fin.castAdd d) a, ?_⟩
      induction a using MvPolynomial.induction_on with
      | C a =>
        change F (rename _ (algebraMap ℂ (Poly n) a)) = C (q (algebraMap ℂ (Poly n) a))
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
        rfl
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha, rename_X]
        simp only [F, q, aeval_X, Fin.append_left]
    | add a b ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨u+v,map_add F _ _⟩
    | mul_X b i hb =>
      obtain ⟨u,rfl⟩ := hb
      exact ⟨u * X (i.natAdd n), by simp only [map_mul, F, aeval_X, Fin.append_right]⟩
  have he (x : Point n) (hx : x ∈ S) (y : Point d) (a : Poly (n+d)) :
      eval y (MvPolynomial.map (evalAt x hx).toRingHom (F a)) = aeval (Fin.append x y) a := by
    change aeval y (mapAlgHom (evalAt x hx) (F a)) = _
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    congr 1
    ext i
    cases i using Fin.addCases with
    | left i =>
      simp only [AlgHom.comp_apply, F, aeval_X, Fin.append_left, mapAlgHom_apply, map_C, aeval_C]
      exact aeval_X x i
    | right i =>
      simp only [AlgHom.comp_apply, F, aeval_X, Fin.append_right, mapAlgHom_apply, map_X]
  have hk : vanishingIdeal ℂ (cylinder S d) = RingHom.ker F := by
    ext a
    rw [RingHom.mem_ker]
    constructor
    · intro ha
      have hz (x : Point n) (hx : x ∈ S) :
          MvPolynomial.map (evalAt x hx).toRingHom (F a) = 0 := by
        apply MvPolynomial.funext
        intro y
        rw [he x hx y, map_zero]
        exact ha _ ⟨x,hx,y,rfl⟩
      ext i
      change (F a).coeff i = 0
      obtain ⟨b,hb⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanishingIdeal ℂ S) ((F a).coeff i)
      rw [← hb, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      intro x hx
      have e := congrArg (fun f : Poly d => f.coeff i) (hz x hx)
      rw [coeff_map, ← hb] at e
      exact e
    · rintro ha _ ⟨x,hx,y,rfl⟩
      rw [← he x hx y, ha, map_zero, map_zero]
  have hn : (cylinder S d).Nonempty := ⟨_,h.choose,h.choose_spec,0,rfl⟩
  have hd := dim_coord hn
  unfold Coord at hd
  rw [hk, ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hs).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, dim_coord h, Nat.card_fin] at hd
  exact_mod_cast hd.symm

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
  let : Module.Finite (Poly s) B := hf
  let J := (N.under (Poly s)).map g.toRingHom
  have hj : J ≤ N := Ideal.map_le_iff_le_comap.mpr le_rfl
  have he : (J.map u).radical = (N.map u).radical := by
    apply le_antisymm (Ideal.radical_mono (Ideal.map_mono hj))
    rw [Ideal.radical_eq_sInf (J.map u)]
    apply le_sInf
    rintro P ⟨hP,hp⟩
    have h1 : P.comap u ≤ N := hu ▸ Ideal.comap_mono (IsLocalRing.le_maximalIdeal_of_isPrime P)
    have h2 : N.under (Poly s) ≤ (P.comap u).under (Poly s) :=
      Ideal.map_le_iff_le_comap.mp (Ideal.map_le_iff_le_comap.mp hP)
    have h3 := (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Poly s) N).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) h2
    have h4 : (P.comap u).IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_under
      (R := Poly s) _ (h3 ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal N)
    have h5 : P.comap u = N := h4.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h1
    exact (Ideal.radical_mono (Ideal.map_le_iff_le_comap.mpr h5.ge)).trans hp.radical.le
  obtain ⟨x,hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Poly s) N)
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

private theorem local_quot_dim {A : Type} [CommRing A] (q : Poly n →+* A)
    (hq : Function.Surjective q) (M : Ideal A) [M.IsPrime]
    {L : Type} [CommRing L] [Algebra A L] [IsLocalization.AtPrime L M]
    (I : Ideal (Poly n)) (J : Ideal L)
    (h : I ≤ J.comap ((algebraMap A L).comp q)) :
    ringKrullDim (L ⧸ J) ≤ ringKrullDim (Poly n ⧸ I) := by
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

def pointIdeal (P : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus ℂ P) :
    Ideal (Poly n ⧸ P) :=
  RingHom.ker (Ideal.Quotient.liftₐ P (aeval x) (fun _ h => hx _ h))

instance pointIdeal_maximal (P : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus ℂ P) :
    (pointIdeal P x hx).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Ideal.Quotient.mk P (C c), by
    change aeval x (C c) = c
    simp⟩)

private theorem cone_aux (P : Ideal (Poly n)) [P.IsPrime]
    (h0 : (0 : Point n) ∈ zeroLocus ℂ P) (f : Fin m → Poly n) (hf : polyMap f 0 = 0)
    (L : Type) [CommRing L] [Algebra (Poly n ⧸ P) L] [IsLocalRing L] [IsNoetherianRing L]
    [IsLocalization.AtPrime L (pointIdeal P 0 h0)] :
    krullDim n (zeroLocus ℂ P) ≤ krullDim m (polyMap f '' zeroLocus ℂ P) +
      krullDim n (zeroLocus ℂ P ∩ polyMap f ⁻¹' {0}) := by
  let S := zeroLocus ℂ P
  let T := polyMap f '' S
  have ht : (0 : Point m) ∈ T := ⟨0,h0,hf⟩
  let A := Poly n ⧸ P
  let M := pointIdeal P 0 h0
  let q := Ideal.Quotient.mk P
  let v := (algebraMap A L).comp q
  let Q := vanishingIdeal ℂ T
  let B := Poly m ⧸ Q
  let N := pointIdeal Q 0 (zeroLocus_vanishingIdeal_le T ht)
  let : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr (by
    intro e
    have h : (1 : Poly m) ∈ Q := by rw [e]; trivial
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
        change aeval (0 : Point m) (X i : Poly m) = 0
        rw [aeval_X]; rfl
      have hv := Ideal.mem_map_of_mem u hi
      change v (aeval f (X i)) ∈ N.map u at hv
      rwa [aeval_X] at hv
  have hl : zeroLocus ℂ I ⊆ S ∩ polyMap f ⁻¹' {0} := by
    intro x hx
    refine ⟨zeroLocus_anti_mono (show P ≤ I from le_sup_left) hx, ?_⟩
    exact funext fun i => hx _ (show f i ∈ I from
      (show Ideal.span (Set.range f) ≤ I from le_sup_right) (Ideal.subset_span ⟨i,rfl⟩))
  have hd : ringKrullDim (Poly n ⧸ I) ≤ (krullDim n (S ∩ polyMap f ⁻¹' {0}) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    exact (krullDim_le_iff _ _).mp (krullDim_mono n hl)
  rw [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,
    ← height_eq_ringKrullDim_of_isMaximal_of_fg_domain_complex M,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height M L, Nat.cast_add, add_comm]
  have hq := local_quot_dim q Ideal.Quotient.mk_surjective M I (N.map u) hI
  exact (local_relative_dim u N hu).trans (add_le_add (hq.trans hd) (dim_coord ⟨0,ht⟩).le)

theorem krullDim_cone_le_image_add_zero_fiber (P : Ideal (Poly n)) [P.IsPrime]
    (h0 : (0 : Point n) ∈ zeroLocus ℂ P) (f : Fin m → Poly n) (hf : polyMap f 0 = 0) :
    krullDim n (zeroLocus ℂ P) ≤ krullDim m (polyMap f '' zeroLocus ℂ P) +
      krullDim n (zeroLocus ℂ P ∩ polyMap f ⁻¹' {0}) := by
  exact cone_aux P h0 f hf (Localization.AtPrime (pointIdeal P 0 h0))

/-! ## Cotangent generators and the Zariski tangent space -/

def linearPartAt (x : Point n) (f : Poly n) : Module.Dual ℂ (Point n) :=
  ∑ i, aeval x (pderiv i f) • LinearMap.proj i

theorem linearPartAt_X (x : Point n) (i : Fin n) :
    linearPartAt x (X i) = LinearMap.proj i := by
  unfold linearPartAt
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj.symm]
  · simp

theorem linearPartAt_C (x : Point n) (c : ℂ) : linearPartAt x (C c) = 0 := by
  simp [linearPartAt]

theorem linearPartAt_add (x : Point n) (f g : Poly n) :
    linearPartAt x (f+g) = linearPartAt x f + linearPartAt x g := by
  simp [linearPartAt, add_smul, Finset.sum_add_distrib]

theorem linearPartAt_mul (x : Point n) (f g : Poly n) :
    linearPartAt x (f*g) = aeval x f • linearPartAt x g + aeval x g • linearPartAt x f := by
  simp [linearPartAt, Derivation.leibniz, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
    mul_smul]

def zariskiTangent (P : Ideal (Poly n)) (x : Point n) : Submodule ℂ (Point n) where
  carrier := {v | ∀ f ∈ P, linearPartAt x f v = 0}
  zero_mem' := fun f _ => map_zero _
  add_mem' := by
    intro a b ha hb f hf
    rw [map_add, ha f hf, hb f hf, add_zero]
  smul_mem' := by
    intro c a ha f hf
    rw [map_smul, ha f hf, smul_zero]

private theorem cotangent_bound {L : Type} [CommRing L] [IsLocalRing L] [Algebra ℂ L]
    [IsNoetherianRing L] (u : Fin n → maximalIdeal L)
    (hu : Submodule.span L (Set.range u) = ⊤)
    (D : Module.Dual ℂ (Point n) →ₗ[ℂ] CotangentSpace L)
    (hD : ∀ i, D (LinearMap.proj i) = (maximalIdeal L).toCotangent (u i)) :
    (maximalIdeal L).spanFinrank ≤ Module.finrank ℂ (LinearMap.range D) := by
  let b := Module.finBasis ℂ (LinearMap.range D)
  let v := fun i => (b i).val
  have hv : Submodule.span ℂ (Set.range v) = LinearMap.range D := by
    rw [show v = (LinearMap.range D).subtype ∘ b from rfl, Set.range_comp,
      ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have h := (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mpr hu
  rw [← Set.range_comp] at h
  have he : Submodule.span (ResidueField L) (Set.range v) = ⊤ := by
    apply top_unique
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply, ← hD]
    have hh : D (LinearMap.proj i) ∈ Submodule.span ℂ (Set.range v) := by
      rw [hv]; exact LinearMap.mem_range_self _ _
    exact Submodule.span_le_restrictScalars L (ResidueField L) _
      (Submodule.span_le_restrictScalars ℂ L _ hh)
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    ← finrank_top (R := ResidueField L) (M := CotangentSpace L), ← he]
  simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ResidueField L) v)

private theorem tangent_bound {L : Type} [CommRing L] [IsLocalRing L] [Algebra ℂ L]
    [IsNoetherianRing L] (P : Ideal (Poly n)) (x : Point n) (F : Poly n →ₐ[ℂ] L)
    (hP : ∀ f ∈ P, F f = 0)
    (hker : ∀ f, F f ∈ maximalIdeal L ↔ aeval x f = 0)
    (hspan : Ideal.map F (vanishingIdeal ℂ {x}) = maximalIdeal L) :
    ringKrullDim L ≤ (Module.finrank ℂ (zariskiTangent P x) : WithBot ℕ∞) := by
  let I := maximalIdeal L
  let w (f : Poly n) : I := ⟨F (f - C (aeval x f)), (hker _).mpr (by simp)⟩
  let u (i : Fin n) := w (X i)
  have hu : Submodule.span L (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective I.injective_subtype
    rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
    rw [point_ideal_eq, Ideal.map_span, ← Set.range_comp] at hspan
    simpa only [u, w, Function.comp_def, Submodule.subtype_apply, aeval_X] using hspan
  let D : Module.Dual ℂ (Point n) →ₗ[ℂ] CotangentSpace L :=
    ∑ i, (Module.Dual.eval ℂ (Point n) (Pi.single i 1)).smulRight (I.toCotangent (u i))
  have hD (i : Fin n) : D (LinearMap.proj i) = I.toCotangent (u i) := by
    simp [D, LinearMap.sum_apply, Pi.single_apply, ite_smul]
  have hw (f : Poly n) : D (linearPartAt x f) = I.toCotangent (w f) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hw : w (C c) = 0 := by ext; simp [w]
      rw [linearPartAt_C, hw, map_zero, map_zero]
    | add f g hf hg =>
      have hw : w (f+g) = w f + w g := by
        ext
        simp only [w, map_add, map_sub, Submodule.coe_add]
        ring
      rw [linearPartAt_add, map_add, hf, hg, hw, map_add]
    | mul_X f i hf =>
      rw [linearPartAt_mul, linearPartAt_X, map_add, map_smul, map_smul, hf, hD,
        ← IsScalarTower.algebraMap_smul L (aeval x f),
        ← IsScalarTower.algebraMap_smul L (aeval x (X i : Poly n)), ← map_smul, ← map_smul,
        ← map_add, Ideal.toCotangent_eq, pow_two]
      convert (I*I).neg_mem (Ideal.mul_mem_mul (w f).property (w (X i)).property) using 1
      simp only [w, u, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_eq_mul, map_mul,
        map_sub, aeval_X]
      change algebraMap ℂ L (aeval x f) * (F (X i) - F (C (x i))) +
          algebraMap ℂ L (x i) * (F f - F (C (aeval x f))) -
          (F f * F (X i) - F (C (aeval x f)) * F (C (x i))) =
        -((F f - F (C (aeval x f))) * (F (X i) - F (C (x i))))
      have hc (z : ℂ) : F (C z) = algebraMap ℂ L z := F.commutes z
      simp only [hc]
      ring
  have ht : (LinearMap.ker D).dualCoannihilator ≤ zariskiTangent P x := by
    intro v hv f hf
    apply (Submodule.mem_dualCoannihilator v).mp hv
    rw [LinearMap.mem_ker, hw]
    have he : aeval x f = 0 := (hker f).mp (by rw [hP f hf]; exact I.zero_mem)
    have hz : w f = 0 := Subtype.ext (by simp [w, he, hP f hf])
    rw [hz, map_zero]
  have hd := D.finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq] at hd
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker D)
  have hh := Submodule.finrank_mono ht
  apply (ringKrullDim_le_spanFinrank_maximalIdeal L).trans
  exact Nat.cast_le.mpr ((cotangent_bound u hu D hD).trans (by omega))

private theorem tangent_aux (P : Ideal (Poly n)) [P.IsPrime] (x : Point n)
    (hx : x ∈ zeroLocus ℂ P)
    (L : Type) [CommRing L] [Algebra (Poly n ⧸ P) L] [IsLocalRing L] [IsNoetherianRing L]
    [Algebra ℂ L] [IsScalarTower ℂ (Poly n ⧸ P) L]
    [IsLocalization.AtPrime L (pointIdeal P x hx)] :
    krullDim n (zeroLocus ℂ P) ≤ Module.finrank ℂ (zariskiTangent P x) := by
  let A := Poly n ⧸ P
  let M := pointIdeal P x hx
  let F := (IsScalarTower.toAlgHom ℂ A L).comp (Ideal.Quotient.mkₐ ℂ P)
  rw [krullDim_le_iff, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus,
    ← height_eq_ringKrullDim_of_isMaximal_of_fg_domain_complex M,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height M L]
  apply tangent_bound (L := L) P x F
  · intro f hf
    change algebraMap A L (Ideal.Quotient.mk P f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · intro f
    change Ideal.Quotient.mk P f ∈ (maximalIdeal L).under A ↔ _
    rw [IsLocalization.AtPrime.under_maximalIdeal L M]
    rfl
  · have he : vanishingIdeal ℂ {x} = M.comap (Ideal.Quotient.mk P) := by
      ext a
      rw [mem_vanishingIdeal_singleton_iff]; rfl
    change Ideal.map ((algebraMap A L).comp (Ideal.Quotient.mk P)) _ = _
    rw [he, ← Ideal.map_map, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      IsLocalization.AtPrime.map_eq_maximalIdeal M L]

theorem krullDim_le_zariski_tangent_dim (P : Ideal (Poly n)) [P.IsPrime] (x : Point n)
    (hx : x ∈ zeroLocus ℂ P) :
    krullDim n (zeroLocus ℂ P) ≤ Module.finrank ℂ (zariskiTangent P x) := by
  exact tangent_aux P x hx (Localization.AtPrime (pointIdeal P x hx))

open Matrix

variable {ι : Type} [Fintype ι] {r : ℕ}

/-! ## Linear fibres over arbitrary subsets -/

private theorem select_rows (A : Matrix ι (Fin m) ℂ) (h : r ≤ A.rank) :
    ∃ a : Fin r → ι, LinearIndependent ℂ (A.row ∘ a) := by
  classical
  obtain ⟨κ,b,hb,he,hi⟩ := exists_linearIndependent' ℂ A.row
  let := Fintype.ofInjective b hb
  have hc : Fintype.card κ = A.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, he,
      rank_eq_finrank_span_row]
  let e := Fintype.equivFin κ
  let j : Fin r ↪ Fin (Fintype.card κ) := Fin.castLEEmb (h.trans_eq hc.symm)
  exact ⟨b ∘ e.symm ∘ j, hi.comp _ (e.symm.injective.comp j.injective)⟩

theorem exists_minor (A : Matrix ι (Fin m) ℂ) (h : r ≤ A.rank) :
    ∃ (a : Fin r → ι) (c : Fin r → Fin m), Function.Injective c ∧
      (A.submatrix a c).det ≠ 0 := by
  obtain ⟨a,ha⟩ := select_rows A h
  let D := A.submatrix a id
  have hd : r ≤ Dᵀ.rank := by
    rw [rank_transpose, rank_eq_finrank_span_row]
    have hh := linearIndependent_iff_card_eq_finrank_span.mp ha
    rw [Fintype.card_fin, Set.finrank] at hh
    exact hh.le
  obtain ⟨c,hc⟩ := select_rows Dᵀ hd
  exact ⟨a, c, Function.Injective.of_comp hc.injective,
    ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp hc)).ne_zero⟩

private theorem extend_columns (c : Fin r → Fin m) (hc : Function.Injective c)
    (h : r + d = m) : ∃ e : Fin r ⊕ Fin d ≃ Fin m, ∀ i, e (.inl i) = c i := by
  classical
  let e := Equiv.ofInjective c hc
  let g := Equiv.sumCompl (· ∈ Set.range c)
  have hg := Fintype.card_congr g
  rw [Fintype.card_sum, ← Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin] at hg
  let k : Fin d ≃ {x // x ∉ Set.range c} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    omega)
  exact ⟨(Equiv.sumCongr e k).trans g, fun _ => rfl⟩

def linearFiber (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ) :
    Set (Point (n+m)) :=
  {z | ∃ x ∈ B, ∃ y, M x *ᵥ y = 0 ∧ Fin.append x y = z}

def puncturedFiber (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ) :
    Set (Point (n+m)) :=
  {z | ∃ x ∈ B, ∃ y, y ≠ 0 ∧ M x *ᵥ y = 0 ∧ Fin.append x y = z}

/-- On the open set det A ≠ 0 use z = (det A)⁻¹ q for the free coordinates q.
The pivot equation A p + D q = 0 then gives p = -adj(A) D z. -/
private def param {R : Type} [CommRing R] (A : Matrix (Fin r) (Fin r) R)
    (D : Matrix (Fin r) (Fin d) R) (z : Fin d → R) : Fin r ⊕ Fin d → R :=
  Sum.elim (-(A.adjugate *ᵥ (D *ᵥ z))) (A.det • z)

private theorem map_param {R : Type} [CommRing R] (f : R →+* ℂ)
    (A : Matrix (Fin r) (Fin r) R) (D : Matrix (Fin r) (Fin d) R) (z : Fin d → R) :
    f ∘ param A D z = param (A.map f) (D.map f) (f ∘ z) := by
  funext i
  cases i with
  | inl i =>
    have h : A.adjugate.map f = (A.map f).adjugate := f.map_adjugate _
    have hd : f ∘ (D *ᵥ z) = D.map f *ᵥ f ∘ z := funext (f.map_mulVec _ _)
    simp only [Function.comp_apply, param, Sum.elim_inl, Pi.neg_apply, map_neg,
      RingHom.map_mulVec, h, hd]
  | inr i =>
    simp only [Function.comp_apply, param, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      map_mul, RingHom.map_det]
    rfl

private theorem solve_minor (A : Matrix (Fin r) (Fin r) ℂ)
    (D : Matrix (Fin r) (Fin d) ℂ) (ha : A.det ≠ 0) (y : Fin r ⊕ Fin d → ℂ)
    (hy : Matrix.fromCols A D *ᵥ y = 0) : ∃ z, param A D z = y := by
  let p := y ∘ Sum.inl
  let q := y ∘ Sum.inr
  have he : Sum.elim p q = y := by funext i; cases i <;> rfl
  rw [← he, Matrix.fromCols_mulVec_sumElim] at hy
  have h1 : D *ᵥ q = -(A *ᵥ p) := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  refine ⟨A.det⁻¹ • q, ?_⟩
  unfold param
  rw [Matrix.mulVec_smul, h1, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_neg,
    inv_smul_smul₀ ha, neg_neg, smul_inv_smul₀ ha, he]

private theorem eval_append (x : Point n) (y : Point m) (p : Poly n) :
    eval (Fin.append x y) (rename (Fin.castAdd m) p) = eval x p := by
  rw [eval_rename]
  simp [Function.comp_def]

omit [Fintype ι] in
private theorem chart_dim (B : Set (Point n)) (hb : B.Nonempty)
    (M : Point n → Matrix ι (Fin m) ℂ) (F : Matrix ι (Fin m) (Poly n))
    (hf : ∀ x, F.map (eval x) = M x) (a : Fin r → ι) (e : Fin r ⊕ Fin d ≃ Fin m) :
    krullDim (n+m) (linearFiber {x ∈ B | ((M x).submatrix a (e ∘ Sum.inl)).det ≠ 0} M) ≤
      krullDim n B + d := by
  let G := F.map (rename (Fin.castAdd d))
  let A := G.submatrix a (e ∘ Sum.inl)
  let D := G.submatrix a (e ∘ Sum.inr)
  let z (i : Fin d) : Poly (n+d) := X (Fin.natAdd n i)
  let H := Fin.append (fun i => X (Fin.castAdd d i)) (param A D z ∘ e.symm)
  rw [← cylinder_dim hb d]
  apply le_trans _ (krullDim_poly_image_le _ H)
  apply krullDim_mono
  rintro _ ⟨x,⟨hx,ha⟩,y,hy,rfl⟩
  let R := (M x).submatrix a (e ∘ Sum.inl)
  let T := (M x).submatrix a (e ∘ Sum.inr)
  have he : Matrix.fromCols R T = (M x).submatrix a e := by
    ext i j; cases j <;> rfl
  have hz : Matrix.fromCols R T *ᵥ (y ∘ e) = 0 := by
    rw [he, submatrix_mulVec_equiv]
    simp [Function.comp_assoc, hy]
  obtain ⟨t,ht⟩ := solve_minor R T ha (y ∘ e) hz
  refine ⟨Fin.append x t, ⟨x,hx,t,rfl⟩, ?_⟩
  let v := eval (Fin.append x t)
  have hG : G.map v = M x := by
    rw [← hf]
    ext i j
    exact eval_append x t _
  have hA : A.map v = R := by unfold A; rw [← submatrix_map, hG]
  have hD : D.map v = T := by unfold D; rw [← submatrix_map, hG]
  have hZ : v ∘ z = t := by funext i; simp [v,z]
  have hpar := map_param v A D z
  rw [hA,hD,hZ,ht] at hpar
  funext j
  cases j using Fin.addCases with
  | left i => simp [polyMap,H]
  | right i =>
    simp only [polyMap, H, Fin.append_right, aeval_eq_eval]
    exact (congrFun hpar (e.symm i)).trans (by simp)

/-- Each minor gives a separate chart, so the estimate also applies to strata
where the rank drops below its generic value. -/
theorem linear_fiber_krullDim_le (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ)
    (hp : ∀ i j, ∃ p : Poly n, ∀ x, eval x p = M x i j) (hd : d ≤ m)
    (hr : ∀ x ∈ B, m ≤ (M x).rank + d) :
    krullDim (n+m) (linearFiber B M) ≤ krullDim n B + d := by
  classical
  obtain hb | hb := B.eq_empty_or_nonempty
  · rw [show linearFiber B M = ∅ by ext; simp [linearFiber,hb], krullDim_empty]
    exact Nat.zero_le _
  choose F hf using hp
  let U (w : (Fin (m-d) → ι) × (Fin (m-d) ⊕ Fin d ≃ Fin m)) :=
    linearFiber {x ∈ B | ((M x).submatrix w.1 (w.2 ∘ Sum.inl)).det ≠ 0} M
  apply krullDim_cover U
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,c,hc,hm⟩ := exists_minor (M x) (Nat.sub_le_iff_le_add.mpr (hr x hx))
    obtain ⟨e,he⟩ := extend_columns c hc (Nat.sub_add_cancel hd)
    exact ⟨(a,e),x,⟨hx,by rwa [show (e ∘ Sum.inl) = c from funext he]⟩,y,hy,rfl⟩
  · exact fun w => chart_dim B hb M (Matrix.of F) (fun x => Matrix.ext fun i j => hf i j x) w.1 w.2

omit [Fintype ι] in
private theorem ker_projection (A : Matrix ι (Fin m) ℂ) (h : A.rank + d ≤ m) :
    ∃ c : Fin d → Fin m, ∀ t : Point d, ∃ y, A *ᵥ y = 0 ∧ y ∘ c = t := by
  let K := LinearMap.ker A.mulVecLin
  let e := (Module.finBasis ℂ K).equivFun.symm
  let L := K.subtype.comp e.toLinearMap
  let G := L.toMatrix'
  have hi : Function.Injective L := K.injective_subtype.comp e.injective
  have he : G.mulVecLin = L := LinearMap.ext fun _ => L.toMatrix'_mulVec _
  have hr : d ≤ G.rank := by
    have hh := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    rw [Matrix.rank, he, LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
    unfold K
    unfold Matrix.rank at h
    omega
  obtain ⟨c,hc⟩ := select_rows G hr
  let T := G.submatrix c id
  have ht : T.rank = d := by
    have heq := linearIndependent_iff_card_eq_finrank_span.mp hc
    rw [Set.finrank, Fintype.card_fin] at heq
    rw [rank_eq_finrank_span_row]
    exact heq.symm
  have hs : Function.Surjective T.mulVecLin := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact ht))
  refine ⟨c, fun t => ?_⟩
  obtain ⟨v,rfl⟩ := hs t
  refine ⟨L v,(e v).property,?_⟩
  rw [← he]
  rfl

omit [Fintype ι] in
/-- Cover by the finite choices of d coordinates projecting the kernel onto affine d-space. -/
theorem linear_fiber_krullDim_ge (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ)
    (hb : B.Nonempty) (hr : ∀ x ∈ B, (M x).rank + d ≤ m) :
    krullDim n B + d ≤ krullDim (n+m) (linearFiber B M) := by
  let U (c : Fin d → Fin m) :=
    {x ∈ B | ∀ t : Point d, ∃ y, M x *ᵥ y = 0 ∧ y ∘ c = t}
  have hc (x) (hx : x ∈ B) : ∃ c, x ∈ U c := by
    obtain ⟨c,hh⟩ := ker_projection (M x) (hr x hx)
    exact ⟨c,hx,hh⟩
  have hs (c) (hu : (U c).Nonempty) :
      krullDim n (U c) + d ≤ krullDim (n+m) (linearFiber B M) := by
    rw [← cylinder_dim hu d]
    let H : Fin (n+d) → Poly (n+m) :=
      Fin.append (fun i => X (Fin.castAdd m i)) (fun i => X (Fin.natAdd n (c i)))
    apply le_trans _ (krullDim_poly_image_le _ H)
    apply krullDim_mono
    rintro _ ⟨x,⟨hx,h⟩,t,rfl⟩
    obtain ⟨y,hy,rfl⟩ := h t
    refine ⟨_,⟨x,hx,y,hy,rfl⟩,?_⟩
    funext j
    cases j using Fin.addCases <;> simp [H,polyMap]
  obtain ⟨x,hx⟩ := hb
  obtain ⟨c,hm⟩ := hc x hx
  have hd := (Nat.le_add_left d _).trans (hs c ⟨x,hm⟩)
  apply (Nat.le_sub_iff_add_le hd).mp
  apply krullDim_cover U hc
  intro i
  obtain hi | hi := (U i).eq_empty_or_nonempty
  · rw [hi, krullDim_empty]; exact Nat.zero_le _
  exact (Nat.le_sub_iff_add_le hd).mpr (hs i hi)

omit [Fintype ι] in
theorem linear_fiber_remove_zero (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ)
    (hd : 1 ≤ d) (hr : ∀ x ∈ B, (M x).rank + d ≤ m) :
    krullDim (n+m) (puncturedFiber B M) = krullDim (n+m) (linearFiber B M) := by
  have he : vanishingIdeal ℂ (puncturedFiber B M) = vanishingIdeal ℂ (linearFiber B M) := by
    apply le_antisymm _ (vanishingIdeal_anti_mono (by
      rintro _ ⟨x,hx,y,_,hy,rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩))
    rintro f hf _ ⟨x,hx,y,hy,rfl⟩
    by_cases h : y = 0
    · subst y
      obtain ⟨c,hc⟩ := ker_projection (M x) (hr x hx)
      let j : Fin d := ⟨0,hd⟩
      obtain ⟨u,hu,he⟩ := hc 1
      have hj : u (c j) = 1 := congrFun he j
      let F : Fin (n+m) → Poly 1 := Fin.append (fun i => C (x i)) (fun i => X 0 * C (u i))
      have hF (t : Point 1) : polyMap F t = Fin.append x (t 0 • u) := by
        funext i
        cases i using Fin.addCases <;> simp [F,polyMap]
      have hz : aeval F f * X 0 = 0 := by
        apply MvPolynomial.funext
        intro t
        rw [map_mul, eval_X, map_zero, ← aeval_eq_eval, eval_comp, hF]
        by_cases ht : t 0 = 0
        · rw [ht, mul_zero]
        have hn : t 0 • u ≠ 0 := by
          intro e
          have h1 := congrFun e (c j)
          simp [hj,ht] at h1
        rw [hf _ ⟨x,hx,_,hn,by rw [mulVec_smul, hu, smul_zero],rfl⟩,zero_mul]
      have hp := (mul_eq_zero.mp hz).resolve_right (X_ne_zero _)
      have h0 := eval_comp F 0 f
      rw [hp, map_zero, hF] at h0
      simpa using h0.symm
    · exact hf _ ⟨x,hx,y,h,hy,rfl⟩
  unfold krullDim
  rw [he]

end

end W4_CoupledCluster.CCZ412KrullTools
