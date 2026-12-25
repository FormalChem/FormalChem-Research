module

public import FormalChemResearch.CoupledCluster.Numbering
public import FormalChemResearch.CoupledCluster.SD.GenericPoint

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered
open MvPolynomial
open CCSD (krullDim krullDim_le_iff ringKrullDim_eq_of_isIntegral_inj)

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {n : ℕ}
theorem quotientDim_antitone {R : Type*} [CommRing R] {I J : Ideal R} (h : I ≤ J) :
    ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  exact Order.krullDim_le_of_strictMono
    (fun p => ⟨p.val, show I ≤ p.val.asIdeal from h.trans p.property⟩)
    (fun _ _ hlt => hlt)

theorem quotientDim_eq_iSup_minimalPrimes {R : Type*} [CommRing R] (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ⨆ P ∈ I.minimalPrimes, ringKrullDim (R ⧸ P) := by
  apply le_antisymm
  · apply CCSD.quotientDim_le_of_primes
    intro P hp h
    obtain ⟨J,hJ,hJP⟩ := Ideal.exists_minimalPrimes_le h
    exact (quotientDim_antitone hJP).trans (le_iSup₂_of_le J hJ le_rfl)
  · exact iSup₂_le fun _ hP => quotientDim_antitone hP.1.2
theorem origin_ideal_eq (n : ℕ) :
    vanishingIdeal ℂ ({0} : Set (Fin n → ℂ)) =
      Ideal.span (Set.range (X : Fin n → MvPolynomial (Fin n) ℂ)) := by
  change _ = idealOfVars (Fin n) ℂ
  ext p
  rw [mem_vanishingIdeal_singleton_iff, ← pow_one (idealOfVars (Fin n) ℂ),
    mem_pow_idealOfVars_iff', aeval_eq_eval, eval_zero, constantCoeff_eq]
  simp [Finsupp.degree_eq_zero_iff]


private theorem norm_dim {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {s : ℕ} (g : MvPolynomial (Fin s) K →ₐ[K] A) (hg : Function.Injective g)
    (hf : g.Finite) : ringKrullDim A = (s : WithBot ℕ∞) := by
  let := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial (Fin s) K) A := hf
  rw [← ringKrullDim_eq_of_isIntegral_inj (MvPolynomial (Fin s) K) A hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin]
def translate {n : ℕ} (x : Point n) : Poly n ≃ₐ[ℂ] Poly n :=
  AlgEquiv.ofAlgHom (aeval fun (i : Fin n) => X i + C (x i)) (aeval fun i => X i - C (x i))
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
  simpa using CCSD.origin_height_ge ℂ (Fin n)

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

def pointIdeal (P : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus ℂ P) :
    Ideal (Poly n ⧸ P) :=
  RingHom.ker (Ideal.Quotient.liftₐ P (aeval x) (fun a h => hx a h))

instance pointIdeal_maximal (P : Ideal (Poly n)) (x : Point n) (hx : x ∈ zeroLocus ℂ P) :
    (pointIdeal P x hx).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Ideal.Quotient.mk P (C c), by
    change aeval x (C c) = c
    simp⟩)

open IsLocalRing
def linearPartAt (x : Point n) (f : Poly n) : Module.Dual ℂ (Point n) :=
  ∑ i : Fin n, aeval x (pderiv i f) • LinearMap.proj i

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
  carrier := {v : Point n | ∀ f ∈ P, linearPartAt x f v = 0}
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
    krullDim (zeroLocus ℂ P) ≤ Module.finrank ℂ (zariskiTangent P x) := by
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
    krullDim (zeroLocus ℂ P) ≤ Module.finrank ℂ (zariskiTangent P x) := by
  exact tangent_aux P x hx (Localization.AtPrime (pointIdeal P x hx))
private theorem rabinowitsch_clear_denom {n : ℕ} (Q : Ideal (Poly (n + 1)))
    (g : Poly n)
    (hg : X (Fin.last n) * rename Fin.castSucc g - 1 ∈ Q) (p : Poly (n + 1)) :
    ∃ (k : ℕ) (h : Poly n),
      (rename Fin.castSucc g) ^ k * p - rename Fin.castSucc h ∈ Q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, C c, by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨k₁, h₁, hp₁⟩ := ih₁
    obtain ⟨k₂, h₂, hp₂⟩ := ih₂
    refine ⟨k₁ + k₂, g ^ k₂ * h₁ + g ^ k₁ * h₂, ?_⟩
    have heq : (rename Fin.castSucc g) ^ (k₁ + k₂) * (p₁ + p₂) -
        rename Fin.castSucc (g ^ k₂ * h₁ + g ^ k₁ * h₂) =
        (rename Fin.castSucc g) ^ k₂ * ((rename Fin.castSucc g) ^ k₁ * p₁ - rename Fin.castSucc h₁) +
        (rename Fin.castSucc g) ^ k₁ * ((rename Fin.castSucc g) ^ k₂ * p₂ - rename Fin.castSucc h₂) := by
      simp only [map_add, map_mul, map_pow, pow_add]
      ring
    rw [heq]
    exact Q.add_mem (Q.mul_mem_left _ hp₁) (Q.mul_mem_left _ hp₂)
  | mul_X p j ih =>
    obtain ⟨k, h, hp⟩ := ih
    refine Fin.lastCases ?_ (fun i => ?_) j
    · refine ⟨k + 1, h, ?_⟩
      have heq : (rename Fin.castSucc g) ^ (k + 1) * (p * X (Fin.last n)) - rename Fin.castSucc h =
          ((rename Fin.castSucc g) ^ k * p) * (X (Fin.last n) * rename Fin.castSucc g - 1) +
          ((rename Fin.castSucc g) ^ k * p - rename Fin.castSucc h) := by
        rw [pow_succ]
        ring
      rw [heq]
      exact Q.add_mem (Q.mul_mem_left _ hg) hp
    · refine ⟨k, h * X i, ?_⟩
      have heq : (rename Fin.castSucc g) ^ k * (p * X i.castSucc) - rename Fin.castSucc (h * X i) =
          X i.castSucc * ((rename Fin.castSucc g) ^ k * p - rename Fin.castSucc h) := by
        simp only [map_mul, rename_X]
        ring
      rw [heq]
      exact Q.mul_mem_left _ hp

private theorem rabinowitsch_ringKrullDim_le {n : ℕ} (Q : Ideal (Poly (n + 1)))
    [Q.IsPrime]
    (g : Poly n) (hg : X (Fin.last n) * rename Fin.castSucc g - 1 ∈ Q) :
    ringKrullDim (Poly (n + 1) ⧸ Q) ≤
      ringKrullDim (Poly n ⧸ Q.comap (rename Fin.castSucc).toRingHom) := by
  let P := Q.comap (rename Fin.castSucc).toRingHom
  let φ : Poly n ⧸ P →+* Poly (n + 1) ⧸ Q :=
    Ideal.Quotient.lift P ((Ideal.Quotient.mk Q).comp (rename Fin.castSucc).toRingHom)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hunit : IsUnit (φ (Ideal.Quotient.mk P g)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk Q (X (Fin.last n)), ?_⟩
    change Ideal.Quotient.mk Q (rename Fin.castSucc g) * Ideal.Quotient.mk Q (X (Fin.last n)) = 1
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk Q), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact hg
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ)
  intro p q hpq
  refine lt_of_le_not_ge (Ideal.comap_mono (show p.asIdeal ≤ q.asIdeal from hpq.le)) ?_
  intro hge
  apply hpq.not_ge
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨k, h, hfh⟩ := rabinowitsch_clear_denom Q g hg f
  have hrel : (φ (Ideal.Quotient.mk P g)) ^ k * Ideal.Quotient.mk Q f =
      φ (Ideal.Quotient.mk P h) := by
    have h0 : Ideal.Quotient.mk Q ((rename Fin.castSucc g) ^ k * f - rename Fin.castSucc h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hfh
    rw [map_sub, sub_eq_zero, map_mul, map_pow] at h0
    exact h0
  have hmem_q : φ (Ideal.Quotient.mk P h) ∈ q.asIdeal := by
    rw [← hrel]
    exact q.asIdeal.mul_mem_left _ ha
  have hmem_p : (φ (Ideal.Quotient.mk P g)) ^ k * Ideal.Quotient.mk Q f ∈ p.asIdeal := by
    rw [hrel]
    exact hge hmem_q
  rcases p.isPrime.mem_or_mem hmem_p with hgk | hf
  · exfalso
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal (p.isPrime.mem_of_pow_mem k hgk) hunit)
  · exact hf

private theorem local_prime_comap_dim_le {R : Type} [CommRing R] (M : Ideal R) [M.IsPrime]
    (Q_L : Ideal (Localization.AtPrime M)) [Q_L.IsPrime] :
    ringKrullDim (Localization.AtPrime M ⧸ Q_L) ≤
      ringKrullDim (R ⧸ Q_L.comap (algebraMap R (Localization.AtPrime M))) := by
  let L := Localization.AtPrime M
  let u := algebraMap R L
  rw [ringKrullDim_quotient, ringKrullDim_quotient]
  apply Order.krullDim_le_of_strictMono
    (fun p => ⟨PrimeSpectrum.comap u p.val, Ideal.comap_mono p.property⟩)
  intro p q hpq
  refine lt_of_le_not_ge (Ideal.comap_mono (show p.val.asIdeal ≤ q.val.asIdeal from hpq.le)) ?_
  intro hge
  apply hpq.not_ge
  exact (IsLocalization.orderEmbedding M.primeCompl L).le_iff_le.mp hge

/-- Local Rabinowitsch component lower bound: if `r` polynomials `f` vanish at `x₀`, `g(x₀) ≠ 0`,
and every point of `V(f) \ V(g)` belongs to `S`, then `S` has an irreducible component through
`x₀` of Krull dimension at least `n - r`. -/
theorem exists_component_dim_ge_of_rabinowitsch
    {n r : ℕ} (S : Set (Point n)) (x₀ : Point n)
    (f : Fin r → Poly n) (g : Poly n)
    (hx₀ : ∀ i, aeval x₀ (f i) = 0) (hg₀ : aeval x₀ g ≠ 0)
    (hsub : ∀ x : Point n, (∀ i, aeval x (f i) = 0) → aeval x g ≠ 0 → x ∈ S) :
    ∃ P ∈ (vanishingIdeal ℂ S).minimalPrimes,
      x₀ ∈ zeroLocus ℂ P ∧ n - r ≤ krullDim (zeroLocus ℂ P) := by
  classical
  have hxS : x₀ ∈ S := hsub x₀ hx₀ hg₀
  by_cases hnr : n ≤ r
  · have hle : vanishingIdeal ℂ S ≤ vanishingIdeal ℂ ({x₀} : Set (Point n)) :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hxS)
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
    refine ⟨P, hP, ?_, by omega⟩
    exact (zeroLocus_anti_mono hPx) (zeroLocus_vanishingIdeal_le _ (Set.mem_singleton x₀))
  have hpos : 0 < n - r := by omega
  let F : Fin (r + 1) → Poly (n + 1) :=
    Fin.snoc (fun i : Fin r => rename Fin.castSucc (f i)) (X (Fin.last n) * rename Fin.castSucc g - 1)
  let w₀ : Point (n + 1) := Fin.snoc x₀ (aeval x₀ g)⁻¹
  have hw₀_cast : (fun i : Fin n => w₀ i.castSucc) = x₀ := by
    funext i; simp [w₀]
  have hw₀_eval (p : Poly n) : aeval w₀ (rename Fin.castSucc p) = aeval x₀ p := by
    rw [aeval_eq_eval, eval_rename, aeval_eq_eval]
    exact congrArg (fun v => eval v p) hw₀_cast
  have hF0 : ∀ k : Fin (r + 1), aeval w₀ (F k) = 0 := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [F, Fin.snoc_last, map_sub, map_mul, aeval_X, map_one, hw₀_eval]
      simp only [w₀, Fin.snoc_last, inv_mul_cancel₀ hg₀, sub_self]
    · simp only [F, Fin.snoc_castSucc, hw₀_eval, hx₀]
  let M : Ideal (Poly (n + 1)) :=
    vanishingIdeal ℂ ({w₀} : Set (Point (n + 1)))
  have hMmax : M.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨w₀, rfl⟩
  let L := Localization.AtPrime M
  let u := algebraMap (Poly (n + 1)) L
  let J : Ideal (Poly (n + 1)) := Ideal.span (Set.range F)
  have hJM : J ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr (hF0 k)
  let t : Finset L := Finset.univ.image (fun k => u (F k))
  have hJmap : J.map u = Ideal.span (t : Set L) := by
    unfold J t
    rw [Ideal.map_span, Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  have ht_jac : (t : Set L) ⊆ Ring.jacobson L := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← Ideal.span_le, ← hJmap,
      Ideal.map_le_iff_le_comap]
    have hum : Ideal.comap u (IsLocalRing.maximalIdeal L) = M :=
      IsLocalization.AtPrime.under_maximalIdeal L M
    rw [hum]
    exact hJM
  have hdimL : ringKrullDim L = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M L,
      height_eq_ringKrullDim_of_isMaximal_of_fg_domain_complex M,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have hbound := ringKrullDim_le_ringKrullDim_quotient_add_card t ht_jac
  rw [← hJmap, hdimL] at hbound
  have htcard : t.card ≤ r + 1 := Finset.card_image_le.trans (by simp)
  have hJL_ge : ((n - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (L ⧸ J.map u) := by
    have h1 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (L ⧸ J.map u) + ((r + 1 : ℕ) : WithBot ℕ∞) :=
      hbound.trans (add_le_add le_rfl (by exact_mod_cast htcard))
    cases hval : ringKrullDim (L ⧸ J.map u) with
    | bot =>
      rw [hval] at h1
      simp at h1
    | coe a =>
      rw [hval] at h1
      cases a with
      | top => simp
      | coe m =>
        have h1' : n + 1 ≤ m + (r + 1) := by
          have h1'' : ((n + 1 : ℕ) : ℕ∞) ≤ ((m + (r + 1) : ℕ) : ℕ∞) := by
            have := WithBot.coe_le_coe.mp (show (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
              (((m : ℕ∞) + ((r + 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) from h1)
            simpa [Nat.cast_add] using this
          exact Nat.cast_le.mp h1''
        have h2' : n - r ≤ m := by omega
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h2')
  have hexQ : ∃ Q_L ∈ (J.map u).minimalPrimes,
      ((n - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (L ⧸ Q_L) := by
    by_contra! hall
    have hle_d : ∀ Q_L ∈ (J.map u).minimalPrimes,
        ringKrullDim (L ⧸ Q_L) ≤ ((n - r - 1 : ℕ) : WithBot ℕ∞) := by
      intro Q_L hQ
      have hlt := hall Q_L hQ
      cases hval : ringKrullDim (L ⧸ Q_L) with
      | bot => exact bot_le
      | coe a =>
        rw [hval] at hlt
        cases a with
        | top =>
          simp only [← WithBot.coe_natCast, WithBot.coe_lt_coe, not_top_lt] at hlt
        | coe m =>
          have hlt' : m < n - r := Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
          have hle' : m ≤ n - r - 1 := by omega
          exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle')
    have hsup : ringKrullDim (L ⧸ J.map u) ≤ ((n - r - 1 : ℕ) : WithBot ℕ∞) := by
      rw [quotientDim_eq_iSup_minimalPrimes]
      exact iSup₂_le hle_d
    have hcontra : n - r ≤ n - r - 1 :=
      Nat.cast_le.mp (WithBot.coe_le_coe.mp (hJL_ge.trans hsup))
    omega
  obtain ⟨Q_L, hQL_min, hQL_dim⟩ := hexQ
  have : Q_L.IsPrime := hQL_min.1.1
  let Q : Ideal (Poly (n + 1)) := Q_L.comap u
  have : Q.IsPrime := Ideal.IsPrime.comap u
  have hJQ : J ≤ Q := Ideal.map_le_iff_le_comap.mp hQL_min.1.2
  have hQM : Q ≤ M := by
    have hle := IsLocalRing.le_maximalIdeal_of_isPrime Q_L
    have hc := Ideal.comap_mono (f := u) hle
    have hum : Ideal.comap u (IsLocalRing.maximalIdeal L) = M :=
      IsLocalization.AtPrime.under_maximalIdeal L M
    rwa [hum] at hc
  have hQ_dim : ((n - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Poly (n + 1) ⧸ Q) :=
    hQL_dim.trans (local_prime_comap_dim_le M Q_L)
  let P' : Ideal (Poly n) := Q.comap (rename Fin.castSucc).toRingHom
  have : P'.IsPrime := Ideal.IsPrime.comap _
  have hhg : X (Fin.last n) * rename Fin.castSucc g - 1 ∈ Q :=
    hJQ (Ideal.subset_span ⟨Fin.last r, by simp [F]⟩)
  have hP'_dim : ((n - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Poly n ⧸ P') :=
    hQ_dim.trans (rabinowitsch_ringKrullDim_le Q g hhg)
  have hx₀P' : x₀ ∈ zeroLocus ℂ P' := by
    intro a ha
    have haM : rename Fin.castSucc a ∈ M := hQM ha
    have hev := (mem_vanishingIdeal_singleton_iff _ _).mp haM
    rwa [hw₀_eval] at hev
  have hIP' : vanishingIdeal ℂ S ≤ P' := by
    intro a ha
    change rename Fin.castSucc a ∈ Q
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q]
    intro w hw
    have hw_pi : (fun i : Fin n => w i.castSucc) ∈ S := by
      apply hsub (fun i => w i.castSucc)
      · intro i
        have hi : F i.castSucc ∈ Q := hJQ (Ideal.subset_span ⟨i.castSucc, rfl⟩)
        have h0 := hw _ hi
        simp only [F, Fin.snoc_castSucc, aeval_eq_eval, eval_rename] at h0
        exact h0
      · have h0 := hw _ hhg
        simp only [map_sub, map_mul, aeval_X, map_one, sub_eq_zero, aeval_eq_eval,
          eval_rename] at h0
        intro hzg
        change eval (w ∘ Fin.castSucc) g = 0 at hzg
        rw [hzg, mul_zero] at h0
        exact zero_ne_one h0
    rw [aeval_eq_eval, eval_rename]
    exact ha _ hw_pi
  obtain ⟨P, hP_min, hPP'⟩ := Ideal.exists_minimalPrimes_le hIP'
  have : P.IsPrime := hP_min.1.1
  refine ⟨P, hP_min, zeroLocus_anti_mono hPP' hx₀P', ?_⟩
  have hP_dim : ((n - r : ℕ) : WithBot ℕ∞) ≤ (krullDim (zeroLocus ℂ P) : WithBot ℕ∞) := by
    have h1 := hP'_dim.trans (quotientDim_antitone hPP')
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P] at h1
    exact h1.trans ((krullDim_le_iff _ _).mp le_rfl)
  exact_mod_cast hP_dim
end FormalChemResearch.CoupledCluster.Ordered
