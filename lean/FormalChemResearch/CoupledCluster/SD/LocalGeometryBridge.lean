module

public import FormalChemResearch.CoupledCluster.SD.Strata
public import FormalChemResearch.CoupledCluster.SD.FibreEquation

@[expose] public section


/-! Fibres, smooth charts and minimal primes of the (4,4) CCSD equations. -/

noncomputable section
open MvPolynomial Module
namespace FormalChemResearch.CCSD
open Four

variable {K : Type} [Field K]

section Smooth

open Algebra Matrix

private theorem smooth_chart {ι τ A : Type} [Fintype ι] [Fintype τ]
    [CommRing A] [Algebra K A] (P : PreSubmersivePresentation K A ι τ) :
    IsStandardSmoothOfRelativeDimension (Fintype.card ι - Fintype.card τ) K
      (Localization.Away P.jacobian) := by
  let L := Localization.Away P.jacobian
  let Q := PreSubmersivePresentation.localizationAway L P.jacobian
  let U : SubmersivePresentation K L (Unit ⊕ ι) (Unit ⊕ τ) :=
    { toPreSubmersivePresentation := Q.comp P
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.smul_def, show Q.jacobian = algebraMap A L P.jacobian from
            PreSubmersivePresentation.localizationAway_jacobian (S := L) P.jacobian]
        exact (IsLocalization.Away.algebraMap_isUnit _).mul
          (IsLocalization.Away.algebraMap_isUnit _) }
  apply U.isStandardSmoothOfRelativeDimension
  simp [Presentation.dimension, Nat.card_eq_fintype_card, Nat.add_sub_add_left]

private theorem smooth_of_rank {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (f : τ → MvPolynomial ι K) (x : ι → K)
    (hr : (Matrix.of fun i j => eval x (pderiv j (f i))).rank = Fintype.card τ)
    (q : PrimeSpectrum (MvPolynomial ι K ⧸ Ideal.span (Set.range f)))
    (hq : ∀ p, Ideal.Quotient.mk _ p ∈ q.asIdeal ↔ eval x p = 0) :
    q ∈ smoothLocus K _ ∧ ∃ g ∉ q.asIdeal,
      IsStandardSmoothOfRelativeDimension (Fintype.card ι - Fintype.card τ) K
        (Localization.Away g) := by
  classical
  let J := Matrix.of fun i j => eval x (pderiv j (f i))
  let A := MvPolynomial ι K ⧸ Ideal.span (Set.range f)
  obtain ⟨a,ha⟩ := Pivot.cols J hr
  let b := a ∘ Fintype.equivFin τ
  let P := PreSubmersivePresentation.naive (v := f) b
    (a.injective.comp (Fintype.equivFin τ).injective)
  have hm : (eval x).mapMatrix P.jacobiMatrix = (J.submatrix id b)ᵀ := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
    rfl
  have hb : (J.submatrix id b).rank = Fintype.card τ :=
    ((J.submatrix id a).rank_submatrix (Equiv.refl τ) (Fintype.equivFin τ)).trans ha
  have hval : aeval (R := K) P.val = Ideal.Quotient.mkₐ K (Ideal.span (Set.range f)) := by
    ext i
    rw [aeval_X]
    rfl
  have hn : P.jacobian ∉ q.asIdeal := by
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, hval]
    change Ideal.Quotient.mk _ _ ∉ q.asIdeal
    rw [hq, RingHom.map_det, hm, Matrix.det_transpose, ← ne_eq, ← isUnit_iff_ne_zero,
      ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card]
    exact hb
  have hc := smooth_chart P
  refine ⟨?_, P.jacobian, hn, hc⟩
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsStandardSmooth K (Localization.Away P.jacobian) :=
    IsStandardSmoothOfRelativeDimension.isStandardSmooth (Fintype.card ι - Fintype.card τ)
  exact (basicOpen_subset_smoothLocus_iff_smooth (R := K) (f := P.jacobian)).mpr
    inferInstance (show q ∈ PrimeSpectrum.basicOpen P.jacobian from hn)

end Smooth

theorem ccsd_44_tangent_dim (x : Pt K) (hr : (jacobian x).rank = 17) :
    finrank K (jacobian x).mulVecLin.ker = 35 := by
  have h := (jacobian x).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, card_var, show ccsdVars 4 4 = 52 by decide, ← Matrix.rank, hr] at h
  omega

def quotientPoint (I : Ideal (Poly K 4 4)) (x : Pt K) (hx : x ∈ zeroLocus K I) :
    PrimeSpectrum (Poly K 4 4 ⧸ I) :=
  ⟨Ideal.map (Ideal.Quotient.mk _) (vanishingIdeal K {x}), by
    apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    intro p hp
    exact (mem_vanishingIdeal_singleton_iff _ _).mpr
      (hx p (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hp)))⟩

private theorem quotientPoint_mem (I : Ideal (Poly K 4 4)) (x : Pt K) (hx : x ∈ zeroLocus K I)
    (p : Poly K 4 4) :
    Ideal.Quotient.mk _ p ∈ (quotientPoint I x hx).asIdeal ↔ eval x p = 0 := by
  change _ ∈ (vanishingIdeal K {x}).map _ ↔ _
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, ← aeval_eq_eval]
  constructor
  · rintro ⟨u,hu,he⟩
    have h := hx _ ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he)
    rw [map_sub, (mem_vanishingIdeal_singleton_iff _ _).mp hu, zero_sub, neg_eq_zero] at h
    exact h
  · exact fun h => ⟨p,(mem_vanishingIdeal_singleton_iff _ _).mpr h,rfl⟩

/-- The point in the quotient by the original equations, before reduction. -/
def Four.equationPoint (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4) :=
  quotientPoint (K := K) (ccsdIdeal K 4 4) x hx

/-- The point in the reduced coordinate ring. -/
def Four.reducedPoint (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4) :=
  quotientPoint (K := K) (vanishingIdeal K (ccsdZeroLocus K 4 4)) x (zeroLocus_vanishingIdeal_le _ hx)

variable [CharZero K] [IsAlgClosed K]

theorem ccsd_44_local_dimension (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4) :
    ringKrullDim (Localization.AtPrime (equationPoint x hx).asIdeal) = 35 := by
  let M := vanishingIdeal K {x}
  have : M.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x,rfl⟩
  let q := equationPoint x hx
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal)]
  apply le_antisymm
  · refine Ideal.height_le_ringKrullDim_of_isPrime.trans ?_
    have h := (krullDim_le_iff _ 35).mp (ccsd_44_dimension K).le
    rw [ccsdZeroLocus, vanishingIdeal_zeroLocus_eq_radical, ringKrullDim_quotient,
      PrimeSpectrum.zeroLocus_radical, ← ringKrullDim_quotient] at h
    exact h
  · have hs : Set.range (ccsdEquations K 4 4) ⊆ M := by
      rintro _ ⟨i,rfl⟩
      exact (mem_vanishingIdeal_singleton_iff _ _).mpr
        (hx _ (Ideal.subset_span (Set.mem_range_self i)))
    have he : (Set.range (ccsdEquations K 4 4)).encard ≤ (Fintype.card (EqIndex 4 4) : ℕ∞) := by
      simpa using Set.encard_image_le (ccsdEquations K 4 4) Set.univ
    have h : (Fintype.card (Var 4 4) : ℕ∞) ≤ q.asIdeal.height + Fintype.card (EqIndex 4 4) :=
      (point_height_ge x).trans ((Ideal.height_le_height_add_encard_of_subset _ hs).trans
        (add_le_add le_rfl he))
    rw [card_var, card_eqIndex, show ccsdVars 4 4 = 52 by decide,
      show ccsdEqs 4 4 = 17 by decide] at h
    have hl : (35 : ℕ∞) ≤ q.asIdeal.height := by
      apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top 17)).mp
      exact h
    exact WithBot.coe_le_coe.mpr hl

/-- The Jacobian criterion on the equation scheme, with the dimension of a
standard smooth neighbourhood and of the local ring at the given point. -/
theorem ccsd_44_jacobian_criterion (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4)
    (hr : (jacobian x).rank = 17) :
    let q := equationPoint x hx
    finrank K (jacobian x).mulVecLin.ker = 35 ∧
    Algebra.IsSmoothAt K q.asIdeal ∧
    ringKrullDim (Localization.AtPrime q.asIdeal) = 35 ∧
    ∃ g ∉ q.asIdeal, Algebra.IsStandardSmoothOfRelativeDimension 35 K
      (Localization.Away g) := by
  let q := equationPoint x hx
  have hj : (jacobian x).rank = Fintype.card (EqIndex 4 4) := by
    rw [hr, card_eqIndex]; decide
  obtain ⟨h,hg⟩ := smooth_of_rank (ccsdEquations K 4 4) x hj q (quotientPoint_mem _ x hx)
  rw [card_var, card_eqIndex, show ccsdVars 4 4 - ccsdEqs 4 4 = 35 by decide] at hg
  exact ⟨ccsd_44_tangent_dim x hr, h, ccsd_44_local_dimension x hx, hg⟩

section Reduction

open Algebra

/-- A standard smooth chart over a field embeds into its generic étale fibre. -/
private theorem reduced_chart {A : Type} [CommRing A] (K : Type) [Field K]
    [Algebra K A] (n : ℕ) [IsStandardSmoothOfRelativeDimension n K A] :
    IsReduced A := by
  obtain ⟨g,hg⟩ := IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n K A
  let R := MvPolynomial (Fin n) K
  let L := FractionRing R
  let := g.toRingHom.toAlgebra
  have : Etale R A := RingHom.etale_algebraMap.mp hg
  have : Module.Flat R A := inferInstance
  let f := TensorProduct.includeRight (R := R) (A := L) (B := A)
  have hi : Function.Injective f := by
    have h : ⇑f = (LinearMap.rTensor A (Algebra.ofId R L).toLinearMap).comp
        (Algebra.TensorProduct.lid R A).symm.toLinearMap := by
      ext x; simp [f]
    rw [h]
    suffices Function.Injective (LinearMap.rTensor A (Algebra.ofId R L).toLinearMap) from
      this.comp (Algebra.TensorProduct.lid R A).symm.injective
    apply Module.Flat.rTensor_preserves_injective_linearMap
    exact IsFractionRing.injective R L
  have := FormallyUnramified.isReduced_of_field L (TensorProduct R L A)
  constructor
  intro x hx
  apply hi
  rw [map_zero]
  exact (hx.map f).eq_zero

omit [CharZero K] [IsAlgClosed K] in
private theorem reduce_smooth_chart {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Surjective f)
    (hk : ∀ x, f x = 0 → IsNilpotent x) (g : A) (n : ℕ)
    [IsStandardSmoothOfRelativeDimension n K (Localization.Away g)] :
    IsStandardSmoothOfRelativeDimension n K (Localization.Away (f g)) := by
  let U := Localization.Away g
  let V := Localization.Away (f g)
  have : IsReduced U := reduced_chart K n
  let m := IsLocalization.Away.mapₐ U V f g
  have hi : Function.Injective m := by
    apply (IsLocalization.Away.map_injective_iff V (S := U) f.toRingHom g).mpr
    intro a ha
    have hz := ((hk a ha).map (algebraMap A U)).eq_zero
    obtain ⟨⟨_,k,rfl⟩,he⟩ := (IsLocalization.map_eq_zero_iff (.powers g) U a).mp hz
    exact ⟨k,he⟩
  have hs : Function.Surjective m := IsLocalization.Away.mapₐ_surjective_of_surjective g hf
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv n (AlgEquiv.ofBijective m ⟨hi,hs⟩)

private theorem same_height {R : Type} [CommRing R] {I J : Ideal R}
    (h : PrimeSpectrum.zeroLocus (R := R) I = PrimeSpectrum.zeroLocus (R := R) J)
    (p : PrimeSpectrum (R ⧸ I)) (q : PrimeSpectrum (R ⧸ J))
    (he : ∀ a, Ideal.Quotient.mk _ a ∈ p.asIdeal ↔ Ideal.Quotient.mk _ a ∈ q.asIdeal) :
    p.asIdeal.height = q.asIdeal.height := by
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight,
    ← Order.height_orderIso I.primeSpectrumQuotientOrderIsoZeroLocus,
    ← Order.height_orderIso J.primeSpectrumQuotientOrderIsoZeroLocus]
  have aux {U V : Set (PrimeSpectrum R)} (e : U = V) (x : U) (y : V) (he : x.val = y.val) :
      Order.height x = Order.height y := by
    subst V
    rw [show x = y from Subtype.ext he]
  exact aux h _ _ (PrimeSpectrum.ext (Ideal.ext he))

theorem ccsd_44_reduced_local_dimension (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4) :
    ringKrullDim (Localization.AtPrime (reducedPoint x hx).asIdeal) = 35 := by
  let p := equationPoint x hx
  let q := reducedPoint x hx
  rw [← ccsd_44_local_dimension x hx,
    IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal),
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal)]
  congr 1
  apply same_height _ q p
  · intro a
    exact (quotientPoint_mem _ x (zeroLocus_vanishingIdeal_le _ hx) a).trans
      (quotientPoint_mem _ x hx a).symm
  · rw [ccsdZeroLocus, vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.zeroLocus_radical]

omit [CharZero K] in
private theorem nilpotent_of_vanishing {I : Ideal (Poly K 4 4)} {p : Poly K 4 4}
    (hp : p ∈ vanishingIdeal K (zeroLocus K I)) : IsNilpotent (Ideal.Quotient.mk I p) := by
  rw [vanishingIdeal_zeroLocus_eq_radical] at hp
  obtain ⟨n,hn⟩ := hp
  exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

/-- The same open chart on the reduced variety in the paper's convention. -/
theorem ccsd_44_reduced_jacobian_criterion (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4)
    (hr : (jacobian x).rank = 17) :
    let q := reducedPoint x hx
    IsSmoothAt K q.asIdeal ∧ ringKrullDim (Localization.AtPrime q.asIdeal) = 35 ∧
    ∃ g ∉ q.asIdeal, IsStandardSmoothOfRelativeDimension 35 K (Localization.Away g) := by
  let I := ccsdIdeal K 4 4
  let J := vanishingIdeal K (ccsdZeroLocus K 4 4)
  have h : I ≤ J := le_vanishingIdeal_zeroLocus I
  let f := Ideal.Quotient.factorₐ K h
  have hk (z) (hz : f z = 0) : IsNilpotent z := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hp : p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact nilpotent_of_vanishing (I := I) hp
  obtain ⟨_,_,_,g,hg,hs⟩ := ccsd_44_jacobian_criterion x hx hr
  let q := reducedPoint x hx
  have hn : f g ∉ q.asIdeal := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective g
    intro he
    exact hg ((quotientPoint_mem I x hx p).mpr
      ((quotientPoint_mem J x (zeroLocus_vanishingIdeal_le _ hx) p).mp he))
  have hc := reduce_smooth_chart f (Ideal.Quotient.factor_surjective h) hk g 35
  refine ⟨?_, ccsd_44_reduced_local_dimension x hx, f g, hn, hc⟩
  have : Algebra.FinitePresentation K (Poly K 4 4 ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsStandardSmooth K (Localization.Away (f g)) :=
    IsStandardSmoothOfRelativeDimension.isStandardSmooth 35
  exact (basicOpen_subset_smoothLocus_iff_smooth (R := K) (f := f g)).mpr
    inferInstance (show q ∈ PrimeSpectrum.basicOpen (f g) from hn)

/-- At a full-rank point the equations detect all tangent conditions of
the reduced zero locus, including polynomials in the radical. -/
theorem ccsd_44_mem_reduced_tangent (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4)
    (hr : (jacobian x).rank = 17) (v : Pt K) :
    v ∈ (jacobian x).mulVecLin.ker ↔
      ∀ p ∈ vanishingIdeal K (ccsdZeroLocus K 4 4),
        ∑ j, eval x (pderiv j p) * v j = 0 := by
  let I := ccsdIdeal K 4 4
  let δ : Delta K := mkDerivation K (C ∘ v)
  obtain ⟨w,hw⟩ := exists_vector x δ
  have hvw : v = w := by
    funext j
    simpa [δ, mkDerivation_X, pderiv_X, Pi.single_apply] using hw (X j)
  subst w
  constructor
  · intro hv
    have hd (p : Poly K 4 4) (hp : p ∈ I) : eval x (δ p) = 0 := by
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨i,rfl⟩ := hp
        rw [hw]
        exact congrFun (LinearMap.mem_ker.mp hv) i
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | smul a b hb h =>
        have h0 := hx b hb
        rw [aeval_eq_eval] at h0
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
          map_mul, map_mul, h, h0, mul_zero, zero_mul, add_zero]
    intro p hp
    obtain ⟨_,_,_,g,hg,hs⟩ := ccsd_44_jacobian_criterion x hx hr
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective g
    let r := Ideal.Quotient.mk I a
    let U := Localization.Away r
    have : IsReduced U := reduced_chart K 35
    have ha : eval x a ≠ 0 := fun h => hg ((quotientPoint_mem I x hx a).mpr h)
    have hn := nilpotent_of_vanishing (I := I) hp
    have hz := (hn.map (algebraMap (Poly K 4 4 ⧸ I) U)).eq_zero
    obtain ⟨⟨_,n,rfl⟩,he⟩ := (IsLocalization.map_eq_zero_iff (.powers r) U _).mp hz
    have hmem : a^n * p ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
      exact he
    have h := hd _ hmem
    have h0 := hp x hx
    rw [aeval_eq_eval] at h0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      h0, zero_mul, add_zero, map_pow, mul_eq_zero, or_iff_right (pow_ne_zero n ha), hw] at h
    exact h
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ (le_vanishingIdeal_zeroLocus I (Ideal.subset_span (Set.mem_range_self i)))

end Reduction

theorem ccsd_44_witness_geometry (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ∀ x ∈ ({point0 K, point4 K} : Set (Pt K)), ∃ hx : x ∈ ccsdZeroLocus K 4 4,
      finrank K (jacobian x).mulVecLin.ker = 35 ∧
      Algebra.IsSmoothAt K (reducedPoint x hx).asIdeal ∧
      ringKrullDim (Localization.AtPrime (reducedPoint x hx).asIdeal) = 35 := by
  intro x hx
  have h : x ∈ ccsdZeroLocus K 4 4 ∧ (jacobian x).rank = 17 := by
    rcases hx with rfl | hx
    · exact zero_smooth K
    · rw [Set.mem_singleton_iff.mp hx]; exact full_smooth K
  obtain ⟨hs,hl,_⟩ := ccsd_44_reduced_jacobian_criterion x h.1 h.2
  exact ⟨h.1,ccsd_44_tangent_dim x h.2,hs,hl⟩

section Fibre

omit [CharZero K] in
/-- The coordinate ring of an affine subspace embeds in the polynomial ring
on a basis. A polynomial separating it from Z gives a nonzero divisor in
the kernel of restriction to Z. -/
private theorem affine_cut {ι : Type} [Fintype ι] (V : Submodule K (ι → K))
    (u : ι → K) (Z : Set (ι → K)) (hz : ∀ x ∈ Z, u - x ∈ V)
    (p : MvPolynomial ι K) (hp : ∀ x ∈ Z, eval x p = 0)
    (hn : ∃ y ∈ V, eval (u - y) p ≠ 0) (hv : 0 < finrank K V) :
    krullDim Z + 1 ≤ finrank K V := by
  let b := Module.finBasis K V
  let f : ι → MvPolynomial (Fin (finrank K V)) K :=
    fun i => C (u i) - ∑ j, X j * C ((b j).val i)
  let F := aeval (R := K) f
  have he (y : V) (q : MvPolynomial ι K) :
      eval (b.equivFun y) (F q) = eval (u - y.val) q := by
    have h : (aeval (R := K) (b.equivFun y)).comp F = aeval (u - y.val) := by
      ext i
      simp only [AlgHom.comp_apply, F, aeval_X, f, map_sub, map_sum, map_mul, aeval_C,
        Pi.sub_apply]
      congr 1
      have hh := congrArg (fun z : V => z.val i) (b.equivFun.symm_apply_apply y)
      rw [Basis.equivFun_symm_apply] at hh
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] using hh
    rw [← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, h]
  let I := RingHom.ker F
  let J := vanishingIdeal K Z
  have hi : I ≤ J := by
    intro q hq x hx
    have h := he ⟨u-x,hz x hx⟩ q
    rw [RingHom.mem_ker.mp hq, map_zero, sub_sub_cancel] at h
    rw [aeval_eq_eval, ← h]
  obtain ⟨y,hy,hy'⟩ := hn
  have hne : Ideal.Quotient.mk I p ≠ 0 := by
    intro h
    apply hy'
    rw [← he ⟨y,hy⟩, RingHom.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp h), map_zero]
  have : I.IsPrime := RingHom.ker_isPrime _
  have hh := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hi)
    (Ideal.Quotient.factor_surjective hi) (mem_nonZeroDivisors_iff_ne_zero.mpr hne)
    (Ideal.Quotient.eq_zero_iff_mem.mpr (show p ∈ J from fun x hx => by
      rw [aeval_eq_eval, hp x hx]))
  let G := Ideal.Quotient.liftₐ I F (fun _ h => RingHom.mem_ker.mp h)
  have hg : Function.Injective G := RingHom.lift_injective_of_ker_le_ideal I
    (f := F.toRingHom) (fun _ h => RingHom.mem_ker.mp h) le_rfl
  obtain ⟨n,hd,ht⟩ := fg_domain_krullDim_and_trdeg K (MvPolynomial ι K ⧸ I)
  have hu := trdeg_le_of_injective G hg
  rw [ht, MvPolynomial.trdeg_of_isDomain] at hu
  have hn' : n ≤ finrank K V := by
    rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] at hu
    exact_mod_cast hu
  rw [hd] at hh
  have hle := hh.trans (show (n : WithBot ℕ∞) ≤ finrank K V by exact_mod_cast hn')
  suffices krullDim Z ≤ finrank K V - 1 by omega
  rw [krullDim_le_iff]
  change ringKrullDim (MvPolynomial ι K ⧸ J) ≤ _
  generalize finrank K V = m at hv hle ⊢
  generalize ringKrullDim (MvPolynomial ι K ⧸ J) = a at hle ⊢
  cases a with
  | bot => exact bot_le
  | coe a =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hle
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
    enat_to_nat
    omega

/-- The fibre of the projection to singles, in the original doubles coordinates. -/
def Four.doublesFibre (s : Singles K) := (pt s) ⁻¹' (ccsdZeroLocus K 4 4)

theorem ccsd_44_fibre_nonempty (s : Singles K) : (doublesFibre s).Nonempty := by
  let V := (multiplySingle s).ker
  obtain ⟨y, hy, hn⟩ : ∃ y ∈ V, pairing K y y ≠ 0 := by
    by_contra! h
    obtain ⟨z,hz,w,hw,hn⟩ := exists_pair s
    have he := h (z+w) (V.add_mem hz hw)
    rw [map_add (pairing K), LinearMap.add_apply, map_add, map_add, h z hz, h w hw, pairing_symm w z] at he
    apply hn
    apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
    linear_combination he
  let a := halfSquare s
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (2 * pairing K a a / (9 * pairing K y y)) (show 0 < 2 by decide)
  refine ⟨(3:K)⁻¹ • a - t • y, ?_⟩
  apply (fibre44 s _).mpr
  change (3:K)⁻¹ • a - _ ∈ V ∧ _
  rw [sub_sub_cancel]
  refine ⟨V.smul_mem t hy, ?_⟩
  rw [map_smul (pairing K), LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  rw [show 9 * (t * (t * pairing K y y)) = t^2 * (9 * pairing K y y) by ring, ht,
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)]

private theorem fibre_upper (s : Singles K) :
    krullDim (doublesFibre s) + 1 ≤ finrank K (multiplySingle s).ker := by
  let a := halfSquare s
  let u := (3:K)⁻¹ • a
  let p := wedge rfl (X : B → MvPolynomial B K) (fun b => C (a b) - X b) top4
  have he (d : Doubles K) : eval d p = pairing K d (a-d) := by
    unfold p
    rw [map_wedge]
    conv_lhs => simp only [Function.comp_def, eval_X, map_sub, eval_C]
    rfl
  apply affine_cut (multiplySingle s).ker u _ (fun d hd => ((fibre44 s d).mp hd).1) p
  · intro d hd
    have hx := (mem_iff_exterior K _).mp hd
    have h := hx 4 (by decide) top4
    rw [ev4 s d (hx 3 le_rfl)] at h
    rw [he]
    simpa using h
  · by_contra! h
    apply quad_not_on_kernel a u s
    intro y hy
    rw [eval_quadratic]
    simpa [he, Algebra.algebraMap_self] using h y hy
  · exact lt_of_lt_of_le (by decide : 0 < 20) (kernel_lower s)

private theorem fibre_lower (s : Singles K) :
    finrank K (multiplySingle s).ker ≤ krullDim (doublesFibre s) + 1 := by
  let M := incMatrix s
  obtain ⟨q,hq⟩ := Pivot.exists_of_rank M rfl
  let sub := aeval (R := K) (Sum.elim (C ∘ s) (X : B → MvPolynomial B K))
  have he (d : Doubles K) (p : Poly K 4 4) : eval d (sub p) = eval (pt s d) p := by
    have h : (aeval (R := K) d).comp sub = aeval (pt s d) := by
      ext i
      cases i <;> simp [sub,pt]
    rw [← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, h]
  let f : Fin M.rank ⊕ Unit → MvPolynomial B K :=
    Sum.elim (fun i => sub (exterior K 4 4 3 (q.row i)))
      (fun _ => sub (exterior K 4 4 4 top4))
  obtain ⟨d,hd⟩ := ccsd_44_fibre_nonempty s
  have hx := (mem_iff_exterior K _).mp hd
  have hfd (i) : eval d (f i) = 0 := by
    cases i with
    | inl i => exact (he d _).trans (hx 3 le_rfl _)
    | inr i => exact (he d _).trans (hx 4 (by decide) _)
  have hz (w : Doubles K) (hw : ∀ i, eval w (f i) = 0) : w ∈ doublesFibre s := by
    apply mem44
    · have hl : M.mulVec (eval (pt s w) ∘ centered K) = 0 := by
        apply q.kill M hq le_rfl
        intro i
        exact (ev_inc (pt s w) _).symm.trans ((he w _).symm.trans (hw (.inl i)))
      intro z
      rw [ev_inc]
      exact congrFun hl z
    · exact (he w _).symm.trans (hw (.inr ()))
  have hb := patch_lower f (doublesFibre s) d 1 hfd (by simp) (fun w hw _ => hz w hw)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, card_exc] at hb
  have hm := rank_inc s
  unfold M at hb
  omega

theorem ccsd_44_fibre_codimension (s : Singles K) :
    krullDim (doublesFibre s) + 1 = finrank K (multiplySingle s).ker :=
  le_antisymm (fibre_upper s) (fibre_lower s)

theorem ccsd_44_fibre_dimension (s : Singles K) :
    krullDim (doublesFibre s) = 19 + dualBound (singleMatrix s).rank := by
  have h := ccsd_44_fibre_codimension s
  rw [(ccsd_44_fibre_ranks s).1] at h
  omega

end Fibre

section Components

/-- The full-rank branch is specified by the ideal of the open stratum. -/
def Four.fullClosure (K : Type) [Field K] :=
  zeroLocus K (vanishingIdeal K (rankStratum K 4 4 (r := 4)))

theorem ccsd_44_full_stratum (K : Type) [Field K] :
    rankStratum K 4 4 4 =
      {x ∈ ccsdZeroLocus K 4 4 | (singleMatrix (x ∘ Sum.inl)).det ≠ 0} := by
  ext x
  have h : Fintype.card (Occ 4 1) = 4 := by simp [Occ, Fintype.card_finset_len]
  simp only [rankStratum, Set.mem_ofPred_eq, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card, h]

theorem ccsd_44_zero_stratum (K : Type) [Field K] [CharZero K] :
    rankStratum K 4 4 0 = ccdZeroLocus K 4 4 := by
  rw [← ccsd_singles_off_eq_ccd]
  ext x
  constructor
  · rintro ⟨hx,hr⟩
    refine ⟨?_,hx⟩
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hr
    rintro ⟨i,j⟩
    have h := Submodule.subset_span (R := K)
      (Set.mem_range_self (f := (singleMatrix (x ∘ Sum.inl)).col) j)
    rw [hr] at h
    exact congrFun (show (singleMatrix (x ∘ Sum.inl)).col j = 0 from h) i
  · rintro ⟨hx,h⟩
    have he : x ∘ Sum.inl = (0 : Singles K) := funext hx
    refine ⟨h,?_⟩
    rw [he]
    exact Matrix.rank_zero

/-- The intersection of any component with one of the two top strata is dense
in that component, expressed as equality of vanishing ideals. -/
theorem ccsd_44_dense_stratum (P : Ideal (Poly K 4 4))
    (hp : P ∈ (ccsdIdeal K 4 4).minimalPrimes) :
    ∃ r : ℕ, (r = 0 ∨ r = 4) ∧
      vanishingIdeal K (zeroLocus K P ∩ rankStratum K 4 4 r) = P := by
  classical
  have : P.IsPrime := hp.1.1
  let Z (r : ℕ) := zeroLocus K P ∩ rankStratum K 4 4 r
  obtain ⟨r,hr⟩ : ∃ r : Fin 5, vanishingIdeal K (Z r) ≤ P := by
    by_contra! hn
    have hex (r : Fin 5) : ∃ f ∈ vanishingIdeal K (Z r), f ∉ P :=
      Set.not_subset.mp (hn r)
    choose f hf hn' using hex
    have h : ∏ i, f i ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
      intro x hx
      let s := x ∘ Sum.inl
      have hb : (singleMatrix s).rank ≤ 4 := by
        simpa [Occ, Fintype.card_finset_len] using (singleMatrix s).rank_le_card_height
      let i : Fin 5 := ⟨(singleMatrix s).rank,by omega⟩
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (hf i x ⟨hx, zeroLocus_anti_mono hp.1.2 hx, rfl⟩)
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hn' i hi
  have he : vanishingIdeal K (Z r) = P := le_antisymm hr
    (fun p h x hx => hx.1 p h)
  have hd : krullDim (Z r) = 35 := by
    rw [← ccsd_44_equidimensional P hp]
    unfold krullDim
    rw [he, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  refine ⟨r, (ccsd_44_top_strata K (r := r) (by omega)).mp ?_, he⟩
  apply le_antisymm
  · exact (krullDim_mono (S := rankStratum K 4 4 r) (T := ccsdZeroLocus K 4 4) (fun _ h => h.1)).trans (ccsd_44_dimension K).le
  · exact hd.ge.trans (krullDim_mono Set.inter_subset_right)

theorem ccsd_44_component_location (P : Ideal (Poly K 4 4))
    (hp : P ∈ (ccsdIdeal K 4 4).minimalPrimes) :
    zeroLocus K P ⊆ ccdZeroLocus K 4 4 ∨ zeroLocus K P ⊆ fullClosure K := by
  obtain ⟨r,hr,he⟩ := ccsd_44_dense_stratum P hp
  have h : zeroLocus K P ⊆ zeroLocus K (vanishingIdeal K (rankStratum K 4 4 r)) :=
    zeroLocus_anti_mono ((vanishingIdeal_anti_mono Set.inter_subset_right).trans he.le)
  rcases hr with rfl | rfl
  · left
    rw [ccsd_44_zero_stratum, ← restricted_eq] at h
    rw [← restricted_eq]
    exact h.trans (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _))
  · exact Or.inr h

namespace Four

def tripleIndex : A1 ≃ T :=
  Fintype.equivOfCardEq (by simp only [card_exc]; decide)

def cubicMatrix {R : Type} [CommRing R] (y : Doubles R) : Matrix A1 A1 R :=
  Matrix.of fun (i a : A1) =>
    if h : inside a (tripleIndex i) then
      let b := rest a (tripleIndex i) h (show 3 = 1+2 from rfl)
      (-1:R)^crossings a b * y b
    else 0

/-- Determinant of the map on singles given by multiplication by D - S²/6. -/
def cubicDet (K : Type) [Field K] : Poly K 4 4 :=
  Matrix.det (cubicMatrix (fun b => -centered K b))

omit [CharZero K] [IsAlgClosed K] in
private theorem cubicMatrix_apply (y : Doubles K) (s : Singles K) (i : A1) :
    (cubicMatrix y).mulVec s i = wedge rfl s y (tripleIndex i) := by
  rw [Matrix.mulVec_apply, dotProduct, wedge]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.row, cubicMatrix, Matrix.of_apply]
  split <;> ring

omit [CharZero K] [IsAlgClosed K] in
private theorem eval_cubicDet (x : Pt K) :
    eval x (cubicDet K) = (cubicMatrix (-(eval x ∘ centered K) : Doubles K)).det := by
  rw [cubicDet, RingHom.map_det]
  congr 1
  ext i a
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, cubicMatrix, cubicMatrix,
    Matrix.of_apply, Matrix.of_apply]
  split <;> simp

omit [IsAlgClosed K] in
theorem cubicDet_forces_singles_off (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4)
    (hn : eval x (cubicDet K) ≠ 0) : x ∈ singlesOff K 4 4 := by
  rw [eval_cubicDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit] at hn
  suffices x ∘ Sum.inl = (0 : Singles K) from fun a => congrFun this a
  apply hn
  rw [Matrix.mulVec_zero]
  funext i
  rw [cubicMatrix_apply]
  have he : eval x ∘ S K = x ∘ Sum.inl := by funext; simp [S]
  have h := (mem_iff_exterior K _).mp hx 3 le_rfl (tripleIndex i)
  rw [exterior_three, map_wedge, he] at h
  change multiplySingle (x ∘ Sum.inl) (-(eval x ∘ centered K)) (tripleIndex i) = 0
  rw [map_neg, Pi.neg_apply, neg_eq_zero]
  exact h

theorem cubicDet_point0 (K : Type) [Field K] [CharZero K] :
    eval (point0 K) (cubicDet K) ≠ 0 := by
  let d := Int.castRingHom K ∘ D0
  have hh : halfSquare (0 : Singles K) = 0 := by ext; simp [halfSquare,wedge]
  rw [eval_cubicDet, show point0 K = pt 0 d from rfl, evY, hh, smul_zero, zero_sub,
    neg_neg, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨s,hs⟩ := tangent0_surjective K (y ∘ tripleIndex.symm)
  refine ⟨s,?_⟩
  funext i
  rw [cubicMatrix_apply, show wedge rfl s d = _ from hs, Function.comp_apply,
    tripleIndex.symm_apply_apply]

omit [IsAlgClosed K] in
theorem cubicDet_fullClosure (x : Pt K) (hx : x ∈ fullClosure K) :
    eval x (cubicDet K) = 0 := by
  rw [← aeval_eq_eval]
  apply hx
  intro z hz
  rw [aeval_eq_eval]
  by_contra hn
  have h := cubicDet_forces_singles_off z hz.1 hn
  have he : z ∘ Sum.inl = (0 : Singles K) := funext h
  have hr := hz.2
  rw [he, show singleMatrix (0 : Singles K) = 0 from rfl, Matrix.rank_zero] at hr
  contradiction

end Four

theorem ccsd_44_separate_witnesses (K : Type) [Field K] [CharZero K] :
    point0 K ∈ ccdZeroLocus K 4 4 ∧ point0 K ∉ fullClosure K ∧
    point4 K ∈ rankStratum K 4 4 4 ∧ point4 K ∉ ccdZeroLocus K 4 4 := by
  rw [← ccsd_44_zero_stratum]
  have h4 : point4 K ∈ rankStratum K 4 4 4 := ⟨(full_smooth K).1,S4_rank K⟩
  refine ⟨⟨(zero_smooth K).1, Matrix.rank_zero⟩,
    fun h => cubicDet_point0 K (cubicDet_fullClosure _ h), h4, ?_⟩
  exact fun h => (by decide : (4:ℕ) ≠ 0) (h4.2.symm.trans h.2)

omit [CharZero K] [IsAlgClosed K] in
private theorem component_through (x : Pt K) (hx : x ∈ ccsdZeroLocus K 4 4) :
    ∃ P ∈ (ccsdIdeal K 4 4).minimalPrimes, x ∈ zeroLocus K P := by
  have h : ccsdIdeal K 4 4 ≤ vanishingIdeal K {x} :=
    fun p hp => (mem_vanishingIdeal_singleton_iff _ _).mpr (hx p hp)
  obtain ⟨P,hP,hxP⟩ := Ideal.exists_minimalPrimes_le h
  exact ⟨P,hP,fun p hp => (mem_vanishingIdeal_singleton_iff _ _).mp (hxP hp)⟩

/-- Two distinct minimal primes through the explicit witnesses. No uniqueness
or irreducibility of either entire stratum closure is needed. -/
theorem ccsd_44_two_components (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ P ∈ (ccsdIdeal K 4 4).minimalPrimes, ∃ Q ∈ (ccsdIdeal K 4 4).minimalPrimes,
      P ≠ Q ∧ point0 K ∈ zeroLocus K P ∧ point4 K ∈ zeroLocus K Q ∧
      zeroLocus K P ⊆ ccdZeroLocus K 4 4 ∧ zeroLocus K Q ⊆ fullClosure K ∧
      krullDim (zeroLocus K P) = 35 ∧ krullDim (zeroLocus K Q) = 35 := by
  obtain ⟨P,hP,h0⟩ := component_through _ (zero_smooth K).1
  obtain ⟨Q,hQ,h4⟩ := component_through _ (full_smooth K).1
  obtain ⟨_,hn0,_,hn4⟩ := ccsd_44_separate_witnesses K
  have hp := (ccsd_44_component_location P hP).resolve_right (fun h => hn0 (h h0))
  have hq := (ccsd_44_component_location Q hQ).resolve_left (fun h => hn4 (h h4))
  exact ⟨P,hP,Q,hQ,fun he => hn4 (hp (he.symm ▸ h4)),h0,h4,hp,hq,
    ccsd_44_equidimensional P hP, ccsd_44_equidimensional Q hQ⟩

end Components

end FormalChemResearch.CCSD
