import Conjectures.CoupledCluster.Stage12CCdeg.Rank
import Conjectures.CoupledCluster.Stage11CCSD.Complete

/-! The exact corank-eight incidence has dimension at most the dimension
of its base plus eight. Larger fibres belong to other strata. -/
noncomputable section
namespace W4_CoupledCluster.Stage12CCdeg

open Stage11CCSD CCInfiniteFamiliesAndPfaffian MvPolynomial

abbrev Coordinates := Fin 90 ⊕ Fin 60

def D8 (K : Type) [Field K] : Set (Fin 90 → K) :=
  {x | (∀ r, z410Quadric x r = 0) ∧ (z511FiberMatrix x).rank ≤ 52}

def incidence8 (K : Type) [Field K] : Set (Coordinates → K) :=
  {z | z ∘ Sum.inl ∈ D8 K ∧ (z511FiberMatrix (z ∘ Sum.inl)).rank = 52 ∧
    (z511FiberMatrix (z ∘ Sum.inl)).mulVec (z ∘ Sum.inr) = 0}

theorem map_fibre {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (x : Fin 90 → R) :
    f.mapMatrix (z511FiberMatrix x) = z511FiberMatrix (f ∘ x) := by
  have h (w : Fin 6 → R) (a b : Fin 4) :
      f (dualSkew w a b) = dualSkew (f ∘ w) a b := by
    fin_cases a <;> fin_cases b <;> simp [dualSkew]
  ext i j
  let e : Fin 4 × Fin 15 ≃ Fin 60 := finProdFinEquiv
  obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,v⟩,rfl⟩ := e.surjective j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  unfold e
  rw [block_entry, block_entry, map_zsmul, h]
  rfl

variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι]

private theorem projected_bound (S : Set (ι → K)) (x : ι → F)
    (hx : ∀ p ∈ vanishingIdeal K S, aeval x p = 0) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) ≤ (krullDim S : Cardinal) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let y : ι → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hg : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    let L := IntermediateField.adjoin K (Set.range y)
    have h : E ≤ L.map E.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨y i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i), rfl⟩
    apply top_unique
    intro a _
    obtain ⟨b,hb,e⟩ := h a.property
    exact (show b = a from Subtype.ext e) ▸ hb
  let A := Algebra.adjoin K (Set.range y)
  have hA : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have ha := algebraic_of_generates _ hg
  obtain ⟨s,hd,ht⟩ := fg_domain_krullDim_and_trdeg K A
  have hq : ringKrullDim A ≤ (krullDim S : WithBot ℕ∞) := by
    let g := (aeval (R := K) y).rangeRestrict
    have he : E.val.comp (aeval (R := K) y) = aeval x := by ext i; simp [y]
    have hv : vanishingIdeal K S ≤ RingHom.ker g := by
      intro p hp
      rw [RingHom.mem_ker]
      apply Subtype.ext
      change aeval y p = 0
      apply (show Function.Injective E.val from Subtype.val_injective)
      rw [← AlgHom.comp_apply,he,hx p hp,map_zero]
    unfold A
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact (ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ g.toRingHom hv)
      (Ideal.Quotient.lift_surjective_of_surjective _ _ (AlgHom.rangeRestrict_surjective _))).trans
      ((krullDim_le_iff S _).mp le_rfl)
  rw [hd] at hq
  change Algebra.trdeg K E ≤ _
  let : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K A).injective
  let : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  rw [← trdeg_add_eq K A, trdeg_eq_zero (R := A) (A := E), add_zero, ht]
  exact_mod_cast hq

private def fibrePoly (K : Type) [Field K] : Matrix (Fin 60) (Fin 60) (MvPolynomial Coordinates K) :=
  z511FiberMatrix (fun i => X (.inl i))

private theorem fibre_eval (z : Coordinates → F) :
    (aeval (R := K) z).toRingHom.mapMatrix (fibrePoly K) = z511FiberMatrix (z ∘ Sum.inl) := by
  rw [fibrePoly, map_fibre]
  simp [Function.comp_def]

private theorem minor_eval (z : Coordinates → F) (p : Pivot (Fin 60) (Fin 60) 52) :
    aeval (R := K) z (p.block (fibrePoly K)).det =
      (p.block (z511FiberMatrix (z ∘ Sum.inl))).det := by
  rw [← AlgHom.coe_toRingHom, RingHom.map_det, ← fibre_eval (K := K)]
  rfl

theorem incidence8_dimension (K : Type) [Field K] :
    krullDim (incidence8 K) ≤ krullDim (D8 K) + 8 := by
  apply krull_upper_specialization
  intro F _ _ z hz hv y hy hs
  let x := z ∘ Sum.inl
  let w := z ∘ Sum.inr
  let E := IntermediateField.adjoin K (Set.range x)
  let M := z511FiberMatrix x
  have hb : Algebra.trdeg K E ≤ (krullDim (D8 K) : Cardinal) := by
    apply projected_bound
    intro p hp
    rw [show x = z ∘ Sum.inl from rfl, ← aeval_rename]
    apply hv
    intro a ha
    rw [aeval_rename]
    exact hp _ ha.1
  have hg : IntermediateField.adjoin E (Set.range w) = ⊤ := by
    let L := IntermediateField.adjoin E (Set.range w)
    have h : IntermediateField.adjoin K (Set.range z) ≤ L.restrictScalars K := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨a,rfl⟩
      change z a ∈ L
      cases a with
      | inl i => exact L.algebraMap_mem ⟨x i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
      | inr i => exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    rw [hz] at h
    exact top_unique (fun a _ => h (show a ∈ (⊤ : IntermediateField K F) from trivial))
  have hm : M.mulVec w = 0 := by
    funext i
    let f := (fibrePoly K).mulVec (fun j => X (.inr j)) i
    have e {T : Type} [Field T] [Algebra K T] (a : Coordinates → T) :
        aeval a f = (z511FiberMatrix (a ∘ Sum.inl)).mulVec (a ∘ Sum.inr) i := by
      rw [← fibre_eval (K := K) a]
      simp [f, Matrix.mulVec, dotProduct]
    exact (e z).symm.trans (hv f (fun a ha => (e a).trans (congrFun ha.2.2 i)))
  have hker (f : F →ₗ[E] F) : f ∘ w ∈ M.mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    have h := congrArg f (congrFun hm i)
    rw [Matrix.mulVec, dotProduct, map_sum] at h
    have he (j) (a : F) : f (M i j * a) = M i j * f a := by
      let u : Fin 90 → E := fun k => ⟨x k,IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)⟩
      have e : M i j = E.val (z511FiberMatrix u i j) :=
        (congrArg (fun N => N i j) (map_fibre E.val.toRingHom u)).symm
      rw [e]
      exact f.map_smul _ _
    simp only [he, Pi.zero_apply, map_zero] at h
    exact h
  have hl : 52 ≤ M.rank := by
    obtain ⟨p,hp⟩ := Pivot.exists_of_rank _ hy.2.1
    apply p.rank_le
    exact fun h => hp (by rw [← minor_eval (K := K)]; apply hs; rw [minor_eval]; exact h)
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.rank] at hr
  have h8 : Module.finrank F M.mulVecLin.ker ≤ 8 := by omega
  have hw := (trdeg_linear_bound w hg _ hker).1
  rw [← trdeg_add_eq K E, Nat.cast_add]
  exact add_le_add hb (hw.trans (by exact_mod_cast h8))

theorem z511_no_excess_over_D8 (h : krullDim (D8 K) ≤ 71) :
    krullDim (incidence8 K) < 80 :=
  lt_of_le_of_lt (incidence8_dimension K) (by omega)

end W4_CoupledCluster.Stage12CCdeg
