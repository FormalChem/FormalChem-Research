module

public import FormalChemResearch.CoupledCluster.Boundary.Geometry

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Incidence
open MvPolynomial
open CCSD (krullDim krullDim_le_iff krullDim_mono fg_domain_krullDim_and_trdeg
  ringKrullDim_eq_of_isIntegral_inj)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev Coord {n : ℕ} (S : Set (Point n)) := MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ S

theorem krullDim_le_ambient (n : ℕ) (S : Set (Point n)) : krullDim S ≤ n := by
  apply (krullDim_le_iff S _).mpr
  simpa using CCSD.ambient_bound (vanishingIdeal ℂ S)

theorem krullDim_union_le {n d : ℕ} {S T : Set (Point n)}
    (hs : krullDim S ≤ d) (ht : krullDim T ≤ d) : krullDim (S ∪ T) ≤ d := by
  rw [krullDim_le_iff] at hs ht ⊢
  apply CCSD.quotientDim_le_of_primes
  intro P hp h
  have hm : vanishingIdeal ℂ S ⊓ vanishingIdeal ℂ T ≤ P :=
    le_trans (fun _ hf x hx => hx.elim (hf.1 x) (hf.2 x)) h
  rcases hp.inf_le.mp hm with hl | hr
  · exact (quotientDim_antitone hl).trans hs
  · exact (quotientDim_antitone hr).trans ht

private theorem norm_dim {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {s : ℕ} (g : MvPolynomial (Fin s) K →ₐ[K] A) (hg : Function.Injective g)
    (hf : g.Finite) : ringKrullDim A = (s : WithBot ℕ∞) := by
  let := g.toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial (Fin s) K) A := hf
  rw [← ringKrullDim_eq_of_isIntegral_inj (MvPolynomial (Fin s) K) A hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin]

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

def polyMap (f : Fin m → Poly n) (x : Point n) : Point m := (aeval x) ∘ f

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
    krullDim (polyMap f '' S) ≤ krullDim S := by
  rw [krullDim_le_iff, ← ker_coordMap]
  let h := coordMap S f
  let u := Ideal.Quotient.liftₐ (RingHom.ker h) h (fun _ ha => ha)
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun he => Ideal.Quotient.eq_zero_iff_mem.mpr he
  exact (ringDim_mono u hu).trans ((krullDim_le_iff S _).mp le_rfl)

theorem krullDim_empty (n : ℕ) : krullDim (∅ : Set (Point n)) = 0 := by
  have h : Subsingleton (Coord (∅ : Set (Point n))) :=
    Ideal.Quotient.subsingleton_iff.mpr (by ext; simp [mem_vanishingIdeal_iff])
  apply Nat.eq_zero_of_le_zero
  rw [krullDim_le_iff, ringKrullDim_eq_bot_of_subsingleton]
  exact bot_le

theorem krullDim_cover {ι : Type} [Finite ι] {S : Set (Point n)} (T : ι → Set (Point n))
    (hc : ∀ x ∈ S, ∃ i, x ∈ T i) (hb : ∀ i, krullDim (T i) ≤ d) : krullDim S ≤ d := by
  classical
  let := Fintype.ofFinite ι
  have aux (t : Finset ι) : krullDim (⋃ i ∈ t, T i) ≤ d := by
    induction t using Finset.induction_on with
    | empty => simp [krullDim_empty]
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact krullDim_union_le (hb i) ih
  apply (krullDim_mono _).trans (aux Finset.univ)
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem linear_polys (L : Point n →ₗ[ℂ] Point m) : ∃ f : Fin m → Poly n, polyMap f = L := by
  refine ⟨fun i => ∑ j, C (L.toMatrix' i j) * X j, ?_⟩
  funext x i
  rw [← LinearMap.toMatrix'_mulVec]
  simp [polyMap, Matrix.mulVec, dotProduct]

theorem krullDim_poly_image_subspace_le (V : Submodule ℂ (Point n)) (f : Fin m → Poly n) :
    krullDim (polyMap f '' (V : Set (Point n))) ≤ Module.finrank ℂ V := by
  let e := (Module.finBasis ℂ V).equivFun.symm
  obtain ⟨g,hg⟩ := linear_polys (V.subtype.comp e.toLinearMap)
  apply (krullDim_poly_image_le _ _).trans
  apply le_trans _ (krullDim_le_ambient _ (Set.univ : Set (Point (Module.finrank ℂ V))))
  apply le_trans _ (krullDim_poly_image_le _ g)
  apply krullDim_mono
  intro x hx
  exact ⟨e.symm ⟨x,hx⟩, Set.mem_univ _, by rw [hg]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem dim_coord {S : Set (Point n)} (h : S.Nonempty) :
    ringKrullDim (Coord S) = (krullDim S : WithBot ℕ∞) := by
  obtain ⟨x,hx⟩ := h
  have : Nontrivial (Coord S) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro he
    have hp : (1 : Poly n) ∈ vanishingIdeal ℂ S := by rw [he]; trivial
    simpa using hp x hx)
  obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℂ (Coord S)
  rw [norm_dim g hg hf]
  congr 1
  apply le_antisymm
  · have hle : ringKrullDim (Coord S) ≤ (krullDim S : WithBot ℕ∞) :=
      (krullDim_le_iff S _).mp le_rfl
    rw [norm_dim g hg hf] at hle
    exact_mod_cast hle
  · exact (krullDim_le_iff _ _).mpr (norm_dim g hg hf).le

def cylinder (S : Set (Point n)) (d : ℕ) : Set (Point (n+d)) :=
  {z | ∃ x ∈ S, ∃ y : Point d, Fin.append x y = z}

def evalAt {S : Set (Point n)} (x : Point n) (hx : x ∈ S) : Coord S →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun _ h => h x hx)

theorem cylinder_dim {S : Set (Point n)} (h : S.Nonempty) (d : ℕ) :
    krullDim (cylinder S d) = krullDim S + d := by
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
  {z | ∃ x ∈ B, ∃ y,  M x *ᵥ y = 0 ∧ Fin.append x y = z}

def puncturedFiber (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ) :
    Set (Point (n+m)) :=
  {z | ∃ x ∈ B, ∃ y,  y ≠ 0 ∧ M x *ᵥ y = 0 ∧ Fin.append x y = z}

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
    krullDim (linearFiber {x ∈ B | ((M x).submatrix a (e ∘ Sum.inl)).det ≠ 0} M) ≤
      krullDim B + d := by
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
    simp only [polyMap, Function.comp_apply, H, Fin.append_right, aeval_eq_eval]
    exact (congrFun hpar (e.symm i)).trans (by simp)

/-- Each minor gives a separate chart, so the estimate also applies to strata
where the rank drops below its generic value. -/
theorem linear_fiber_krullDim_le (B : Set (Point n)) (M : Point n → Matrix ι (Fin m) ℂ)
    (hp : ∀ i j, ∃ p : Poly n, ∀ x, eval x p = M x i j) (hd : d ≤ m)
    (hr : ∀ x ∈ B, m ≤ (M x).rank + d) :
    krullDim (linearFiber B M) ≤ krullDim B + d := by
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
    krullDim B + d ≤ krullDim (linearFiber B M) := by
  let U (c : Fin d → Fin m) :=
    {x ∈ B | ∀ t : Point d, ∃ y, M x *ᵥ y = 0 ∧ y ∘ c = t}
  have hc (x) (hx : x ∈ B) : ∃ c, x ∈ U c := by
    obtain ⟨c,hh⟩ := ker_projection (M x) (hr x hx)
    exact ⟨c,hx,hh⟩
  have hs (c) (hu : (U c).Nonempty) :
      krullDim (U c) + d ≤ krullDim (linearFiber B M) := by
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
    krullDim (puncturedFiber B M) = krullDim (linearFiber B M) := by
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

theorem krullDim_linearEquiv_image {n m : ℕ} (e : Point n ≃ₗ[ℂ] Point m) (S : Set (Point n)) :
    krullDim (e '' S) = krullDim S := by
  obtain ⟨f, hf⟩ := linear_polys e.toLinearMap
  obtain ⟨g, hg⟩ := linear_polys e.symm.toLinearMap
  apply le_antisymm
  · have himg : (e '' S) = polyMap f '' S := by
      ext y; simp [hf]
    rw [himg]
    exact krullDim_poly_image_le S f
  · have hback : polyMap g '' (e '' S) = S := by
      rw [hg, ← Set.image_comp]
      ext x
      simp
    calc
      krullDim S = krullDim (polyMap g '' (e '' S)) := by rw [hback]
      _ ≤ krullDim (e '' S) := krullDim_poly_image_le (e '' S) g
/-- General corank-stratification upper bound for linear fibers `{(x, y) ∈ B × ℂ^m | M(x) y = 0}`
controlled by a dual incidence cone `I_cone ⊆ ℂ^(n + q)`. -/
theorem linear_fiber_corank_bound {n m q K : ℕ} (hqm : q ≤ m)
    (B : Set (Point n)) (M : Point n → Matrix (Fin q) (Fin m) ℂ)
    (hpoly : ∀ i j, ∃ p : Poly n, ∀ x, MvPolynomial.eval x p = M x i j)
    (I_cone : Set (Point (n + q)))
    (hinc : ∀ x ∈ B, ∀ α : Point q, α ≠ 0 → (M x)ᵀ *ᵥ α = 0 → Fin.append x α ∈ I_cone)
    (hK : krullDim I_cone ≤ K) :
    krullDim (linearFiber B M) ≤ max (krullDim B + (m - q)) (K + (m - q)) := by
  classical
  let stratum (c : Fin (q + 1)) : Set (Point n) := {x ∈ B | (M x).rank = q - c.val}
  apply krullDim_cover (fun c : Fin (q + 1) => linearFiber (stratum c) M)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have hr : (M x).rank ≤ q := by simpa using Matrix.rank_le_card_height (M x)
    let c : Fin (q + 1) := ⟨q - (M x).rank, by omega⟩
    exact ⟨c, x, ⟨hx, by dsimp only [c]; omega⟩, y, hy, rfl⟩
  · intro c
    by_cases hc0 : c.val = 0
    · have hle := linear_fiber_krullDim_le (stratum c) M hpoly (Nat.sub_le m q) (fun x hx => by
        have hrx : (M x).rank = q := by have := hx.2; omega
        omega)
      have hB : krullDim (stratum c) ≤ krullDim B := krullDim_mono (fun _ hx => hx.1)
      exact hle.trans ((Nat.add_le_add_right hB _).trans (le_max_left _ _))
    · obtain hemp | hne := (stratum c).eq_empty_or_nonempty
      · rw [show linearFiber (stratum c) M = ∅ by ext; simp [linearFiber, hemp], krullDim_empty]
        exact Nat.zero_le _
      · have hc1 : 1 ≤ c.val := by omega
        have hrankT : ∀ x ∈ stratum c, ((M x)ᵀ).rank + c.val ≤ q := by
          intro x hx
          rw [Matrix.rank_transpose, hx.2]
          omega
        have hge := linear_fiber_krullDim_ge (stratum c) (fun x => (M x)ᵀ) hne hrankT
        have hrem := linear_fiber_remove_zero (stratum c) (fun x => (M x)ᵀ) hc1 hrankT
        have hsub : puncturedFiber (stratum c) (fun x => (M x)ᵀ) ⊆ I_cone := by
          rintro _ ⟨x, hx, α, hα0, hα, rfl⟩
          exact hinc x hx.1 α hα0 hα
        have hdim_c : krullDim (stratum c) + c.val ≤ K :=
          hge.trans ((hrem.symm ▸ krullDim_mono hsub).trans hK)
        have hd_le : m - q + c.val ≤ m := by have := c.isLt; omega
        have hfib := linear_fiber_krullDim_le (stratum c) M hpoly hd_le (fun x hx => by
          have := hx.2; omega)
        have harith : krullDim (stratum c) + (m - q + c.val) ≤ K + (m - q) := by omega
        exact hfib.trans (harith.trans (le_max_right _ _))

end FormalChemResearch.CoupledCluster.Ordered.Incidence
