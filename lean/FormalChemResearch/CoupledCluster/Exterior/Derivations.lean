module

public import FormalChemResearch.CoupledCluster.Exterior.Reduction

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Matrix MvPolynomial
open FormalChemResearch.CoupledCluster.Ordered
open FormalChemResearch.CoupledCluster.Ordered.Incidence
open FormalChemResearch.CCSD (krullDim krullDim_le_iff krullDim_mono ringKrullDim_eq_of_isIntegral_inj)
namespace FormalChemResearch.CoupledCluster.Exterior.Orbit
open Cartan Chart Certificates Cone Reduction
noncomputable section

/-! ## Derivations on rational function fields -/

section Derivations

variable {F K : Type} [Field F] [Field K] [Algebra F K] {ι σ : Type}

open TrivSqZeroExt in
theorem exists_direction [Algebra (MvPolynomial σ F) K]
    [IsScalarTower F (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    (v : σ → K) :
    ∃ D : Derivation F K K, ∀ s, D (algebraMap (MvPolynomial σ F) K (X s)) = v s := by
  let a := algebraMap (MvPolynomial σ F) K
  let u : σ → TrivSqZeroExt K K := fun s => inl (a (X s)) + inr (v s)
  let g : MvPolynomial σ F →ₐ[F] TrivSqZeroExt K K := aeval u
  let p := fstHom F K K
  have hg : p.comp g = Algebra.algHom F (MvPolynomial σ F) K := by
    ext s
    simp [g, u, p, a]
    rfl
  have hu (y : nonZeroDivisors (MvPolynomial σ F)) : IsUnit (g y) := by
    rw [isUnit_iff_isUnit_fst]
    change IsUnit ((p.comp g) y)
    rw [hg]
    exact IsLocalization.map_units K y
  let h : K →ₐ[F] TrivSqZeroExt K K := IsLocalization.liftAlgHom hu
  have hl (x : MvPolynomial σ F) : h (a x) = g x := IsLocalization.lift_eq hu x
  have hp : p.comp h = AlgHom.id F K := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial σ F))
    apply AlgHom.ext
    intro x
    change p (h (a x)) = a x
    rw [hl]
    exact DFunLike.congr_fun hg x
  have hf (x : K) : (h x).fst = x := DFunLike.congr_fun hp x
  let L := ((sndHom K K).restrictScalars F).comp h.toLinearMap
  have hd (x y : K) : L (x*y) = x • L y + y • L x := by
    change (h (x*y)).snd = x • (h y).snd + y • (h x).snd
    rw [map_mul, snd_mul, hf, hf, op_smul_eq_smul]
  refine ⟨Derivation.mk' L hd, fun s => ?_⟩
  change (h (a (X s))).snd = _
  rw [hl]
  simp [g, u]

def constants (D : Derivation F K K) : IntermediateField F K where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by change D a = 0 at ha; change D b = 0 at hb; simp [ha,hb]
  mul_mem' {a b} ha hb := by change D a = 0 at ha; change D b = 0 at hb; simp [ha,hb]
  algebraMap_mem' := D.map_algebraMap
  inv_mem' {a} ha := by change D a = 0 at ha; simp [D.leibniz_inv, ha]

theorem kill_algebraic [CharZero K] (D : Derivation F K K)
    {x : K} (hx : IsAlgebraic (constants D) x) : D x = 0 := by
  let E := constants D
  have hc (a : E) : D (algebraMap E K a) = 0 := a.property
  have hd (p : Polynomial E) :
      D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, D.leibniz,
        hc, D.leibniz_pow, smul_eq_mul, map_mul, map_natCast,
        nsmul_eq_mul]
      ring
  have h := hd (minpoly E x)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval E x))

theorem kill_basis [CharZero K] {A : Type} [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra A K] [IsScalarTower F A K] [FaithfulSMul A K]
    (D : Derivation F K K) (b : ι → A) (hb : IsTranscendenceBasis F b)
    (h : ∀ i, D (algebraMap A K (b i)) = 0) (x : A) : D (algebraMap A K x) = 0 := by
  let R := Algebra.adjoin F (Set.range b)
  let E := constants D
  have hR (a : R) : algebraMap A K a ∈ E := by
    have hz : Set.EqOn (D.compAlgebraMap A) (0 : Derivation F A K) (Set.range b) := by
      rintro _ ⟨i, rfl⟩
      exact h i
    exact Derivation.eqOn_adjoin hz a.property
  let g : R →+* E := (algebraMap A K).comp R.val.toRingHom |>.codRestrict E.toSubring hR
  have hi : Function.Injective g := by
    intro a b he
    exact Subtype.ext (FaithfulSMul.algebraMap_injective A K (congrArg Subtype.val he))
  obtain ⟨p,hp,he⟩ := (show IsAlgebraic R x from hb.isAlgebraic.isAlgebraic x)
  apply kill_algebraic D
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff hi).mpr hp, ?_⟩
  have heq : (algebraMap E K).comp g = (algebraMap A K).comp (algebraMap R A) := rfl
  rw [← Polynomial.map_aeval_eq_aeval_map heq, he, map_zero]

def jacobian (D : σ → Derivation F K K) (f : ι → K) : Matrix ι σ K :=
  .of fun i s => D s (f i)

variable [Fintype σ]

def along (D : σ → Derivation F K K) (v : σ → K) : Derivation F K K :=
  ∑ s, v s • D s

theorem along_apply (D : σ → Derivation F K K) (v : σ → K) (x : K) :
    along D v x = ∑ s, D s x * v s := by
  change FunLike.coeAddMonoidHom (Derivation F K K) K K (∑ s, v s • D s) x = _
  rw [map_sum, Finset.sum_apply]
  simp [FunLike.coeAddMonoidHom_apply, mul_comm]

theorem ker_jacobian (D : σ → Derivation F K K) (f : ι → K) (v : σ → K) :
    v ∈ LinearMap.ker (jacobian D f).mulVecLin ↔ ∀ i, along D v (f i) = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply, funext_iff]
  simp only [along_apply]
  rfl

theorem independent_jacobian [CharZero K] [DecidableEq σ] (D : σ → Derivation F K K)
    (z : σ → K) (hz : ∀ s t, D s (z t) = if s = t then 1 else 0)
    (hc : Algebra.trdeg F K = Fintype.card σ) (f : ι → K) (hf : AlgebraicIndependent F f) :
    LinearIndependent K (jacobian D f).row := by
  classical
  obtain ⟨B, hB, hb⟩ := exists_isTranscendenceBasis_superset hf.to_subtype_range
  have he := hb.cardinalMk_eq_trdeg.trans hc
  have : Finite B := Cardinal.mk_lt_aleph0_iff.mp (he.trans_lt Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite B
  have hcard : Fintype.card B = Fintype.card σ := by simpa using he
  let A := jacobian D (Subtype.val : B → K)
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have h := (ker_jacobian _ _ _).mp hv
    change v = 0
    funext t
    have ht := kill_basis (along D v) _ hb h (z t)
    change along D v (z t) = 0 at ht
    simpa [along_apply, hz] using ht
  have hr : A.rank = Fintype.card σ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hi : LinearIndependent K A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← rank_eq_finrank_span_row]
    exact hcard.trans hr.symm
  exact hi.comp (fun i => (⟨f i, hB (Set.mem_range_self i)⟩ : B))
    (fun _ _ e => hf.injective (congrArg Subtype.val e))

/-- The kernel of the differential depends only on the generated algebra.
A transcendence basis gives independent rows with the very same kernel. -/
theorem jacobian_rank_eq_trdeg [CharZero K] [DecidableEq σ]
    (D : σ → Derivation F K K) (z : σ → K)
    (hz : ∀ s t, D s (z t) = if s = t then 1 else 0)
    (hc : Algebra.trdeg F K = Fintype.card σ) (f : ι → K) :
    ((jacobian D f).rank : Cardinal) = Algebra.trdeg F (Algebra.adjoin F (Set.range f)) := by
  classical
  let A := Algebra.adjoin F (Set.range f)
  obtain ⟨κ,b,hb⟩ := exists_isTranscendenceBasis' F A
  let y := A.val ∘ b
  have hy : AlgebraicIndependent F y := hb.1.map' (f := A.val) Subtype.val_injective
  have hfin := hy.cardinalMk_le_trdeg.trans_eq hc
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp (hfin.trans_lt Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite κ
  have hk : LinearMap.ker (jacobian D f).mulVecLin = LinearMap.ker (jacobian D y).mulVecLin := by
    ext v
    rw [ker_jacobian, ker_jacobian]
    constructor
    · intro hv i
      have he : Set.EqOn (along D v) (0 : Derivation F K K) (Set.range f) := by
        rintro _ ⟨j,rfl⟩
        exact hv j
      exact Derivation.eqOn_adjoin he (b i).property
    · intro hv i
      exact kill_basis (along D v) b hb hv ⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hr : (jacobian D f).rank = (jacobian D y).rank := by
    unfold Matrix.rank
    refine add_right_cancel (b := Module.finrank K (LinearMap.ker (jacobian D f).mulVecLin)) ?_
    rw [LinearMap.finrank_range_add_finrank_ker, hk, LinearMap.finrank_range_add_finrank_ker]
  rw [hr, (independent_jacobian D z hz hc y hy).rank_matrix, ← hb.cardinalMk_eq_trdeg,
    Cardinal.mk_fintype]

omit [Fintype σ] in
theorem exists_coordinate_derivations [DecidableEq σ] [Algebra (MvPolynomial σ F) K]
    [IsScalarTower F (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K] :
    ∃ D : σ → Derivation F K K, ∀ s t, D s (algebraMap (MvPolynomial σ F) K (X t)) =
      if s = t then 1 else 0 := by
  choose D hD using fun s : σ => exists_direction (F := F) (fun t => if s = t then (1 : K) else 0)
  exact ⟨D,hD⟩

theorem rational_jacobian_rank [CharZero K] [DecidableEq σ] [Algebra (MvPolynomial σ F) K]
    [IsScalarTower F (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    (D : σ → Derivation F K K)
    (hz : ∀ s t, D s (algebraMap (MvPolynomial σ F) K (X t)) = if s = t then 1 else 0)
    (f : ι → K) :
    ((jacobian D f).rank : Cardinal) = Algebra.trdeg F (Algebra.adjoin F (Set.range f)) := by
  have : Algebra.IsAlgebraic (MvPolynomial σ F) K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors (MvPolynomial σ F))
  refine jacobian_rank_eq_trdeg D _ hz ?_ f
  rw [← trdeg_add_eq F (MvPolynomial σ F), trdeg_eq_zero (A := K), add_zero,
    MvPolynomial.trdeg_of_isDomain]
  simp

theorem multivariate_chain_rule (D : Derivation F K K) (y : σ → K) (p : MvPolynomial σ F) :
    D (aeval y p) = ∑ s, aeval y (pderiv s p) * D (y s) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, D.map_algebraMap, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : (∑ s, aeval y (pderiv s (X i : MvPolynomial σ F)) * D (y s)) = D (y i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs
        rw [pderiv_X_of_ne hs.symm, map_zero, zero_mul]
      · simp
    rw [map_mul, aeval_X, D.leibniz, hp, smul_eq_mul, smul_eq_mul, add_comm]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp only [mul_assoc, ← Finset.mul_sum, hx]

end Derivations

/-! ## Exterior powers over a ring in which two is a unit

The ordered pairs are the same as in the complex action. Using a ring here
allows us to apply the composition formula over the dual numbers as well. -/

section Exterior
variable {S : Type} [CommRing S]

def wedgeLinK (S : Type) [CommRing S] : (Fin 70 → S) →ₗ[S] Matrix (Fin 28) (Fin 28) S where
  toFun := wedgeMatrix48
  map_add' x y := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Certificates.coefficient, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' a x := by
    ext i j
    simp only [wedgeMatrix48, of_apply, Certificates.coefficient, Pi.smul_apply, RingHom.id_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

theorem wedge_symmK (x : Fin 70 → S) : (wedgeMatrix48 x)ᵀ = wedgeMatrix48 x := by
  rw [wedgeMatrix48_eq_bridgeWedge]
  have h : ∀ i j : Fin 28, wedgeCode i j = wedgeCode j i := by decide +kernel
  ext i j
  exact congrArg (Certificates.coefficient x) (h j i)

/-! ## The action in the lexicographically ordered pair and four-subset bases -/
abbrev lo := Reduction.lo
abbrev hi := Reduction.hi

theorem sum_pairs (h2 : IsUnit (2 : S)) (f : Fin 8 → Fin 8 → S) (hf : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ p, (f (lo p) (hi p) + f (hi p) (lo p)) := by
  let e (p : Fin 28) := (lo p,hi p)
  have hinj : Function.Injective e := by unfold Function.Injective; decide +kernel
  have hlt : ∀ p, lo p < hi p := by decide +kernel
  have hall : ∀ i j, i < j → ∃ p, e p = (i,j) := by decide +kernel
  let F (i j : Fin 8) := if i < j then f i j + f j i else 0
  have h : (∑ p, (f (lo p) (hi p) + f (hi p) (lo p))) =
      ∑ p : Fin 8 × Fin 8, F p.1 p.2 := by
    apply Fintype.sum_of_injective e hinj
    · rintro ⟨i,j⟩ hn
      exact ite_eq_right fun hij => hn (hall i j hij)
    · intro p
      exact (ite_eq_left (hlt p)).symm
  rw [h, Fintype.sum_prod_type]
  have he (i j : Fin 8) : F i j + F j i = f i j + f j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [F,h,h.not_gt]
    · simp [F,hf]
    · simp [F,h,h.not_gt,add_comm]
  apply h2.mul_left_cancel
  rw [two_mul,two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, he]

theorem wedge2_entry (g : Mat8 S) (p q : Fin 28) :
    wedge2 g p q = g (lo p) (lo q) * g (hi p) (hi q) - g (lo p) (hi q) * g (hi p) (lo q) := rfl

theorem wedge2_oneK (S : Type) [CommRing S] : wedge2 (1 : Mat8 S) = 1 := by
  have h : ∀ p q, ((lo p = lo q ∧ hi p = hi q) ↔ p = q) ∧
      ¬(lo p = hi q ∧ hi p = lo q) := by decide +kernel
  ext p q
  obtain ⟨h1,h2⟩ := h p q
  simp only [wedge2_entry, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_and,
    ← h1]
  by_cases he : lo p = hi q
  · simp [he, show hi p ≠ lo q from fun hh => h2 ⟨he,hh⟩]
  · simp [he]

theorem wedge2_mulK (h2 : IsUnit (2 : S)) (g h : Mat8 S) : wedge2 (g*h) = wedge2 g * wedge2 h := by
  ext p q
  let f (i j : Fin 8) := g (lo p) i * g (hi p) j *
    (h i (lo q) * h j (hi q) - h i (hi q) * h j (lo q))
  calc
    _ = ∑ i, ∑ j, f i j := by
      simp only [wedge2_entry, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold f
      ring
    _ = _ := by
      rw [sum_pairs h2 f (by intro i; unfold f; ring), Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [wedge2_entry, f]
      ring

def form (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :=
  let p (a b : Fin 8) (s : Fin 28) := g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
  dotProduct (p i j) (wedgeMatrix48 α *ᵥ p k l)

theorem form_flip (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :
    form α g j i k l = -form α g i j k l := by
  let p (a b : Fin 8) (s : Fin 28) := g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
  have he : p j i = -p i j := by funext t; simp [p]
  change dotProduct (p j i) _ = -dotProduct (p i j) _
  rw [he, neg_dotProduct]

theorem form_swap (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :
    form α g k l i j = form α g i j k l := by
  unfold form
  exact (dotProduct_transpose_mulVec (wedgeMatrix48 α) _ _).symm.trans
    (by rw [wedge_symmK])

theorem slots : ∀ (q : Fin 70) (u : Fin 6),
    lo (bridgeSlot q u) = bridgeRowDigit q (![0,0,0,1,1,2] u) ∧
    hi (bridgeSlot q u) = bridgeRowDigit q (![1,2,3,2,3,3] u) := by decide +kernel

theorem six_terms (f : Fin 6 → Fin 6 → S) :
    (∑ u, oriented u (f u u.rev)) =
      f 0 5 - f 1 4 + f 2 3 + f 3 2 - f 4 1 + f 5 0 := by
  rw [show (∑ u, oriented u (f u u.rev)) = f 0 5 + (-f 1 4 + (f 2 3 + (f 3 2 +
      (-f 4 1 + (f 5 0 + 0))))) from by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]; rfl]
  ring

theorem middle_aux (g : Mat8 S) (i j k l : Fin 8) (q : Fin 70) :
    let p (a b : Fin 8) (u : Fin 6) :=
      let s := bridgeSlot q u
      g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
    (∑ u, oriented u (p i j u * p k l u.rev)) =
      -(∑ u, oriented u (p i k u * p j l u.rev)) := by
  intro p
  rw [six_terms (fun a b => p i j a * p k l b),six_terms (fun a b => p i k a * p j l b)]
  simp only [p, (slots _ _).1, (slots _ _).2]
  norm_num [Matrix.cons_val]
  ring

theorem form_middle (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :
    form α g i j k l = -form α g i k j l := by
  simp only [form, wedge_pair_sum, ← Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_neg, middle_aux g i j k l q]

theorem form_cols (α : Fin 70 → S) (g : Mat8 S) (p q : Fin 28) :
    ((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g) p q =
      form α g (lo p) (hi p) (lo q) (hi q) := by
  rw [Matrix.mul_assoc]
  rfl

theorem form_degenerate (h2 : IsUnit (2 : S)) (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8)
    (h : i = k ∨ i = l ∨ j = k ∨ j = l) : form α g i j k l = 0 := by
  have h1 (a b c : Fin 8) : form α g a b b c = 0 := by
    have hh := form_middle α g a b b c
    apply h2.mul_left_cancel
    rw [two_mul, mul_zero, eq_neg_iff_add_eq_zero.mp hh]
  rcases h with rfl | rfl | rfl | rfl
  · rw [form_flip α g j i, h1, neg_zero]
  · rw [form_swap α g k i, h1]
  · exact h1 _ _ _
  · rw [form_swap α g k j, form_flip α g j k, form_swap α g i j, h1, neg_zero]

theorem form_order (α : Fin 70 → S) (g : Mat8 S) (a b c d : Fin 8) (u : Fin 6) :
    let i := ![a,a,a,b,b,c]
    let j := ![b,c,d,c,d,d]
    form α g (i u) (j u) (i u.rev) (j u.rev) = oriented u (form α g a b c d) := by
  have h : form α g a d b c = form α g a b c d := by
    rw [form_middle α g a d b c, form_swap α g d c, form_flip α g c d,
      form_swap α g a b, neg_neg]
  fin_cases u
  · rfl
  · exact form_middle α g a c b d
  · exact h
  · exact (form_swap α g a d b c).trans h
  · exact (form_swap α g a c b d).trans (form_middle α g a c b d)
  · exact form_swap α g a b c d

theorem form_slots (α : Fin 70 → S) (g : Mat8 S) (q : Fin 70) (u : Fin 6) :
    let T := (wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g
    T (bridgeSlot q u) (bridgeSlot q u.rev) =
      oriented u (T (bridgeSlot q 0) (bridgeSlot q 5)) := by
  intro T
  simp only [T, form_cols, (slots _ _).1, (slots _ _).2]
  have he (i : Fin 6) : bridgeRowDigit q (![0,0,0,1,1,2] i) =
      ![bridgeRowDigit q 0,bridgeRowDigit q 0,bridgeRowDigit q 0,
        bridgeRowDigit q 1,bridgeRowDigit q 1,bridgeRowDigit q 2] i := by fin_cases i <;> rfl
  have hf (i : Fin 6) : bridgeRowDigit q (![1,2,3,2,3,3] i) =
      ![bridgeRowDigit q 1,bridgeRowDigit q 2,bridgeRowDigit q 3,
        bridgeRowDigit q 2,bridgeRowDigit q 3,bridgeRowDigit q 3] i := by fin_cases i <;> rfl
  rw [he u,hf u,he u.rev,hf u.rev]
  exact form_order α g (bridgeRowDigit q 0) (bridgeRowDigit q 1)
    (bridgeRowDigit q 2) (bridgeRowDigit q 3) u

theorem wedge_slot (α : Fin 70 → S) (i : Fin 70) (u : Fin 6) :
    wedgeMatrix48 α (bridgeSlot i u) (bridgeSlot i u.rev) =
      oriented u (epsilon S i * α i.rev) := by
  obtain ⟨hn,hi,hs⟩ := wedgeCode_pair i u
  rw [wedgeMatrix48_eq_bridgeWedge]
  simp only [bridgeWedge, Matrix.of_apply, Certificates.coefficient, ite_eq_right hn, hi,hs,epsilon,oriented]
  cases complementNegative i <;> by_cases h : u.val = 1 ∨ u.val = 4 <;> simp [h]

theorem wedge_injective (S : Type) [CommRing S] : Function.Injective (wedgeMatrix48 (K := S)) := by
  intro α β h
  funext q
  have he := congrArg (fun M : Matrix (Fin 28) (Fin 28) S =>
    M (bridgeSlot q.rev 0) (bridgeSlot q.rev (0 : Fin 6).rev)) h
  rw [wedge_slot,wedge_slot,Fin.rev_rev] at he
  have hh : IsUnit (epsilon S q.rev) := by unfold epsilon; split <;> simp
  exact hh.mul_left_cancel he

theorem wedge_pull4K (h2 : IsUnit (2 : S)) (g : Mat8 S) (α : Fin 70 → S) :
    wedgeMatrix48 (pull4 g α) = (wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g := by
  ext p q
  by_cases h : wedgeCode p q = 0
  · have ho : ∀ p q : Fin 28, wedgeCode p q = 0 →
        lo p = lo q ∨ lo p = hi q ∨ hi p = lo q ∨ hi p = hi q := by decide +kernel
    rw [form_cols, form_degenerate h2 _ _ _ _ _ _ (ho p q h), wedgeMatrix48_eq_bridgeWedge]
    simp [bridgeWedge,Certificates.coefficient,h]
  · obtain ⟨u,hu⟩ := wedgeCode_support p q h
    generalize (Fin.ofNat 70 (wedgeCode p q % 128 - 1)).rev = i at hu
    change (bridgeSlot i u, bridgeSlot i u.rev) = (p,q) at hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    rw [wedge_slot,form_slots, pull4, Fin.rev_rev]
    congr 1
    unfold epsilon
    split <;> simp

theorem pull4_mul (h2 : IsUnit (2 : S)) (g h : Mat8 S) (x : Fin 70 → S) :
    pull4 (g*h) x = pull4 h (pull4 g x) := by
  apply wedge_injective S
  rw [wedge_pull4K h2, wedge_pull4K h2, wedge_pull4K h2, wedge2_mulK h2, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

variable {K : Type} [Field K] [CharZero K]

theorem twoUnit (K : Type) [Field K] [CharZero K] : IsUnit (2 : K) :=
  isUnit_iff_ne_zero.mpr (by norm_num)

def sl8Wedge4ActionK (g : Mat8 K) (α : Fin 70 → K) : Fin 70 → K := g.det • pull4 g⁻¹ α

theorem wedge_actionK (g : Mat8 K) (α : Fin 70 → K) :
    (wedge2 g)ᵀ * wedgeMatrix48 (sl8Wedge4ActionK g α) * wedge2 g =
      g.det • wedgeMatrix48 α := by
  have he : wedgeMatrix48 (sl8Wedge4ActionK g α) =
      g.det • wedgeMatrix48 (pull4 g⁻¹ α) := (wedgeLinK K).map_smul _ _
  rw [he, Matrix.mul_smul, Matrix.smul_mul]
  by_cases hg : g.det = 0
  · rw [hg,zero_smul,zero_smul]
  have h : wedge2 g⁻¹ * wedge2 g = 1 := by
    rw [← wedge2_mulK (twoUnit K),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),wedge2_oneK]
  rw [wedge_pull4K (twoUnit K), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h,
    transpose_one, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem sl8Wedge4ActionK_one (α : Fin 70 → K) : sl8Wedge4ActionK 1 α = α := by
  apply wedge_injective K
  simpa [wedge2_oneK] using wedge_actionK 1 α

theorem sl8Wedge4ActionK_mul (g h : Mat8 K) (α : Fin 70 → K) :
    sl8Wedge4ActionK (g*h) α = sl8Wedge4ActionK g (sl8Wedge4ActionK h α) := by
  have he (a : Mat8 K) (x : Fin 70 → K) :
      wedgeMatrix48 (sl8Wedge4ActionK a x) =
        a.det • ((wedge2 a⁻¹)ᵀ * wedgeMatrix48 x * wedge2 a⁻¹) := by
    rw [← wedge_pull4K (twoUnit K)]
    exact (wedgeLinK K).map_smul _ _
  apply wedge_injective K
  rw [he,he,he,Matrix.mul_inv_rev,wedge2_mulK (twoUnit K),Matrix.transpose_mul,Matrix.det_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Matrix.mul_assoc]

end Exterior

theorem map_wedge {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (α : Fin 70 → R) :
    (wedgeMatrix48 α).map f = wedgeMatrix48 (f ∘ α) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, Certificates.coefficient]
  split_ifs <;> simp

theorem map_pull {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Mat8 R)
    (α : Fin 70 → R) : f ∘ pull4 g α = pull4 (g.map f) (f ∘ α) := by
  have hg : (wedge2 g).map f = wedge2 (g.map f) := by
    apply Matrix.ext
    intro i j
    simp only [wedge2_entry, Matrix.map_apply, map_mul, map_sub]
  have he (q : Fin 70) : f (epsilon R q) = epsilon S q := by
    unfold epsilon; split <;> simp
  funext q
  simp only [Function.comp_apply, pull4, map_mul, he]
  congr 1
  change (((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g).map f) _ _ = _
  rw [Matrix.map_mul,Matrix.map_mul,transpose_map,hg,map_wedge]

open Matrix.TransvectionStruct in
theorem rank_square {ι K L : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field L]
    (f : K →+* L) (A : Matrix ι ι K) : (A.map f).rank = A.rank := by
  classical
  obtain ⟨P,Q,d,h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have hd (l : List (TransvectionStruct ι K)) : ((l.map toMatrix).prod.map f).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← f.map_det, det_toMatrix_prod, map_one]
    exact one_ne_zero
  have hu (l : List (TransvectionStruct ι K)) : (l.map toMatrix).prod.det ≠ 0 :=
    (det_toMatrix_prod l).trans_ne one_ne_zero
  rw [h, Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_det_ne_zero _ _ (hd Q),
    rank_mul_eq_right_of_det_ne_zero _ _ (hd P),
    rank_mul_eq_left_of_det_ne_zero _ _ (hu Q),
    rank_mul_eq_right_of_det_ne_zero _ _ (hu P),
    Matrix.diagonal_map (map_zero _), Matrix.rank_diagonal, Matrix.rank_diagonal]
  simp [Fintype.card_subtype]

theorem rank_map_field {ι κ K L : Type} [Fintype ι] [Fintype κ] [Field K] [Field L]
    (f : K →+* L) (A : Matrix ι κ K) : (A.map f).rank = A.rank := by
  classical
  obtain he | hι := isEmpty_or_nonempty ι
  · exact (Nat.eq_zero_of_le_zero (by simpa using (A.map f).rank_le_card_height)).trans
      (Nat.eq_zero_of_le_zero (by simpa using A.rank_le_card_height)).symm
  obtain he | hκ := isEmpty_or_nonempty κ
  · exact (Nat.eq_zero_of_le_zero (by simpa using (A.map f).rank_le_card_width)).trans
      (Nat.eq_zero_of_le_zero (by simpa using A.rank_le_card_width)).symm
  let a := Sum.elim (id : ι → ι) (fun _ : κ => Classical.choice hι)
  let b := Sum.elim (fun _ : ι => Classical.choice hκ) (id : κ → κ)
  have pad {R : Type} [Field R] (M : Matrix ι κ R) : (M.submatrix a b).rank = M.rank :=
    le_antisymm (M.rank_submatrix_le _ _) ((M.submatrix a b).rank_submatrix_le Sum.inl Sum.inr)
  rw [← pad A, ← pad (A.map f)]
  exact rank_square f (A.submatrix a b)

/-! ## The determinant chart and its coordinate ring -/

def index8 : Fin 8 × Fin 8 ≃ Fin 64 := finProdFinEquiv
def mat {S : Type} (z : Fin 64 → S) : Mat8 S :=
  .of fun a b => z (index8 (a,b))

def vec {S : Type} (T : Mat8 S) (j : Fin 64) :=
  T (index8.symm j).1 (index8.symm j).2

theorem mat_vec {S : Type} (T : Mat8 S) : mat (vec T) = T := by
  ext a b
  simp [mat, vec]

def scaleLast {R : Type} [CommRing R] (d : R) : Mat8 R :=
  diagonal (fun a => if a = 7 then d else 1)

def chart {K : Type} [Field K] (T : Mat8 K) := scaleLast T.det⁻¹ * T

theorem chart_det {K : Type} [Field K] (T : Mat8 K) (h : T.det ≠ 0) :
    (chart T).det = 1 := by
  rw [chart, det_mul, scaleLast, det_diagonal]
  simp [h]

theorem chart_fixed {K : Type} [Field K] (T : Mat8 K) (h : T.det = 1) :
    chart T = T := by
  simp [chart, h, scaleLast, diagonal_one]

def rep (R : Type) [CommRing R] (i : Fin 94) (q : Fin 70) := (z412NilpotentRep i q : R)

def orbitMap {K : Type} [Field K] (i : Fin 94) (T : Mat8 K) :=
  pull4 (chart T)⁻¹ (rep K i)

theorem orbitMap_eq (i : Fin 94) (T : Mat8 ℂ) (ht : T.det ≠ 0) :
    orbitMap i T = sl8Wedge4Action (chart T) (z412Rep i) := by
  rw [sl8Wedge4Action, chart_det T ht, one_smul]
  rfl

abbrev Base := MvPolynomial (Fin 64) ℂ
def generic : Mat8 Base := mat X
def discr : Base := generic.det

theorem eval_generic (z : Fin 64 → ℂ) : generic.map (aeval z : Base →ₐ[ℂ] ℂ) = mat z := by
  ext a b
  exact aeval_X z _

theorem eval_discr (z : Fin 64 → ℂ) : aeval z discr = (mat z).det :=
  ((aeval z : Base →ₐ[ℂ] ℂ).map_det generic).trans (congrArg Matrix.det (eval_generic z))

theorem discr_ne : discr ≠ 0 := by
  intro h
  have he := eval_discr (vec 1)
  rw [h, map_zero, mat_vec, det_one] at he
  exact zero_ne_one he

theorem numerator (i : Fin 94) (p : Ordered.Poly 70) :
    ∃ (n : ℕ) (q : Base), ∀ (K : Type) [Field K] [Algebra ℂ K] (e : Base →ₐ[ℂ] K),
      e discr ≠ 0 → aeval (orbitMap i (generic.map e)) p * e discr ^ n = e q := by
  let L := Localization.Away discr
  let j := algebraMap Base L
  let G := scaleLast (IsLocalization.Away.invSelf discr : L) * generic.map j
  let y := pull4 G.adjugate (rep L i)
  obtain ⟨n,q,hq⟩ := IsLocalization.Away.surj discr (aeval y p)
  refine ⟨n,q,?_⟩
  intro K _ _ e he
  let u : L →ₐ[ℂ] K := IsLocalization.Away.liftAlgHom discr (isUnit_iff_ne_zero.mpr he)
  have hu (x : Base) : u (j x) = e x :=
    IsLocalization.Away.lift_eq discr (g := e.toRingHom) (isUnit_iff_ne_zero.mpr he) x
  have ht : (generic.map e).det = e discr := (e.map_det generic).symm
  have hv : u (IsLocalization.Away.invSelf discr) = (e discr)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← hu, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hg : G.map u.toRingHom = chart (generic.map e) := by
    unfold G chart
    rw [Matrix.map_mul, ht]
    congr 1
    · ext a b
      simp only [scaleLast, diagonal_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, apply_ite u, map_zero, map_one, hv]
    · ext a b
      exact hu _
  have hy : (fun t => u (y t)) = orbitMap i (generic.map e) := by
    change u.toRingHom ∘ pull4 G.adjugate (rep L i) = _
    have hr : u.toRingHom ∘ rep L i = rep K i := by
      funext r
      exact map_intCast u.toRingHom (z412NilpotentRep i r)
    have had : G.adjugate.map u.toRingHom = (G.map u.toRingHom).adjugate :=
      u.toRingHom.map_adjugate _
    rw [map_pull, had, hg, hr, orbitMap, Matrix.inv_def, chart_det _ (ht.trans_ne he)]
    simp
  have hp : u (aeval y p) = aeval (orbitMap i (generic.map e)) p := by
    rw [comp_aeval_apply, hy]
  have h := congrArg u hq
  rw [map_mul, map_pow, hp, hu, hu] at h
  exact h

theorem orbit_ker {K : Type} [Field K] [Algebra ℂ K] (e : Base →ₐ[ℂ] K)
    (he : Function.Injective e) (i : Fin 94) :
    vanishingIdeal ℂ (sl8Orbit i) = RingHom.ker (aeval (orbitMap i (generic.map e))) := by
  ext p
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  have hd : e discr ≠ 0 := (map_ne_zero_iff e he).mpr discr_ne
  obtain ⟨n,q,hq⟩ := numerator i p
  have hk := hq K e hd
  constructor
  · intro h
    have hz : discr * q = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [← aeval_eq_eval, map_mul, map_zero]
      by_cases ht : aeval z discr = 0
      · rw [ht, zero_mul]
      have hez := hq ℂ (aeval z) ht
      rw [eval_generic] at hez
      rw [eval_discr] at ht
      have hx : orbitMap i (mat z) ∈ sl8Orbit i :=
        ⟨chart (mat z), chart_det _ ht, (orbitMap_eq i _ ht).symm⟩
      rw [← hez, h _ hx, zero_mul, mul_zero]
    rw [(mul_eq_zero.mp hz).resolve_left discr_ne, map_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_right (pow_ne_zero _ hd)
  · intro h x hx
    obtain ⟨T,ht,rfl⟩ := hx
    rw [h, zero_mul] at hk
    have hq0 : q = 0 := he (hk.symm.trans (map_zero e).symm)
    have hu : aeval (vec T) discr ≠ 0 := by rw [eval_discr, mat_vec, ht]; exact one_ne_zero
    have hz := hq ℂ (aeval (vec T)) hu
    rw [eval_generic, mat_vec, orbitMap_eq _ _ (ht.trans_ne one_ne_zero), chart_fixed _ ht,
      hq0, map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hu)

theorem dim_of_ker {K : Type} [Field K] [Algebra ℂ K] (S : Set Z412Alpha)
    (y : Fin 70 → K) (h : vanishingIdeal ℂ S = RingHom.ker (aeval y)) :
    (krullDim S : Cardinal) = Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range y)) := by
  let e := Ideal.quotientKerEquivRange (aeval (R := ℂ) y)
  have : (RingHom.ker (aeval (R := ℂ) y)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨n,hn,ht⟩ := CCSD.fg_domain_krullDim_and_trdeg ℂ (Ordered.Poly 70 ⧸ RingHom.ker (aeval (R := ℂ) y))
  rw [krullDim, h, hn, ← aeval_range, ← e.trdeg_eq, ht, ← WithBot.coe_natCast]
  simp


end
end FormalChemResearch.CoupledCluster.Exterior.Orbit
