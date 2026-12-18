import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412AGReduction

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1000000

open MvPolynomial Matrix
open W4_CoupledCluster.CCZ412CoordBridge W4_CoupledCluster.CCZ412KrullTools
open W4_CoupledCluster.CCZ412CompleteIntersection W4_CoupledCluster.CCZ412NilpotentOrbits
open W4_CoupledCluster.CCZ412NilpotentOrbits.Certificates W4_CoupledCluster.CCZ412AGReduction

namespace W4_CoupledCluster.CCZ412OrbitDimension
noncomputable section

/-! ## Derivations on rational function fields -/

section Derivations

variable {F K : Type} [Field F] [Field K] [Algebra F K] {ι σ : Type}

open TrivSqZeroExt in
private theorem exists_direction [Algebra (MvPolynomial σ F) K]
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

private def constants (D : Derivation F K K) : IntermediateField F K where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by change D a = 0 at ha; change D b = 0 at hb; simp [ha,hb]
  mul_mem' {a b} ha hb := by change D a = 0 at ha; change D b = 0 at hb; simp [ha,hb]
  algebraMap_mem' := D.map_algebraMap
  inv_mem' {a} ha := by change D a = 0 at ha; simp [D.leibniz_inv, ha]

private theorem kill_algebraic [CharZero K] (D : Derivation F K K)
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

private theorem kill_basis [CharZero K] {A : Type} [CommRing A] [IsDomain A]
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

private def along (D : σ → Derivation F K K) (v : σ → K) : Derivation F K K :=
  ∑ s, v s • D s

private theorem along_apply (D : σ → Derivation F K K) (v : σ → K) (x : K) :
    along D v x = ∑ s, D s x * v s := by
  change FunLike.coeAddMonoidHom (Derivation F K K) K K (∑ s, v s • D s) x = _
  rw [map_sum, Finset.sum_apply]
  simp [FunLike.coeAddMonoidHom_apply, mul_comm]

private theorem ker_jacobian (D : σ → Derivation F K K) (f : ι → K) (v : σ → K) :
    v ∈ LinearMap.ker (jacobian D f).mulVecLin ↔ ∀ i, along D v (f i) = 0 := by
  rw [LinearMap.mem_ker, mulVecLin_apply, funext_iff]
  simp only [along_apply]
  rfl

private theorem independent_jacobian [CharZero K] [DecidableEq σ] (D : σ → Derivation F K K)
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
    simp only [wedgeMatrix48, of_apply, coefficient, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' a x := by
    ext i j
    simp only [wedgeMatrix48, of_apply, coefficient, Pi.smul_apply, RingHom.id_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

theorem wedge_symmK (x : Fin 70 → S) : (wedgeMatrix48 x)ᵀ = wedgeMatrix48 x := by
  rw [wedgeMatrix48_eq_bridgeWedge]
  have h : ∀ i j : Fin 28, wedgeCode i j = wedgeCode j i := by decide +kernel
  ext i j
  exact congrArg (coefficient x) (h j i)

/-! ## The action in the lexicographically ordered pair and four-subset bases -/
private def lo (p : Fin 28) := Fin.ofNat 8 (0xd6c91b6d2491249200000 >>> (3*p.val))
private def hi (p : Fin 28) := Fin.ofNat 8 (0xff7d7eb3eb1fd635f58d1 >>> (3*p.val))

private theorem sum_pairs (h2 : IsUnit (2 : S)) (f : Fin 8 → Fin 8 → S) (hf : ∀ i, f i i = 0) :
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

private theorem wedge2_entry (g : Mat8 S) (p q : Fin 28) :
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

private def form (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :=
  let p (a b : Fin 8) (s : Fin 28) := g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
  dotProduct (p i j) (wedgeMatrix48 α *ᵥ p k l)

private theorem form_flip (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :
    form α g j i k l = -form α g i j k l := by
  let p (a b : Fin 8) (s : Fin 28) := g (lo s) a * g (hi s) b - g (lo s) b * g (hi s) a
  have he : p j i = -p i j := by funext t; simp [p]
  change dotProduct (p j i) _ = -dotProduct (p i j) _
  rw [he, neg_dotProduct]

private theorem form_swap (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :
    form α g k l i j = form α g i j k l := by
  unfold form
  exact (dotProduct_transpose_mulVec (wedgeMatrix48 α) _ _).symm.trans
    (by rw [wedge_symmK])

private theorem slots : ∀ (q : Fin 70) (u : Fin 6),
    lo (bridgeSlot q u) = bridgeRowDigit q (![0,0,0,1,1,2] u) ∧
    hi (bridgeSlot q u) = bridgeRowDigit q (![1,2,3,2,3,3] u) := by decide +kernel

private theorem six_terms (f : Fin 6 → Fin 6 → S) :
    (∑ u, oriented u (f u u.rev)) =
      f 0 5 - f 1 4 + f 2 3 + f 3 2 - f 4 1 + f 5 0 := by
  rw [show (∑ u, oriented u (f u u.rev)) = f 0 5 + (-f 1 4 + (f 2 3 + (f 3 2 +
      (-f 4 1 + (f 5 0 + 0))))) from by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]; rfl]
  ring

private theorem middle_aux (g : Mat8 S) (i j k l : Fin 8) (q : Fin 70) :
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

private theorem form_middle (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8) :
    form α g i j k l = -form α g i k j l := by
  simp only [form, wedge_pair_sum, ← Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_neg, middle_aux g i j k l q]

private theorem form_cols (α : Fin 70 → S) (g : Mat8 S) (p q : Fin 28) :
    ((wedge2 g)ᵀ * wedgeMatrix48 α * wedge2 g) p q =
      form α g (lo p) (hi p) (lo q) (hi q) := by
  rw [Matrix.mul_assoc]
  rfl

private theorem form_degenerate (h2 : IsUnit (2 : S)) (α : Fin 70 → S) (g : Mat8 S) (i j k l : Fin 8)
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

private theorem form_order (α : Fin 70 → S) (g : Mat8 S) (a b c d : Fin 8) (u : Fin 6) :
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

private theorem form_slots (α : Fin 70 → S) (g : Mat8 S) (q : Fin 70) (u : Fin 6) :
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

private theorem wedge_slot (α : Fin 70 → S) (i : Fin 70) (u : Fin 6) :
    wedgeMatrix48 α (bridgeSlot i u) (bridgeSlot i u.rev) =
      oriented u (epsilon S i * α i.rev) := by
  obtain ⟨hn,hi,hs⟩ := wedgeCode_pair i u
  rw [wedgeMatrix48_eq_bridgeWedge]
  simp only [bridgeWedge, Matrix.of_apply, coefficient, ite_eq_right hn, hi,hs,epsilon,oriented]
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
    simp [bridgeWedge,coefficient,h]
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

private theorem twoUnit (K : Type) [Field K] [CharZero K] : IsUnit (2 : K) :=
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

private theorem map_wedge {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (α : Fin 70 → R) :
    (wedgeMatrix48 α).map f = wedgeMatrix48 (f ∘ α) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, coefficient]
  split_ifs <;> simp

private theorem map_pull {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Mat8 R)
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
private theorem rank_square {ι K L : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field L]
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

private def index8 : Fin 8 × Fin 8 ≃ Fin 64 := finProdFinEquiv
private def mat {S : Type} (z : Fin 64 → S) : Mat8 S :=
  .of fun a b => z (index8 (a,b))

private def vec {S : Type} (T : Mat8 S) (j : Fin 64) :=
  T (index8.symm j).1 (index8.symm j).2

private theorem mat_vec {S : Type} (T : Mat8 S) : mat (vec T) = T := by
  ext a b
  simp [mat, vec]

private def scaleLast {R : Type} [CommRing R] (d : R) : Mat8 R :=
  diagonal (fun a => if a = 7 then d else 1)

private def chart {K : Type} [Field K] (T : Mat8 K) := scaleLast T.det⁻¹ * T

private theorem chart_det {K : Type} [Field K] (T : Mat8 K) (h : T.det ≠ 0) :
    (chart T).det = 1 := by
  rw [chart, det_mul, scaleLast, det_diagonal]
  simp [h]

private theorem chart_fixed {K : Type} [Field K] (T : Mat8 K) (h : T.det = 1) :
    chart T = T := by
  simp [chart, h, scaleLast, diagonal_one]

private def rep (R : Type) [CommRing R] (i : Fin 94) (q : Fin 70) := (z412NilpotentRep i q : R)

private def orbitMap {K : Type} [Field K] (i : Fin 94) (T : Mat8 K) :=
  pull4 (chart T)⁻¹ (rep K i)

private theorem orbitMap_eq (i : Fin 94) (T : Mat8 ℂ) (ht : T.det ≠ 0) :
    orbitMap i T = sl8Wedge4Action (chart T) (z412Rep i) := by
  rw [sl8Wedge4Action, chart_det T ht, one_smul]
  rfl

private abbrev Base := MvPolynomial (Fin 64) ℂ
private def generic : Mat8 Base := mat X
private def discr : Base := generic.det

private theorem eval_generic (z : Fin 64 → ℂ) : generic.map (aeval z : Base →ₐ[ℂ] ℂ) = mat z := by
  ext a b
  exact aeval_X z _

private theorem eval_discr (z : Fin 64 → ℂ) : aeval z discr = (mat z).det :=
  ((aeval z : Base →ₐ[ℂ] ℂ).map_det generic).trans (congrArg Matrix.det (eval_generic z))

private theorem discr_ne : discr ≠ 0 := by
  intro h
  have he := eval_discr (vec 1)
  rw [h, map_zero, mat_vec, det_one] at he
  exact zero_ne_one he

private theorem numerator (i : Fin 94) (p : Poly 70) :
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

private theorem orbit_ker {K : Type} [Field K] [Algebra ℂ K] (e : Base →ₐ[ℂ] K)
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

private theorem dim_of_ker {K : Type} [Field K] [Algebra ℂ K] (S : Set Z412Alpha)
    (y : Fin 70 → K) (h : vanishingIdeal ℂ S = RingHom.ker (aeval y)) :
    (krullDim 70 S : Cardinal) = Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range y)) := by
  let e := Ideal.quotientKerEquivRange (aeval (R := ℂ) y)
  have : (RingHom.ker (aeval (R := ℂ) y)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨n,hn,ht⟩ := fg_domain_krullDim_and_trdeg ℂ (Poly 70 ⧸ RingHom.ker (aeval (R := ℂ) y))
  rw [krullDim, h, hn, ← aeval_range, ← e.trdeg_eq, ht, ← WithBot.coe_natCast]
  simp

/-! ## First-order matrix formulas -/

section Jets

open TrivSqZeroExt
variable {K : Type} [Field K]

private abbrev Dual (K : Type) := TrivSqZeroExt K K

private def jet {F : Type} [Field F] [Algebra F K] (D : Derivation F K K) : K →+* Dual K where
  toFun a := inl a + inr (D a)
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [snd_mul, mul_comm]

private def frame {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) : Matrix ι ι (Dual K) :=
  1 + (inr 1 : Dual K) • (A.map (inlHom K K))

private theorem frame_val {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) (i j : ι) :
    (frame A i j).fst = (1 : Matrix ι ι K) i j ∧ (frame A i j).snd = A i j := by
  simp [frame, Matrix.one_apply, apply_ite TrivSqZeroExt.fst, apply_ite TrivSqZeroExt.snd,
    smul_eq_mul, snd_mul, inlHom]

private theorem smul_left {ι S : Type} [Fintype ι] [CommRing S]
    (d : S) (A B : Matrix ι ι S) : (d • A) * B = d • (A * B) := Matrix.smul_mul _ _ _

private theorem smul_right {ι S : Type} [Fintype ι] [CommRing S]
    (d : S) (A B : Matrix ι ι S) : A * (d • B) = d • (A * B) := Matrix.mul_smul _ _ _

private theorem square_zero_mul {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (d : S) (hd : d * d = 0) (A : Matrix ι ι S) :
    (1 + d • A) * (1 + d • -A) = 1 := by
  rw [add_mul, one_mul, mul_add, Matrix.mul_one, smul_left, smul_right, smul_smul,
    hd, zero_smul, add_zero, smul_neg, add_assoc, neg_add_cancel, add_zero]

private theorem frame_mul {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) :
    frame A * frame (-A) = 1 := by
  have he : (-A).map (inlHom K K) = -(A.map (inlHom K K)) :=
    Matrix.ext fun i j => map_neg (inlHom K K) (A i j)
  rw [frame, frame, he]
  exact square_zero_mul _ (inr_mul_inr K 1 1) _

private theorem det_frame (A : Mat8 K) :
    (frame A).det = 1 + (inr A.trace : Dual K) := by
  rw [frame, det_one_add_smul, sq, inr_mul_inr, mul_zero, add_zero]
  congr 1
  have he : (A.map (inlHom K K)).trace = inlHom K K A.trace := by simp [Matrix.trace, diag]
  rw [he]
  ext <;> simp [snd_mul, inlHom]

private theorem map_jet {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T : Mat8 K) : T.map (jet D) =
      T.map (inlHom K K) + (inr 1 : Dual K) • (T.map D).map (inlHom K K) := by
  ext a b <;> simp [jet, inlHom, smul_eq_mul, snd_mul]

private theorem jet_right {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T H : Mat8 K) (h : T.map D = T * H) :
    T.map (jet D) = T.map (inlHom K K) * frame H := by
  rw [map_jet, h, Matrix.map_mul, frame, mul_add, Matrix.mul_one, smul_right]

private theorem det_direction {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T H : Mat8 K) (h : T.map D = T * H) : D T.det = T.det * H.trace := by
  have hd : jet D T.det = (inlHom K K T.det) * (1 + inr H.trace) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, jet_right D T H h, det_mul,
      det_frame, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa [jet, inlHom, snd_mul] using congrArg TrivSqZeroExt.snd hd

private theorem det_vertical {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T H : Mat8 K) (h : T.map D = H * T) : D T.det = H.trace * T.det := by
  have he : T.map (jet D) = frame H * T.map (inlHom K K) := by
    rw [map_jet, h, Matrix.map_mul, frame, add_mul, one_mul, smul_left]
  have hd : jet D T.det = (1 + inr H.trace) * (inlHom K K T.det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, he, det_mul,
      det_frame, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simpa [jet, inlHom, snd_mul, mul_comm] using congrArg TrivSqZeroExt.snd hd

private def dPair (H : Mat8 K) : Matrix (Fin 28) (Fin 28) K := .of fun p q =>
  H (lo p) (lo q) * (1 : Mat8 K) (hi p) (hi q) +
  H (hi p) (hi q) * (1 : Mat8 K) (lo p) (lo q) -
  H (lo p) (hi q) * (1 : Mat8 K) (hi p) (lo q) -
  H (hi p) (lo q) * (1 : Mat8 K) (lo p) (hi q)

private theorem wedge_frame (H : Mat8 K) : wedge2 (frame H) = frame (dPair H) := by
  ext i j
  · rw [wedge2_entry, fst_sub, fst_mul, fst_mul, (frame_val _ _ _).1, (frame_val _ _ _).1,
      (frame_val _ _ _).1, (frame_val _ _ _).1, (frame_val _ _ _).1]
    exact congrFun (congrFun (wedge2_oneK K) i) j
  · simp only [wedge2_entry, snd_sub, snd_mul, op_smul_eq_smul, smul_eq_mul,
      (frame_val _ _ _).1, (frame_val _ _ _).2, dPair, Matrix.of_apply]
    ring

private theorem dual_mul {ι : Type} [Fintype ι]
    (A B : Matrix ι ι (Dual K)) :
    (A * B).map TrivSqZeroExt.snd = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j
  change sndHom K K ((A * B) i j) = _
  rw [Matrix.mul_apply, map_sum, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (A i k * B k j).snd = _
  rw [snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul, mul_comm (B k j).fst]
  rfl

private theorem const_fst {ι : Type} (A : Matrix ι ι K) :
    (A.map (inlHom K K)).map TrivSqZeroExt.fst = A := rfl

private theorem const_snd {ι : Type} (A : Matrix ι ι K) :
    (A.map (inlHom K K)).map TrivSqZeroExt.snd = 0 := rfl

private theorem frame_fst {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) :
    (frame A).map TrivSqZeroExt.fst = 1 := Matrix.ext fun i j => (frame_val A i j).1

private theorem frame_snd {ι : Type} [DecidableEq ι] (A : Matrix ι ι K) :
    (frame A).map TrivSqZeroExt.snd = A := Matrix.ext fun i j => (frame_val A i j).2

private theorem dual_fst_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι (Dual K)) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst :=
  Matrix.map_mul (f := (fstHom K K K).toRingHom)

private theorem snd_wedge (x : Fin 70 → Dual K) :
    (wedgeMatrix48 x).map TrivSqZeroExt.snd = wedgeMatrix48 (TrivSqZeroExt.snd ∘ x) := by
  ext i j
  simp only [wedgeMatrix48, Matrix.of_apply, Matrix.map_apply, coefficient]
  split_ifs <;> simp

private theorem snd_pull (g : Mat8 K) (x : Fin 70 → Dual K) :
    TrivSqZeroExt.snd ∘ pull4 (g.map (inlHom K K)) x = pull4 g (TrivSqZeroExt.snd ∘ x) := by
  have hg : wedge2 (g.map (inlHom K K)) = (wedge2 g).map (inlHom K K) := by
    apply Matrix.ext
    intro i j
    simp only [wedge2_entry, Matrix.map_apply, map_mul, map_sub]
  funext q
  rw [Function.comp_apply, pull4, pull4, hg]
  have he (a : Dual K) : (epsilon (Dual K) q.rev * a).snd = epsilon K q.rev * a.snd := by
    unfold epsilon
    split <;> simp
  rw [he]
  congr 1
  change (((_ : Matrix (Fin 28) (Fin 28) (Dual K)) * _ * _).map TrivSqZeroExt.snd) _ _ = _
  rw [dual_mul, const_snd, const_fst, Matrix.mul_zero, zero_add, dual_mul,
    transpose_map, transpose_map, const_snd, const_fst, transpose_zero, Matrix.zero_mul,
    add_zero, snd_wedge]

private def infinitesimal (H : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :=
  epsilon K r.rev * ((dPair H)ᵀ * wedgeMatrix48 x + wedgeMatrix48 x * dPair H)
    (bridgeSlot r.rev 0) (bridgeSlot r.rev 5)

private theorem snd_frame (H : Mat8 K) (x : Fin 70 → K) :
    TrivSqZeroExt.snd ∘ pull4 (frame H) (inlHom K K ∘ x) = infinitesimal H x := by
  funext q
  rw [Function.comp_apply, pull4, wedge_frame, ← map_wedge, infinitesimal]
  have he (a : Dual K) : (epsilon (Dual K) q.rev * a).snd = epsilon K q.rev * a.snd := by
    unfold epsilon
    split <;> simp
  rw [he]
  congr 1
  change (((_ : Matrix (Fin 28) (Fin 28) (Dual K)) * _ * _).map TrivSqZeroExt.snd) _ _ = _
  rw [dual_mul, dual_fst_mul, dual_mul, frame_snd, frame_fst, const_fst, const_snd,
    transpose_map, transpose_map, frame_snd, frame_fst, transpose_one, Matrix.one_mul,
    Matrix.mul_zero, zero_add, Matrix.mul_one, add_comm]

private theorem action_derivative {F : Type} [Field F] [Algebra F K] [CharZero K]
    (D : Derivation F K K) (g H : Mat8 K) (hg : g.det = 1) (hd : g.map D = g * H)
    (i : Fin 94) :
    D ∘ pull4 g⁻¹ (rep K i) = pull4 g⁻¹ (infinitesimal (-H) (rep K i)) := by
  have hu : IsUnit g.det := hg ▸ isUnit_one
  have h2 : IsUnit (2 : Dual K) := by
    rw [isUnit_iff_isUnit_fst]
    rw [show (2 : Dual K).fst = 2 by rw [← one_add_one_eq_two, fst_add, fst_one, one_add_one_eq_two]]
    exact twoUnit K
  have hi : g⁻¹.map (jet D) = frame (-H) * g⁻¹.map (inlHom K K) := by
    have h1 : g⁻¹.map (jet D) * g.map (jet D) = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2' : g.map (jet D) * (frame (-H) * g⁻¹.map (inlHom K K)) = 1 := by
      rw [jet_right _ _ _ hd, ← Matrix.mul_assoc, Matrix.mul_assoc _ (frame H), frame_mul,
        Matrix.mul_one, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu,
        Matrix.map_one _ (map_zero _) (map_one _)]
    exact left_inv_eq_right_inv h1 h2'
  have hc : jet D ∘ rep K i = inlHom K K ∘ rep K i := by
    funext q
    simp [rep]
  have he : TrivSqZeroExt.snd ∘ jet D = D := by funext a; simp [jet]
  rw [← he, Function.comp_assoc, map_pull, hi, hc, pull4_mul h2, snd_pull, snd_frame]

end Jets

/-! ## Matching the infinitesimal action with the signed coordinate table -/

private def basisDir (K : Type) [Field K] (a b : Fin 8) : Mat8 K :=
  if a = b then single a b 1 - single 7 7 1 else single a b 1

private def pairIdx (i j : Fin 8) : Fin 28 :=
  Fin.ofNat 28 (i.val * (15-i.val) / 2 + (j.val-i.val-1))

private abbrev Slot := Option (Fin 70 × Bool)

private def readSlot (n : ℕ) : Slot :=
  if n = 0 then none else some (Fin.ofNat 70 (n%128-1), decide (128 ≤ n))

private def negSlot (c : Slot) : Slot := c.map fun p => (p.1, !p.2)

private def slotVal {K : Type} [Field K] (x : Fin 70 → K) : Slot → K
  | none => 0
  | some (r,s) => if s then -x r else x r

private def pairSlot (i j : Fin 8) (q : Fin 28) : Slot :=
  if i < j then readSlot (wedgeCode (pairIdx i j) q)
  else if j < i then negSlot (readSlot (wedgeCode (pairIdx j i) q)) else none

private def halfSlot (a b : Fin 8) (p q : Fin 28) : Slot :=
  if b = lo p then pairSlot a (hi p) q
  else if b = hi p then pairSlot (lo p) a q else none

private def bothSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  let c := (halfSlot a b p q).or (halfSlot a b q p)
  if complementNegative r.rev then negSlot c else c

private def actSlot (a b : Fin 8) (r : Fin 70) : Slot :=
  let c := bothSlot a b r
  let d := bothSlot 7 7 r
  if a = b then if d = c then none else d.or (negSlot c)
  else negSlot c

private theorem half_disjoint : ∀ (a b : Fin 8) (r : Fin 70),
    let p := bridgeSlot r.rev 0
    let q := bridgeSlot r.rev 5
    halfSlot a b p q = none ∨ halfSlot a b q p = none := by decide +kernel

private theorem diag_disjoint : ∀ (a : Fin 8) (r : Fin 70),
    bothSlot 7 7 r = bothSlot a a r ∨ bothSlot 7 7 r = none ∨
      bothSlot a a r = none := by decide +kernel

private theorem action_slots : ∀ (a b : Fin 8) (r : Fin 70),
    actSlot a b r = readSlot (actionCode (index8 (b,a)) r) := by decide +kernel

section Slots

variable {K : Type} [Field K]

private theorem slot_neg (x : Fin 70 → K) (c : Slot) :
    slotVal x (negSlot c) = -slotVal x c := by
  rcases c with _ | ⟨q,s⟩
  · simp [negSlot, slotVal]
  · cases s <;> simp [negSlot, slotVal]

private theorem slot_or (x : Fin 70 → K) (c d : Slot) (h : c = none ∨ d = none) :
    slotVal x (c.or d) = slotVal x c + slotVal x d := by
  rcases h with rfl | rfl <;> simp [slotVal]

private theorem slot_read (x : Fin 70 → K) (n : ℕ) :
    slotVal x (readSlot n) = coefficient x n := by
  unfold readSlot coefficient
  split_ifs <;> simp_all [slotVal]

private theorem sum_pairIdx (f : Fin 28 → K) (i j : Fin 8) :
    (∑ s, if lo s = i ∧ hi s = j then f s else 0) =
      if i < j then f (pairIdx i j) else 0 := by
  have h : ∀ (s : Fin 28) (i j : Fin 8),
      (lo s = i ∧ hi s = j) ↔ i < j ∧ s = pairIdx i j := by decide +kernel
  simp only [h, ite_and]
  split <;> simp

private def alt (i j : Fin 8) (s : Fin 28) : K :=
  (if lo s = i ∧ hi s = j then 1 else 0) - (if lo s = j ∧ hi s = i then 1 else 0)

private theorem alt_sum (x : Fin 70 → K) (i j : Fin 8) (q : Fin 28) :
    (∑ s, alt i j s * wedgeMatrix48 x s q) = slotVal x (pairSlot i j q) := by
  simp only [alt, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, sum_pairIdx,
    wedgeMatrix48_eq_bridgeWedge, bridgeWedge, Matrix.of_apply, pairSlot]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,h.not_gt,slot_read]
  · simp [slotVal]
  · simp [h,h.not_gt,slot_neg,slot_read]

private theorem pair_single (a b : Fin 8) (s p : Fin 28) :
    dPair (single a b (1 : K)) s p =
    if b = lo p then alt a (hi p) s else if b = hi p then alt (lo p) a s else 0 := by
  have hlt : ∀ p : Fin 28, lo p < hi p := by decide +kernel
  have hn := (hlt p).ne
  simp only [dPair, Matrix.of_apply, Matrix.single_apply, Matrix.one_apply, alt]
  by_cases h : b = lo p
  · subst b
    simp [hn, eq_comm (a := a), and_comm, ite_and, mul_ite]
    split_ifs <;> rfl
  · by_cases h' : b = hi p
    · subst b
      simp [hn.symm, eq_comm (a := a), and_comm, ite_and, mul_ite]
      split_ifs <;> rfl
    · simp [h,h']

private theorem half_entry (x : Fin 70 → K) (a b : Fin 8) (p q : Fin 28) :
    ((dPair (single a b (1 : K)))ᵀ * wedgeMatrix48 x) p q = slotVal x (halfSlot a b p q) := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, pair_single, halfSlot]
  split_ifs <;> simp [alt_sum, slotVal]

private theorem single_entry (x : Fin 70 → K) (a b : Fin 8) (r : Fin 70) :
    infinitesimal (single a b (1 : K)) x r = slotVal x (bothSlot a b r) := by
  let p := bridgeSlot r.rev 0
  let q := bridgeSlot r.rev 5
  have hr : (wedgeMatrix48 x * dPair (single a b (1 : K))) p q =
      slotVal x (halfSlot a b q p) := by
    rw [← half_entry]
    change _ = ((dPair _ )ᵀ * wedgeMatrix48 x)ᵀ p q
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, wedge_symmK]
  rw [infinitesimal, Matrix.add_apply, half_entry, hr]
  simp only [bothSlot, epsilon]
  split <;> simp [slot_neg, slot_or x _ _ (half_disjoint a b r), p, q]

private theorem infinitesimal_sub (A B : Mat8 K) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (A-B) x r = infinitesimal A x r - infinitesimal B x r := by
  have he : dPair (A-B) = dPair A - dPair B := by
    ext; simp only [dPair, Matrix.of_apply, Matrix.sub_apply]; ring
  simp only [infinitesimal, he, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_apply, Matrix.sub_apply]
  ring

private theorem infinitesimal_basis (a b : Fin 8) (x : Fin 70 → K) (r : Fin 70) :
    infinitesimal (-basisDir K a b) x r = slotVal x (readSlot (actionCode (index8 (b,a)) r)) := by
  rw [← action_slots, basisDir]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl, neg_sub, infinitesimal_sub, single_entry, single_entry]
    simp only [actSlot, ite_true]
    rcases diag_disjoint a r with h | h | h
    · rw [h, ite_eq_left rfl, sub_self]; rfl
    · split
      · rename_i he
        rw [he, sub_self]; rfl
      · rw [h, slot_or _ _ _ (Or.inl rfl), slot_neg, sub_eq_add_neg]
    · rw [h]
      split
      · rename_i he
        rw [he]; simp [slotVal]
      · simp [negSlot, slotVal]
  · have hz : dPair (0 : Mat8 K) = 0 := by ext; simp [dPair]
    rw [ite_eq_right h, ← zero_sub, infinitesimal_sub, single_entry]
    simp [actSlot, h, slot_neg, infinitesimal, hz]

end Slots

private theorem code_matrix (xs : List (Fin 70)) (c : Fin 64 → Fin 70 → ℕ)
    (h : ∀ (g : Fin 64) (q : Fin 70), actionCode g q = c g q) :
    (Matrix.of fun r g => columnEntry (decodeAction xs (c g)) r) =
      (Matrix.of fun r (g : Fin 64) => columnEntry (decodeAction xs (fun q => actionCode g q)) r) := by
  rw [show c = fun (g : Fin 64) (q : Fin 70) => actionCode g q from
    funext fun g => funext fun q => (h g q).symm]

private def tableSlot (a b : Fin 8) (q : Fin 70) := readSlot (actionCode (index8 (a,b)) q)

private theorem table_inverse : ∀ (a b : Fin 8) (q : Fin 70),
    (match tableSlot a b q with
    | none => true
    | some (r,s) => decide (tableSlot b a r = some (q,s))) = true := by decide +kernel

private theorem table_iff (a b : Fin 8) (q r : Fin 70) (s : Bool) :
    tableSlot a b q = some (r,s) ↔ tableSlot b a r = some (q,s) := by
  constructor
  · intro h
    have he := table_inverse a b q
    rw [h] at he
    exact of_decide_eq_true he
  · intro h
    have he := table_inverse b a r
    rw [h] at he
    exact of_decide_eq_true he

private theorem table_decode : ∀ (a b : Fin 8) (q : Fin 70),
    let n := actionCode (index8 (a,b)) q
    tableSlot a b q =
      (if 0 < n && n < 128 then some (Fin.ofNat 70 (n-1), false)
       else if 128 < n then some (Fin.ofNat 70 (n-129), true) else none) := by decide +kernel

private def weight (c : Slot) (r : Fin 70) : ℤ :=
  (if c = some (r,false) then 1 else 0) - (if c = some (r,true) then 1 else 0)

private theorem decode_cons (a b : Fin 8) (q r : Fin 70) (xs : List (Fin 70)) :
    let f := fun j : Fin 70 => actionCode (index8 (a,b)) j
    columnEntry (decodeAction (q::xs) f) r =
      weight (tableSlot a b q) r + columnEntry (decodeAction xs f) r := by
  intro f
  let n := f q
  have he := table_decode a b q
  change tableSlot a b q =
    (if 0 < n && n < 128 then some (Fin.ofNat 70 (n-1), false)
     else if 128 < n then some (Fin.ofNat 70 (n-129), true) else none) at he
  simp only [columnEntry, decodeAction, List.map_cons, List.filter_cons, weight, he]
  by_cases hp : (0 < n && n < 128) = true
  · have hn : ¬ 128 < n := by simp at hp; omega
    simp [show f q = n from rfl, hp, hn, Certificates.multiplicity]
    ring
  · by_cases hn : 128 < n <;> simp [show f q = n from rfl, hp, hn, Certificates.multiplicity]
    ring

private theorem decode_list {K : Type} [Field K] (a b : Fin 8) (xs : List (Fin 70)) (r : Fin 70) :
    slotVal (fun q => (Certificates.multiplicity q xs : K)) (tableSlot b a r) =
      (columnEntry (decodeAction xs (fun q => actionCode (index8 (a,b)) q)) r : K) := by
  induction xs with
  | nil =>
    cases h : tableSlot b a r with
    | none => simp [slotVal, columnEntry, decodeAction, Certificates.multiplicity]
    | some p => simp [slotVal, columnEntry, decodeAction, Certificates.multiplicity]
  | cons q xs ih =>
    rw [decode_cons a b q r xs, Int.cast_add, ← ih]
    simp only [weight, table_iff a b q r]
    rcases h : tableSlot b a r with _ | ⟨j,s⟩
    · simp [slotVal]
    · cases s <;> simp [slotVal, Certificates.multiplicity, eq_comm (a := j), add_comm]

/-- Check the two halves separately to keep the reduction of the subset table small. -/
private theorem check_columns (P : Fin 64 → Prop)
    (l : ∀ j : Fin 32, P (Fin.castAdd 32 j)) (r : ∀ j : Fin 32, P (Fin.natAdd 32 j)) :
    ∀ j : Fin 64, P j := @Fin.addCases 32 32 P l r

private theorem matrix_column (K : Type) [Field K] (i : Fin 94) (a b : Fin 8) :
    infinitesimal (-basisDir K a b) (rep K i) =
      ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → K)).col (index8 (a,b)) := by
  funext r
  rw [infinitesimal_basis]
  unfold z412Sl8ActionMatrix
  rw [code_matrix]
  · exact decode_list a b _ r
  · apply check_columns <;> decide +kernel

/-! ## The change of tangent coordinates -/

section Tangent

variable {K : Type} [Field K]

private def lastIndex : Fin 64 := index8 (7,7)
private def dir (K : Type) [Field K] (s : Fin 64) :=
  basisDir K (index8.symm s).1 (index8.symm s).2

private theorem dir_trace (K : Type) [Field K] (s : Fin 64) : (dir K s).trace = 0 := by
  unfold dir basisDir
  split
  · rename_i h
    rw [h, trace_sub, trace_single_eq_same, trace_single_eq_same, sub_self]
  · exact trace_single_eq_of_ne _ _ _ (by assumption)

private theorem dir_last (K : Type) [Field K] : dir K lastIndex = 0 := by
  simp [dir,lastIndex,basisDir]

private theorem dir_entry (K : Type) [Field K] (s j : Fin 64) (hj : j ≠ lastIndex) :
    vec (dir K s) j = if s = j then 1 else 0 := by
  have he : ∀ u v : Fin 64, ((index8.symm u).1 = (index8.symm v).1 ∧
      (index8.symm u).2 = (index8.symm v).2) ↔ u = v :=
    fun u v => Prod.ext_iff.symm.trans index8.symm.injective.eq_iff
  have hn : ¬(7 = (index8.symm j).1 ∧ 7 = (index8.symm j).2) := by
    intro h
    apply hj
    apply index8.symm.injective
    rw [lastIndex, Equiv.symm_apply_apply]
    exact Prod.ext h.1.symm h.2.symm
  unfold vec dir basisDir
  split <;> simp only [Matrix.sub_apply, Matrix.single_apply, he, ite_eq_right hn, sub_zero]

private def tangentDir (T : Mat8 K) (s : Fin 64) : Mat8 K :=
  if s = lastIndex then single 7 7 1 * T else T * dir K s

private def tangent (T : Mat8 K) : Matrix (Fin 64) (Fin 64) K :=
  .of fun t s => vec (tangentDir T s) t

private theorem tangent_unit (T : Mat8 K) (ht : T.det ≠ 0) : IsUnit (tangent T) := by
  have hu := isUnit_iff_ne_zero.mpr ht
  have htrace (s : Fin 64) :
      (T⁻¹ * tangentDir T s).trace = if s = lastIndex then 1 else 0 := by
    unfold tangentDir
    split
    · rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv T hu,
        Matrix.one_mul, trace_single_eq_same]
    · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hu, Matrix.one_mul, dir_trace]
  rw [← linearIndependent_col_iff_isUnit, Fintype.linearIndependent_iff]
  intro v hv
  have hs : ∑ s, v s • tangentDir T s = 0 := by
    ext a b
    have he := congrFun hv (index8 (a,b))
    simpa [tangent, vec, Matrix.col, Function.swap, Finset.sum_apply, Matrix.sum_apply] using he
  have hz : ∑ s, v s • (T⁻¹ * tangentDir T s) = 0 := by
    rw [← Matrix.mul_zero T⁻¹, ← hs, Matrix.mul_sum]
    simp only [Matrix.mul_smul]
  have hl : v lastIndex = 0 := by
    have he := congrArg Matrix.trace hz
    simpa [trace_sum, trace_smul, htrace, smul_ite] using he
  have he (s : Fin 64) : v s • (T⁻¹ * tangentDir T s) = v s • dir K s := by
    unfold tangentDir
    split
    · subst s
      rw [hl, zero_smul, zero_smul]
    · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hu, Matrix.one_mul]
  simp_rw [he] at hz
  intro j
  by_cases hj : j = lastIndex
  · exact hj.symm ▸ hl
  have h := congrArg (fun M : Mat8 K => vec M j) hz
  have hentry (s : Fin 64) : dir K s (index8.symm j).1 (index8.symm j).2 =
      if s = j then 1 else 0 := dir_entry K s j hj
  simpa [vec, Matrix.sum_apply, hentry, smul_ite] using h

private theorem chart_direction {F : Type} [Field F] [Algebra F K] (D : Derivation F K K)
    (T : Mat8 K) (ht : T.det ≠ 0) (s : Fin 64) (hd : T.map D = tangentDir T s) :
    (chart T).map D = chart T * dir K s := by
  unfold tangentDir at hd
  by_cases hs : s = lastIndex
  · subst s
    rw [ite_eq_left rfl] at hd
    have he := det_vertical D T _ hd
    rw [trace_single_eq_same, one_mul] at he
    rw [dir_last, Matrix.mul_zero]
    ext a b
    have ha := congrFun (congrFun hd a) b
    rw [Matrix.map_apply] at ha
    rw [Matrix.map_apply, chart, scaleLast, diagonal_mul]
    by_cases h : a = 7
    · subst a
      rw [single_mul_apply_same, one_mul] at ha
      rw [ite_eq_left rfl, D.leibniz, ha, D.leibniz_inv, he, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, Matrix.zero_apply]
      field_simp
      ring
    · rw [single_mul_apply_of_ne _ _ _ _ _ h] at ha
      rw [ite_eq_right h, one_mul, ha, Matrix.zero_apply]
  · rw [ite_eq_right hs] at hd
    have he := det_direction D T _ hd
    rw [dir_trace, mul_zero] at he
    rw [chart, Matrix.mul_assoc]
    ext a b
    have ha := congrFun (congrFun hd a) b
    rw [Matrix.map_apply] at ha
    rw [Matrix.map_apply, scaleLast, diagonal_mul, diagonal_mul, D.leibniz, ha]
    split <;> simp [D.leibniz_inv, he]

private def pullLin (g : Mat8 K) : (Fin 70 → K) →ₗ[K] (Fin 70 → K) where
  toFun := pull4 g
  map_add' x y := by
    have he : wedgeMatrix48 (x+y) = wedgeMatrix48 x + wedgeMatrix48 y := (wedgeLinK K).map_add _ _
    funext q
    simp only [pull4, he, Matrix.add_mul, Matrix.add_apply, mul_add, Pi.add_apply]
  map_smul' a x := by
    have he : wedgeMatrix48 (a • x) = a • wedgeMatrix48 x := (wedgeLinK K).map_smul _ _
    funext q
    simp only [pull4, he, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem pull_unit [CharZero K] (g : Mat8 K) (hg : g.det = 1) :
    IsUnit (pullLin g⁻¹).toMatrix' := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y h
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  have he (z : Fin 70 → K) : pull4 g (pullLin g⁻¹ z) = z := by
    change pull4 g (pull4 g⁻¹ z) = _
    rw [← pull4_mul (twoUnit K), Matrix.nonsing_inv_mul _ (hg ▸ isUnit_one)]
    apply wedge_injective K
    rw [wedge_pull4K (twoUnit K), wedge2_oneK, transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact (he x).symm.trans ((congrArg (pull4 g) h).trans (he y))

private theorem dir_column (K : Type) [Field K] (i : Fin 94) (s : Fin 64) :
    infinitesimal (-dir K s) (rep K i) =
      ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → K)).col s := by
  obtain ⟨⟨a,b⟩,rfl⟩ := index8.surjective s
  rw [dir, Equiv.symm_apply_apply]
  exact matrix_column K i a b

private theorem factor_jacobian [CharZero K] [Algebra ℂ K] (z : Fin 64 → K)
    (D : Fin 64 → Derivation ℂ K K)
    (hd : ∀ s t, D s (z t) = if s = t then 1 else 0)
    (ht : (mat z).det ≠ 0) (i : Fin 94) :
    jacobian D (orbitMap i (mat z)) * tangent (mat z) =
      (pullLin (chart (mat z))⁻¹).toMatrix' * (z412Sl8ActionMatrix i).map (Int.cast : ℤ → K) := by
  let T := mat z
  ext r s
  let v := (tangent T).col s
  let d := along D v
  have hv : T.map d = tangentDir T s := by
    ext a b
    change along D v (z (index8 (a,b))) = _
    simp [along_apply, hd, v, tangent, Matrix.col, Function.swap, vec]
  have h := action_derivative d (chart T) (dir K s) (chart_det T ht)
    (chart_direction d T ht s hv) i
  rw [dir_column] at h
  have ha : (jacobian D (orbitMap i T) * tangent T) r s = d (orbitMap i T r) := by
    rw [Matrix.mul_apply, show d = along D v from rfl, along_apply]
    rfl
  rw [ha]
  change (d ∘ pull4 (chart T)⁻¹ (rep K i)) r =
    ((pullLin (chart T)⁻¹).toMatrix' *ᵥ ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → K)).col s) r
  rw [h, LinearMap.toMatrix'_mulVec]
  rfl

end Tangent

theorem sl8Orbit_krullDim (i : Fin 94) :
    krullDim 70 (sl8Orbit i) =
      ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).rank := by
  let K := FractionRing Base
  let e := Algebra.algHom ℂ Base K
  let z : Fin 64 → K := fun t => e (X t)
  obtain ⟨D,hd⟩ := exists_coordinate_derivations (F := ℂ) (K := K) (σ := Fin 64)
  have hi : Function.Injective e := IsFractionRing.injective Base K
  have ht : (mat z).det ≠ 0 := by
    have he : (mat z).det = e discr := (e.map_det generic).symm
    exact he.trans_ne ((map_ne_zero_iff e hi).mpr discr_ne)
  have hdim : krullDim 70 (sl8Orbit i) = (jacobian D (orbitMap i (mat z))).rank := by
    apply Nat.cast_injective (R := Cardinal.{0})
    rw [rational_jacobian_rank D hd]
    exact dim_of_ker _ _ (orbit_ker e hi i)
  have he : ((z412Sl8ActionMatrix i).map (Int.cast : ℤ → ℂ)).map (algebraMap ℂ K) =
      (z412Sl8ActionMatrix i).map (Int.cast : ℤ → K) := by ext a b; simp
  rw [hdim, ← rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (tangent_unit _ ht)),
    factor_jacobian z D hd ht i, rank_mul_eq_right_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp (pull_unit _ (chart_det _ ht))), ← he, rank_map_field]

end
end W4_CoupledCluster.CCZ412OrbitDimension
