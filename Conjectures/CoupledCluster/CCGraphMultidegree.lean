import Conjectures.CoupledCluster.CCRegularHilbert

/-! # The CCD graph, its Hilbert polynomial and the linear projection correspondence

The two sets of graph coordinates have independent degrees. Their images in
`S[s,t]` have separate markers `s` and `t`. The coefficient of `s^a t^b` ranges
over the degree `a + 2*b` part of a power of the base ideal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

open scoped BigOperators Pointwise
open MvPolynomial W4_CoupledCluster.CCResolventDegree
open W4_CoupledCluster.CCGlobalCIAndExcess W4_CoupledCluster.CCRegularHilbert

namespace W4_CoupledCluster.CCGraphMultidegree

noncomputable section

section Graph

variable {K : Type*} [Field K] {m r : ℕ}

local notation "S" => MvPolynomial (Fin (m + 1)) K
local notation "T" => MvPolynomial (Fin (m + 1) ⊕ Fin 2) K

variable (q : Fin r → MvPolynomial (Fin (m+1)) K)

/-- Quadratic coordinates of the rational map, including the square of the fresh variable. -/
def graphPhi : Fin (m + 1 + r) → S :=
  Fin.addCases (motive := fun _ => MvPolynomial (Fin (m+1)) K) (fun j => X 0 * X j) q

@[simp] theorem graphPhi_left (j : Fin (m + 1)) :
    graphPhi q (Fin.castAdd r j) = X 0 * X j := by simp [graphPhi]

@[simp] theorem graphPhi_right (i : Fin r) :
    graphPhi q (Fin.natAdd (m + 1) i) = q i := by simp [graphPhi]

theorem graphPhi_homogeneous (hq : ∀ i, (q i).IsHomogeneous 2) (k : Fin (m + 1 + r)) :
    (graphPhi q k).IsHomogeneous 2 := by
  cases k using Fin.addCases with
  | left j =>
    rw [graphPhi_left]
    exact (isHomogeneous_X K 0).mul (isHomogeneous_X K j)
  | right i => rw [graphPhi_right]; exact hq i

def graphIdeal : Ideal S := Ideal.span (Set.range (graphPhi q))

theorem graphIdeal_le : graphIdeal q ≤ linearQuadraticIdeal q := by
  apply Ideal.span_le.mpr
  rintro _ ⟨k, rfl⟩
  cases k using Fin.addCases with
  | left j =>
    rw [graphPhi_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.mem_cons_self ..))
  | right i =>
    rw [graphPhi_right]
    exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- The coefficient space before adjoining the two markers. -/
private def graphCoefficients (a b : ℕ) : Submodule K S :=
  homogeneousSubmodule _ K a * (Submodule.span K (Set.range (graphPhi q))) ^ b

private theorem graphCoefficients_le (hq : ∀ i, (q i).IsHomogeneous 2) (a b : ℕ) :
    graphCoefficients q a b ≤ homogeneousSubmodule _ K (a + 2*b) ⊓
      ((graphIdeal q ^ b).restrictScalars K) := by
  let B := Submodule.span K (Set.range (graphPhi q))
  have hB : B ≤ homogeneousSubmodule _ K 2 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact graphPhi_homogeneous q hq i
  have hJ : B ≤ (graphIdeal q).restrictScalars K :=
    Submodule.span_le.mpr fun _ h => Ideal.subset_span h
  have hp : B ^ b ≤ (graphIdeal q ^ b).restrictScalars K := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun _ hx _ hy => Ideal.mul_mem_mul (ih hx) (hJ hy)
  apply le_inf
  · have hd : B ^ b ≤ homogeneousSubmodule _ K (2*b) := by
      rw [← homogeneousSubmodule_one_pow, pow_mul, homogeneousSubmodule_one_pow]
      exact pow_le_pow_left' hB b
    exact (mul_le_mul_right hd _).trans (homogeneousSubmodule_mul _ _)
  · exact Submodule.mul_le.mpr fun x _ _ hy => Ideal.mul_mem_left _ x (hp hy)

private theorem graphCoefficients_mul_X_zero (a b : ℕ) {p : S}
    (hp : p ∈ graphCoefficients q (a + 1) b) :
    p * X 0 ∈ graphCoefficients q a (b + 1) := by
  let B := Submodule.span K (Set.range (graphPhi q))
  have pair : homogeneousSubmodule (Fin (m + 1)) K 1 * Submodule.span K {X 0} ≤ B := by
    rw [homogeneousSubmodule_one_eq_span_X, mul_comm, Submodule.span_mul_span,
      Set.singleton_mul, ← Set.range_comp]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨_, graphPhi_left q j⟩
  have h : graphCoefficients q (a+1) b * Submodule.span K {X 0} ≤
      graphCoefficients q a (b+1) := by
    unfold graphCoefficients
    rw [← homogeneousSubmodule_one_pow K (a+1), pow_succ,
      homogeneousSubmodule_one_pow, pow_succ, mul_right_comm _ _ (B ^ b),
      mul_assoc, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right pair _) _
  exact h (Submodule.mul_mem_mul hp (Submodule.subset_span (Set.mem_singleton _)))

/-- Project a general element of the mixed ideal power onto the required degree.
Each occurrence of the linear generator uses one additional source variable. -/
private theorem component_mem_graphCoefficients (hq : ∀ i, (q i).IsHomogeneous 2)
    (a b : ℕ) {p : S} (hp : p ∈ linearQuadraticIdeal q ^ b) :
    homogeneousComponent (a + 2*b) p ∈ graphCoefficients q a b := by
  induction b generalizing a p with
  | zero =>
    simp only [graphCoefficients, pow_zero, mul_one, Nat.mul_zero, Nat.add_zero]
    exact homogeneousComponent_isHomogeneous _ _
  | succ b ih =>
    let f : Fin (r+1) → S := Fin.cons (X 0) q
    have hf : linearQuadraticIdeal q = Ideal.span (Set.range f) := by
      have e : List.ofFn f = X 0 :: List.ofFn q := by simp [f, List.ofFn_succ]
      rw [linearQuadraticIdeal, ← e, Ideal.ofList]
      congr 1
      ext x
      exact List.mem_ofFn
    rw [pow_succ, hf] at hp
    obtain ⟨c, hc, rfl⟩ :=
      (Submodule.mem_ideal_smul_span_iff_exists_sum (Ideal.span (Set.range f) ^ b) f p).mp hp
    rw [← hf] at hc
    rw [Finsupp.sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [smul_eq_mul]
    cases i using Fin.cases with
    | zero =>
      rw [show f 0 = X 0 from rfl, show a + 2*(b+1) = a+1 + 2*b + 1 by omega,
        homogeneousComponent_mul_homogeneous (isHomogeneous_X K 0)]
      exact graphCoefficients_mul_X_zero q _ _ (ih (a+1) (hc 0))
    | succ i =>
      rw [show f i.succ = q i by simp [f], show a + 2*(b+1) = a + 2*b + 2 by omega,
        homogeneousComponent_mul_homogeneous (hq i), graphCoefficients, pow_succ,
        ← mul_assoc]
      exact Submodule.mul_mem_mul (ih a (hc i.succ))
        (Submodule.subset_span ⟨_, graphPhi_right q i⟩)

/-- The two powers agree in every graph bidegree, including both axes. -/
theorem graphIdeal_power_piece (hq : ∀ i, (q i).IsHomogeneous 2) (a b : ℕ) :
    idealPiece (graphIdeal q ^ b) (a + 2*b) =
      idealPiece (linearQuadraticIdeal q ^ b) (a + 2*b) := by
  apply le_antisymm
  · exact fun _ hp => pow_le_pow_left' (graphIdeal_le q) b hp
  · intro p hp
    have hc := component_mem_graphCoefficients q hq a b (p := p.val) hp
    rw [homogeneousComponent_eq_self p.property] at hc
    exact (graphCoefficients_le q hq a b hc).2

local notation "U" => MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1 + r)) K

/-- Send the source and target coordinates to `s*x_j` and `t*Φ_k`, respectively. -/
def graphHom : U →ₐ[K] T :=
  aeval (Sum.elim (fun j => X (Sum.inr 0) * X (Sum.inl j))
    (fun k => X (Sum.inr 1) * rename Sum.inl (graphPhi q k)))

@[simp] theorem graphHom_inl (j : Fin (m+1)) :
    graphHom q (X (Sum.inl j)) = X (Sum.inr 0) * X (Sum.inl j) := by
  simp [graphHom]

@[simp] theorem graphHom_inr (k : Fin (m+1+r)) :
    graphHom q (X (Sum.inr k)) = X (Sum.inr 1) * rename Sum.inl (graphPhi q k) := by
  simp [graphHom]

/-- The graph coordinate ring as a subalgebra of the polynomial ring with markers. -/
def graphRing : Subalgebra K T := (graphHom q).range

/-- Products with exactly `a` source factors and `b` target factors span the
bihomogeneous piece in the presentation polynomial ring. -/
def sourceBidegree (K : Type*) [Field K] (m r a b : ℕ) :
    Submodule K (MvPolynomial (Fin (m+1) ⊕ Fin (m+1+r)) K) :=
  Submodule.span K (Set.range fun j => X (Sum.inl j)) ^ a *
    Submodule.span K (Set.range fun k => X (Sum.inr k)) ^ b

/-- The image of the bihomogeneous piece, retaining both markers. -/
def graphBidegreePiece (a b : ℕ) : Submodule K T :=
  (sourceBidegree K m r a b).map (graphHom q).toLinearMap

def graphTag (K : Type*) [Field K] (m a b : ℕ) :
    MvPolynomial (Fin (m+1)) K →ₗ[K] MvPolynomial (Fin (m+1) ⊕ Fin 2) K :=
  (LinearMap.mul K _ (X (Sum.inr 0) ^ a * X (Sum.inr 1) ^ b)).comp (rename Sum.inl).toLinearMap

private theorem graphBidegreePiece_map (a b : ℕ) :
    graphBidegreePiece q a b = (graphCoefficients q a b).map (graphTag K m a b) := by
  let ρ : S →ₐ[K] T := rename Sum.inl
  have h₁ : (Submodule.span K (Set.range fun j => (X (Sum.inl j) : U))).map
      (graphHom q).toLinearMap =
      Submodule.span K {X (Sum.inr 0)} * (homogeneousSubmodule _ K 1).map ρ.toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, Submodule.map_span,
      Submodule.span_mul_span, Set.singleton_mul]
    simp only [← Set.range_comp, Function.comp_def, AlgHom.toLinearMap_apply, graphHom_inl,
      ρ, rename_X]
  have h₂ : (Submodule.span K (Set.range fun k => (X (Sum.inr k) : U))).map
      (graphHom q).toLinearMap =
      Submodule.span K {X (Sum.inr 1)} *
        (Submodule.span K (Set.range (graphPhi q))).map ρ.toLinearMap := by
    rw [Submodule.map_span, Submodule.map_span, Submodule.span_mul_span, Set.singleton_mul]
    simp only [← Set.range_comp, Function.comp_def, AlgHom.toLinearMap_apply, graphHom_inr, ρ]
  rw [graphBidegreePiece, sourceBidegree, Submodule.map_mul, Submodule.map_pow,
    Submodule.map_pow, h₁, h₂, mul_pow, mul_pow, mul_mul_mul_comm,
    Submodule.span_pow, Submodule.span_pow, Set.singleton_pow, Set.singleton_pow,
    Submodule.span_mul_span, Set.singleton_mul_singleton, ← Submodule.map_pow,
    ← Submodule.map_pow, ← Submodule.map_mul, homogeneousSubmodule_one_pow]
  ext z
  rw [Submodule.mem_span_singleton_mul]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩

private theorem graphTag_injective (a b : ℕ) :
    Function.Injective (graphTag K m a b) := by
  intro x y h
  have hn : (X (Sum.inr 0) ^ a * X (Sum.inr 1) ^ b : T) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))
  exact rename_injective (Sum.inl : Fin (m+1) → Fin (m+1) ⊕ Fin 2) Sum.inl_injective
    (mul_left_cancel₀ hn h)

/-- Removing the markers identifies the image piece with the actual ideal-power piece. -/
def graphBidegreeEquiv (hq : ∀ i, (q i).IsHomogeneous 2) (a b : ℕ) :
    graphBidegreePiece q a b ≃ₗ[K] idealPiece (graphIdeal q ^ b) (a + 2*b) := by
  let H := homogeneousSubmodule (Fin (m+1)) K (a + 2*b)
  let P := idealPiece (graphIdeal q ^ b) (a + 2*b)
  have he : graphCoefficients q a b = P.map H.subtype := by
    rw [show P = ((graphIdeal q ^ b).restrictScalars K).comap H.subtype from rfl,
      Submodule.map_comap_subtype]
    refine le_antisymm (graphCoefficients_le q hq a b) ?_
    intro p hp
    have hc := component_mem_graphCoefficients q hq a b (p := p)
      (pow_le_pow_left' (graphIdeal_le q) b hp.2)
    rwa [homogeneousComponent_eq_self hp.1] at hc
  exact (LinearEquiv.ofEq _ _ (graphBidegreePiece_map q a b)).trans <|
    (Submodule.equivMapOfInjective _ (graphTag_injective a b) _).symm.trans <|
    (LinearEquiv.ofEq _ _ he).trans <|
    (Submodule.equivMapOfInjective _ H.subtype_injective P).symm

/-- Regard `K[x,s,t]` as `K[x][s,t]` to read off the two marker degrees. -/
private def separateMarkers : T ≃ₐ[K] MvPolynomial (Fin 2) S :=
  (renameEquiv K (Equiv.sumComm _ _)).trans (sumAlgEquiv K _ _)

/-- The exponent vector for the two indicated powers. -/
def markerExponent (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem separateMarkers_tag (a b : ℕ) (p : S) :
    separateMarkers (graphTag K m a b p) = monomial (markerExponent a b) p := by
  have hr : separateMarkers (K := K) (m := m) (rename Sum.inl p) = C p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [separateMarkers]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, map_mul]
      simp [separateMarkers]
  simp only [graphTag, LinearMap.comp_apply, LinearMap.mul_apply_apply, AlgHom.toLinearMap_apply]
  rw [map_mul, hr, mul_comm, map_mul, map_pow, map_pow]
  simp [separateMarkers, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    markerExponent]

private theorem graphRing_coeff (a b : ℕ) (z : T) (hz : z ∈ graphRing q) :
    (separateMarkers z).coeff (markerExponent a b) ∈ graphCoefficients q a b := by
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range (graphHom q)).mp hz
  clear hz
  suffices h : ∀ i j (g : U), g ∈ sourceBidegree K m r i j →
      (separateMarkers (graphHom q (f * g))).coeff (markerExponent a b) ∈
        graphCoefficients q a b by
    simpa only [mul_one] using h 0 0 1 (by
      simp only [sourceBidegree, pow_zero, mul_one, Submodule.mem_one]
      exact ⟨1, map_one _⟩)
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro i j g hg
    have h : graphHom q (C c * g) ∈ graphBidegreePiece q i j :=
      ⟨_, by rw [C_mul']; exact Submodule.smul_mem _ c hg, rfl⟩
    rw [graphBidegreePiece_map] at h
    obtain ⟨p, hp, he⟩ := h
    rw [← he, separateMarkers_tag, coeff_monomial]
    split_ifs with heq
    · have hi : i = a := by simpa [markerExponent] using DFunLike.congr_fun heq 0
      have hj : j = b := by simpa [markerExponent] using DFunLike.congr_fun heq 1
      exact hi ▸ hj ▸ hp
    · exact Submodule.zero_mem _
  | add f g hf hg =>
    intro i j p hp
    rw [add_mul, map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hf i j p hp) (hg i j p hp)
  | mul_X f k hf =>
    intro i j p hp
    rw [mul_assoc]
    cases k with
    | inl k =>
      apply hf (i+1) j
      rw [sourceBidegree, pow_succ', mul_assoc]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨k, rfl⟩) hp
    | inr k =>
      apply hf i (j+1)
      rw [sourceBidegree, pow_succ', mul_left_comm]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨k, rfl⟩) hp

/-- Intersection with the ambient marker bidegree recovers precisely the image
of the corresponding source piece, even if the presentation has relations. -/
theorem graphBidegreePiece_eq_inf (a b : ℕ) :
    graphBidegreePiece q a b =
      (graphRing q).toSubmodule ⊓ LinearMap.range (graphTag K m a b) := by
  apply le_antisymm
  · apply le_inf
    · rintro _ ⟨p, _, rfl⟩
      exact ⟨p, rfl⟩
    · rw [graphBidegreePiece_map]
      exact LinearMap.map_le_range
  · rintro _ ⟨hz, p, rfl⟩
    have h := graphRing_coeff q a b _ hz
    rw [separateMarkers_tag, coeff_monomial, ite_eq_left rfl] at h
    rw [graphBidegreePiece_map]
    exact ⟨p, h, rfl⟩

variable (hq : ∀ i, (q i).IsHomogeneous 2)
  (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m+1)) K) (X 0 :: List.ofFn q))

include hq hreg in
theorem graphBidegreePiece_finrank (a b : ℕ) :
    Module.finrank K (graphBidegreePiece q a b) =
      (a + 2*b + m).choose m -
        mixedShiftSum (hilbertFunction (linearQuadraticIdeal q)) r b (a + 2*b) := by
  rw [(graphBidegreeEquiv q hq a b).finrank_eq, graphIdeal_power_piece q hq]
  exact linearQuadraticIdeal_power_finrank q hq hreg a b

include hq hreg in
theorem graphBidegreePiece_polynomial (a b : ℕ) (hm : 1 ≤ m) (hr : r ≤ m) (ha : r ≤ a) :
    (Module.finrank K (graphBidegreePiece q a b) : ℚ) =
      eval ![(a : ℚ), (b : ℚ)] (graphHilbertPolynomial m r) := by
  rw [(graphBidegreeEquiv q hq a b).finrank_eq, graphIdeal_power_piece q hq]
  exact linearQuadraticIdeal_power_polynomial q hq hreg a b hm hr ha

end Graph

section Multidegrees

/-- The factorial-normalized leading coefficient of the graph Hilbert polynomial. -/
def graphMultidegree (m r k : ℕ) : ℚ :=
  ((m-k).factorial : ℚ) * k.factorial *
    (graphHilbertPolynomial m r).coeff (graphExponent m k)

theorem graphMultidegree_eq (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ m) :
    graphMultidegree m r k = 2 ^ min k r := by
  rw [graphMultidegree, graphHilbertPolynomial_coeff m r k hr hk]
  have hm : ((m-k).factorial : ℚ) ≠ 0 := by positivity
  have hk' : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem graphMultidegree_eq_fultonDelta (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ m) :
    graphMultidegree m r k = (fultonDelta (completeIntersectionSegre r) k : ℚ) := by
  rw [graphMultidegree_eq m r k hr hk, fultonDelta_complete_intersection]
  norm_num

theorem graphMultidegree_sum_eq_fultonDelta (m r : ℕ) (hr : r ≤ m) :
    ∑ k ∈ Finset.range (m+1), graphMultidegree m r k =
      ((∑ k ∈ Finset.range (m+1), fultonDelta (completeIntersectionSegre r) k : ℤ) : ℚ) := by
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun k hk =>
    graphMultidegree_eq_fultonDelta m r k hr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem fultonDelta_sum_nat (m r : ℕ) (hr : r ≤ m) :
    ∑ k ∈ Finset.range (m+1), fultonDelta (completeIntersectionSegre r) k =
      (((m-r+2) * 2^r - 1 : ℕ) : ℤ) := by
  rw [fultonDelta_complete_intersection_sum r m hr, Nat.cast_sub (by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)), Nat.cast_mul, Nat.cast_pow]
  norm_num

theorem graphMultidegree_sum (m r : ℕ) (hr : r ≤ m) :
    ∑ k ∈ Finset.range (m+1), graphMultidegree m r k =
      (((m-r+2) * 2^r - 1 : ℕ) : ℚ) := by
  rw [graphMultidegree_sum_eq_fultonDelta m r hr, fultonDelta_sum_nat m r hr,
    Int.cast_natCast]

end Multidegrees

section Incidence

def productRelations (m r : ℕ) : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {X 0 ^ (m+1), X 1 ^ (m+r+1)}

/-- Integral Chow ring presentation for `ℙ^m × ℙ^(m+r)`. -/
abbrev ProductCohomology (m r : ℕ) :=
  MvPolynomial (Fin 2) ℤ ⧸ productRelations m r

def h₁ (m r : ℕ) : ProductCohomology m r :=
  Ideal.Quotient.mk (productRelations m r) (X 0)

def h₂ (m r : ℕ) : ProductCohomology m r :=
  Ideal.Quotient.mk (productRelations m r) (X 1)

theorem h1_relation (m r : ℕ) : h₁ m r ^ (m+1) = 0 := by
  rw [h₁, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem h2_relation (m r : ℕ) : h₂ m r ^ (m+r+1) = 0 := by
  rw [h₂, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The coefficient of the top monomial descends through both truncation relations. -/
def topCoeff (m r : ℕ) : ProductCohomology m r →ₗ[ℤ] ℤ :=
  ((productRelations m r).restrictScalars ℤ).liftQ
    (lcoeff ℤ (markerExponent m (m+r))) (by
      intro p hp
      obtain ⟨f, g, rfl⟩ := Ideal.mem_span_pair.mp
        (show p ∈ productRelations m r from hp)
      change (f * X 0 ^ (m+1) + g * X 1 ^ (m+r+1)).coeff (markerExponent m (m+r)) = 0
      have hx : ¬ Finsupp.single 0 (m+1) ≤ markerExponent m (m+r) := by
        rw [Finsupp.single_le_iff]
        simp [markerExponent]
      have hy : ¬ Finsupp.single 1 (m+r+1) ≤ markerExponent m (m+r) := by
        rw [Finsupp.single_le_iff]
        simp [markerExponent]
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, X_pow_eq_monomial, X_pow_eq_monomial, coeff_mul_monomial',
        coeff_mul_monomial', ite_eq_right hx, ite_eq_right hy, add_zero])

theorem topCoeff_mk (m r : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    topCoeff m r (Ideal.Quotient.mk (productRelations m r) p) =
      p.coeff (markerExponent m (m+r)) := rfl

theorem topCoeff_top (m r : ℕ) :
    topCoeff m r (h₁ m r ^ m * h₂ m r ^ (m+r)) = 1 := by
  rw [h₁, h₂, ← map_pow, ← map_pow, ← map_mul, topCoeff_mk, X_pow_eq_monomial,
    X_pow_eq_monomial, monomial_mul_monomial, coeff_monomial, markerExponent, ite_eq_left rfl, one_mul]

/-- The cycle class with the multidegrees computed by `graphMultidegree_eq`. -/
def graphClass (m r : ℕ) : ProductCohomology m r :=
  ∑ k ∈ Finset.range (m+1), (2 ^ min k r : ℤ) • (h₁ m r ^ k * h₂ m r ^ (m+r-k))

/-- Codimension-`m` incidence class of a linear projection to the source. -/
def linearProjectionClass (m r : ℕ) : ProductCohomology m r :=
  ∑ j ∈ Finset.range (m+1), h₁ m r ^ (m-j) * h₂ m r ^ j

private theorem pair_projection (m r k : ℕ) (hk : k ≤ m) :
    h₁ m r ^ k * h₂ m r ^ (m+r-k) * linearProjectionClass m r =
      h₁ m r ^ m * h₂ m r ^ (m+r) := by
  rw [linearProjectionClass, Finset.mul_sum, Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le hk,
      Nat.sub_add_cancel (by omega)]
  · intro j hj hjk
    have hj' := Finset.mem_range.mp hj
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [pow_eq_zero_of_le (by omega) (h1_relation m r), zero_mul]
    · rw [pow_eq_zero_of_le (by omega) (h2_relation m r), mul_zero]

theorem graphClass_mul_linearProjectionClass (m r : ℕ) :
    graphClass m r * linearProjectionClass m r =
      (∑ k ∈ Finset.range (m+1), (2 ^ min k r : ℤ)) •
        (h₁ m r ^ m * h₂ m r ^ (m+r)) := by
  rw [graphClass, Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_mul_assoc, pair_projection m r k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem graphClass_mul_linearProjectionClass_closed (m r : ℕ) (hr : r ≤ m) :
    graphClass m r * linearProjectionClass m r =
      (((m-r+2) * 2^r - 1 : ℕ) : ℤ) • (h₁ m r ^ m * h₂ m r ^ (m+r)) := by
  rw [graphClass_mul_linearProjectionClass, ← fultonDelta_sum_nat m r hr]
  simp_rw [fultonDelta_complete_intersection]

theorem graph_intersection_number (m r : ℕ) (hr : r ≤ m) :
    topCoeff m r (graphClass m r * linearProjectionClass m r) =
      (((m-r+2) * 2^r - 1 : ℕ) : ℤ) := by
  rw [graphClass_mul_linearProjectionClass_closed m r hr, map_smul, topCoeff_top,
    smul_eq_mul, mul_one]

theorem graph_intersection_eq_multidegree_sum (m r : ℕ) (hr : r ≤ m) :
    (topCoeff m r (graphClass m r * linearProjectionClass m r) : ℚ) =
      ∑ k ∈ Finset.range (m+1), graphMultidegree m r k := by
  rw [graph_intersection_number m r hr, graphMultidegree_sum m r hr, Int.cast_natCast]

end Incidence

section CCD

variable {K : Type*} [Field K] {m r d v : ℕ}

/-- One statement for the actual graph: the Hilbert function on the stable strip,
the total degree and normalized coefficients of that polynomial, their sum, and
the pairing with the projection class. -/
def GraphDegreeFormula (q : Fin r → MvPolynomial (Fin (m+1)) K) (total : ℕ) : Prop :=
  (∀ a b : ℕ, r ≤ a → (Module.finrank K (graphBidegreePiece q a b) : ℚ) =
    eval ![(a : ℚ), (b : ℚ)] (graphHilbertPolynomial m r)) ∧
  (graphHilbertPolynomial m r).totalDegree = m ∧
  (∀ k : ℕ, k ≤ m → graphMultidegree m r k = 2 ^ min k r) ∧
  (∑ k ∈ Finset.range (m+1), graphMultidegree m r k) = (total : ℚ) ∧
  topCoeff m r (graphClass m r * linearProjectionClass m r) = (total : ℤ)

theorem graphDegreeFormula_of_regular (q : Fin r → MvPolynomial (Fin (m+1)) K)
    (hq : ∀ i, (q i).IsHomogeneous 2)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m+1)) K) (X 0 :: List.ofFn q))
    (hm : 1 ≤ m) (hr : r ≤ m) :
    GraphDegreeFormula q ((m-r+2) * 2^r - 1) :=
  ⟨fun a b => graphBidegreePiece_polynomial q hq hreg a b hm hr,
    graphHilbertPolynomial_totalDegree m r hr, fun k => graphMultidegree_eq m r k hr,
    graphMultidegree_sum m r hr, graph_intersection_number m r hr⟩

/-- Place every double excitation at a distinct nonzero variable, reserving zero
for homogenization. The row equivalence enumerates all quadruple excitations. -/
def ccdGraphQuadrics (K : Type*) [Field K] (d v : ℕ) (e : Fin r ≃ QuadExc d v)
    (i : Fin r) : MvPolynomial (Fin (ccdVars d v + 1)) K :=
  rename (Fin.succ ∘ Fintype.equivFinOfCardEq (card_doubleExc d v)) (ccdQuad K d v (e i))

private theorem regular_from_fresh {σ : Type*} (x : σ ≃ Fin m)
    (f : Fin r → MvPolynomial σ K)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Option σ) K)
      (X none :: (List.ofFn f).map (rename some))) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (m+1)) K)
      (X 0 :: List.ofFn fun i => rename (Fin.succ ∘ x) (f i)) := by
  let E := (Equiv.optionCongr x).trans (finSuccEquiv m).symm
  have he : E ∘ some = Fin.succ ∘ x := by funext i; simp [E]
  apply ((renameEquiv K E).toAddEquiv.isRegular_congr _).mp hf
  apply List.Forall₂.cons
  · intro p
    simp [smul_eq_mul, E]
  · rw [← show (List.ofFn f).map (rename (Fin.succ ∘ x)) =
        List.ofFn (fun i => rename (Fin.succ ∘ x) (f i)) by
          simp only [List.map_ofFn, Function.comp_def],
      List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro p _ y
    change rename E (rename some p * y) = rename (Fin.succ ∘ x) p * rename E y
    simp only [map_mul, rename_rename, he]

/-- CCD(4,8), over any field. The single quadric is regular. -/
theorem z48_graph_degree (K : Type*) [Field K] :
    GraphDegreeFormula (m := 36) (r := 1)
      (ccdGraphQuadrics K 4 4 (Equiv.ofBijective z48Quad z48Quad_bijective)) 73 := by
  exact graphDegreeFormula_of_regular (m := 36) (r := 1) _
    (fun i => (ccdQuad_isHomogeneous_two K 4 4 (z48Quad i)).rename_isHomogeneous)
    (regular_from_fresh (Fintype.equivFinOfCardEq (card_doubleExc 4 4))
      (fun i => ccdQuad K 4 4 (z48Quad i)) (z48_fresh_regular K)) (by decide) (by decide)

/-- CCD(4,9), over any field. The five quadrics form a regular sequence. -/
theorem z49_graph_degree (K : Type*) [Field K] :
    GraphDegreeFormula (m := 60) (r := 5)
      (ccdGraphQuadrics K 4 5 (Equiv.ofBijective z49Quad z49Quad_bijective)) 1823 := by
  exact graphDegreeFormula_of_regular (m := 60) (r := 5) _
    (fun i => (ccdQuad_isHomogeneous_two K 4 5 (z49Quad i)).rename_isHomogeneous)
    (regular_from_fresh (Fintype.equivFinOfCardEq (card_doubleExc 4 5))
      (fun i => ccdQuad K 4 5 (z49Quad i)) (z49_fresh_regular K)) (by decide) (by decide)

/-- Regularity of the original CCD quadrics suffices. For the CCD cases below,
Sverrisdóttir, arXiv:2505.17276v2, Theorem 6.1 identifies this sum with the
generic Hamiltonian solution count over the complex numbers: the only level
`(2,2)` has no nontrivial partition over the singleton level set. The geometric
identification is cited separately from the graph computation proved here. -/
theorem ccd_graph_degree_of_regular (e : Fin r ≃ QuadExc d v)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc d v) K)
      (List.ofFn fun i => ccdQuad K d v (e i)))
    (hm : 1 ≤ ccdVars d v) (hr : r ≤ ccdVars d v) :
    GraphDegreeFormula (ccdGraphQuadrics K d v e) ((ccdVars d v-r+2) * 2^r - 1) :=
  graphDegreeFormula_of_regular _
    (fun i => (ccdQuad_isHomogeneous_two K d v (e i)).rename_isHomogeneous)
    (prepend_zero_regular (Fintype.equivFinOfCardEq (card_doubleExc d v))
      (fun i => ccdQuad K d v (e i)) hreg) hm hr

theorem z410_graph_degree (e : Fin 15 ≃ QuadExc 4 6)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc 4 6) K)
      (List.ofFn fun i => ccdQuad K 4 6 (e i))) :
    GraphDegreeFormula (m := 90) (ccdGraphQuadrics K 4 6 e) 2523135 :=
  ccd_graph_degree_of_regular e hreg (by decide) (by decide)

theorem z411_graph_degree (e : Fin 35 ≃ QuadExc 4 7)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc 4 7) K)
      (List.ofFn fun i => ccdQuad K 4 7 (e i))) :
    GraphDegreeFormula (m := 126) (ccdGraphQuadrics K 4 7 e) 3195455668223 :=
  ccd_graph_degree_of_regular e hreg (by decide) (by decide)

theorem z510_graph_degree (e : Fin 25 ≃ QuadExc 5 5)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc 5 5) K)
      (List.ofFn fun i => ccdQuad K 5 5 (e i))) :
    GraphDegreeFormula (m := 100) (ccdGraphQuadrics K 5 5 e) 2583691263 :=
  ccd_graph_degree_of_regular e hreg (by decide) (by decide)

theorem z412_graph_degree (e : Fin 70 ≃ QuadExc 4 8)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (DoubleExc 4 8) K)
      (List.ofFn fun i => ccdQuad K 4 8 (e i))) :
    GraphDegreeFormula (m := 168) (ccdGraphQuadrics K 4 8 e) 118059162071741130342399 :=
  ccd_graph_degree_of_regular e hreg (by decide) (by decide)

end CCD

end

end W4_CoupledCluster.CCGraphMultidegree
