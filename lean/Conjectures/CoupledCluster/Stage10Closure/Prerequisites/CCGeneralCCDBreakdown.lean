import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCResolventDegree
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCGlobalCIAndExcess
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ412KrullTools
import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCZ511NonEquidimAndPfaffian

/-! # General (d, v) CCD complete-intersection dichotomy, Z(5,11) disproofs, and small CI equalities

This module establishes:
1. The explicit coordinate bijection `excIndexEquiv d v : DoubleExc d v ≃ Fin (d.choose 2 * v.choose 2)`
   matching `CCGlobalCIAndExcess.excIndex` and the complex affine CCD variety `ccdZeroLocus d v`.
2. Universal hole-star and virtual-star linear subspaces inside `ccdZeroLocus d v`, yielding
   `krullDim (ccdVars d v) (ccdZeroLocus d v) ≥ max ((d - 1) * v.choose 2) (d.choose 2 * (v - 1))`,
   together with the exact arithmetic boundary characterization outside the 10 symmetric CI pairs
   plus `(5, 6)` and `(6, 5)`.
3. Strict non-CI (`krullDim 150 (ccdZeroLocus 5 6) ≥ 80 > 75`) via Rabinowitsch localization of the
   `pFull` 5×5 syzygy determinant, strict non-equidimensionality of `Z(5,11)` over `ℂ` lifting the
   `80, 80, 79`-dimensional smooth witnesses, the global disproof
   `ccd_not_complete_intersection_outside_six`, falsification of the five-electron CI extension,
   and formal/affine excess-drop models.
4. Unconditional `krullDim` complete-intersection equalities for the four small CI pairs
   `(4, 4)`, `(4, 5)`, `(4, 6)`, and `(5, 5)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix Polynomial
open MvPolynomial Matrix
open W4_CoupledCluster.CCResolventDegree
open W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCZ412CoordBridge
open W4_CoupledCluster.CCZ412KrullTools
open W4_CoupledCluster.CCZ511SmoothAndToys
open W4_CoupledCluster.CCZ511NonEquidimAndPfaffian

namespace W4_CoupledCluster.CCGeneralCCDBreakdown

noncomputable section

/-! ## Section 1: Explicit `excIndex` bijection and general `(d, v)` CCD variety -/

/-- Lexicographic ordinal of an increasing pair `(i, j)` in `Fin n`. -/
def pairOrdinal (n : ℕ) (p : Pair n) : ℕ :=
  p.val.1.val * (2 * n - 1 - p.val.1.val) / 2 + (p.val.2.val - p.val.1.val - 1)

private def pairOffset (n i : ℕ) : ℕ :=
  i * (2 * n - 1 - i) / 2

private theorem two_mul_pairOffset (n i : ℕ) (hi : i ≤ n) :
    2 * pairOffset n i = i * (2 * n - 1 - i) := by
  unfold pairOffset
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * n - 1 - (k + k)), by ring⟩
  · refine ⟨(2 * k + 1) * (n - 1 - k), ?_⟩
    have hsub : 2 * n - 1 - (2 * k + 1) = 2 * (n - 1 - k) := by omega
    rw [hsub]
    ring

private theorem pairOffset_succ (n i : ℕ) (hi : i < n) :
    pairOffset n (i + 1) = pairOffset n i + (n - 1 - i) := by
  have h1 := two_mul_pairOffset n (i + 1) (by omega)
  have h2 := two_mul_pairOffset n i (by omega)
  have hsub1 : 2 * n - 1 - (i + 1) = 2 * n - 2 - i := by omega
  have hsub2 : 2 * n - 1 - i = (2 * n - 2 - i) + 1 := by omega
  have h3 : (i + 1) * (2 * n - 1 - (i + 1)) = i * (2 * n - 1 - i) + 2 * (n - 1 - i) := by
    rw [hsub1, hsub2]
    have h4 : 2 * n - 2 - i = 2 * (n - 1 - i) + i := by omega
    nlinarith
  omega

private theorem pairOffset_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    pairOffset n a ≤ pairOffset n b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) hb
    rw [pairOffset_succ n m hm']
    exact (ih (le_of_lt hm')).trans (Nat.le_add_right _ _)

private theorem pairOffset_self (n : ℕ) : pairOffset n n = n.choose 2 := by
  rw [Nat.choose_two_right, pairOffset]
  have h : 2 * n - 1 - n = n - 1 := by omega
  rw [h]

private theorem pairOrdinal_lt (n : ℕ) (p : Pair n) : pairOrdinal n p < n.choose 2 := by
  have hlt : p.val.1.val < p.val.2.val := p.property
  have h2 : p.val.2.val < n := p.val.2.isLt
  have h1 : p.val.1.val < n := lt_trans hlt h2
  calc
    pairOrdinal n p = pairOffset n p.val.1.val + (p.val.2.val - p.val.1.val - 1) := rfl
    _ < pairOffset n p.val.1.val + (n - 1 - p.val.1.val) := by omega
    _ = pairOffset n (p.val.1.val + 1) := (pairOffset_succ n p.val.1.val h1).symm
    _ ≤ pairOffset n n := pairOffset_mono n (by omega) le_rfl
    _ = n.choose 2 := pairOffset_self n

private theorem pairOrdinal_strict_lex (n : ℕ) {p q : Pair n}
    (h : p.val.1 < q.val.1 ∨ (p.val.1 = q.val.1 ∧ p.val.2 < q.val.2)) :
    pairOrdinal n p < pairOrdinal n q := by
  have hp : p.val.1.val < p.val.2.val := p.property
  have hp2 : p.val.2.val < n := p.val.2.isLt
  have hp1 : p.val.1.val < n := lt_trans hp hp2
  have hq1 : q.val.1.val < n := q.val.1.isLt
  rcases h with h1 | ⟨h1, h2⟩
  · have hstep : pairOrdinal n p < pairOffset n (p.val.1.val + 1) := by
      rw [pairOffset_succ n p.val.1.val hp1]
      change pairOffset n p.val.1.val + (p.val.2.val - p.val.1.val - 1) < _
      omega
    have hmon : pairOffset n (p.val.1.val + 1) ≤ pairOffset n q.val.1.val :=
      pairOffset_mono n (Nat.succ_le_of_lt h1) (le_of_lt hq1)
    exact lt_of_lt_of_le hstep (hmon.trans (Nat.le_add_right _ _))
  · have h1' : p.val.1.val = q.val.1.val := congrArg Fin.val h1
    change pairOffset n p.val.1.val + (p.val.2.val - p.val.1.val - 1) <
      pairOffset n q.val.1.val + (q.val.2.val - q.val.1.val - 1)
    rw [h1']
    have h2' : p.val.2.val < q.val.2.val := h2
    omega

theorem pairOrdinal_injective (n : ℕ) : Function.Injective (pairOrdinal n) := by
  intro p q h
  by_contra hne
  have hlex : p.val.1 < q.val.1 ∨ (p.val.1 = q.val.1 ∧ p.val.2 < q.val.2) ∨
      q.val.1 < p.val.1 ∨ (q.val.1 = p.val.1 ∧ q.val.2 < p.val.2) := by
    rcases lt_trichotomy p.val.1 q.val.1 with h1 | h1 | h1
    · exact Or.inl h1
    · rcases lt_trichotomy p.val.2 q.val.2 with h2 | h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact (hne (Subtype.ext (Prod.ext h1 h2))).elim
      · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
  rcases hlex with hlt | hlt | hgt | hgt
  · exact ne_of_lt (pairOrdinal_strict_lex n (Or.inl hlt)) h
  · exact ne_of_lt (pairOrdinal_strict_lex n (Or.inr hlt)) h
  · exact ne_of_gt (pairOrdinal_strict_lex n (Or.inl hgt)) h
  · exact ne_of_gt (pairOrdinal_strict_lex n (Or.inr hgt)) h

/-- Explicit bijection between `Pair n` and `Fin (n.choose 2)` realizing `pairOrdinal`. -/
def pairEquiv (n : ℕ) : Pair n ≃ Fin (n.choose 2) :=
  Equiv.ofBijective (fun p => ⟨pairOrdinal n p, pairOrdinal_lt n p⟩) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro p q h
      exact pairOrdinal_injective n (congrArg Fin.val h)
    · rw [card_pair, Fintype.card_fin])

theorem pairEquiv_val (n : ℕ) (p : Pair n) : (pairEquiv n p).val = pairOrdinal n p := rfl

theorem excIndex_eq (d v : ℕ) (p : DoubleExc d v) :
    excIndex p = pairOrdinal d p.1 * v.choose 2 + pairOrdinal v p.2 := rfl

theorem excIndex_lt (d v : ℕ) (p : DoubleExc d v) :
    excIndex p < d.choose 2 * v.choose 2 := by
  rw [excIndex_eq]
  have h1 : pairOrdinal d p.1 < d.choose 2 := pairOrdinal_lt d p.1
  have h2 : pairOrdinal v p.2 < v.choose 2 := pairOrdinal_lt v p.2
  have h3 : (pairOrdinal d p.1 + 1) * v.choose 2 ≤ d.choose 2 * v.choose 2 :=
    Nat.mul_le_mul_right _ h1
  nlinarith

theorem excIndex_injective (d v : ℕ) : Function.Injective (excIndex (d := d) (v := v)) := by
  intro p q h
  have h1 := pairOrdinal_lt v p.2
  have h2 := pairOrdinal_lt v q.2
  have hv : 0 < v.choose 2 := lt_of_le_of_lt (Nat.zero_le _) h1
  rw [excIndex_eq, excIndex_eq] at h
  have hdiv : pairOrdinal d p.1 = pairOrdinal d q.1 := by
    have hp := Nat.mul_add_div hv (pairOrdinal d p.1) (pairOrdinal v p.2)
    have hq := Nat.mul_add_div hv (pairOrdinal d q.1) (pairOrdinal v q.2)
    rw [Nat.div_eq_of_lt h1, add_zero] at hp
    rw [Nat.div_eq_of_lt h2, add_zero] at hq
    rw [mul_comm (v.choose 2)] at hp hq
    rw [← hp, h, hq]
  have hmod : pairOrdinal v p.2 = pairOrdinal v q.2 := by
    rw [hdiv] at h
    omega
  exact Prod.ext (pairOrdinal_injective d hdiv) (pairOrdinal_injective v hmod)

/-- Explicit bijection between `DoubleExc d v` and `Fin (d.choose 2 * v.choose 2)` matching
`CCGlobalCIAndExcess.excIndex`. -/
def excIndexEquiv (d v : ℕ) : DoubleExc d v ≃ Fin (d.choose 2 * v.choose 2) :=
  Equiv.ofBijective (fun p => ⟨excIndex p, excIndex_lt d v p⟩) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro p q h
      exact excIndex_injective d v (congrArg Fin.val h)
    · rw [card_doubleExc, ccdVars, Fintype.card_fin])

theorem excIndexEquiv_val (d v : ℕ) (p : DoubleExc d v) :
    (excIndexEquiv d v p).val = excIndex p := rfl

/-- The complex CCD quadric `ccdQuad ℂ d v q` transported to `Poly (ccdVars d v)` via
`excIndexEquiv d v`. -/
def ccdPoly (d v : ℕ) (q : QuadExc d v) : Poly (d.choose 2 * v.choose 2) :=
  MvPolynomial.rename (excIndexEquiv d v) (ccdQuad ℂ d v q)

/-- The complex affine CCD zero locus in `ℂ^(d.choose 2 * v.choose 2)`. -/
def ccdZeroLocus (d v : ℕ) : Set (Point (d.choose 2 * v.choose 2)) :=
  {x | ∀ q : QuadExc d v, MvPolynomial.eval x (ccdPoly d v q) = 0}

theorem mem_ccdZeroLocus_iff {d v : ℕ} (x : Point (d.choose 2 * v.choose 2)) :
    x ∈ ccdZeroLocus d v ↔ ∀ q : QuadExc d v,
      MvPolynomial.eval (x ∘ excIndexEquiv d v) (ccdQuad ℂ d v q) = 0 := by
  simp only [ccdZeroLocus, ccdPoly, Set.mem_ofPred_eq, MvPolynomial.eval_rename]

theorem ccdZeroLocus_eq_zeroLocus (d v : ℕ) :
    ccdZeroLocus d v = zeroLocus ℂ (Ideal.span (Set.range (ccdPoly d v))) := by
  rw [zeroLocus_span]
  ext x
  simp only [ccdZeroLocus, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval]

theorem ccdPoly_eval_zero (d v : ℕ) (q : QuadExc d v) :
    aeval (0 : Point (d.choose 2 * v.choose 2)) (ccdPoly d v q) = 0 := by
  rw [aeval_eq_eval, ccdPoly, eval_rename]
  have h0 : ((0 : Point (d.choose 2 * v.choose 2)) ∘ excIndexEquiv d v) = 0 := rfl
  rw [h0, eval_zero]
  have hh := ccdQuad_isHomogeneous_two ℂ d v q
  have hc := hh.coeff_eq_zero (d := 0) (by simp)
  simpa [constantCoeff_eq] using hc

/-- General Krull lower bound: `dim ccdZeroLocus d v ≥ N - M`. -/
theorem ccdZeroLocus_krullDim_ge_expected (d v : ℕ) :
    ccdVars d v - ccdQuads d v ≤ krullDim (ccdVars d v) (ccdZeroLocus d v) := by
  let e : Fin (ccdQuads d v) ≃ QuadExc d v :=
    (Fintype.equivFinOfCardEq (card_quadExc d v)).symm
  have hspan : Ideal.span (Set.range (ccdPoly d v ∘ e)) = Ideal.span (Set.range (ccdPoly d v)) := by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [ccdZeroLocus_eq_zeroLocus, ← hspan]
  exact krullDim_zeroLocus_lower (ccdPoly d v ∘ e) (fun i => ccdPoly_eval_zero d v (e i))

/-! ## Section 2: Particle-hole symmetry, star subspaces, and arithmetic CI boundary -/

/-- Particle-hole swap on double excitations. -/
def doubleExcSwap (d v : ℕ) : DoubleExc d v ≃ DoubleExc v d :=
  Equiv.prodComm (Pair d) (Pair v)

/-- Particle-hole swap on quadruple excitations. -/
def quadExcSwap (d v : ℕ) : QuadExc d v ≃ QuadExc v d :=
  Equiv.prodComm (Quad4 d) (Quad4 v)

theorem rename_doubleExcSwap_ccdQuad (R : Type*) [CommRing R] (d v : ℕ) (q : QuadExc d v) :
    MvPolynomial.rename (doubleExcSwap d v) (ccdQuad R d v q) =
      ccdQuad R v d (quadExcSwap d v q) := by
  unfold ccdQuad
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  change MvPolynomial.rename (doubleExcSwap d v)
      (if decide (a = 1) ^^ decide (b = 1) then
        -(X _ * X _ + X _ * X _ : MvPolynomial (DoubleExc d v) R)
      else (X _ * X _ + X _ * X _ : MvPolynomial (DoubleExc d v) R)) =
    (if decide (b = 1) ^^ decide (a = 1) then
      -(X _ * X _ + X _ * X _ : MvPolynomial (DoubleExc v d) R)
    else (X _ * X _ + X _ * X _ : MvPolynomial (DoubleExc v d) R))
  rw [Bool.xor_comm (decide (a = 1)) (decide (b = 1))]
  split_ifs <;>
    simp only [map_neg, map_add, map_mul, rename_X, doubleExcSwap, Equiv.prodComm_apply,
      Prod.swap_prod_mk, quadExcSwap, Prod.fst_swap, Prod.snd_swap] <;> ring

theorem ccdQuad_eval_virtualFixed_eq_zero {R : Type*} [CommRing R] {d v : ℕ}
    (v₀ : Fin v) (t : DoubleExc d v → R)
    (ht : ∀ e : DoubleExc d v, e.2.val.1 ≠ v₀ → e.2.val.2 ≠ v₀ → t e = 0)
    (α : QuadExc d v) : MvPolynomial.eval t (ccdQuad R d v α) = 0 := by
  have h1 := ccdQuad_eval_holeFixed_eq_zero (R := R) v₀ (t ∘ (doubleExcSwap d v).symm)
    (fun e h1 h2 => ht ((doubleExcSwap d v).symm e) h1 h2) (quadExcSwap d v α)
  rw [← rename_doubleExcSwap_ccdQuad R d v α, eval_rename] at h1
  simpa [Function.comp_def] using h1

/-- Linear coordinate transport of `krullDim` along a `Fin`-indexed linear equivalence. -/
theorem krullDim_linearEquiv_image {n m : ℕ} (e : Point n ≃ₗ[ℂ] Point m) (S : Set (Point n)) :
    krullDim m (e '' S) = krullDim n S := by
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
      krullDim n S = krullDim n (polyMap g '' (e '' S)) := by rw [hback]
      _ ≤ krullDim m (e '' S) := krullDim_poly_image_le (e '' S) g

/-- Particle-hole symmetry preserves the Krull dimension of `ccdZeroLocus`. -/
theorem ccdZeroLocus_krullDim_symm (d v : ℕ) :
    krullDim (ccdVars d v) (ccdZeroLocus d v) = krullDim (ccdVars v d) (ccdZeroLocus v d) := by
  unfold ccdVars
  let σ : Fin (d.choose 2 * v.choose 2) ≃ Fin (v.choose 2 * d.choose 2) :=
    (excIndexEquiv d v).symm.trans ((doubleExcSwap d v).trans (excIndexEquiv v d))
  let L : Point (d.choose 2 * v.choose 2) ≃ₗ[ℂ] Point (v.choose 2 * d.choose 2) :=
    LinearEquiv.funCongrLeft ℂ ℂ σ.symm
  have himg : L '' ccdZeroLocus d v = ccdZeroLocus v d := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ccdZeroLocus_iff] at hx ⊢
      intro q
      have hq := hx ((quadExcSwap d v).symm q)
      have hr := congrArg (MvPolynomial.eval (L x ∘ excIndexEquiv v d))
        (rename_doubleExcSwap_ccdQuad ℂ d v ((quadExcSwap d v).symm q))
      rw [Equiv.apply_symm_apply, eval_rename] at hr
      rw [← hr]
      have hfn : (L x ∘ excIndexEquiv v d) ∘ doubleExcSwap d v = x ∘ excIndexEquiv d v := by
        funext e; simp [L, σ]
      rw [hfn]
      exact hq
    · intro hy
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      rw [mem_ccdZeroLocus_iff] at hy ⊢
      intro q
      have hq := hy (quadExcSwap d v q)
      rw [← rename_doubleExcSwap_ccdQuad ℂ d v q, eval_rename] at hq
      have hfn : L.symm y ∘ excIndexEquiv d v = (y ∘ excIndexEquiv v d) ∘ doubleExcSwap d v := by
        funext e; simp [L, σ]
      rw [hfn]
      exact hq
  rw [← himg, krullDim_linearEquiv_image]

/-- Krull dimension of any linear subspace equals its `ℂ`-dimension. -/
theorem krullDim_subspace_eq_finrank {n : ℕ} (V : Submodule ℂ (Point n)) :
    krullDim n (V : Set (Point n)) = Module.finrank ℂ V := by
  apply le_antisymm
  · have h := krullDim_poly_image_subspace_le V (fun i : Fin n => (X i : Poly n))
    have hid : polyMap (fun i : Fin n => (X i : Poly n)) = id := by
      funext x i; simp [polyMap]
    simpa [hid] using h
  · let k := Module.finrank ℂ V
    let b := (Module.finBasis ℂ V).equivFun.symm
    let L : Point k →ₗ[ℂ] Point n := V.subtype.comp b.toLinearMap
    have hL : Function.Injective L := V.injective_subtype.comp b.injective
    obtain ⟨P, hP⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
    obtain ⟨g, hg⟩ := linear_polys P
    have huniv : polyMap g '' (V : Set (Point n)) = Set.univ := by
      rw [hg]
      ext t
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_univ, iff_true]
      refine ⟨L t, (b t).property, ?_⟩
      exact DFunLike.congr_fun hP t
    have hlow : k ≤ krullDim k (Set.univ : Set (Point k)) := by
      have h := krullDim_zeroLocus_lower (n := k) (m := 0) Fin.elim0 (fun i => Fin.elim0 i)
      have hz : zeroLocus ℂ (Ideal.span (Set.range (Fin.elim0 : Fin 0 → Poly k))) = Set.univ := by
        rw [zeroLocus_span]
        ext x
        simp
      simpa [hz] using h
    exact hlow.trans (huniv ▸ krullDim_poly_image_le (V : Set (Point n)) g)

/-- The hole-star linear subspace: amplitudes supported on hole pairs containing hole `0`. -/
def holeStarSubmodule (d v : ℕ) : Submodule ℂ (Point (d.choose 2 * v.choose 2)) where
  carrier := {x | ∀ e : DoubleExc d v, e.1.val.1.val ≠ 0 → x (excIndexEquiv d v e) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb e he => by simp [ha e he, hb e he]
  smul_mem' := fun c _ ha e he => by simp [ha e he]

/-- The hole-star linear subspace as a subset of `Point (ccdVars d v)`. -/
def holeStarSubspace (d v : ℕ) : Set (Point (d.choose 2 * v.choose 2)) :=
  (holeStarSubmodule d v : Set (Point (d.choose 2 * v.choose 2)))

/-- The virtual-star linear subspace: amplitudes supported on virtual pairs containing virtual `0`. -/
def virtualStarSubmodule (d v : ℕ) : Submodule ℂ (Point (d.choose 2 * v.choose 2)) where
  carrier := {x | ∀ e : DoubleExc d v, e.2.val.1.val ≠ 0 → x (excIndexEquiv d v e) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb e he => by simp [ha e he, hb e he]
  smul_mem' := fun c _ ha e he => by simp [ha e he]

/-- The virtual-star linear subspace as a subset of `Point (ccdVars d v)`. -/
def virtualStarSubspace (d v : ℕ) : Set (Point (d.choose 2 * v.choose 2)) :=
  (virtualStarSubmodule d v : Set (Point (d.choose 2 * v.choose 2)))

theorem holeStarSubspace_subset (d v : ℕ) :
    holeStarSubspace d v ⊆ ccdZeroLocus d v := by
  intro x hx
  rw [mem_ccdZeroLocus_iff]
  intro q
  by_cases hd : 0 < d
  · let h₀ : Fin d := ⟨0, hd⟩
    apply ccdQuad_eval_holeFixed_eq_zero h₀ (x ∘ excIndexEquiv d v)
    intro e h1 _
    exact hx e (fun h0 => h1 (Fin.ext h0))
  · exfalso
    have hq := q.1.property
    have hc := Finset.card_le_univ q.1.val
    rw [hq, Fintype.card_fin] at hc
    omega

theorem virtualStarSubspace_subset (d v : ℕ) :
    virtualStarSubspace d v ⊆ ccdZeroLocus d v := by
  intro x hx
  rw [mem_ccdZeroLocus_iff]
  intro q
  by_cases hv : 0 < v
  · let v₀ : Fin v := ⟨0, hv⟩
    apply ccdQuad_eval_virtualFixed_eq_zero v₀ (x ∘ excIndexEquiv d v)
    intro e h1 _
    exact hx e (fun h0 => h1 (Fin.ext h0))
  · exfalso
    have hq := q.2.property
    have hc := Finset.card_le_univ q.2.val
    rw [hq, Fintype.card_fin] at hc
    omega

theorem holeStarSubmodule_finrank (d v : ℕ) :
    Module.finrank ℂ (holeStarSubmodule d v) = (d - 1) * v.choose 2 := by
  cases d with
  | zero =>
    have : Subsingleton (holeStarSubmodule 0 v) := by
      constructor
      intro a b
      ext i
      have hi := i.isLt
      simp at hi
    rw [Module.finrank_zero_of_subsingleton]
    simp
  | succ d' =>
    let ins : (Fin d' × Pair v → ℂ) →ₗ[ℂ] Point ((d' + 1).choose 2 * v.choose 2) :=
      { toFun := fun c j =>
          let e := (excIndexEquiv (d' + 1) v).symm j
          if h : e.1.val.1.val = 0 then
            c (e.1.val.2.pred (by
              have := e.1.property
              intro hz
              have hv : e.1.val.2.val = 0 := by simpa using congrArg Fin.val hz
              have hlt : e.1.val.1.val < e.1.val.2.val := this
              omega), e.2)
          else 0
        map_add' := by
          intro a b; funext j; dsimp only
          by_cases h : ((excIndexEquiv (d' + 1) v).symm j).1.val.1.val = 0
          · simp only [Pi.add_apply, dite_eq_left h]
          · simp only [Pi.add_apply, dite_eq_right h, add_zero]
        map_smul' := by
          intro r a; funext j; dsimp only
          by_cases h : ((excIndexEquiv (d' + 1) v).symm j).1.val.1.val = 0
          · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dite_eq_left h]
          · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dite_eq_right h, mul_zero] }
    have hinj : Function.Injective ins := by
      intro c c' h
      funext ⟨j, p⟩
      let e : DoubleExc (d' + 1) v := (⟨(0, j.succ), Fin.succ_pos j⟩, p)
      have he := congrFun h (excIndexEquiv (d' + 1) v e)
      simpa [ins, e] using he
    have hrange : LinearMap.range ins = holeStarSubmodule (d' + 1) v := by
      ext x
      constructor
      · rintro ⟨c, rfl⟩ e hne
        change (if h : ((excIndexEquiv (d' + 1) v).symm (excIndexEquiv (d' + 1) v e)).1.val.1.val = 0
          then _ else 0) = 0
        exact dite_eq_right (by rwa [Equiv.symm_apply_apply])
      · intro hx
        refine ⟨fun ⟨j, p⟩ => x (excIndexEquiv (d' + 1) v (⟨(0, j.succ), Fin.succ_pos j⟩, p)), ?_⟩
        funext j
        obtain ⟨e, rfl⟩ := (excIndexEquiv (d' + 1) v).surjective j
        simp only [ins, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        by_cases h0 : e.1.val.1.val = 0
        · rw [dite_eq_left h0]
          congr 1
          apply congrArg (excIndexEquiv (d' + 1) v)
          exact Prod.ext (Subtype.ext (Prod.ext (Fin.ext h0).symm (Fin.succ_pred _ (by
            intro hz
            have hv : e.1.val.2.val = 0 := congrArg Fin.val hz
            have hlt : e.1.val.1.val < e.1.val.2.val := e.1.property
            omega)))) rfl
        · rw [dite_eq_right h0]
          exact (hx e h0).symm
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, card_pair, Nat.add_sub_cancel]

theorem virtualStarSubmodule_finrank (d v : ℕ) :
    Module.finrank ℂ (virtualStarSubmodule d v) = d.choose 2 * (v - 1) := by
  let σ : Fin (d.choose 2 * v.choose 2) ≃ Fin (v.choose 2 * d.choose 2) :=
    (excIndexEquiv d v).symm.trans ((doubleExcSwap d v).trans (excIndexEquiv v d))
  let L : Point (d.choose 2 * v.choose 2) ≃ₗ[ℂ] Point (v.choose 2 * d.choose 2) :=
    LinearEquiv.funCongrLeft ℂ ℂ σ.symm
  have hmap : Submodule.map L.toLinearMap (virtualStarSubmodule d v) = holeStarSubmodule v d := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩ e he
      have hxe := hx ((doubleExcSwap d v).symm e) he
      change x (σ.symm (excIndexEquiv v d e)) = 0
      simpa [σ] using hxe
    · intro hy
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      intro e he
      have hye := hy (doubleExcSwap d v e) he
      change y (σ (excIndexEquiv d v e)) = 0
      simpa [σ] using hye
  have hfr : Module.finrank ℂ (virtualStarSubmodule d v) =
      Module.finrank ℂ (holeStarSubmodule v d) := by
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq L _).symm
  rw [hfr, holeStarSubmodule_finrank, mul_comm]

/-- Universal star-subspace Krull dimension lower bound for all `(d, v)`. -/
theorem ccdZeroLocus_krullDim_ge_star (d v : ℕ) :
    max ((d - 1) * v.choose 2) (d.choose 2 * (v - 1)) ≤
      krullDim (d.choose 2 * v.choose 2) (ccdZeroLocus d v) := by
  apply max_le
  · rw [← holeStarSubmodule_finrank d v, ← krullDim_subspace_eq_finrank]
    exact krullDim_mono _ (holeStarSubspace_subset d v)
  · rw [← virtualStarSubmodule_finrank d v, ← krullDim_subspace_eq_finrank]
    exact krullDim_mono _ (virtualStarSubspace_subset d v)

/-! ### Exact arithmetic characterization of the star-subspace obstruction -/

private theorem choose2_sub_pred (d : ℕ) (hd : 2 ≤ d) :
    d.choose 2 - (d - 1) = (d - 1).choose 2 := by
  have h := Nat.choose_succ_succ (d - 1) 1
  have hd1 : (d - 1).succ = d := by omega
  rw [hd1, Nat.choose_one_right] at h
  change d.choose 2 = (d - 1) + (d - 1).choose 2 at h
  omega

private theorem choose4_mul_24 (n : ℕ) :
    n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  have ha := Nat.choose_succ_right_eq n 0
  have hb := Nat.choose_succ_right_eq n 1
  have hc := Nat.choose_succ_right_eq n 2
  have he := Nat.choose_succ_right_eq n 3
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_one_right] at ha hb hc he
  calc
    n.choose 4 * 24 = (n.choose 4 * 4) * 3 * 2 := by ring
    _ = (n.choose 3 * (n - 3)) * 3 * 2 := by rw [he]
    _ = ((n.choose 3 * 3) * 2) * (n - 3) := by ring
    _ = ((n.choose 2 * (n - 2)) * 2) * (n - 3) := by rw [hc]
    _ = (n.choose 2 * 2) * (n - 2) * (n - 3) := by ring
    _ = (n * (n - 1)) * (n - 2) * (n - 3) := by rw [hb]

private theorem twelve_mul_choose4_hole (d : ℕ) (hd : 4 ≤ d) :
    12 * d.choose 4 = (d - 1).choose 2 * (d * (d - 3)) := by
  have h1 := choose4_mul_24 d
  have h2 : (d - 1).choose 2 * 2 = (d - 1) * (d - 2) := by
    have hb := Nat.choose_succ_right_eq (d - 1) 1
    simp only [Nat.choose_one_right] at hb
    have hsub : d - 1 - 1 = d - 2 := by omega
    rwa [hsub] at hb
  have h3 : 2 * (12 * d.choose 4) = 2 * ((d - 1).choose 2 * (d * (d - 3))) := by
    calc
      2 * (12 * d.choose 4) = d.choose 4 * 24 := by ring
      _ = d * (d - 1) * (d - 2) * (d - 3) := h1
      _ = ((d - 1) * (d - 2)) * (d * (d - 3)) := by ring
      _ = ((d - 1).choose 2 * 2) * (d * (d - 3)) := by rw [← h2]
      _ = 2 * ((d - 1).choose 2 * (d * (d - 3))) := by ring
  omega

private theorem twelve_mul_choose4_virt (v : ℕ) (_hv : 4 ≤ v) :
    12 * v.choose 4 = v.choose 2 * ((v - 2) * (v - 3)) := by
  have h1 := choose4_mul_24 v
  have h2 : v.choose 2 * 2 = v * (v - 1) := by
    have hb := Nat.choose_succ_right_eq v 1
    simp only [Nat.choose_one_right] at hb
    exact hb
  have h3 : 2 * (12 * v.choose 4) = 2 * (v.choose 2 * ((v - 2) * (v - 3))) := by
    calc
      2 * (12 * v.choose 4) = v.choose 4 * 24 := by ring
      _ = v * (v - 1) * (v - 2) * (v - 3) := h1
      _ = (v * (v - 1)) * ((v - 2) * (v - 3)) := by ring
      _ = (v.choose 2 * 2) * ((v - 2) * (v - 3)) := by rw [← h2]
      _ = 2 * (v.choose 2 * ((v - 2) * (v - 3))) := by ring
  omega

/-- Exact product-inequality equivalence for the hole-star obstruction (`4 ≤ d`, `4 ≤ v`). -/
theorem holeStar_gt_expected_iff_prod {d v : ℕ} (hd : 4 ≤ d) (hv : 4 ≤ v) :
    (d - 1) * v.choose 2 > ccdVars d v - ccdQuads d v ↔
      d * (d - 3) * (v - 2) * (v - 3) > 144 := by
  have hpos_v : 0 < v.choose 2 := Nat.choose_pos (by omega)
  have hpos_c : 0 < (d - 1) * v.choose 2 := Nat.mul_pos (by omega) hpos_v
  have hle : (d - 1) * v.choose 2 ≤ d.choose 2 * v.choose 2 := by
    apply Nat.mul_le_mul_right
    have h := Nat.choose_succ_succ (d - 1) 1
    have hd1 : (d - 1).succ = d := by omega
    rw [hd1, Nat.choose_one_right] at h
    change d.choose 2 = (d - 1) + (d - 1).choose 2 at h
    omega
  have hstep : (d - 1) * v.choose 2 > ccdVars d v - ccdQuads d v ↔
      (d - 1).choose 2 * v.choose 2 < ccdQuads d v := by
    simp only [ccdVars, ccdQuads]
    have hsub : d.choose 2 * v.choose 2 - (d - 1) * v.choose 2 = (d - 1).choose 2 * v.choose 2 := by
      rw [← Nat.sub_mul, choose2_sub_pred d (by omega)]
    omega
  rw [hstep]
  have hpos : 0 < (d - 1).choose 2 * v.choose 2 :=
    Nat.mul_pos (Nat.choose_pos (by omega)) hpos_v
  have hid : 144 * ccdQuads d v =
      ((d - 1).choose 2 * v.choose 2) * (d * (d - 3) * (v - 2) * (v - 3)) := by
    calc
      144 * ccdQuads d v = (12 * d.choose 4) * (12 * v.choose 4) := by unfold ccdQuads; ring
      _ = ((d - 1).choose 2 * (d * (d - 3))) * (v.choose 2 * ((v - 2) * (v - 3))) := by
        rw [twelve_mul_choose4_hole d hd, twelve_mul_choose4_virt v hv]
      _ = ((d - 1).choose 2 * v.choose 2) * (d * (d - 3) * (v - 2) * (v - 3)) := by ring
  constructor
  · intro h
    have h1 : 144 * ((d - 1).choose 2 * v.choose 2) < 144 * ccdQuads d v :=
      Nat.mul_lt_mul_of_pos_left h (by decide)
    rw [hid] at h1
    rw [mul_comm 144] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  · intro h
    have h1 : ((d - 1).choose 2 * v.choose 2) * 144 <
        ((d - 1).choose 2 * v.choose 2) * (d * (d - 3) * (v - 2) * (v - 3)) :=
      Nat.mul_lt_mul_of_pos_left h hpos
    rw [← hid, mul_comm _ 144] at h1
    exact Nat.lt_of_mul_lt_mul_left h1

/-- The 7 ordered pairs `(d, v)` with `4 ≤ d ≤ v` where the hole-star subspace does not exceed
the expected complete-intersection dimension: the 6 CI pairs plus `(5, 6)`. -/
def starExceptionPairsOrdered : Finset (ℕ × ℕ) :=
  {(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (5, 5), (5, 6)}

/-- The 6 ordered CI candidate pairs with `4 ≤ d ≤ v`. -/
def ciPairsOrdered : Finset (ℕ × ℕ) :=
  {(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (5, 5)}

/-- The 10 symmetric CI candidate pairs with `4 ≤ d` and `4 ≤ v`. -/
def ciPairsSymmetric : Finset (ℕ × ℕ) :=
  {(4, 4), (4, 5), (5, 4), (4, 6), (6, 4), (4, 7), (7, 4), (4, 8), (8, 4), (5, 5)}

/-- The 12 symmetric pairs with `4 ≤ d, 4 ≤ v` where neither star subspace exceeds `N - M`:
the 10 symmetric CI pairs plus `(5, 6)` and `(6, 5)`. -/
def starExceptionPairsSymmetric : Finset (ℕ × ℕ) :=
  ciPairsSymmetric ∪ {(5, 6), (6, 5)}

theorem card_ciPairsSymmetric : ciPairsSymmetric.card = 10 := by decide

theorem holeStar_prod_gt_144_iff {d v : ℕ} (hd : 4 ≤ d) (hdv : d ≤ v) :
    d * (d - 3) * (v - 2) * (v - 3) > 144 ↔ (d, v) ∉ starExceptionPairsOrdered := by
  by_cases hd6 : 6 ≤ d
  · have hv6 : 6 ≤ v := le_trans hd6 hdv
    have hgt : d * (d - 3) * (v - 2) * (v - 3) > 144 := by
      have h1 : 18 ≤ d * (d - 3) := by
        have ha : 3 ≤ d - 3 := by omega
        exact (by decide : 18 = 6 * 3) ▸ Nat.mul_le_mul hd6 ha
      have h2 : 12 ≤ (v - 2) * (v - 3) := by
        have ha : 4 ≤ v - 2 := by omega
        have hb : 3 ≤ v - 3 := by omega
        exact (by decide : 12 = 4 * 3) ▸ Nat.mul_le_mul ha hb
      have h3 : 18 * 12 ≤ (d * (d - 3)) * ((v - 2) * (v - 3)) := Nat.mul_le_mul h1 h2
      have h4 : d * (d - 3) * (v - 2) * (v - 3) = (d * (d - 3)) * ((v - 2) * (v - 3)) := by ring
      omega
    have hnot : (d, v) ∉ starExceptionPairsOrdered := by
      simp only [starExceptionPairsOrdered, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    exact ⟨fun _ => hnot, fun _ => hgt⟩
  · have hd_cases : d = 4 ∨ d = 5 := by omega
    rcases hd_cases with rfl | rfl
    · by_cases hv9 : 9 ≤ v
      · have hgt : 4 * (4 - 3) * (v - 2) * (v - 3) > 144 := by
          have ha : 7 ≤ v - 2 := by omega
          have hb : 6 ≤ v - 3 := by omega
          have h2 : 42 ≤ (v - 2) * (v - 3) :=
            (by decide : 42 = 7 * 6) ▸ Nat.mul_le_mul ha hb
          have h4 : 4 * (4 - 3) * (v - 2) * (v - 3) = 4 * ((v - 2) * (v - 3)) := by ring
          omega
        have hnot : (4, v) ∉ starExceptionPairsOrdered := by
          simp only [starExceptionPairsOrdered, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          omega
        exact ⟨fun _ => hnot, fun _ => hgt⟩
      · interval_cases v <;> decide
    · by_cases hv7 : 7 ≤ v
      · have hgt : 5 * (5 - 3) * (v - 2) * (v - 3) > 144 := by
          have ha : 5 ≤ v - 2 := by omega
          have hb : 4 ≤ v - 3 := by omega
          have h2 : 20 ≤ (v - 2) * (v - 3) :=
            (by decide : 20 = 5 * 4) ▸ Nat.mul_le_mul ha hb
          have h4 : 5 * (5 - 3) * (v - 2) * (v - 3) = 10 * ((v - 2) * (v - 3)) := by ring
          omega
        have hnot : (5, v) ∉ starExceptionPairsOrdered := by
          simp only [starExceptionPairsOrdered, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          omega
        exact ⟨fun _ => hnot, fun _ => hgt⟩
      · interval_cases v <;> decide

/-- Exact three-way arithmetic characterization for `4 ≤ d ≤ v`. -/
theorem star_obstruction_exact_ordered {d v : ℕ} (hd : 4 ≤ d) (hdv : d ≤ v) :
    ((d - 1) * v.choose 2 > ccdVars d v - ccdQuads d v ↔
      d * (d - 3) * (v - 2) * (v - 3) > 144) ∧
    (d * (d - 3) * (v - 2) * (v - 3) > 144 ↔ (d, v) ∉ starExceptionPairsOrdered) :=
  ⟨holeStar_gt_expected_iff_prod hd (le_trans hd hdv), holeStar_prod_gt_144_iff hd hdv⟩

/-- Symmetric star-subspace arithmetic characterization for all `4 ≤ d`, `4 ≤ v`:
the larger star subspace exceeds `N - M` iff `(d, v)` is outside the 10 symmetric CI pairs
plus `(5, 6)` and `(6, 5)`. -/
theorem star_obstruction_exact_symmetric {d v : ℕ} (hd : 4 ≤ d) (hv : 4 ≤ v) :
    max ((d - 1) * v.choose 2) (d.choose 2 * (v - 1)) > ccdVars d v - ccdQuads d v ↔
      (d, v) ∉ starExceptionPairsSymmetric := by
  have hcmp : ∀ a b : ℕ, 4 ≤ a → a ≤ b → b.choose 2 * (a - 1) ≥ a.choose 2 * (b - 1) := by
    intro a b ha hab
    have h1 : 2 * (b.choose 2 * (a - 1)) = b * (b - 1) * (a - 1) := by
      rw [Nat.choose_two_right]
      have hd2 : 2 * (b * (b - 1) / 2) = b * (b - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self b))
      calc
        2 * (b * (b - 1) / 2 * (a - 1)) = 2 * (b * (b - 1) / 2) * (a - 1) := by ring
        _ = b * (b - 1) * (a - 1) := by rw [hd2]
    have h2 : 2 * (a.choose 2 * (b - 1)) = a * (a - 1) * (b - 1) := by
      rw [Nat.choose_two_right]
      have hd2 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self a))
      calc
        2 * (a * (a - 1) / 2 * (b - 1)) = 2 * (a * (a - 1) / 2) * (b - 1) := by ring
        _ = a * (a - 1) * (b - 1) := by rw [hd2]
    have h3 : a * ((a - 1) * (b - 1)) ≤ b * ((a - 1) * (b - 1)) := Nat.mul_le_mul_right _ hab
    have h4 : 2 * (a.choose 2 * (b - 1)) ≤ 2 * (b.choose 2 * (a - 1)) := by
      rw [h1, h2]
      convert h3 using 1 <;> ring
    omega
  rcases le_total d v with hdv | hvd
  · have hmax : max ((d - 1) * v.choose 2) (d.choose 2 * (v - 1)) = (d - 1) * v.choose 2 := by
      apply max_eq_left
      have := hcmp d v hd hdv
      linarith
    rw [hmax, (star_obstruction_exact_ordered hd hdv).1, (star_obstruction_exact_ordered hd hdv).2]
    have hmem : (d, v) ∈ starExceptionPairsOrdered ↔ (d, v) ∈ starExceptionPairsSymmetric := by
      simp only [starExceptionPairsOrdered, starExceptionPairsSymmetric, ciPairsSymmetric,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro h
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    exact not_congr hmem
  · have hmax : max ((d - 1) * v.choose 2) (d.choose 2 * (v - 1)) = (v - 1) * d.choose 2 := by
      rw [max_comm, mul_comm (d.choose 2) (v - 1)]
      apply max_eq_left
      have := hcmp v d hv hvd
      linarith
    have hvars : ccdVars d v = ccdVars v d := Nat.mul_comm _ _
    have hquads : ccdQuads d v = ccdQuads v d := Nat.mul_comm _ _
    rw [hmax, hvars, hquads, (star_obstruction_exact_ordered hv hvd).1,
      (star_obstruction_exact_ordered hv hvd).2]
    have hmem : (v, d) ∈ starExceptionPairsOrdered ↔ (d, v) ∈ starExceptionPairsSymmetric := by
      simp only [starExceptionPairsOrdered, starExceptionPairsSymmetric, ciPairsSymmetric,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro h
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    exact not_congr hmem

/-! ## Section 3: Explicit `Z(5,11)` non-CI, non-equidimensionality, and algebraic disproofs -/

/-! ### Local Rabinowitsch component lower bound -/

private theorem rabinowitsch_clear_denom {n : ℕ} (Q : Ideal (CCZ412KrullTools.Poly (n + 1)))
    (g : CCZ412KrullTools.Poly n)
    (hg : X (Fin.last n) * rename Fin.castSucc g - 1 ∈ Q) (p : CCZ412KrullTools.Poly (n + 1)) :
    ∃ (k : ℕ) (h : CCZ412KrullTools.Poly n),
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

private theorem rabinowitsch_ringKrullDim_le {n : ℕ} (Q : Ideal (CCZ412KrullTools.Poly (n + 1)))
    [Q.IsPrime]
    (g : CCZ412KrullTools.Poly n) (hg : X (Fin.last n) * rename Fin.castSucc g - 1 ∈ Q) :
    ringKrullDim (CCZ412KrullTools.Poly (n + 1) ⧸ Q) ≤
      ringKrullDim (CCZ412KrullTools.Poly n ⧸ Q.comap (rename Fin.castSucc).toRingHom) := by
  let P := Q.comap (rename Fin.castSucc).toRingHom
  let φ : CCZ412KrullTools.Poly n ⧸ P →+* CCZ412KrullTools.Poly (n + 1) ⧸ Q :=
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
      x₀ ∈ zeroLocus ℂ P ∧ n - r ≤ krullDim n (zeroLocus ℂ P) := by
  classical
  have hxS : x₀ ∈ S := hsub x₀ hx₀ hg₀
  by_cases hnr : n ≤ r
  · have hle : vanishingIdeal ℂ S ≤ vanishingIdeal ℂ ({x₀} : Set (Point n)) :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hxS)
    obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
    refine ⟨P, hP, ?_, by omega⟩
    exact (zeroLocus_anti_mono hPx) (zeroLocus_vanishingIdeal_le _ (Set.mem_singleton x₀))
  have hpos : 0 < n - r := by omega
  let F : Fin (r + 1) → CCZ412KrullTools.Poly (n + 1) :=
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
  let M : Ideal (CCZ412KrullTools.Poly (n + 1)) :=
    vanishingIdeal ℂ ({w₀} : Set (Point (n + 1)))
  have hMmax : M.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨w₀, rfl⟩
  let L := Localization.AtPrime M
  let u := algebraMap (CCZ412KrullTools.Poly (n + 1)) L
  let J : Ideal (CCZ412KrullTools.Poly (n + 1)) := Ideal.span (Set.range F)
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
  let Q : Ideal (CCZ412KrullTools.Poly (n + 1)) := Q_L.comap u
  have : Q.IsPrime := Ideal.IsPrime.comap u
  have hJQ : J ≤ Q := Ideal.map_le_iff_le_comap.mp hQL_min.1.2
  have hQM : Q ≤ M := by
    have hle := IsLocalRing.le_maximalIdeal_of_isPrime Q_L
    have hc := Ideal.comap_mono (f := u) hle
    have hum : Ideal.comap u (IsLocalRing.maximalIdeal L) = M :=
      IsLocalization.AtPrime.under_maximalIdeal L M
    rwa [hum] at hc
  have hQ_dim : ((n - r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (CCZ412KrullTools.Poly (n + 1) ⧸ Q) :=
    hQL_dim.trans (local_prime_comap_dim_le M Q_L)
  let P' : Ideal (CCZ412KrullTools.Poly n) := Q.comap (rename Fin.castSucc).toRingHom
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
  have hP_dim : ((n - r : ℕ) : WithBot ℕ∞) ≤ (krullDim n (zeroLocus ℂ P) : WithBot ℕ∞) := by
    have h1 := hP'_dim.trans (quotientDim_antitone hPP')
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P] at h1
    exact h1.trans ((krullDim_le_iff _ _).mp le_rfl)
  exact_mod_cast hP_dim

/-! ### Jacobian rank preservation under `ℚ ↪ ℂ` and Zariski tangent upper bound -/

private theorem eval_map_ratCast {σ : Type*} (t : σ → ℚ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval (fun u => (t u : ℂ)) (MvPolynomial.map (Rat.castHom ℂ) p) =
      ((MvPolynomial.eval t p : ℚ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a u ha => simp [ha]

private theorem matrix_rank_map_ratCast_sq {α : Type} [Fintype α]
    (A : Matrix α α ℚ) : (A.map (Rat.cast : ℚ → ℂ)).rank = A.rank := by
  classical
  let φ := Rat.castHom ℂ
  have hle1 : A.rank ≤ (A.map φ).rank := by
    obtain ⟨U, V, e, _, _, hnf⟩ := A.exists_rank_normal_form
    let a : Fin A.rank → α := fun i => e.symm (Sum.inl i)
    have hsub : (U * A * V).submatrix a a = 1 := by
      rw [hnf]; ext i j; simp [a, Matrix.one_apply]
    have hdet : ((U.map φ * A.map φ * V.map φ).submatrix a a).det ≠ 0 := by
      have hm : (U.map φ * A.map φ * V.map φ).submatrix a a =
          ((U * A * V).submatrix a a).map φ := by
        rw [← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul]
      rw [hm, hsub, Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.det_one]
      exact one_ne_zero
    have hr := Matrix.rank_submatrix_le (U.map φ * A.map φ * V.map φ) a a
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hr
    exact hr.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  have hle2 : (A.map φ).rank ≤ A.rank := by
    obtain ⟨U, V, e, hU, hV, hnf⟩ := A.exists_rank_normal_form
    have hU' : IsUnit (U.map φ) := hU.map (φ.mapMatrix)
    have hV' : IsUnit (V.map φ) := hV.map (φ.mapMatrix)
    have heq : (U.map φ * A.map φ * V.map φ).rank = (A.map φ).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV'),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU')]
    rw [← heq]
    have hmap : U.map φ * A.map φ * V.map φ =
        (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) 0 0 0).submatrix e e := by
      have h1 : U.map φ * A.map φ * V.map φ = (U * A * V).map φ := by
        rw [Matrix.map_mul, Matrix.map_mul]
      rw [h1, hnf, ← Matrix.submatrix_map]
      congr 1
      ext i j
      cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [hmap, Matrix.rank_submatrix]
    let B : Matrix (Fin A.rank ⊕ Fin (Fintype.card α - A.rank)) (Fin A.rank) ℂ :=
      Matrix.of fun i j => match i with | Sum.inl k => if k = j then 1 else 0 | Sum.inr _ => 0
    let C : Matrix (Fin A.rank) (Fin A.rank ⊕ Fin (Fintype.card α - A.rank)) ℂ :=
      Matrix.of fun i j => match j with | Sum.inl k => if i = k then 1 else 0 | Sum.inr _ => 0
    have hBC : Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) 0 0 0 = B * C := by
      ext i j
      cases i <;> cases j <;> simp [B, C, Matrix.mul_apply, Matrix.one_apply]
    rw [hBC]
    exact (Matrix.rank_mul_le_left B C).trans (by simpa using Matrix.rank_le_card_width B)
  exact le_antisymm hle2 hle1

private theorem matrix_rank_fromBlocks_topRight {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) :
    (Matrix.fromBlocks (0 : Matrix ι ι K) A (0 : Matrix κ ι K) (0 : Matrix κ κ K)).rank = A.rank := by
  classical
  apply le_antisymm
  · let L : Matrix (ι ⊕ κ) ι K := Matrix.fromRows (1 : Matrix ι ι K) (0 : Matrix κ ι K)
    let R : Matrix κ (ι ⊕ κ) K := Matrix.fromCols (0 : Matrix κ ι K) (1 : Matrix κ κ K)
    have hfac : Matrix.fromBlocks (0 : Matrix ι ι K) A (0 : Matrix κ ι K) (0 : Matrix κ κ K) =
        L * A * R := by
      ext i j
      cases i <;> cases j <;>
        simp [L, R, Matrix.mul_apply, Matrix.one_apply,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hsub : (Matrix.fromBlocks (0 : Matrix ι ι K) A (0 : Matrix κ ι K) (0 : Matrix κ κ K)).submatrix
        Sum.inl Sum.inr = A := by
      ext i j; rfl
    simpa [hsub] using Matrix.rank_submatrix_le
      (Matrix.fromBlocks (0 : Matrix ι ι K) A (0 : Matrix κ ι K) (0 : Matrix κ κ K)) Sum.inl Sum.inr

private theorem matrix_rank_map_ratCast {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) : (A.map (Rat.cast : ℚ → ℂ)).rank = A.rank := by
  let B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ := Matrix.fromBlocks 0 A 0 0
  have hmap : B.map (Rat.cast : ℚ → ℂ) =
      Matrix.fromBlocks (0 : Matrix ι ι ℂ) (A.map (Rat.cast : ℚ → ℂ))
        (0 : Matrix κ ι ℂ) (0 : Matrix κ κ ℂ) := by
    ext i j; cases i <;> cases j <;> simp [B]
  rw [← matrix_rank_fromBlocks_topRight A, ← matrix_rank_fromBlocks_topRight (A.map _), ← hmap]
  exact matrix_rank_map_ratCast_sq B

private theorem map_ratCast_signed_pair {σ : Type*} (b : Bool) (u w u' w' : σ) :
    MvPolynomial.map (Rat.castHom ℂ)
      (if b then -((X u * X w + X u' * X w' : MvPolynomial σ ℚ))
       else (X u * X w + X u' * X w')) =
    (if b then -((X u * X w + X u' * X w' : MvPolynomial σ ℂ))
     else (X u * X w + X u' * X w')) := by
  cases b <;> simp

private theorem map_ratCast_signed_X {σ : Type*} (b : Bool) (e : σ) :
    MvPolynomial.map (Rat.castHom ℂ)
      (if b then -(X e : MvPolynomial σ ℚ) else X e) =
    (if b then -(X e : MvPolynomial σ ℂ) else X e) := by
  cases b <;> simp

private theorem ccdQuad_map_ratCast {d v : ℕ} (q : QuadExc d v) :
    MvPolynomial.map (Rat.castHom ℂ) (ccdQuad ℚ d v q) = ccdQuad ℂ d v q := by
  unfold ccdQuad
  simp only [map_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  exact map_ratCast_signed_pair _ _ _ _ _

private theorem ccdJacobian_rat_cast (d v : ℕ) (t : DoubleExc d v → ℚ) :
    ccdJacobian ℂ d v (fun e => (t e : ℂ)) =
      (ccdJacobian ℚ d v t).map (Rat.cast : ℚ → ℂ) := by
  ext q e
  simp only [ccdJacobian, Matrix.of_apply, Matrix.map_apply]
  have h1 : ∀ (p : MvPolynomial (DoubleExc d v) ℚ),
      MvPolynomial.eval (fun u => (t u : ℂ))
        (MvPolynomial.pderiv e (MvPolynomial.map (Rat.castHom ℂ) p)) =
      ((MvPolynomial.eval t (MvPolynomial.pderiv e p) : ℚ) : ℂ) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a u ha =>
      simp only [map_mul, map_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add,
        MvPolynomial.eval_X, ha, Rat.cast_add, Rat.cast_mul, eval_map_ratCast]
      by_cases hu : u = e <;> simp [hu]
  rw [← ccdQuad_map_ratCast q]
  exact h1 (ccdQuad ℚ d v q)

private theorem pderiv_rename_equiv {σ τ R : Type*} [CommRing R] (e : σ ≃ τ)
    (i : τ) (p : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.rename e p) =
      MvPolynomial.rename e (MvPolynomial.pderiv (e.symm i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a u ha =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, map_add, ha]
    by_cases h : e u = i
    · have h' : u = e.symm i := by rw [← h, Equiv.symm_apply_apply]
      simp [h']
    · have h' : u ≠ e.symm i := fun hh => h (by rw [hh, Equiv.apply_symm_apply])
      simp [h, h']

/-- Upper bound on the Krull dimension of any irreducible component through a rational point
of `ccdZeroLocus d v`, given by the `ℚ`-Jacobian nullity. -/
theorem component_dim_le_jacobian_ker_dim {d v : ℕ} (t : DoubleExc d v → ℚ)
    (P : Ideal (CCZ412KrullTools.Poly (d.choose 2 * v.choose 2))) [P.IsPrime]
    (hIP : vanishingIdeal ℂ (ccdZeroLocus d v) ≤ P)
    (hxP : (fun j => (t ((excIndexEquiv d v).symm j) : ℂ)) ∈ zeroLocus ℂ P) :
    krullDim (d.choose 2 * v.choose 2) (zeroLocus ℂ P) ≤
      Module.finrank ℚ (LinearMap.ker (ccdJacobian ℚ d v t).mulVecLin) := by
  let x : Point (d.choose 2 * v.choose 2) := fun j => (t ((excIndexEquiv d v).symm j) : ℂ)
  have htan : krullDim (d.choose 2 * v.choose 2) (zeroLocus ℂ P) ≤
      Module.finrank ℂ (zariskiTangent P x) :=
    krullDim_le_zariski_tangent_dim P x hxP
  let J_C : Matrix (QuadExc d v) (DoubleExc d v) ℂ := ccdJacobian ℂ d v (fun e => (t e : ℂ))
  let L : Point (d.choose 2 * v.choose 2) ≃ₗ[ℂ] (DoubleExc d v → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (excIndexEquiv d v)
  have hsub : Submodule.map L.toLinearMap (zariskiTangent P x) ≤ LinearMap.ker J_C.mulVecLin := by
    rintro w ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker]
    funext q
    have hqP : ccdPoly d v q ∈ P := by
      apply hIP
      intro y hy
      exact hy q
    have hlin : linearPartAt x (ccdPoly d v q) u = 0 := hu _ hqP
    change ∑ e : DoubleExc d v, J_C q e * u (excIndexEquiv d v e) = 0
    have hsum : (∑ e : DoubleExc d v, J_C q e * u (excIndexEquiv d v e)) =
        ∑ j : Fin (d.choose 2 * v.choose 2), J_C q ((excIndexEquiv d v).symm j) * u j := by
      rw [← (excIndexEquiv d v).sum_comp (fun j => J_C q ((excIndexEquiv d v).symm j) * u j)]
      apply Finset.sum_congr rfl
      intro e _
      rw [Equiv.symm_apply_apply]
    rw [hsum]
    convert hlin using 1
    simp only [linearPartAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [J_C, ccdJacobian, Matrix.of_apply, ccdPoly, pderiv_rename_equiv,
      aeval_eq_eval, eval_rename]
    congr 2
    funext e
    simp [x]
  have hdim_le : Module.finrank ℂ (zariskiTangent P x) ≤
      Module.finrank ℂ (LinearMap.ker J_C.mulVecLin) := by
    rw [← LinearEquiv.finrank_map_eq L (zariskiTangent P x)]
    exact Submodule.finrank_mono hsub
  have hker_eq : Module.finrank ℂ (LinearMap.ker J_C.mulVecLin) =
      Module.finrank ℚ (LinearMap.ker (ccdJacobian ℚ d v t).mulVecLin) := by
    have h1 := J_C.mulVecLin.finrank_range_add_finrank_ker
    have h2 := (ccdJacobian ℚ d v t).mulVecLin.finrank_range_add_finrank_ker
    change J_C.rank + _ = _ at h1
    change (ccdJacobian ℚ d v t).rank + _ = _ at h2
    rw [Module.finrank_pi] at h1 h2
    have hr : J_C.rank = (ccdJacobian ℚ d v t).rank := by
      unfold J_C
      rw [ccdJacobian_rat_cast]
      exact matrix_rank_map_ratCast _
    omega
  exact htan.trans (hdim_le.trans_eq hker_eq)

/-! ### Exact `Z(5,11)` (`(5,6)`) witness points, Rabinowitsch non-CI, and non-equidimensionality -/

/-- Lift a 150-entry integer witness vector to `Point 150` via `excIndexEquiv 5 6`. -/
def z511PointC (t : Vector ℤ 150) : Point 150 :=
  fun j => (z511PointQ t ((excIndexEquiv 5 6).symm j) : ℂ)

private theorem z511PointC_comp (t : Vector ℤ 150) :
    (fun e => z511PointC t (excIndexEquiv 5 6 e)) = z511PointK ℂ t := by
  funext e
  change ((z511PointQ t ((excIndexEquiv 5 6).symm (excIndexEquiv 5 6 e)) : ℚ) : ℂ) = _
  rw [Equiv.symm_apply_apply]
  simp [z511PointK, z511PointQ]

/-- Syzygy elimination helper for `Z(5,11)` over `ℂ`: if `k` rows of the 5×75 syzygy matrix have
an invertible `k×k` minor on `d : Fin k → QuadExc 5 6`, then the remaining `75 - k` quadrics
together with `det(D) ≠ 0` cut out a subset of `ccdZeroLocus 5 6`. -/
private theorem z511_rabinowitsch_of_syz_minor {k : ℕ} (hk : k ≤ 5) (t : Vector ℤ 150)
    (ht : ∀ q : QuadExc 5 6, MvPolynomial.eval (z511PointQ t) (ccdQuad ℚ 5 6 q) = 0)
    (rows : Fin k → Fin 5) (d : Fin k → QuadExc 5 6)
    (hd : ((z511Syzygies (z511PointQ t)).submatrix rows d).det ≠ 0) :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      z511PointC t ∈ zeroLocus ℂ P ∧ 75 + k ≤ krullDim 150 (zeroLocus ℂ P) := by
  classical
  have hinj_d : Function.Injective d := by
    intro a b hab
    by_contra hne
    exact hd (Matrix.det_zero_of_column_eq hne (fun _ => by simp [hab]))
  have hcard_compl : Fintype.card {q : QuadExc 5 6 // q ∉ Set.range d} = 75 - k := by
    have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range d))
    rw [Fintype.card_sum, card_quadExc] at h1
    change Fintype.card {q // q ∈ Set.range d} + Fintype.card {q // q ∉ Set.range d} = 75 at h1
    have h2 : Fintype.card {q // q ∈ Set.range d} = k :=
      (Fintype.card_congr (Equiv.ofInjective d hinj_d)).symm.trans (Fintype.card_fin k)
    omega
  let eCompl : Fin (75 - k) ≃ {q : QuadExc 5 6 // q ∉ Set.range d} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let kept : Fin (75 - k) → QuadExc 5 6 := fun i => (eCompl i).val
  have hbij : Function.Bijective (Sum.elim kept d) := by
    let e1 : Fin (75 - k) ⊕ Fin k ≃ {q // q ∉ Set.range d} ⊕ {q // q ∈ Set.range d} :=
      Equiv.sumCongr eCompl (Equiv.ofInjective d hinj_d)
    let e2 := e1.trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range d)))
    convert e2.bijective using 1
    funext x
    cases x <;> rfl
  let ePart : Fin (75 - k) ⊕ Fin k ≃ QuadExc 5 6 := Equiv.ofBijective (Sum.elim kept d) hbij
  let D_poly : Matrix (Fin k) (Fin k) (CCZ412KrullTools.Poly (Nat.choose 5 2 * Nat.choose 6 2)) :=
    Matrix.of fun i j => MvPolynomial.rename (excIndexEquiv 5 6)
      (syzCoeff ℂ 6 (rows i) (RelEmbedding.refl _) (d j))
  let g : CCZ412KrullTools.Poly (Nat.choose 5 2 * Nat.choose 6 2) := D_poly.det
  let x₀ : Point (Nat.choose 5 2 * Nat.choose 6 2) := z511PointC t
  have hx₀_comp : x₀ ∘ excIndexEquiv 5 6 = fun e => (z511PointQ t e : ℂ) := by
    funext e
    change ((z511PointQ t ((excIndexEquiv 5 6).symm (excIndexEquiv 5 6 e)) : ℚ) : ℂ) = _
    rw [Equiv.symm_apply_apply]
  have hEvalSyz : ∀ (x : Point (Nat.choose 5 2 * Nat.choose 6 2)) (i j : Fin k),
      aeval x (D_poly i j) =
        MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (syzCoeff ℂ 6 (rows i) (RelEmbedding.refl _) (d j)) := by
    intro x i j
    simp [D_poly, aeval_eq_eval, eval_rename]
  have hSyzCast : ∀ (ξ : Fin 5) (q : QuadExc 5 6),
      MvPolynomial.eval (x₀ ∘ excIndexEquiv 5 6) (syzCoeff ℂ 6 ξ (RelEmbedding.refl _) q) =
        ((MvPolynomial.eval (z511PointQ t) (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) q) : ℚ) : ℂ) := by
    intro ξ q
    have hmap : MvPolynomial.map (Rat.castHom ℂ) (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) q) =
        syzCoeff ℂ 6 ξ (RelEmbedding.refl _) q := by
      unfold syzCoeff syzCoeffGen
      simp only [map_sum]
      apply Finset.sum_congr rfl; intro z _
      split_ifs
      · exact map_ratCast_signed_X _ _
      · simp
    rw [hx₀_comp, ← hmap]
    exact eval_map_ratCast (z511PointQ t) _
  have hg₀ : aeval x₀ g ≠ 0 := by
    rw [show g = D_poly.det from rfl, (aeval x₀).map_det]
    have hmat : (aeval x₀).mapMatrix D_poly =
        ((z511Syzygies (z511PointQ t)).submatrix rows d).map (Rat.castHom ℂ) := by
      ext i j
      change aeval x₀ (D_poly i j) = _
      rw [hEvalSyz, hSyzCast]
      rfl
    rw [hmat]
    change ((Rat.castHom ℂ).mapMatrix ((z511Syzygies (z511PointQ t)).submatrix rows d)).det ≠ 0
    rw [← RingHom.map_det]
    exact Rat.cast_ne_zero.mpr hd
  have hx₀ : ∀ i : Fin (75 - k), aeval x₀ (ccdPoly 5 6 (kept i)) = 0 := by
    intro i
    rw [aeval_eq_eval, ccdPoly, eval_rename, hx₀_comp]
    rw [← ccdQuad_map_ratCast (kept i), eval_map_ratCast, ht (kept i), Rat.cast_zero]
  have hsub : ∀ x : Point (Nat.choose 5 2 * Nat.choose 6 2),
      (∀ i : Fin (75 - k), aeval x (ccdPoly 5 6 (kept i)) = 0) →
      aeval x g ≠ 0 → x ∈ ccdZeroLocus 5 6 := by
    intro x hxk hxg
    rw [mem_ccdZeroLocus_iff]
    let M_x : Matrix (Fin k) (Fin k) ℂ := (aeval x).mapMatrix D_poly
    have hdet_x : M_x.det ≠ 0 := by
      rwa [show M_x.det = aeval x g from ((aeval x).map_det D_poly).symm]
    let v_om : Fin k → ℂ := fun j => MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (ccdQuad ℂ 5 6 (d j))
    have hmul : M_x *ᵥ v_om = 0 := by
      funext i
      have hsyz := congrArg (MvPolynomial.eval (x ∘ excIndexEquiv 5 6))
        (d5_exterior_contraction_syzygy ℂ 6 (rows i) (RelEmbedding.refl _))
      rw [← ePart.sum_comp, Fintype.sum_sum_type, map_add, map_sum, map_sum, map_zero] at hsyz
      have hleft : ∑ a : Fin (75 - k), MvPolynomial.eval (x ∘ excIndexEquiv 5 6)
          (syzCoeff ℂ 6 (rows i) (RelEmbedding.refl _) (ePart (Sum.inl a)) *
            ccdQuad ℂ 5 6 (ePart (Sum.inl a))) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        rw [map_mul]
        have ha : MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (ccdQuad ℂ 5 6 (kept a)) = 0 := by
          simpa [ccdPoly, aeval_eq_eval, eval_rename] using hxk a
        change _ * MvPolynomial.eval (x ∘ excIndexEquiv 5 6) (ccdQuad ℂ 5 6 (kept a)) = 0
        rw [ha, mul_zero]
      rw [hleft, zero_add] at hsyz
      change ∑ j : Fin k, M_x i j * v_om j = 0
      rw [← hsyz]
      apply Finset.sum_congr rfl
      intro j _
      change aeval x (D_poly i j) * v_om j = _
      rw [hEvalSyz, map_mul]
      rfl
    have hv0 : v_om = 0 :=
      Matrix.mulVec_injective_of_det_ne_zero hdet_x (hmul.trans (Matrix.mulVec_zero _).symm)
    intro q
    obtain ⟨u, rfl⟩ := ePart.surjective q
    cases u with
    | inl i => simpa [ePart, ccdPoly, aeval_eq_eval, eval_rename] using hxk i
    | inr j => exact congrFun hv0 j
  have hres := exists_component_dim_ge_of_rabinowitsch (ccdZeroLocus 5 6) x₀
    (fun i => ccdPoly 5 6 (kept i)) g hx₀ hg₀ hsub
  obtain ⟨P, hP, hxP, hdim⟩ := hres
  refine ⟨P, hP, hxP, ?_⟩
  have harith : 75 + k ≤ Nat.choose 5 2 * Nat.choose 6 2 - (75 - k) := by
    change 75 + k ≤ 150 - (75 - k)
    omega
  exact harith.trans hdim

/-- Strict non-CI of `Z(5,11)`: via Rabinowitsch localization of `pFull`'s nonzero 5×5 syzygy
determinant (`CCGlobalCIAndExcess.z511_pFull_syzygy_minor`), there is an 80-dimensional
irreducible component through `pFull`, so `krullDim 150 (ccdZeroLocus 5 6) ≥ 80 > 75`. -/
theorem z511_pFull_component_dim_eq_80 :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      z511PointC pFull ∈ zeroLocus ℂ P ∧ krullDim 150 (zeroLocus ℂ P) = 80 := by
  have ht : ∀ q, MvPolynomial.eval (z511PointQ pFull) (ccdQuad ℚ 5 6 q) = 0 :=
    (z511_reducible_over_charZero_field ℚ).2.1.1
  obtain ⟨P, hP, hxP, hge⟩ :=
    z511_rabinowitsch_of_syz_minor (k := 5) le_rfl pFull ht id pFullSyzColumns z511_pFull_syzygy_minor
  have hle : krullDim 150 (zeroLocus ℂ P) ≤ 80 := by
    have h1 := @component_dim_le_jacobian_ker_dim 5 6 (z511PointQ pFull) P hP.1.1 hP.1.2 hxP
    rw [z511_three_smooth_witnesses_mixed_dims.1.2] at h1
    exact h1
  exact ⟨P, hP, hxP, le_antisymm hle hge⟩

theorem z511_krullDim_ge_80 : 80 ≤ krullDim 150 (ccdZeroLocus 5 6) := by
  obtain ⟨P, hP, _, hdim⟩ := z511_pFull_component_dim_eq_80
  have hsub : zeroLocus ℂ P ⊆ ccdZeroLocus 5 6 := by
    rw [ccdZeroLocus_eq_zeroLocus]
    intro x hx
    have hv := zeroLocus_anti_mono hP.1.2 hx
    intro f hf
    exact hv f (fun y hy => by
      rw [ccdZeroLocus_eq_zeroLocus] at hy
      exact hy f hf)
  rw [← hdim]
  exact krullDim_mono 150 hsub

/-- Smooth 79-dimensional irreducible component of `Z(5,11)` through `pH4` over `ℂ`. -/
theorem z511_pH4_component_dim_eq_79 :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      z511PointC pH4 ∈ zeroLocus ℂ P ∧ krullDim 150 (zeroLocus ℂ P) = 79 := by
  have ht : ∀ q, MvPolynomial.eval (z511PointQ pH4) (ccdQuad ℚ 5 6 q) = 0 :=
    (z511_reducible_over_charZero_field ℚ).2.2.1
  have hdet : ((z511Syzygies (z511PointQ pH4)).submatrix Fin.castSucc h4Omitted).det ≠ 0 := by
    rw [z511_pH4_syzygy_elimination.1, ← Int.cast_det, z511_pH4_syzygy_elimination.2.2]
    norm_num
  obtain ⟨P, hP, hxP, hge⟩ :=
    z511_rabinowitsch_of_syz_minor (k := 4) (by decide) pH4 ht Fin.castSucc h4Omitted hdet
  have hle : krullDim 150 (zeroLocus ℂ P) ≤ 79 := by
    have h1 := @component_dim_le_jacobian_ker_dim 5 6 (z511PointQ pH4) P hP.1.1 hP.1.2 hxP
    rw [z511_three_smooth_witnesses_mixed_dims.2.2.2] at h1
    exact h1
  exact ⟨P, hP, hxP, le_antisymm hle hge⟩

private def v5OmitQuad (h : Fin 5) (p : Pair 6) : QuadExc 5 6 :=
  let j : Fin 5 := ⟨p.val.2.val - 1, by have := p.val.2.isLt; omega⟩
  let vEmb : Fin 4 ↪o Fin 6 := (Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb p.val.1)
  (⟨Finset.univ.map (Fin.succAboveOrderEmb h).toEmbedding, by simp⟩,
   ⟨Finset.univ.map vEmb.toEmbedding, by simp⟩)

private def v5SyzCols : Fin 5 → QuadExc 5 6 :=
  ![v5OmitQuad 1 ⟨(0, 4), by decide⟩,
    v5OmitQuad 1 ⟨(0, 1), by decide⟩,
    v5OmitQuad 0 ⟨(0, 4), by decide⟩,
    v5OmitQuad 0 ⟨(0, 3), by decide⟩,
    v5OmitQuad 0 ⟨(0, 1), by decide⟩]

private def v5SyzBlockInv : Matrix (Fin 5) (Fin 5) ℚ :=
  ![![-1, 0, 1, 0, 0],
    ![0, 0, -1, 0, 0],
    ![0, 0, -1, 0, 1],
    ![1, -1, -1, 1, -1],
    ![0, -1, 1, 0, -1]]

private def v5Contraction (ξ h : Fin 5) (p : Pair 6) : ℤ :=
  if he : h = ξ then 0
  else
    let e : Pair 5 := if hlt : ξ < h then ⟨(ξ, h), hlt⟩
      else ⟨(h, ξ), lt_of_le_of_ne (le_of_not_gt hlt) he⟩
    let s : Bool := (decide (h < ξ) ^^ (h.val % 2 == 1)) ^^ ((p.val.1.val + p.val.2.val - 1) % 2 == 1)
    if s then -z511Point pV5 (e, p) else z511Point pV5 (e, p)

private noncomputable def v5SignedX (ξ : Fin 5) (z : Fin 4 × Pair 6) :
    MvPolynomial (DoubleExc 5 6) ℚ :=
  let h := ξ.succAbove z.1
  let e : Pair 5 := if hlt : ξ < h then ⟨(ξ, h), hlt⟩
    else ⟨(h, ξ), lt_of_le_of_ne (le_of_not_gt hlt) (ξ.succAbove_ne z.1)⟩
  let x := MvPolynomial.X (R := ℚ) (e, z.2)
  if (decide (h < ξ) ^^ (h.val % 2 == 1)) ^^ ((z.2.val.1.val + z.2.val.2.val - 1) % 2 == 1) then
    -x else x

private theorem v5_syz_entry (ξ h : Fin 5) (p : Pair 6) :
    z511Syzygies (z511PointQ pV5) ξ (v5OmitQuad h p) = (v5Contraction ξ h p : ℚ) := by
  have hinj : ∀ a b : Fin 5, ∀ u v : Pair 6, v5OmitQuad a u = v5OmitQuad b v → a = b ∧ u = v := by
    decide +kernel
  have he : syzCoeff ℚ 6 ξ (RelEmbedding.refl _) (v5OmitQuad h p) =
      ∑ z : Fin 4 × Pair 6,
        if v5OmitQuad (ξ.succAbove z.1) z.2 = v5OmitQuad h p then v5SignedX ξ z else 0 := by
    unfold syzCoeff syzCoeffGen
    apply Finset.sum_congr rfl
    intro z _
    rfl
  change MvPolynomial.eval (z511PointQ pV5) (syzCoeff ℚ 6 ξ (RelEmbedding.refl _) (v5OmitQuad h p)) = _
  rw [he, map_sum]
  by_cases hn : h = ξ
  · subst h
    simp only [v5Contraction, ↓reduceDIte, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro z _
    have hne : v5OmitQuad (ξ.succAbove z.1) z.2 ≠ v5OmitQuad ξ p :=
      fun heq => ξ.succAbove_ne z.1 (hinj _ _ _ _ heq).1
    simp [hne]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hn
    rw [Finset.sum_eq_single (a, p)]
    · simp only [ite_true, v5SignedX, v5Contraction, dite_eq_right hn]
      split_ifs <;> simp [z511PointQ]
    · intro z _ hz
      have hne : v5OmitQuad (ξ.succAbove z.1) z.2 ≠ v5OmitQuad (ξ.succAbove a) p := by
        intro heq
        obtain ⟨h1, h2⟩ := hinj _ _ _ _ heq
        exact hz (Prod.ext (Fin.succAbove_right_injective h1) h2)
      simp [hne]
    · simp

private theorem z511_pV5_syzygy_det_ne_zero :
    ((z511Syzygies (z511PointQ pV5)).submatrix id v5SyzCols).det ≠ 0 := by
  let probes : Fin 5 → Fin 5 × Pair 6 :=
    ![(1, ⟨(0, 4), by decide⟩), (1, ⟨(0, 1), by decide⟩), (0, ⟨(0, 4), by decide⟩),
      (0, ⟨(0, 3), by decide⟩), (0, ⟨(0, 1), by decide⟩)]
  have hcol : ∀ j : Fin 5, v5SyzCols j = v5OmitQuad (probes j).1 (probes j).2 := by
    intro j; fin_cases j <;> rfl
  have hprod : ∀ i j : Fin 5,
      ∑ k : Fin 5, (v5Contraction i (probes k).1 (probes k).2 : ℚ) * v5SyzBlockInv k j =
        if i = j then 1 else 0 := by
    decide +kernel
  apply Matrix.det_ne_zero_of_right_inverse (B := v5SyzBlockInv)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin 5,
      ((z511Syzygies (z511PointQ pV5)).submatrix id v5SyzCols) i k * v5SyzBlockInv k j =
      (v5Contraction i (probes k).1 (probes k).2 : ℚ) * v5SyzBlockInv k j := by
    intro k
    rw [Matrix.submatrix_apply, id_eq, hcol k, v5_syz_entry]
  simp_rw [hterm]
  exact hprod i j

/-- Smooth 80-dimensional irreducible component of `Z(5,11)` through `pV5` over `ℂ`. -/
theorem z511_pV5_component_dim_eq_80 :
    ∃ P ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      z511PointC pV5 ∈ zeroLocus ℂ P ∧ krullDim 150 (zeroLocus ℂ P) = 80 := by
  have ht : ∀ q, MvPolynomial.eval (z511PointQ pV5) (ccdQuad ℚ 5 6 q) = 0 :=
    z511_three_smooth_witnesses_mixed_dims.2.1.1.1
  obtain ⟨P, hP, hxP, hge⟩ :=
    z511_rabinowitsch_of_syz_minor (k := 5) le_rfl pV5 ht id v5SyzCols z511_pV5_syzygy_det_ne_zero
  have hle : krullDim 150 (zeroLocus ℂ P) ≤ 80 := by
    have h1 := @component_dim_le_jacobian_ker_dim 5 6 (z511PointQ pV5) P hP.1.1 hP.1.2 hxP
    rw [z511_three_smooth_witnesses_mixed_dims.2.1.2] at h1
    exact h1
  exact ⟨P, hP, hxP, le_antisymm hle hge⟩

/-- Strict non-equidimensionality of `Z(5,11)` over `ℂ`: lifting the three smooth witnesses
`pFull`, `pV5`, `pH4` (`CCZ511NonEquidimAndPfaffian.z511_three_smooth_witnesses_mixed_dims`) yields
irreducible components of dimensions `80`, `80`, and `79`, hence distinct component dimensions. -/
theorem z511_non_equidimensional_over_complex :
    (∃ P₁ ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      ∃ P₂ ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
      ∃ P₃ ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
        z511PointC pFull ∈ zeroLocus ℂ P₁ ∧ krullDim 150 (zeroLocus ℂ P₁) = 80 ∧
        z511PointC pV5 ∈ zeroLocus ℂ P₂ ∧ krullDim 150 (zeroLocus ℂ P₂) = 80 ∧
        z511PointC pH4 ∈ zeroLocus ℂ P₃ ∧ krullDim 150 (zeroLocus ℂ P₃) = 79 ∧
        krullDim 150 (zeroLocus ℂ P₁) ≠ krullDim 150 (zeroLocus ℂ P₃)) := by
  obtain ⟨P₁, hP₁, hx₁, hd₁⟩ := z511_pFull_component_dim_eq_80
  obtain ⟨P₂, hP₂, hx₂, hd₂⟩ := z511_pV5_component_dim_eq_80
  obtain ⟨P₃, hP₃, hx₃, hd₃⟩ := z511_pH4_component_dim_eq_79
  exact ⟨P₁, hP₁, P₂, hP₂, P₃, hP₃, hx₁, hd₁, hx₂, hd₂, hx₃, hd₃, by omega⟩

/-! ### Global non-CI disproof outside the 6 ordered (10 symmetric) CI pairs -/

/-- Global complete-intersection disproof for EVERY ordered pair `(d, v)` with `4 ≤ d ≤ v`
outside the 6 CI pairs `{(4,4), (4,5), (4,6), (4,7), (4,8), (5,5)}`:
`krullDim (ccdVars d v) (ccdZeroLocus d v) > ccdVars d v - ccdQuads d v`. -/
theorem ccd_not_complete_intersection_outside_six {d v : ℕ} (hd : 4 ≤ d) (hdv : d ≤ v)
    (hnot : (d, v) ∉ ciPairsOrdered) :
    ccdVars d v - ccdQuads d v < krullDim (ccdVars d v) (ccdZeroLocus d v) := by
  by_cases h56 : d = 5 ∧ v = 6
  · rcases h56 with ⟨rfl, rfl⟩
    have h80 := z511_krullDim_ge_80
    change 150 - 75 < krullDim 150 (ccdZeroLocus 5 6)
    omega
  · have hnot_star : (d, v) ∉ starExceptionPairsOrdered := by
      intro hmem
      simp only [starExceptionPairsOrdered, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · exact hnot (by simp [ciPairsOrdered, h])
      · exact hnot (by simp [ciPairsOrdered, h])
      · exact hnot (by simp [ciPairsOrdered, h])
      · exact hnot (by simp [ciPairsOrdered, h])
      · exact hnot (by simp [ciPairsOrdered, h])
      · exact hnot (by simp [ciPairsOrdered, h])
      · exact h56 h
    have hgt : (d - 1) * v.choose 2 > ccdVars d v - ccdQuads d v :=
      ((star_obstruction_exact_ordered hd hdv).1.trans
        (star_obstruction_exact_ordered hd hdv).2).mpr hnot_star
    exact lt_of_lt_of_le hgt ((le_max_left _ _).trans (ccdZeroLocus_krullDim_ge_star d v))

/-- Symmetric global complete-intersection disproof for EVERY `(d, v)` with `4 ≤ d, 4 ≤ v`
outside the 10 symmetric CI pairs. -/
theorem ccd_not_complete_intersection_outside_ten {d v : ℕ} (hd : 4 ≤ d) (hv : 4 ≤ v)
    (hnot : (d, v) ∉ ciPairsSymmetric) :
    ccdVars d v - ccdQuads d v < krullDim (ccdVars d v) (ccdZeroLocus d v) := by
  rcases le_total d v with hdv | hvd
  · apply ccd_not_complete_intersection_outside_six hd hdv
    intro hmem
    apply hnot
    simp only [ciPairsOrdered, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    simp only [ciPairsSymmetric, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hmem with h | h | h | h | h | h <;> simp [h]
  · rw [ccdZeroLocus_krullDim_symm, show ccdVars d v = ccdVars v d from Nat.mul_comm _ _,
      show ccdQuads d v = ccdQuads v d from Nat.mul_comm _ _]
    apply ccd_not_complete_intersection_outside_six hv hvd
    intro hmem
    apply hnot
    simp only [ciPairsOrdered, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    simp only [ciPairsSymmetric, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp

/-! ### Falsification of five-electron CI extension and formal/affine excess-drop models -/

/-- The naive Fulton complete-intersection closed form `(N - M + 2) * 2^M - 1`. -/
def naiveFultonCICCdeg (N M : ℕ) : ℕ := (N - M + 2) * 2 ^ M - 1

/-- At the five-electron case `Z(5,11)` (`(5, 6)`), extending FGNP Conjecture 2.8 (originally
stated for four electrons) fails every complete-intersection premise simultaneously: the quadrics
do not form a regular sequence, `krullDim ≥ 80 > 75 = N - M`, and `Z(5,11)` is non-equidimensional. -/
theorem fgnp_boundary_z511_falsifies_ci_premise :
    (∀ e : Fin (ccdQuads 5 6) ≃ QuadExc 5 6, ¬ IsRegularSeq (fun i => ccdQuad ℂ 5 6 (e i))) ∧
    ccdVars 5 6 - ccdQuads 5 6 < krullDim (ccdVars 5 6) (ccdZeroLocus 5 6) ∧
    (∃ P₁ ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
     ∃ P₂ ∈ (vanishingIdeal ℂ (ccdZeroLocus 5 6)).minimalPrimes,
       krullDim 150 (zeroLocus ℂ P₁) = 80 ∧ krullDim 150 (zeroLocus ℂ P₂) = 79) := by
  obtain ⟨P₁, hP₁, _, _, P₃, hP₃, _, hd₁, _, _, _, hd₃, _⟩ := z511_non_equidimensional_over_complex
  exact ⟨fun e => d5_ccd_not_regularSeq ℂ (by decide) e,
    ccd_not_complete_intersection_outside_six (by decide) (by decide) (by decide),
    ⟨P₁, hP₁, P₃, hP₃, hd₁, hd₃⟩⟩

/-- General Fulton/Segre degree-drop theorem for positive-excess quadratic models (`skewToySegre`):
whenever an excess component of positive multiplicity `T ≥ 1` occurs at codimension `b ≤ m`,
the Fulton/Segre intersection degree drops strictly below the naive CI value `(m - b + 2) * 2^b - 1`
by `(m - b + 1) * T`. -/
theorem fultonDelta_skewToy_strict_drop {b m T : ℕ} (hb : b ≤ m) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range (m + 1), fultonDelta (skewToySegre b T) k =
      ((naiveFultonCICCdeg m b : ℤ) - ((m - b + 1 : ℕ) : ℤ) * (T : ℤ)) ∧
    ∑ k ∈ Finset.range (m + 1), fultonDelta (skewToySegre b T) k < (naiveFultonCICCdeg m b : ℤ) := by
  have hsum : ∑ k ∈ Finset.range (m + 1), fultonDelta (skewToySegre b T) k =
      ((m - b + 2 : ℕ) : ℤ) * 2 ^ b - 1 - ((m - b + 1 : ℕ) : ℤ) * (T : ℤ) := by
    simp_rw [fultonDelta_skewToy_eq]
    rw [show m + 1 = b + (m - b + 1) by omega, Finset.sum_range_add]
    have hleft : (∑ k ∈ Finset.range b, if k < b then (2 : ℤ) ^ k else 2 ^ b - T) = 2 ^ b - 1 := by
      have hcongr : (∑ k ∈ Finset.range b, if k < b then (2 : ℤ) ^ k else 2 ^ b - T) =
          ∑ k ∈ Finset.range b, (2 : ℤ) ^ k :=
        Finset.sum_congr rfl (fun k hk => by simp [Finset.mem_range.mp hk])
      rw [hcongr]
      have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 : ℤ) ^ k = 2 ^ n - 1 := fun n => by
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      exact hgeom b
    have hright : (∑ k ∈ Finset.range (m - b + 1),
        if b + k < b then (2 : ℤ) ^ (b + k) else (2 : ℤ) ^ b - T) =
        ((m - b + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ b - T) := by
      have hcongr : (∑ k ∈ Finset.range (m - b + 1),
          if b + k < b then (2 : ℤ) ^ (b + k) else (2 : ℤ) ^ b - T) =
          ∑ _ ∈ Finset.range (m - b + 1), ((2 : ℤ) ^ b - T) :=
        Finset.sum_congr rfl (fun k _ => by simp)
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hleft, hright]
    push_cast
    ring
  have hnaive : (naiveFultonCICCdeg m b : ℤ) = ((m - b + 2 : ℕ) : ℤ) * 2 ^ b - 1 := by
    unfold naiveFultonCICCdeg
    have hpos : 1 ≤ (m - b + 2) * 2 ^ b :=
      Nat.mul_pos (by omega) (Nat.two_pow_pos b)
    rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hsum, ← hnaive]
  refine ⟨rfl, ?_⟩
  have hdrop : (0 : ℤ) < ((m - b + 1 : ℕ) : ℤ) * (T : ℤ) := by positivity
  linarith

/-- Explicit Segre degree-drop instances on the twisted cubic (`12 < 15`, `17 < 23`) and skew
excess toys (`70 < 95`, `364 < 511`), falsifying naive CI closed-form extrapolation. -/
theorem fultonDelta_excess_concrete_drops :
    (12 < naiveFultonCICCdeg 3 3 ∧ 17 < naiveFultonCICCdeg 4 3) ∧
    (∑ k ∈ Finset.range 9, fultonDelta (skewToySegre 4 5) k < (naiveFultonCICCdeg 8 4 : ℤ)) ∧
    (∑ k ∈ Finset.range 13, fultonDelta (skewToySegre 6 21) k < (naiveFultonCICCdeg 12 6 : ℤ)) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [skewToy_b4_n4_sum]; decide
  · rw [skewToy_b6_n6_sum]; decide

/-! ### Explicit finite-dimensional quadratic excess system in `ℂ³` with exact root count `4 < 8 < 15` -/

/-- Three linearly independent homogeneous quadrics `x², xy, xz` on `ℂ³` whose common zero locus
is the 2-dimensional plane `{x = 0}` (strict excess over expected dimension `3 - 3 = 0`). -/
def excessQuad3 : Fin 3 → Poly 3 :=
  ![X 0 * X 0, X 0 * X 1, X 0 * X 2]

theorem excessQuad3_zeroLocus_krullDim_eq_two :
    krullDim 3 (zeroLocus ℂ (Ideal.span (Set.range excessQuad3))) = 2 := by
  let V : Submodule ℂ (Point 3) :=
    { carrier := {p | p 0 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        show (a + b) 0 = 0
        rw [Pi.add_apply, show a 0 = 0 from ha, show b 0 = 0 from hb, add_zero]
      smul_mem' := fun c {a} ha => by
        show (c • a) 0 = 0
        rw [Pi.smul_apply, smul_eq_mul, show a 0 = 0 from ha, mul_zero] }
  have hset : zeroLocus ℂ (Ideal.span (Set.range excessQuad3)) = (V : Set (Point 3)) := by
    rw [zeroLocus_span]
    ext p
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, SetLike.mem_coe, V]
    constructor
    · intro h
      have h0 := h 0
      simpa [excessQuad3] using h0
    · intro hp i
      have hp0 : p 0 = 0 := hp
      fin_cases i <;> simp [excessQuad3, hp0]
  rw [hset, krullDim_subspace_eq_finrank]
  let ins : Point 2 →ₗ[ℂ] Point 3 :=
    { toFun := fun q => ![0, q 0, q 1]
      map_add' := fun a b => by funext i; fin_cases i <;> simp
      map_smul' := fun c a => by funext i; fin_cases i <;> simp }
  have hinj : Function.Injective ins := by
    intro a b h
    funext i
    fin_cases i
    · simpa [ins] using congrFun h 1
    · simpa [ins] using congrFun h 2
  have hrange : LinearMap.range ins = V := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩; rfl
    · intro hp
      refine ⟨![p 1, p 2], ?_⟩
      funext i
      fin_cases i
      · exact hp.symm
      · rfl
      · rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

/-- Affine quadratic system `x² + y + z - 1 = 0`, `xy + y - 2 = 0`, `xz + 2z - 3 = 0` whose
leading homogeneous part is `excessQuad3`. -/
def excessAffineSolutionSet : Set (Point 3) :=
  {p | p 0 * p 0 + p 1 + p 2 - 1 = 0 ∧
       p 0 * p 1 + p 1 - 2 = 0 ∧
       p 0 * p 2 + 2 * p 2 - 3 = 0}

private def excessElimPoly : ℂ[X] :=
  Polynomial.X ^ 4 + Polynomial.C 3 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
    Polynomial.C 2 * Polynomial.X + Polynomial.C 5

private theorem excessElimPoly_eval (x : ℂ) :
    excessElimPoly.eval x = x ^ 4 + 3 * x ^ 3 + x ^ 2 + 2 * x + 5 := by
  simp [excessElimPoly]

private theorem excessElimPoly_natDegree : excessElimPoly.natDegree = 4 := by
  unfold excessElimPoly
  compute_degree!

private theorem excessElimPoly_monic : excessElimPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, excessElimPoly_natDegree]
  simp [excessElimPoly, Polynomial.coeff_X_pow]

private theorem excessElimPoly_separable : excessElimPoly.Separable := by
  let A₀ : ℂ[X] := -2680 * Polynomial.X ^ 2 - 1354 * Polynomial.X + 3173
  let B₀ : ℂ[X] := 670 * Polynomial.X ^ 3 + 841 * Polynomial.X ^ 2 - 1335 * Polynomial.X + 1547
  refine ⟨Polynomial.C (1 / 18959 : ℂ) * A₀, Polynomial.C (1 / 18959 : ℂ) * B₀, ?_⟩
  have hd : Polynomial.derivative excessElimPoly =
      4 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 + 2 * Polynomial.X + 2 := by
    simp only [excessElimPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat]
    simp only [map_ofNat]
    ring
  have hbez : A₀ * excessElimPoly + B₀ * Polynomial.derivative excessElimPoly = 18959 := by
    rw [hd]
    simp only [A₀, B₀, excessElimPoly, map_ofNat]
    ring
  calc
    Polynomial.C (1 / 18959 : ℂ) * A₀ * excessElimPoly +
        Polynomial.C (1 / 18959 : ℂ) * B₀ * Polynomial.derivative excessElimPoly
      = Polynomial.C (1 / 18959 : ℂ) *
          (A₀ * excessElimPoly + B₀ * Polynomial.derivative excessElimPoly) := by ring
    _ = Polynomial.C (1 / 18959 : ℂ) * Polynomial.C (18959 : ℂ) := by
          rw [hbez, ← map_ofNat Polynomial.C 18959]
    _ = 1 := by rw [← map_mul]; norm_num

/-- Explicit finite-dimensional excess-intersection root-count theorem in `ℂ³`:
the affine perturbation of `excessQuad3` has **exact cardinality 4** over `ℂ` (matching the
excess intersection degree `4`), strictly below both the CI Bézout bound `2³ = 8` and the
naive Fulton CI `CCdeg` `(3 - 3 + 2) * 2³ - 1 = 15`. -/
theorem excess_quadratic_system_exact_root_count_lt_ci :
    excessAffineSolutionSet.Finite ∧
    excessAffineSolutionSet.ncard = 4 ∧
    excessAffineSolutionSet.ncard < 2 ^ 3 ∧
    excessAffineSolutionSet.ncard < naiveFultonCICCdeg 3 3 := by
  have hne0 : excessElimPoly ≠ 0 := excessElimPoly_monic.ne_zero
  have hroots_card : excessElimPoly.roots.toFinset.card = 4 := by
    have hnd : excessElimPoly.roots.Nodup :=
      Polynomial.nodup_roots excessElimPoly_separable
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree,
      excessElimPoly_natDegree]
  let lift : ℂ → Point 3 := fun x => ![x, 2 / (x + 1), 3 / (x + 2)]
  have himg : excessAffineSolutionSet = lift '' (excessElimPoly.roots.toFinset : Set ℂ) := by
    ext p
    simp only [Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hne0, Polynomial.IsRoot]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hx1 : p 0 + 1 ≠ 0 := by
        intro h
        have : (p 0 + 1) * p 1 = 2 := by linear_combination h2
        rw [h, zero_mul] at this
        norm_num at this
      have hx2 : p 0 + 2 ≠ 0 := by
        intro h
        have : (p 0 + 2) * p 2 = 3 := by linear_combination h3
        rw [h, zero_mul] at this
        norm_num at this
      have hp1 : p 1 = 2 / (p 0 + 1) := by
        apply eq_div_of_mul_eq hx1
        linear_combination h2
      have hp2 : p 2 = 3 / (p 0 + 2) := by
        apply eq_div_of_mul_eq hx2
        linear_combination h3
      refine ⟨p 0, ?_, ?_⟩
      · rw [excessElimPoly_eval]
        have hmul : (p 0 + 1) * (p 0 + 2) * (p 0 * p 0 + p 1 + p 2 - 1) = 0 := by
          rw [h1, mul_zero]
        rw [hp1, hp2] at hmul
        field_simp [hx1, hx2] at hmul
        linear_combination hmul
      · funext i
        fin_cases i
        · rfl
        · exact hp1.symm
        · exact hp2.symm
    · rintro ⟨x, hx, rfl⟩
      rw [excessElimPoly_eval] at hx
      have hx1 : x + 1 ≠ 0 := by
        intro h
        have hx' : x = -1 := eq_neg_of_add_eq_zero_left h
        rw [hx'] at hx
        norm_num at hx
      have hx2 : x + 2 ≠ 0 := by
        intro h
        have hx' : x = -2 := eq_neg_of_add_eq_zero_left h
        rw [hx'] at hx
        norm_num at hx
      refine ⟨?_, ?_, ?_⟩
      · simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hx1, hx2]
        linear_combination hx
      · simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hx1]
        ring
      · simp only [lift, Matrix.cons_val_zero, Matrix.cons_val]
        field_simp [hx2]
        ring
  have hinj : Function.Injective lift := by
    intro a b h
    simpa [lift] using congrFun h 0
  have hfin : excessAffineSolutionSet.Finite := by
    rw [himg]
    exact (Finset.finite_toSet _).image lift
  have hncard : excessAffineSolutionSet.ncard = 4 := by
    rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hroots_card]
  refine ⟨hfin, hncard, ?_, ?_⟩
  · rw [hncard]; decide
  · rw [hncard]; decide

/-! ## Section 4: Formal `krullDim` complete-intersection equalities for `(4,4)`, `(4,5)`, `(4,6)`, `(5,5)` -/

/-! ### Section 4A: General weighted-reduction dimension theorem and `Z(4,8)`, `Z(4,9)` -/

/-- Strictly positive weighted degree of a monomial exponent vector. -/
def weightedDeg {n : ℕ} (w : Fin n → ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  m.sum (fun k e => e * w k)

private theorem weightedDeg_zero {n : ℕ} (w : Fin n → ℕ) : weightedDeg w 0 = 0 := by
  simp [weightedDeg]

private theorem weightedDeg_add {n : ℕ} (w : Fin n → ℕ) (m₁ m₂ : Fin n →₀ ℕ) :
    weightedDeg w (m₁ + m₂) = weightedDeg w m₁ + weightedDeg w m₂ := by
  unfold weightedDeg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem weightedDeg_single {n : ℕ} (w : Fin n → ℕ) (k : Fin n) (e : ℕ) :
    weightedDeg w (Finsupp.single k e) = e * w k := by
  unfold weightedDeg
  exact Finsupp.sum_single_index (zero_mul _)

private theorem coord_le_weightedDeg {n : ℕ} {w : Fin n → ℕ} (hw : ∀ k, 0 < w k)
    (m : Fin n →₀ ℕ) (k : Fin n) : m k ≤ weightedDeg w m := by
  by_cases hk : k ∈ m.support
  · have h1 : m k ≤ m k * w k := Nat.le_mul_of_pos_right _ (hw k)
    have h2 : m k * w k ≤ ∑ i ∈ m.support, m i * w i :=
      Finset.single_le_sum (f := fun i => m i * w i) (fun _ _ => Nat.zero_le _) hk
    exact h1.trans h2
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

private theorem weightedDeg_mul_le {n : ℕ} (w : Fin n → ℕ) {a b : CCZ412KrullTools.Poly n}
    {Da Db : ℕ} (ha : ∀ m ∈ a.support, weightedDeg w m ≤ Da)
    (hb : ∀ m ∈ b.support, weightedDeg w m ≤ Db) :
    ∀ m ∈ (a * b).support, weightedDeg w m ≤ Da + Db := by
  intro m hm
  have hmem := MvPolynomial.support_mul a b hm
  rw [Finset.mem_add] at hmem
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hmem
  rw [weightedDeg_add]
  exact Nat.add_le_add (ha m₁ hm₁) (hb m₂ hm₂)

private theorem weightedDeg_pow_le {n : ℕ} (w : Fin n → ℕ) {a : CCZ412KrullTools.Poly n}
    {Da : ℕ} (ha : ∀ m ∈ a.support, weightedDeg w m ≤ Da) (e : ℕ) :
    ∀ m ∈ (a ^ e).support, weightedDeg w m ≤ e * Da := by
  induction e with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    have hm0 : m = 0 := by
      have h1 : (1 : CCZ412KrullTools.Poly n) = monomial 0 1 := rfl
      rw [h1] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm0
    simp [weightedDeg_zero]
  | succ e ih =>
    intro m hm
    rw [pow_succ] at hm
    have h := weightedDeg_mul_le w ih ha m hm
    rw [Nat.succ_mul]
    exact h

private theorem weightedDeg_prod_le {n s : ℕ} (w : Fin n → ℕ)
    (q : Fin s → CCZ412KrullTools.Poly n) (W : ℕ)
    (hq : ∀ j, ∀ m ∈ (q j).support, weightedDeg w m ≤ W)
    (e : Fin s → ℕ) (S : Finset (Fin s)) :
    ∀ m ∈ (∏ j ∈ S, q j ^ e j).support, weightedDeg w m ≤ ∑ j ∈ S, e j * W := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.prod_empty] at hm
    have hm0 : m = 0 := by
      have h1 : (1 : CCZ412KrullTools.Poly n) = monomial 0 1 := rfl
      rw [h1] at hm
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm0
    simp [weightedDeg_zero]
  | @insert j S hj ih =>
    intro m hm
    rw [Finset.prod_insert hj] at hm
    rw [Finset.sum_insert hj]
    exact weightedDeg_mul_le w (weightedDeg_pow_le w (hq j) (e j)) ih m hm

/-- A monomial is reduced with respect to disjoint quadratic leading pairs `(u i, v i)` if no
leading pair divides it. -/
private def IsReducedMon {n r : ℕ} (u v : Fin r → Fin n) (m : Fin n →₀ ℕ) : Prop :=
  ∀ i : Fin r, m (u i) = 0 ∨ m (v i) = 0

private theorem weighted_reduce_mod_span {n r : ℕ} (w : Fin n → ℕ)
    (u v : Fin r → Fin n) (hneq : ∀ i : Fin r, u i ≠ v i)
    (f : Fin r → CCZ412KrullTools.Poly n) (c : Fin r → ℂ) (hc : ∀ i, c i ≠ 0)
    (hlead : ∀ i : Fin r, ∃ tail : CCZ412KrullTools.Poly n,
      f i = C (c i) * monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 + tail ∧
      ∀ m ∈ tail.support,
        weightedDeg w m < weightedDeg w (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) :
    ∀ (D : ℕ) (p : CCZ412KrullTools.Poly n),
      (∀ m ∈ p.support, weightedDeg w m ≤ D) →
      ∃ q : CCZ412KrullTools.Poly n,
        p - q ∈ Ideal.span (Set.range f) ∧
        (∀ m ∈ q.support, weightedDeg w m ≤ D) ∧
        (∀ m ∈ q.support, IsReducedMon u v m) := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    have hmon : ∀ (m : Fin n →₀ ℕ) (a : ℂ), weightedDeg w m ≤ D →
        ∃ q : CCZ412KrullTools.Poly n,
          monomial m a - q ∈ Ideal.span (Set.range f) ∧
          (∀ t ∈ q.support, weightedDeg w t ≤ D) ∧
          (∀ t ∈ q.support, IsReducedMon u v t) := by
      intro m a hmD
      by_cases hred : IsReducedMon u v m
      · refine ⟨monomial m a, by simp, ?_, ?_⟩
        · intro t ht
          have htm : t = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
          rwa [htm]
        · intro t ht
          have htm : t = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
          rwa [htm]
      · simp only [IsReducedMon, not_forall, not_or] at hred
        obtain ⟨i, hu0, hv0⟩ := hred
        let lead : Fin n →₀ ℕ := Finsupp.single (u i) 1 + Finsupp.single (v i) 1
        have hle : lead ≤ m := by
          intro k
          simp only [lead, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hku : u i = k
          · subst hku
            have hvu : v i ≠ u i := (hneq i).symm
            simp only [ite_true, hvu, ite_false, add_zero]
            omega
          · by_cases hkv : v i = k
            · subst hkv
              simp only [hku, ite_false, ite_true, zero_add]
              omega
            · simp [hku, hkv]
        let m' : Fin n →₀ ℕ := m - lead
        have hm_eq : m' + lead = m := tsub_add_cancel_of_le hle
        obtain ⟨tail, hfi, htail⟩ := hlead i
        let p₁ : CCZ412KrullTools.Poly n := -(monomial m' (a * (c i)⁻¹) * tail)
        have hdiff : monomial m a - p₁ = monomial m' (a * (c i)⁻¹) * f i := by
          rw [hfi, mul_add]
          have hprod : monomial m' (a * (c i)⁻¹) * (C (c i) * monomial lead 1) = monomial m a := by
            rw [← monomial_zero', ← mul_assoc, monomial_mul_monomial, monomial_mul_monomial,
              add_zero, hm_eq]
            congr 1
            have hci := hc i
            field_simp [hci]
          dsimp only [p₁]
          rw [hprod]
          ring
        have hp₁_deg : ∀ t ∈ p₁.support, weightedDeg w t < D := by
          intro t ht
          have ht' : t ∈ (monomial m' (a * (c i)⁻¹) * tail).support := by
            simpa [p₁, MvPolynomial.support_neg] using ht
          have hmem := MvPolynomial.support_mul _ _ ht'
          rw [Finset.mem_add] at hmem
          obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := hmem
          have ht₁' : t₁ = m' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht₁)
          subst ht₁'
          rw [weightedDeg_add]
          have hlt : weightedDeg w t₂ < weightedDeg w lead := htail t₂ ht₂
          have hsum : weightedDeg w m' + weightedDeg w lead = weightedDeg w m := by
            rw [← weightedDeg_add, hm_eq]
          omega
        by_cases hD0 : D = 0
        · subst hD0
          have hp₁0 : p₁ = 0 := by
            by_contra hne
            obtain ⟨t, ht⟩ := MvPolynomial.support_nonempty.mpr hne
            have := hp₁_deg t ht
            omega
          refine ⟨0, ?_, by simp, by simp⟩
          rw [sub_zero, ← sub_zero (monomial m a), ← hp₁0, hdiff]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · have hDlt : D - 1 < D := by omega
          obtain ⟨q, hqI, hqD, hqR⟩ := ih (D - 1) hDlt p₁ (fun t ht => by
            have := hp₁_deg t ht; omega)
          refine ⟨q, ?_, fun t ht => (hqD t ht).trans (by omega), hqR⟩
          have heq : monomial m a - q = (monomial m a - p₁) + (p₁ - q) := by ring
          rw [heq, hdiff]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) hqI
    intro p hpD
    have hsum_eq : p = ∑ m ∈ p.support, monomial m (p.coeff m) := p.as_sum
    have hex : ∀ S : Finset (Fin n →₀ ℕ), (∀ m ∈ S, weightedDeg w m ≤ D) →
        ∃ q : CCZ412KrullTools.Poly n,
          (∑ m ∈ S, monomial m (p.coeff m)) - q ∈ Ideal.span (Set.range f) ∧
          (∀ t ∈ q.support, weightedDeg w t ≤ D) ∧
          (∀ t ∈ q.support, IsReducedMon u v t) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, by simp, by simp, by simp⟩
      | @insert m S hmS ihS =>
        intro hSD
        obtain ⟨q₁, hq₁I, hq₁D, hq₁R⟩ := hmon m (p.coeff m) (hSD m (Finset.mem_insert_self m S))
        obtain ⟨q₂, hq₂I, hq₂D, hq₂R⟩ := ihS (fun t ht => hSD t (Finset.mem_insert_of_mem ht))
        refine ⟨q₁ + q₂, ?_, ?_, ?_⟩
        · rw [Finset.sum_insert hmS]
          have heq : (monomial m (p.coeff m) + ∑ x ∈ S, monomial x (p.coeff x)) - (q₁ + q₂) =
              (monomial m (p.coeff m) - q₁) + ((∑ x ∈ S, monomial x (p.coeff x)) - q₂) := by ring
          rw [heq]
          exact Ideal.add_mem _ hq₁I hq₂I
        · intro t ht
          rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h1 | h2
          · exact hq₁D t h1
          · exact hq₂D t h2
        · intro t ht
          rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h1 | h2
          · exact hq₁R t h1
          · exact hq₂R t h2
    obtain ⟨q, hqI, hqD, hqR⟩ := hex p.support hpD
    rw [← hsum_eq] at hqI
    exact ⟨q, hqI, hqD, hqR⟩

/-- General weighted-reduction Krull dimension upper bound: if `r` polynomials in `ℂ[x_0,...,x_{n-1}]`
have pairwise disjoint quadratic leading terms `c_i * x_{u_i} * x_{v_i}` (`c_i ≠ 0`, `u_i ≠ v_i`)
with respect to a strictly positive weight vector `w : Fin n → ℕ`, then
`krullDim n (zeroLocus ℂ (Ideal.span (Set.range f))) ≤ n - r`. -/
theorem krullDim_zeroLocus_le_of_disjoint_leading {n r : ℕ} (w : Fin n → ℕ)
    (hw : ∀ k : Fin n, 0 < w k)
    (u v : Fin r → Fin n)
    (hdisj : ∀ i j : Fin r, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j)
    (hneq : ∀ i : Fin r, u i ≠ v i)
    (f : Fin r → CCZ412KrullTools.Poly n) (c : Fin r → ℂ) (hc : ∀ i, c i ≠ 0)
    (hlead : ∀ i : Fin r, ∃ tail : CCZ412KrullTools.Poly n,
      f i = C (c i) * monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 + tail ∧
      ∀ m ∈ tail.support,
        weightedDeg w m < weightedDeg w (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) :
    krullDim n (zeroLocus ℂ (Ideal.span (Set.range f))) ≤ n - r := by
  classical
  let I : Ideal (CCZ412KrullTools.Poly n) := Ideal.span (Set.range f)
  have hforbid_inj : ∀ b : Fin r → Bool, Function.Injective (fun i : Fin r => if b i then u i else v i) := by
    intro b i j hij
    by_contra hne
    have hd := hdisj i j hne
    cases hbi : b i <;> cases hbj : b j <;> simp [hbi, hbj] at hij
    · exact hd.2.2.2 hij
    · exact hd.2.2.1 hij
    · exact hd.2.1 hij
    · exact hd.1 hij
  have hcompl_card : ∀ b : Fin r → Bool,
      Fintype.card {k : Fin n // k ∉ Set.range (fun i : Fin r => if b i then u i else v i)} = n - r := by
    intro b
    let g := fun i : Fin r => if b i then u i else v i
    have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range g))
    rw [Fintype.card_sum, Fintype.card_fin] at h1
    have h2 : Fintype.card {k : Fin n // k ∈ Set.range g} = r :=
      (Fintype.card_congr (Equiv.ofInjective g (hforbid_inj b))).symm.trans (Fintype.card_fin r)
    change Fintype.card {k : Fin n // k ∈ Set.range g} +
      Fintype.card {k : Fin n // k ∉ Set.range g} = n at h1
    rw [h2] at h1
    dsimp only [g] at h1
    omega
  have hprime_bound : ∀ P : Ideal (CCZ412KrullTools.Poly n), P.IsPrime → I ≤ P →
      ringKrullDim (CCZ412KrullTools.Poly n ⧸ P) ≤ ((n - r : ℕ) : WithBot ℕ∞) := by
    intro P hP hIP
    obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ (CCZ412KrullTools.Poly n ⧸ P)
    have hdim_s : ringKrullDim (CCZ412KrullTools.Poly n ⧸ P) = (s : WithBot ℕ∞) := by
      let : Algebra (MvPolynomial (Fin s) ℂ) (CCZ412KrullTools.Poly n ⧸ P) := g.toRingHom.toAlgebra
      have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (CCZ412KrullTools.Poly n ⧸ P) :=
        @Algebra.IsIntegral.of_finite _ _ _ _ _ hfin
      rw [← @ringKrullDim_eq_of_isIntegral_inj (MvPolynomial (Fin s) ℂ)
        (CCZ412KrullTools.Poly n ⧸ P) _ _ _ this hg,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    rw [hdim_s]
    have hs_le : s ≤ n - r := by
      have hlift : ∀ j : Fin s, ∃ q : CCZ412KrullTools.Poly n, Ideal.Quotient.mk P q = g (X j) :=
        fun j => Ideal.Quotient.mk_surjective (g (X j))
      choose q hq using hlift
      let W : ℕ := 1 + ∑ j : Fin s, (q j).support.sup (weightedDeg w)
      have hqW : ∀ j : Fin s, ∀ m ∈ (q j).support, weightedDeg w m ≤ W := by
        intro j m hm
        have h1 : weightedDeg w m ≤ (q j).support.sup (weightedDeg w) := Finset.le_sup hm
        have h2 : (q j).support.sup (weightedDeg w) ≤ ∑ l : Fin s, (q l).support.sup (weightedDeg w) :=
          Finset.single_le_sum (f := fun l => (q l).support.sup (weightedDeg w))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hgrowth : ∀ k : ℕ, k ^ s ≤ 2 ^ r * (s * k * W + 1) ^ (n - r) := by
        intro k
        let D : ℕ := s * k * W
        let Idx := Σ b : Fin r → Bool,
          ({x : Fin n // x ∉ Set.range (fun i : Fin r => if b i then u i else v i)} → Fin (D + 1))
        let monOf (idx : Idx) : Fin n →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun x =>
            if hx : x ∈ Set.range (fun i : Fin r => if idx.1 i then u i else v i) then 0
            else (idx.2 ⟨x, hx⟩).val
        let L : (Idx → ℂ) →ₗ[ℂ] (CCZ412KrullTools.Poly n ⧸ P) :=
          { toFun := fun a => ∑ idx : Idx, a idx • Ideal.Quotient.mk P (monomial (monOf idx) 1)
            map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun t a => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
        let U : Submodule ℂ (CCZ412KrullTools.Poly n ⧸ P) := LinearMap.range L
        have hred_mem : ∀ m : Fin n →₀ ℕ, weightedDeg w m ≤ D → IsReducedMon u v m →
            Ideal.Quotient.mk P (monomial m 1) ∈ U := by
          intro m hmD hred
          let b : Fin r → Bool := fun i => decide (m (u i) = 0)
          let cfun : {x : Fin n // x ∉ Set.range (fun i : Fin r => if b i then u i else v i)} →
              Fin (D + 1) := fun x => ⟨m x.val, Nat.lt_succ_of_le ((coord_le_weightedDeg hw m x.val).trans hmD)⟩
          let idx₀ : Idx := ⟨b, cfun⟩
          have hm_eq : monOf idx₀ = m := by
            ext x
            change (if hx : x ∈ Set.range (fun i : Fin r => if b i then u i else v i) then 0
              else (cfun ⟨x, hx⟩).val) = m x
            by_cases hx : x ∈ Set.range (fun i : Fin r => if b i then u i else v i)
            · rw [dite_eq_left hx]
              obtain ⟨i, rfl⟩ := hx
              by_cases hu0 : m (u i) = 0
              · simp [b, hu0]
              · have hv0 : m (v i) = 0 := (hred i).resolve_left hu0
                simp [b, hu0, hv0]
            · rw [dite_eq_right hx]
          refine ⟨Pi.single idx₀ 1, ?_⟩
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single idx₀]
          · simp [hm_eq]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact (h (Finset.mem_univ idx₀)).elim
        let expOf (e : Fin s → Fin k) : Fin s →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun j => (e j).val)
        have hexp_inj : Function.Injective expOf := by
          intro e₁ e₂ h
          funext j
          apply Fin.ext
          have := DFunLike.congr_fun h j
          simpa [expOf] using this
        let vec (e : Fin s → Fin k) : CCZ412KrullTools.Poly n ⧸ P :=
          g (monomial (expOf e) (1 : ℂ))
        have hli : LinearIndependent ℂ vec := by
          have hli0 : LinearIndependent ℂ (fun e : Fin s → Fin k => monomial (expOf e) (1 : ℂ)) :=
            (MvPolynomial.basisMonomials (Fin s) ℂ).linearIndependent.comp expOf hexp_inj
          exact hli0.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hg)
        have hmemU : ∀ e : Fin s → Fin k, vec e ∈ U := by
          intro e
          have hmon_prod : monomial (expOf e) (1 : ℂ) = ∏ j : Fin s, (X j : CCZ412KrullTools.Poly s) ^ (e j).val := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul]
            symm
            rw [← Finset.prod_subset (Finset.subset_univ (expOf e).support)]
            · apply Finset.prod_congr rfl; intro j _; rfl
            · intro j _ hj
              have h0 : (e j).val = 0 := by
                simpa [expOf, Finsupp.notMem_support_iff] using hj
              rw [h0, pow_zero]
          have hge : vec e = Ideal.Quotient.mk P (∏ j : Fin s, q j ^ (e j).val) := by
            simp only [vec, hmon_prod, map_prod, map_pow]
            apply Finset.prod_congr rfl
            intro j _
            rw [hq j]
          have hdeg : ∀ m ∈ (∏ j : Fin s, q j ^ (e j).val).support, weightedDeg w m ≤ D := by
            intro m hm
            have h1 := weightedDeg_prod_le w q W hqW (fun j => (e j).val) Finset.univ m hm
            have h2 : ∑ j : Fin s, (e j).val * W ≤ ∑ _j : Fin s, k * W :=
              Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right W (Nat.le_of_lt (e j).isLt))
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h2
            exact h1.trans h2
          obtain ⟨q₀, hq₀I, hq₀D, hq₀R⟩ := weighted_reduce_mod_span w u v hneq f c hc hlead D _ hdeg
          have hmk_eq : Ideal.Quotient.mk P (∏ j : Fin s, q j ^ (e j).val) = Ideal.Quotient.mk P q₀ := by
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            exact hIP hq₀I
          rw [hge, hmk_eq, q₀.as_sum, map_sum]
          refine Submodule.sum_mem U (fun m hm => ?_)
          have hsmul : Ideal.Quotient.mk P (monomial m (q₀.coeff m)) =
              q₀.coeff m • Ideal.Quotient.mk P (monomial m 1) := by
            have h1 : monomial m (q₀.coeff m) = q₀.coeff m • monomial m (1 : ℂ) := by
              simp [smul_monomial]
            rw [h1]
            exact map_smul (Ideal.Quotient.mkₐ ℂ P) (q₀.coeff m) (monomial m 1)
          rw [hsmul]
          exact U.smul_mem _ (hred_mem m (hq₀D m hm) (hq₀R m hm))
        let vecU : (Fin s → Fin k) → U := fun e => ⟨vec e, hmemU e⟩
        have hliU : LinearIndependent ℂ vecU := hli.of_comp U.subtype
        have hcard_le : Fintype.card (Fin s → Fin k) ≤ Module.finrank ℂ U :=
          hliU.fintype_card_le_finrank
        have hfin_U : Module.finrank ℂ U ≤ Fintype.card Idx := by
          calc
            Module.finrank ℂ U ≤ Module.finrank ℂ (Idx → ℂ) := LinearMap.finrank_range_le L
            _ = Fintype.card Idx := Module.finrank_pi ℂ
        have hcard_Idx : Fintype.card Idx = 2 ^ r * (D + 1) ^ (n - r) := by
          simp only [Idx, Fintype.card_sigma, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, hcompl_card, Finset.sum_const, Fintype.card_bool, smul_eq_mul]
        have hcard_dom : Fintype.card (Fin s → Fin k) = k ^ s := by
          simp [Fintype.card_pi, Finset.prod_const]
        rw [← hcard_dom, ← hcard_Idx]
        exact hcard_le.trans hfin_U
      by_contra hgt
      push Not at hgt
      let k : ℕ := 2 ^ r * (s * W + 1) ^ (n - r) + 1
      have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
      have hg_k := hgrowth k
      have hbase : s * k * W + 1 ≤ k * (s * W + 1) := by
        have : k * (s * W + 1) = s * k * W + k := by ring
        omega
      have hpow1 : (s * k * W + 1) ^ (n - r) ≤ k ^ (n - r) * (s * W + 1) ^ (n - r) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hbase (n - r)
      have hpow2 : k ^ (n - r + 1) ≤ k ^ s := Nat.pow_le_pow_right hk_pos hgt
      have hcomb : k * k ^ (n - r) ≤ (2 ^ r * (s * W + 1) ^ (n - r)) * k ^ (n - r) := by
        calc
          k * k ^ (n - r) = k ^ (n - r + 1) := by rw [pow_succ, mul_comm]
          _ ≤ k ^ s := hpow2
          _ ≤ 2 ^ r * (s * k * W + 1) ^ (n - r) := hg_k
          _ ≤ 2 ^ r * (k ^ (n - r) * (s * W + 1) ^ (n - r)) := Nat.mul_le_mul_left _ hpow1
          _ = (2 ^ r * (s * W + 1) ^ (n - r)) * k ^ (n - r) := by ring
      have hk_le : k ≤ 2 ^ r * (s * W + 1) ^ (n - r) :=
        Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos hk_pos)
      dsimp only [k] at hk_le
      omega
    exact_mod_cast hs_le
  rw [krullDim_le_iff, vanishingIdeal_zeroLocus_eq_radical (K := ℂ), ← ringKrullDim_quotient_radical]
  rw [quotientDim_eq_iSup_minimalPrimes]
  refine iSup₂_le fun P hP => ?_
  exact hprime_bound P hP.1.1 hP.1.2

/-- Explicit sum representation of `ccdPoly d v q` over the 18 index triples `(a, b, c)`. -/
private def ccdPolyTerm {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v)
    (t : Fin 3 × Fin 3 × Bool) : CCZ412KrullTools.Poly (d.choose 2 * v.choose 2) :=
  let p := quadFactors H V t.1 t.2.1 t.2.2
  let m : CCZ412KrullTools.Poly (d.choose 2 * v.choose 2) :=
    X (excIndexEquiv d v p.1) * X (excIndexEquiv d v p.2)
  if decide (t.1 = 1) ^^ decide (t.2.1 = 1) then -m else m

private theorem ccdPoly_eq_sum_terms {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v) :
    ccdPoly d v (orderedQuad H, orderedQuad V) = ∑ t : Fin 3 × Fin 3 × Bool, ccdPolyTerm H V t := by
  let F : Fin 3 → Fin 3 → MvPolynomial (DoubleExc d v) ℂ := fun a b =>
    if decide (a = 1) ^^ decide (b = 1) then
      -(X (quadFactors H V a b false).1 * X (quadFactors H V a b false).2 +
        X (quadFactors H V a b true).1 * X (quadFactors H V a b true).2)
    else
      X (quadFactors H V a b false).1 * X (quadFactors H V a b false).2 +
      X (quadFactors H V a b true).1 * X (quadFactors H V a b true).2
  have h1 (a b : Fin 3) :
      MvPolynomial.rename (excIndexEquiv d v) (F a b) =
      ccdPolyTerm H V (a, b, true) + ccdPolyTerm H V (a, b, false) := by
    dsimp only [F, ccdPolyTerm]
    by_cases hs : (decide (a = 1) ^^ decide (b = 1)) = true
    · simp only [hs, ite_true, map_neg, map_add, map_mul, rename_X]
      ring
    · simp only [hs, Bool.false_eq_true, ite_false, map_add, map_mul, rename_X]
      ring
  have hdef : quadSumOn H V (fun u w => (X u * X w : MvPolynomial (DoubleExc d v) ℂ)) =
      (F 0 0 + F 0 1 + F 0 2) + (F 1 0 + F 1 1 + F 1 2) + (F 2 0 + F 2 1 + F 2 2) := rfl
  rw [ccdPoly, ccdQuad_eq_quadSum]
  change MvPolynomial.rename (excIndexEquiv d v)
    (quadSumOn ((orderedQuad H).val.orderEmbOfFin (orderedQuad H).property)
      ((orderedQuad V).val.orderEmbOfFin (orderedQuad V).property)
      (fun u w => MvPolynomial.X u * MvPolynomial.X w)) = _
  rw [orderedQuad_order, orderedQuad_order, hdef]
  simp only [map_add, h1, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]

private theorem ccdPoly_leading_split {d v : ℕ} (H : Fin 4 ↪o Fin d) (V : Fin 4 ↪o Fin v)
    (w : Fin (d.choose 2 * v.choose 2) → ℕ)
    (u₀ v₀ : Fin (d.choose 2 * v.choose 2))
    (t₀ : Fin 3 × Fin 3 × Bool)
    (ht₀ : let p := quadFactors H V t₀.1 t₀.2.1 t₀.2.2
           (excIndex p.1, excIndex p.2) = (u₀.val, v₀.val))
    (hstrict : ∀ t : Fin 3 × Fin 3 × Bool, t ≠ t₀ →
      let p := quadFactors H V t.1 t.2.1 t.2.2
      w (excIndexEquiv d v p.1) + w (excIndexEquiv d v p.2) < w u₀ + w v₀) :
    ∃ (c₀ : ℂ) (tail : CCZ412KrullTools.Poly (d.choose 2 * v.choose 2)),
      c₀ ≠ 0 ∧
      ccdPoly d v (orderedQuad H, orderedQuad V) =
        C c₀ * monomial (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) 1 + tail ∧
      ∀ m ∈ tail.support,
        weightedDeg w m < weightedDeg w (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) := by
  classical
  let sgn : Bool := decide (t₀.1 = 1) ^^ decide (t₀.2.1 = 1)
  let c₀ : ℂ := if sgn then -1 else 1
  let tail : CCZ412KrullTools.Poly (d.choose 2 * v.choose 2) :=
    ∑ t ∈ Finset.univ.erase t₀, ccdPolyTerm H V t
  refine ⟨c₀, tail, by unfold c₀; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [ccdPoly_eq_sum_terms, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
    congr 1
    have hp1 : excIndexEquiv d v (quadFactors H V t₀.1 t₀.2.1 t₀.2.2).1 = u₀ :=
      Fin.ext (congrArg Prod.fst ht₀)
    have hp2 : excIndexEquiv d v (quadFactors H V t₀.1 t₀.2.1 t₀.2.2).2 = v₀ :=
      Fin.ext (congrArg Prod.snd ht₀)
    have hmon : (X u₀ * X v₀ : CCZ412KrullTools.Poly (d.choose 2 * v.choose 2)) =
        monomial (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) 1 := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    simp only [ccdPolyTerm, hp1, hp2, hmon, c₀, sgn]
    split_ifs <;> simp
  · intro m hm
    obtain ⟨t, ht, hmt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hne : t ≠ t₀ := (Finset.mem_erase.mp ht).1
    have hdeg_lead : weightedDeg w (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) = w u₀ + w v₀ := by
      rw [weightedDeg_add, weightedDeg_single, weightedDeg_single, one_mul, one_mul]
    rw [hdeg_lead]
    let p := quadFactors H V t.1 t.2.1 t.2.2
    have hterm_mon : m = Finsupp.single (excIndexEquiv d v p.1) 1 +
        Finsupp.single (excIndexEquiv d v p.2) 1 := by
      have hX : (X (excIndexEquiv d v p.1) * X (excIndexEquiv d v p.2) :
          CCZ412KrullTools.Poly (d.choose 2 * v.choose 2)) =
          monomial (Finsupp.single (excIndexEquiv d v p.1) 1 +
            Finsupp.single (excIndexEquiv d v p.2) 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      dsimp only [ccdPolyTerm] at hmt
      rw [hX] at hmt
      split_ifs at hmt
      · rw [MvPolynomial.support_neg] at hmt
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmt)
      · exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmt)
    rw [hterm_mon, weightedDeg_add, weightedDeg_single, weightedDeg_single, one_mul, one_mul]
    exact hstrict t hne

private def idEmb4 : Fin 4 ↪o Fin 4 := RelEmbedding.refl (· ≤ ·)

private def z48WeightNat (i : ℕ) : ℕ :=
  if i = 0 ∨ i = 35 then 2 else 1

private def z49WeightNat (i : ℕ) : ℕ :=
  match i with
  | 0 | 17 | 43 | 55 => 6
  | 5 | 50 => 4
  | 9 | 51 => 5
  | 8 | 58 => 3
  | _ => 1

/-- Formal complete-intersection Krull dimension equality for `Z(4,8)`:
`krullDim 36 (ccdZeroLocus 4 4) = 35`. -/
theorem z48_complete_intersection_krullDim :
    krullDim 36 (ccdZeroLocus 4 4) = 35 := by
  apply le_antisymm
  · let w : Fin 36 → ℕ := fun j => z48WeightNat j.val
    let u : Fin 1 → Fin 36 := fun _ => ⟨0, by decide⟩
    let v : Fin 1 → Fin 36 := fun _ => ⟨35, by decide⟩
    let q : Fin 1 → QuadExc 4 4 := fun _ => (orderedQuad idEmb4, orderedQuad idEmb4)
    have hq_surj : Function.Surjective q := by
      intro x
      refine ⟨0, ?_⟩
      have hc : Fintype.card (QuadExc 4 4) = 1 := by rw [card_quadExc]; decide
      have : Subsingleton (QuadExc 4 4) := Fintype.card_le_one_iff_subsingleton.mp hc.le
      exact Subsingleton.elim _ _
    have hspan : Ideal.span (Set.range (fun i : Fin 1 => ccdPoly 4 4 (q i))) =
        Ideal.span (Set.range (ccdPoly 4 4)) := by
      rw [show (fun i : Fin 1 => ccdPoly 4 4 (q i)) = ccdPoly 4 4 ∘ q from rfl,
        Set.range_comp, hq_surj.range_eq, Set.image_univ]
    have ht₀_check :
        (let p := quadFactors idEmb4 idEmb4 0 0 false
         (excIndex p.1, excIndex p.2) = (0, 35)) ∧
        (∀ (a b : Fin 3) (c : Bool), (a, b, c) ≠ (0, 0, false) →
          let p := quadFactors idEmb4 idEmb4 a b c
          z48WeightNat (excIndex p.1) + z48WeightNat (excIndex p.2) <
            z48WeightNat 0 + z48WeightNat 35) := by
      decide +kernel
    have hsplit := ccdPoly_leading_split (d := 4) (v := 4)
      idEmb4 idEmb4 w (u 0) (v 0) (0, 0, false)
      ht₀_check.1 (fun t ht => ht₀_check.2 t.1 t.2.1 t.2.2 ht)
    obtain ⟨c₀, tail, hc₀, hlead₀, htail₀⟩ := hsplit
    rw [ccdZeroLocus_eq_zeroLocus, ← hspan]
    exact krullDim_zeroLocus_le_of_disjoint_leading w (fun j => by
        dsimp only [w, z48WeightNat]; split_ifs <;> omega) u v
      (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => by decide)
      (fun i => ccdPoly 4 4 (q i)) (fun _ => c₀) (fun _ => hc₀)
      (fun i => by rw [Subsingleton.elim i 0]; exact ⟨tail, hlead₀, htail₀⟩)
  · exact ccdZeroLocus_krullDim_ge_expected 4 4

private def z49QuadEmb (i : Fin 5) : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb (Fin.rev i)

private def z49LeadTriple : Fin 5 → Fin 3 × Fin 3 × Bool :=
  ![(0, 1, true), (0, 0, false), (0, 0, true), (1, 2, true), (0, 1, true)]

/-- Formal complete-intersection Krull dimension equality for `Z(4,9)`:
`krullDim 60 (ccdZeroLocus 4 5) = 55`. -/
theorem z49_complete_intersection_krullDim :
    krullDim 60 (ccdZeroLocus 4 5) = 55 := by
  apply le_antisymm
  · let w : Fin 60 → ℕ := fun j => z49WeightNat j.val
    let u : Fin 5 → Fin 60 := fun i => ⟨(z49Leading i).1, by fin_cases i <;> decide⟩
    let v : Fin 5 → Fin 60 := fun i => ⟨(z49Leading i).2, by fin_cases i <;> decide⟩
    let q : Fin 5 → QuadExc 4 5 := fun i => (orderedQuad idEmb4, orderedQuad (z49QuadEmb i))
    have hq_surj : Function.Surjective q := by
      have hinj : Function.Injective q := by
        intro i j hij
        have he := congrArg (fun x : QuadExc 4 5 => x.2.val.orderEmbOfFin x.2.property) hij
        dsimp only [q] at he
        rw [orderedQuad_order, orderedQuad_order] at he
        by_contra hne
        have hrev : Fin.rev i ≠ Fin.rev j := fun h => hne (Fin.rev_injective h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hrev
        have hmem := DFunLike.congr_fun he k
        dsimp only [z49QuadEmb] at hmem
        rw [Fin.succAboveOrderEmb_apply, Fin.succAboveOrderEmb_apply, hk] at hmem
        exact Fin.succAbove_ne (Fin.rev i) k hmem
      refine ((Fintype.bijective_iff_injective_and_card q).2 ⟨hinj, ?_⟩).2
      rw [Fintype.card_fin, card_quadExc]
      decide
    have hspan : Ideal.span (Set.range (fun i : Fin 5 => ccdPoly 4 5 (q i))) =
        Ideal.span (Set.range (ccdPoly 4 5)) := by
      rw [show (fun i : Fin 5 => ccdPoly 4 5 (q i)) = ccdPoly 4 5 ∘ q from rfl,
        Set.range_comp, hq_surj.range_eq, Set.image_univ]
    have hcheck :
        (∀ i : Fin 5,
          let t₀ := z49LeadTriple i
          let p := quadFactors idEmb4 (z49QuadEmb i) t₀.1 t₀.2.1 t₀.2.2
          (excIndex p.1, excIndex p.2) = z49Leading i) ∧
        (∀ (i : Fin 5) (a b : Fin 3) (c : Bool), (a, b, c) ≠ z49LeadTriple i →
          let p := quadFactors idEmb4 (z49QuadEmb i) a b c
          z49WeightNat (excIndex p.1) + z49WeightNat (excIndex p.2) <
            z49WeightNat (z49Leading i).1 + z49WeightNat (z49Leading i).2) := by
      decide +kernel
    have hsplit : ∀ i : Fin 5, ∃ (c₀ : ℂ) (tail : CCZ412KrullTools.Poly 60),
        c₀ ≠ 0 ∧
        ccdPoly 4 5 (q i) =
          C c₀ * monomial (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) 1 + tail ∧
        ∀ m ∈ tail.support,
          weightedDeg w m < weightedDeg w (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) := by
      intro i
      exact ccdPoly_leading_split (d := 4) (v := 5)
        idEmb4 (z49QuadEmb i) w (u i) (v i) (z49LeadTriple i)
        (hcheck.1 i) (fun t ht => hcheck.2 i t.1 t.2.1 t.2.2 ht)
    choose c hc_all using hsplit
    have hdisj : ∀ i j : Fin 5, i ≠ j → u i ≠ u j ∧ u i ≠ v j ∧ v i ≠ u j ∧ v i ≠ v j := by
      intro i j hne
      have hc := (z49_weight_certificate.2.2.1 i j).resolve_left hne
      refine ⟨fun h => hc.1 (congrArg Fin.val h), fun h => hc.2.1 (congrArg Fin.val h),
        fun h => hc.2.2.1 (congrArg Fin.val h), fun h => hc.2.2.2 (congrArg Fin.val h)⟩
    have hneq : ∀ i : Fin 5, u i ≠ v i := fun i h =>
      z49_weight_certificate.2.2.2 i (congrArg Fin.val h)
    rw [ccdZeroLocus_eq_zeroLocus, ← hspan]
    exact krullDim_zeroLocus_le_of_disjoint_leading w (fun j => by
        dsimp only [w, z49WeightNat]; split <;> omega) u v hdisj hneq
      (fun i => ccdPoly 4 5 (q i)) c (fun i => (hc_all i).choose_spec.1)
      (fun i => ⟨(hc_all i).choose, (hc_all i).choose_spec.2.1, (hc_all i).choose_spec.2.2⟩)
  · exact ccdZeroLocus_krullDim_ge_expected 4 5

/-! ### Section 4B: Shared stratification tools and `Z(4,10)` CI Krull equality -/

/-- Any proper hypersurface `{x | eval x p = 0}` (`p ≠ 0`) in `ℂ^n` has Krull dimension `≤ n - 1`. -/
private theorem krullDim_hypersurface_le {n : ℕ} (p : CCZ412KrullTools.Poly n) (hp : p ≠ 0) :
    krullDim n {x : Point n | MvPolynomial.eval x p = 0} ≤ n - 1 := by
  let S : Set (Point n) := {x : Point n | MvPolynomial.eval x p = 0}
  have hpI : p ∈ vanishingIdeal ℂ S := fun x hx => by
    rw [aeval_eq_eval]
    exact hx
  rw [krullDim_le_iff, quotientDim_eq_iSup_minimalPrimes]
  refine iSup₂_le fun P hP => ?_
  have hPprime : P.IsPrime := hP.1.1
  have hPne : P ≠ ⊥ := fun hbot => hp (by
    have hmem : p ∈ (⊥ : Ideal (CCZ412KrullTools.Poly n)) := hbot ▸ hP.1.2 hpI
    exact Ideal.mem_bot.mp hmem)
  rw [ringKrullDim_quotient]
  refine iSup_le fun L => ?_
  let f : PrimeSpectrum (CCZ412KrullTools.Poly n) := ⟨⊥, Ideal.isPrime_bot⟩
  let L' : LTSeries (PrimeSpectrum (CCZ412KrullTools.Poly n)) :=
    L.map (fun q => q.val) (fun _ _ h => h)
  have hlt : f < L'.head := by
    change (⊥ : Ideal (CCZ412KrullTools.Poly n)) < L.head.val.asIdeal
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hPne) L.head.property
  let L'' := L'.cons f hlt
  have hlen : (L''.length : WithBot ℕ∞) ≤ ringKrullDim (CCZ412KrullTools.Poly n) :=
    le_iSup (fun s : LTSeries (PrimeSpectrum (CCZ412KrullTools.Poly n)) => (s.length : WithBot ℕ∞)) L''
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hlen
  have hlen' : L.length + 1 ≤ n := by
    have h1 : L''.length = L.length + 1 := RelSeries.cons_length L' f hlt
    rw [h1] at hlen
    exact Nat.cast_le.mp (WithBot.coe_le_coe.mp hlen)
  have hle : L.length ≤ n - 1 := by omega
  exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle)

/-- General corank-stratification upper bound for linear fibers `{(x, y) ∈ B × ℂ^m | M(x) y = 0}`
controlled by a dual incidence cone `I_cone ⊆ ℂ^(n + q)`. -/
private theorem linear_fiber_corank_bound {n m q K : ℕ} (hqm : q ≤ m)
    (B : Set (Point n)) (M : Point n → Matrix (Fin q) (Fin m) ℂ)
    (hpoly : ∀ i j, ∃ p : CCZ412KrullTools.Poly n, ∀ x, MvPolynomial.eval x p = M x i j)
    (I_cone : Set (Point (n + q)))
    (hinc : ∀ x ∈ B, ∀ α : Point q, α ≠ 0 → (M x)ᵀ *ᵥ α = 0 → Fin.append x α ∈ I_cone)
    (hK : krullDim (n + q) I_cone ≤ K) :
    krullDim (n + m) (linearFiber B M) ≤ max (krullDim n B + (m - q)) (K + (m - q)) := by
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
      have hB : krullDim n (stratum c) ≤ krullDim n B := krullDim_mono n (fun _ hx => hx.1)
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
        have hdim_c : krullDim n (stratum c) + c.val ≤ K :=
          hge.trans ((hrem.symm ▸ krullDim_mono (n + q) hsub).trans hK)
        have hd_le : m - q + c.val ≤ m := by have := c.isLt; omega
        have hfib := linear_fiber_krullDim_le (stratum c) M hpoly hd_le (fun x hx => by
          have := hx.2; omega)
        have harith : krullDim n (stratum c) + (m - q + c.val) ≤ K + (m - q) := by omega
        exact hfib.trans (harith.trans (le_max_right _ _))

/-- Canonical alternating-form block matrix of rank `2 * r` inside `n × n`. -/
private def stdSkew (n r : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i.val < 2 * r ∧ j.val < 2 * r then
      if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
      else if j.val % 2 = 0 ∧ i.val = j.val + 1 then -1
      else 0
    else 0

/-- Elementary congruence normal form for alternating matrices over `ℂ`:
every skew-symmetric `n × n` matrix `A` (`Aᵀ = -A`) is congruent to `stdSkew n r` for some
`2 * r ≤ n`. -/
private theorem exists_skew_congruence :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), Aᵀ = -A →
      ∃ (P : Matrix (Fin n) (Fin n) ℂ) (r : ℕ),
        P.det ≠ 0 ∧ 2 * r ≤ n ∧ Pᵀ * A * P = stdSkew n r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA
    have hdiag : ∀ i : Fin n, A i i = 0 := by
      intro i
      have hi := congrFun (congrFun hA i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
      have h2 : (2 : ℂ) * A i i = 0 := by linear_combination hi
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hskew : ∀ i j : Fin n, A j i = -A i j := fun i j => congrFun (congrFun hA i) j
    by_cases hzero : A = 0
    · refine ⟨1, 0, by simp, by omega, ?_⟩
      ext i j
      simp [hzero, stdSkew]
    · have hex : ∃ a b : Fin n, A a b ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hzero (Matrix.ext hall)
      obtain ⟨a, b, hab⟩ := hex
      have hne : a ≠ b := fun h => hab (h ▸ hdiag a)
      have hn2 : 2 ≤ n := by
        have h1 := a.isLt; have h2 := b.isLt
        by_contra hlt
        have ha0 : a.val = 0 := by omega
        have hb0 : b.val = 0 := by omega
        exact hne (Fin.ext (ha0.trans hb0.symm))
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      let b' : Fin n := (Equiv.swap i0 a).symm b
      have hb'0 : b' ≠ i0 := by
        intro h
        have := congrArg (Equiv.swap i0 a) h
        simp only [b', Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
        exact hne this.symm
      let σ : Equiv.Perm (Fin n) := (Equiv.swap i1 b').trans (Equiv.swap i0 a)
      have hσ0 : σ i0 = a := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi01 hb'0.symm,
          Equiv.swap_apply_left]
      have hσ1 : σ i1 = b := by
        simp only [σ, Equiv.trans_apply, Equiv.swap_apply_left, b', Equiv.apply_symm_apply]
      let P₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = σ j then 1 else 0
      have hP₁_det : P₁.det ≠ 0 := by
        have hperm : P₁ = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id σ := by
          ext i j; simp [P₁, Matrix.one_apply]
        rw [hperm, Matrix.det_permute', Matrix.det_one, mul_one]
        exact (Int.cast_ne_zero (α := ℂ)).mpr (Units.ne_zero (Equiv.Perm.sign σ))
      let A₁ : Matrix (Fin n) (Fin n) ℂ := P₁ᵀ * A * P₁
      have hA₁_entry : ∀ i j : Fin n, A₁ i j = A (σ i) (σ j) := by
        intro i j
        simp only [A₁, Matrix.mul_apply, Matrix.transpose_apply, P₁, Matrix.of_apply]
        rw [Finset.sum_eq_single (σ j)]
        · simp only [ite_true, mul_one]
          rw [Finset.sum_eq_single (σ i)]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hA₁_01 : A₁ i0 i1 ≠ 0 := by rw [hA₁_entry, hσ0, hσ1]; exact hab
      let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => if i = i1 then (A₁ i0 i1)⁻¹ else 1)
      have hD_det : D.det ≠ 0 := by
        rw [Matrix.det_diagonal]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        split_ifs
        · exact inv_ne_zero hA₁_01
        · exact one_ne_zero
      let A₂ : Matrix (Fin n) (Fin n) ℂ := Dᵀ * A₁ * D
      have hA₂_skew : ∀ i j : Fin n, A₂ j i = -A₂ i j := by
        intro i j
        have hT : A₂ᵀ = -A₂ := by
          simp only [A₂, A₁, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        exact congrFun (congrFun hT i) j
      have hA₂_00 : A₂ i0 i0 = 0 := by
        have h := hA₂_skew i0 i0
        have h2 : (2 : ℂ) * A₂ i0 i0 = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hA₂_11 : A₂ i1 i1 = 0 := by
        have h := hA₂_skew i1 i1
        have h2 : (2 : ℂ) * A₂ i1 i1 = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hA₂_01 : A₂ i0 i1 = 1 := by
        simp only [A₂, D, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
          hi01, ite_false, ite_true, one_mul, mul_inv_cancel₀ hA₁_01]
      have hA₂_10 : A₂ i1 i0 = -1 := by rw [hA₂_skew i0 i1, hA₂_01]
      let E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
        if i = j then 1
        else if i = i0 ∧ 2 ≤ j.val then A₂ i1 j
        else if i = i1 ∧ 2 ≤ j.val then -A₂ i0 j
        else 0
      have hE_tri : E.BlockTriangular id := by
        intro i j hij
        have hne_ij : i ≠ j := ne_of_gt hij
        have hi_lt : j.val < i.val := hij
        simp only [E, Matrix.of_apply, hne_ij, ite_false]
        split_ifs with h1 h2
        · exfalso; have h1a := congrArg Fin.val h1.1; have h1b := h1.2; dsimp only [i0] at h1a; omega
        · exfalso; have h2a := congrArg Fin.val h2.1; have h2b := h2.2; dsimp only [i1] at h2a; omega
        · rfl
      have hE_det : E.det ≠ 0 := by
        rw [Matrix.det_of_isUpperTriangular hE_tri]
        simp [E]
      let A₃ : Matrix (Fin n) (Fin n) ℂ := Eᵀ * A₂ * E
      have hA₃_skew : A₃ᵀ = -A₃ := by
        simp only [A₃, A₂, A₁, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have hE_col0 : ∀ k : Fin n, E k i0 = if k = i0 then 1 else 0 := by
        intro k
        simp only [E, Matrix.of_apply]
        by_cases hk : k = i0
        · simp [hk]
        · have h0 : ¬ 2 ≤ i0.val := by dsimp only [i0]; omega
          simp [hk, h0]
      have hE_col1 : ∀ k : Fin n, E k i1 = if k = i1 then 1 else 0 := by
        intro k
        simp only [E, Matrix.of_apply]
        by_cases hk : k = i1
        · simp [hk]
        · have h1 : ¬ 2 ≤ i1.val := by dsimp only [i1]; omega
          simp [hk, h1]
      have hE_col_ge : ∀ j : Fin n, 2 ≤ j.val → ∀ k : Fin n,
          E k j = (if k = j then 1 else 0) + (if k = i0 then A₂ i1 j else 0) +
            (if k = i1 then -A₂ i0 j else 0) := by
        intro j hj k
        have hj0 : i0 ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega
        have hj1 : i1 ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [i1] at this; omega
        simp only [E, Matrix.of_apply]
        by_cases hkj : k = j
        · subst hkj; simp [hj0.symm, hj1.symm]
        · by_cases hk0 : k = i0
          · subst hk0; simp [hj0, hi01, hj]
          · by_cases hk1 : k = i1
            · subst hk1; simp [hj1, hi01.symm, hj]
            · simp [hkj, hk0, hk1]
      have hsum_ite (f : Fin n → ℂ) (x₀ : Fin n) (c : ℂ) :
          (∑ x : Fin n, f x * (if x = x₀ then c else 0)) = f x₀ * c := by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsum_ite_l (f : Fin n → ℂ) (x₀ : Fin n) (c : ℂ) :
          (∑ x : Fin n, (if x = x₀ then c else 0) * f x) = c * f x₀ := by
        rw [Finset.sum_eq_single x₀]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hA₃_0j : ∀ j : Fin n, A₃ i0 j = if j = i1 then 1 else 0 := by
        intro j
        have hmul0 : ∀ l : Fin n, (Eᵀ * A₂) i0 l = A₂ i0 l := by
          intro l
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hE_col0]
          rw [hsum_ite_l, one_mul]
        simp only [A₃, Matrix.mul_apply, hmul0]
        by_cases hj0 : j = i0
        · subst hj0
          simp only [hE_col0, hi01, ite_false]
          rw [hsum_ite, mul_one, hA₂_00]
        · by_cases hj1 : j = i1
          · subst hj1
            simp only [hE_col1, ite_true]
            rw [hsum_ite, mul_one, hA₂_01]
          · have hj2 : 2 ≤ j.val := by
              have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
              omega
            simp only [hj1, ite_false, hE_col_ge j hj2, mul_add, Finset.sum_add_distrib,
              hsum_ite, hA₂_00, hA₂_01]
            ring
      have hA₃_1j : ∀ j : Fin n, A₃ i1 j = if j = i0 then -1 else 0 := by
        intro j
        have hmul1 : ∀ l : Fin n, (Eᵀ * A₂) i1 l = A₂ i1 l := by
          intro l
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hE_col1]
          rw [hsum_ite_l, one_mul]
        simp only [A₃, Matrix.mul_apply, hmul1]
        by_cases hj0 : j = i0
        · subst hj0
          simp only [hE_col0, ite_true]
          rw [hsum_ite, mul_one, hA₂_10]
        · by_cases hj1 : j = i1
          · subst hj1
            simp only [hE_col1, hi01.symm, ite_false]
            rw [hsum_ite, mul_one, hA₂_11]
          · have hj2 : 2 ≤ j.val := by
              have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
              omega
            simp only [hj0, ite_false, hE_col_ge j hj2, mul_add, Finset.sum_add_distrib,
              hsum_ite, hA₂_10, hA₂_11]
            ring
      let m := n - 2
      have hm_lt : m < n := by omega
      let shift : Fin m → Fin n := fun k => ⟨k.val + 2, by omega⟩
      let B : Matrix (Fin m) (Fin m) ℂ := A₃.submatrix shift shift
      have hB_skew : Bᵀ = -B := by
        ext i j
        simpa [B] using congrFun (congrFun hA₃_skew (shift i)) (shift j)
      obtain ⟨Q, r', hQ_det, hr', hQ_eq⟩ := ih m hm_lt B hB_skew
      let Q' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
        if hi : i.val < 2 then if i = j then 1 else 0
        else if hj : j.val < 2 then 0
        else Q ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
      have hQ'_det : Q'.det ≠ 0 := by
        let e : Fin 2 ⊕ Fin m ≃ Fin n :=
          { toFun := fun x => match x with
              | Sum.inl k => ⟨k.val, by omega⟩
              | Sum.inr k => ⟨k.val + 2, by omega⟩
            invFun := fun i => if h : i.val < 2 then Sum.inl ⟨i.val, h⟩
              else Sum.inr ⟨i.val - 2, by omega⟩
            left_inv := fun x => by
              cases x with
              | inl k => simp [k.isLt]
              | inr k =>
                have h : ¬ k.val + 2 < 2 := by omega
                simp [h]
            right_inv := fun i => by
              by_cases h : i.val < 2
              · simp [h]
              · simp only [dite_eq_right h]; apply Fin.ext; dsimp only; omega }
        have hblk : Q'.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 Q := by
          ext x y
          cases x with
          | inl a =>
            cases y with
            | inl b =>
              change (if hi : a.val < 2 then if (⟨a.val, by omega⟩ : Fin n) = ⟨b.val, by omega⟩ then 1 else 0 else _) = _
              simp only [dite_eq_left a.isLt, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.ext_iff]
            | inr b =>
              have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val + 2, by omega⟩ := by
                intro h; have hv : a.val = b.val + 2 := congrArg Fin.val h; have ha := a.isLt; omega
              change (if hi : a.val < 2 then if (⟨a.val, by omega⟩ : Fin n) = ⟨b.val + 2, by omega⟩ then 1 else 0 else _) = 0
              simp only [dite_eq_left a.isLt, hne, ite_false]
          | inr a =>
            cases y with
            | inl b =>
              have ha : ¬ a.val + 2 < 2 := by omega
              simp only [Matrix.submatrix_apply, Q', Matrix.of_apply, e, Equiv.coe_fn_mk,
                dite_eq_right ha, dite_eq_left b.isLt, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            | inr b =>
              have ha : ¬ a.val + 2 < 2 := by omega
              have hb : ¬ b.val + 2 < 2 := by omega
              simp only [Matrix.submatrix_apply, Q', Matrix.of_apply, e, Equiv.coe_fn_mk,
                dite_eq_right ha, dite_eq_right hb, Matrix.fromBlocks_apply₂₂]
              have ha' : (⟨a.val + 2 - 2, by omega⟩ : Fin m) = a := Fin.ext (by dsimp only; omega)
              have hb' : (⟨b.val + 2 - 2, by omega⟩ : Fin m) = b := Fin.ext (by dsimp only; omega)
              rw [ha', hb']
        have hdet_eq : Q'.det = Q.det := by
          rw [← Matrix.det_submatrix_equiv_self e Q', hblk, Matrix.det_fromBlocks_zero₂₁,
            Matrix.det_one, one_mul]
        rw [hdet_eq]
        exact hQ_det
      refine ⟨P₁ * D * E * Q', r' + 1, ?_, by omega, ?_⟩
      · simp only [Matrix.det_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP₁_det hD_det) hE_det) hQ'_det
      · have hprod : (P₁ * D * E * Q')ᵀ * A * (P₁ * D * E * Q') = Q'ᵀ * A₃ * Q' := by
          simp only [A₃, A₂, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hprod]
        ext i j
        have hA₃_j0 : ∀ k : Fin n, A₃ k i0 = if k = i1 then -1 else 0 := fun k => by
          have := congrFun (congrFun hA₃_skew i0) k
          simp only [Matrix.transpose_apply, Matrix.neg_apply, hA₃_0j] at this
          split_ifs at this ⊢ <;> linear_combination this
        have hA₃_j1 : ∀ k : Fin n, A₃ k i1 = if k = i0 then 1 else 0 := fun k => by
          have := congrFun (congrFun hA₃_skew i1) k
          simp only [Matrix.transpose_apply, Matrix.neg_apply, hA₃_1j] at this
          split_ifs at this ⊢ <;> linear_combination this
        have hQ'_top : ∀ (a : Fin n), a.val < 2 → ∀ b : Fin n, Q' b a = if b = a then 1 else 0 := by
          intro a ha b
          simp only [Q', Matrix.of_apply]
          by_cases hb : b.val < 2
          · simp [hb]
          · have hba : b ≠ a := fun h => hb (h ▸ ha)
            simp [hb, ha, hba]
        have hQ'_row_top : ∀ (a : Fin n), a.val < 2 → ∀ b : Fin n, Q' a b = if a = b then 1 else 0 := by
          intro a ha b
          simp only [Q', Matrix.of_apply, dite_eq_left ha]
        have hi0_lt : i0.val < 2 := by dsimp only [i0]; omega
        have hi1_lt : i1.val < 2 := by dsimp only [i1]; omega
        by_cases hi : i.val < 2
        · have hrow : ∀ l : Fin n, (Q'ᵀ * A₃) i l = A₃ i l := by
            intro l
            simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ'_top i hi]
            rw [hsum_ite_l, one_mul]
          simp only [Matrix.mul_apply, hrow]
          have hi_cases : i = i0 ∨ i = i1 := by
            by_cases h0 : i.val = 0
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (show i.val = 1 by omega))
          by_cases hj : j.val < 2
          · simp only [hQ'_top j hj, hsum_ite, mul_one]
            rcases hi_cases with rfl | rfl
            · rw [hA₃_0j]
              simp only [stdSkew, Matrix.of_apply, Fin.ext_iff]
              have h0v : i0.val = 0 := rfl
              have h1v : i1.val = 1 := rfl
              by_cases hj1 : j.val = 1
              · simp [h0v, h1v, hj1]; omega
              · simp [h0v, h1v, hj1]
            · rw [hA₃_1j]
              simp only [stdSkew, Matrix.of_apply, Fin.ext_iff]
              have h0v : i0.val = 0 := rfl
              have h1v : i1.val = 1 := rfl
              by_cases hj0 : j.val = 0
              · simp [h0v, h1v, hj0]; omega
              · simp [h0v, h1v, hj0]
          · have hsum0 : ∑ k : Fin n, A₃ i k * Q' k j = 0 := by
              apply Finset.sum_eq_zero
              intro k _
              rcases hi_cases with rfl | rfl
              · rw [hA₃_0j]
                by_cases hk : k = i1
                · subst hk
                  have hne : i1 ≠ j := fun h => hj (h ▸ hi1_lt)
                  simp [hQ'_row_top i1 hi1_lt j, hne]
                · simp [hk]
              · rw [hA₃_1j]
                by_cases hk : k = i0
                · subst hk
                  have hne : i0 ≠ j := fun h => hj (h ▸ hi0_lt)
                  simp [hQ'_row_top i0 hi0_lt j, hne]
                · simp [hk]
            rw [hsum0]
            simp only [stdSkew, Matrix.of_apply]
            have : ¬ (j.val < 2) := hj
            split_ifs <;> first | rfl | omega
        · by_cases hj : j.val < 2
          · have hsum0 : (Q'ᵀ * A₃ * Q') i j = 0 := by
              simp only [Matrix.mul_apply, hQ'_top j hj, hsum_ite, mul_one]
              apply Finset.sum_eq_zero
              intro k _
              have hj_cases : j = i0 ∨ j = i1 := by
                by_cases h0 : j.val = 0
                · exact Or.inl (Fin.ext h0)
                · exact Or.inr (Fin.ext (show j.val = 1 by omega))
              rcases hj_cases with rfl | rfl
              · rw [hA₃_j0]
                by_cases hk : k = i1
                · subst hk
                  have hne : i1 ≠ i := fun h => hi (h ▸ hi1_lt)
                  simp [hQ'_row_top i1 hi1_lt i, hne]
                · simp [hk]
              · rw [hA₃_j1]
                by_cases hk : k = i0
                · subst hk
                  have hne : i0 ≠ i := fun h => hi (h ▸ hi0_lt)
                  simp [hQ'_row_top i0 hi0_lt i, hne]
                · simp [hk]
            rw [hsum0]
            simp only [stdSkew, Matrix.of_apply]
            split_ifs <;> first | rfl | omega
          · let i' : Fin m := ⟨i.val - 2, by omega⟩
            let j' : Fin m := ⟨j.val - 2, by omega⟩
            have hQ'_bot (a b : Fin n) (ha : ¬ a.val < 2) (hb : ¬ b.val < 2) :
                Q' a b = Q ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ := by
              simp only [Q', Matrix.of_apply, dite_eq_right ha, dite_eq_right hb]
            have hblk_mul : (Q'ᵀ * A₃ * Q') i j = (Qᵀ * B * Q) i' j' := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
              have hsplit_sum : ∀ f : Fin n → ℂ, (∀ k : Fin n, k.val < 2 → f k = 0) →
                  ∑ k : Fin n, f k = ∑ k : Fin m, f (shift k) := by
                intro f hf
                let S : Finset (Fin n) := Finset.univ.image shift
                have hcompl : ∑ k : Fin n, f k = ∑ k ∈ S, f k := by
                  symm
                  apply Finset.sum_subset (Finset.subset_univ S)
                  intro k _ hk
                  apply hf k
                  by_contra hge
                  apply hk
                  exact Finset.mem_image.mpr ⟨⟨k.val - 2, by omega⟩, Finset.mem_univ _,
                    Fin.ext (by dsimp only [shift]; omega)⟩
                rw [hcompl, Finset.sum_image]
                intro a _ b _ hab
                exact Fin.ext (by have := congrArg Fin.val hab; dsimp only [shift] at this; omega)
              rw [hsplit_sum]
              · apply Finset.sum_congr rfl; intro l _
                have hl2 : ¬ (shift l).val < 2 := by dsimp only [shift]; omega
                congr 1
                · rw [hsplit_sum]
                  · apply Finset.sum_congr rfl; intro k _
                    have hk2 : ¬ (shift k).val < 2 := by dsimp only [shift]; omega
                    rw [hQ'_bot (shift k) i hk2 hi]
                    have hk_eq : (⟨(shift k).val - 2, by omega⟩ : Fin m) = k :=
                      Fin.ext (by dsimp only [shift]; omega)
                    rw [hk_eq]
                    rfl
                  · intro k hk
                    have hki : k ≠ i := fun h => hi (h ▸ hk)
                    simp [hQ'_row_top k hk i, hki]
                · rw [hQ'_bot (shift l) j hl2 hj]
                  have hl_eq : (⟨(shift l).val - 2, by omega⟩ : Fin m) = l :=
                    Fin.ext (by dsimp only [shift]; omega)
                  rw [hl_eq]
              · intro l hl
                have hlj : l ≠ j := fun h => hj (h ▸ hl)
                simp [hQ'_row_top l hl j, hlj]
            rw [hblk_mul, hQ_eq]
            simp only [stdSkew, Matrix.of_apply, i', j']
            have hmod : ∀ x : ℕ, 2 ≤ x → ((x - 2) % 2 = 0 ↔ x % 2 = 0) := fun x hx => by omega
            split_ifs <;> first | rfl | omega

/-- The `GL_6`-equivariant trilinear form `Φ₆(A, B, C)` on `6 × 6` matrices. -/
private def triForm6 (A B C : Matrix (Fin 6) (Fin 6) ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 6),
    (Equiv.Perm.sign σ : ℂ) * A (σ 0) (σ 1) * B (σ 2) (σ 3) * C (σ 4) (σ 5)

private theorem triForm6_congr (P A B C : Matrix (Fin 6) (Fin 6) ℂ) :
    triForm6 (Pᵀ * A * P) (Pᵀ * B * P) (Pᵀ * C * P) = P.det * triForm6 A B C := by
  classical
  have hentry (M : Matrix (Fin 6) (Fin 6) ℂ) (a b : Fin 6) :
      (Pᵀ * M * P) a b = ∑ x : Fin 6, ∑ y : Fin 6, P x a * M x y * P y b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hexp : ∀ σ : Equiv.Perm (Fin 6),
      (Equiv.Perm.sign σ : ℂ) * (Pᵀ * A * P) (σ 0) (σ 1) *
        (Pᵀ * B * P) (σ 2) (σ 3) * (Pᵀ * C * P) (σ 4) (σ 5) =
      ∑ idx : Fin 6 → Fin 6,
        A (idx 0) (idx 1) * B (idx 2) (idx 3) * C (idx 4) (idx 5) *
          ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 6, P (idx k) (σ k)) := by
    intro σ
    simp only [hentry, Finset.mul_sum, Finset.sum_mul]
    let e : (Fin 6 → Fin 6) ≃ Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
      { toFun := fun f => (f 4, f 5, f 2, f 3, f 0, f 1)
        invFun := fun t => ![t.2.2.2.2.1, t.2.2.2.2.2, t.2.2.1, t.2.2.2.1, t.1, t.2.1]
        left_inv := fun f => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_six, e, Equiv.coe_fn_symm_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply Finset.sum_congr rfl; intro x4 _
    apply Finset.sum_congr rfl; intro x5 _
    apply Finset.sum_congr rfl; intro x2 _
    apply Finset.sum_congr rfl; intro x3 _
    apply Finset.sum_congr rfl; intro x0 _
    apply Finset.sum_congr rfl; intro x1 _
    ring
  unfold triForm6
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hdet_row (idx : Fin 6 → Fin 6) :
      (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 6, P (idx k) (σ k)) =
      (Matrix.of fun k j => P (idx k) j).det := by
    rw [Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 6)))]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Equiv.inv_apply, map_inv, Matrix.of_apply]
    have hsgn : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsgn]
    congr 1
    rw [← Equiv.prod_comp σ (fun k => P (idx k) (σ⁻¹ k))]
    apply Finset.prod_congr rfl; intro i _
    simp
  simp_rw [← Finset.mul_sum, hdet_row]
  let injSet : Finset (Fin 6 → Fin 6) := Finset.univ.filter Function.Injective
  have hfilter : ∑ idx : Fin 6 → Fin 6,
      A (idx 0) (idx 1) * B (idx 2) (idx 3) * C (idx 4) (idx 5) *
        (Matrix.of fun k j => P (idx k) j).det =
      ∑ idx ∈ injSet,
      A (idx 0) (idx 1) * B (idx 2) (idx 3) * C (idx 4) (idx 5) *
        (Matrix.of fun k j => P (idx k) j).det := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro idx _ hni
    have hnot : ¬ Function.Injective idx := by simpa [injSet] using hni
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    have hdet0 : (Matrix.of fun k j => P (idx k) j).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by funext j; simp [hab])
    rw [hdet0, mul_zero]
  rw [hfilter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun τ : Equiv.Perm (Fin 6) => (τ : Fin 6 → Fin 6))
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩)
    (fun τ₁ _ τ₂ _ h => Equiv.ext (congrFun h))
    (fun idx hidx => ?_)
    (fun τ _ => ?_)
  · have hinj : Function.Injective idx := (Finset.mem_filter.mp hidx).2
    have hbij : Function.Bijective idx := (Finite.injective_iff_bijective).mp hinj
    exact ⟨Equiv.ofBijective idx hbij, Finset.mem_univ _, rfl⟩
  · have hsub : (Matrix.of fun k j => P (τ k) j) = P.submatrix τ id := rfl
    have hdp : (P.submatrix τ id).det = (Equiv.Perm.sign τ : ℂ) * P.det := by
      simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute τ P
    rw [hsub, hdp]
    ring

private theorem triForm6_swap12 (A B C : Matrix (Fin 6) (Fin 6) ℂ) :
    triForm6 A B C = triForm6 B A C := by
  let π : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hsign : Equiv.Perm.sign π = 1 := by decide
  unfold triForm6
  rw [← Equiv.sum_comp (Equiv.mulRight π)]
  apply Finset.sum_congr rfl
  intro σ _
  change (Equiv.Perm.sign (σ * π) : ℂ) * A ((σ * π) 0) ((σ * π) 1) * B ((σ * π) 2) ((σ * π) 3) *
      C ((σ * π) 4) ((σ * π) 5) = _
  simp only [map_mul, hsign, mul_one, Equiv.Perm.mul_apply]
  have h0 : π 0 = 2 := by decide
  have h1 : π 1 = 3 := by decide
  have h2 : π 2 = 0 := by decide
  have h3 : π 3 = 1 := by decide
  have h4 : π 4 = 4 := by decide
  have h5 : π 5 = 5 := by decide
  rw [h0, h1, h2, h3, h4, h5]
  ring

private theorem triForm6_swap23 (A B C : Matrix (Fin 6) (Fin 6) ℂ) :
    triForm6 A B C = triForm6 A C B := by
  let π : Equiv.Perm (Fin 6) := Equiv.swap 2 4 * Equiv.swap 3 5
  have hsign : Equiv.Perm.sign π = 1 := by decide
  unfold triForm6
  rw [← Equiv.sum_comp (Equiv.mulRight π)]
  apply Finset.sum_congr rfl
  intro σ _
  change (Equiv.Perm.sign (σ * π) : ℂ) * A ((σ * π) 0) ((σ * π) 1) * B ((σ * π) 2) ((σ * π) 3) *
      C ((σ * π) 4) ((σ * π) 5) = _
  simp only [map_mul, hsign, mul_one, Equiv.Perm.mul_apply]
  have h0 : π 0 = 0 := by decide
  have h1 : π 1 = 1 := by decide
  have h2 : π 2 = 4 := by decide
  have h3 : π 3 = 5 := by decide
  have h4 : π 4 = 2 := by decide
  have h5 : π 5 = 3 := by decide
  rw [h0, h1, h2, h3, h4, h5]
  ring

/-- Map a 2-form `α : Pair 6 → ℂ` to its `6 × 6` skew-symmetric matrix. -/
private def skew6 (α : Pair 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if h : i < j then α ⟨(i, j), h⟩
    else if h' : j < i then -α ⟨(j, i), h'⟩
    else 0

private theorem skew6_transpose (α : Pair 6 → ℂ) : (skew6 α)ᵀ = -skew6 α := by
  ext i j
  simp only [skew6, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases h : i < j
  · have hji : ¬ j < i := not_lt.mpr (le_of_lt h)
    simp [h, hji]
  · by_cases h' : j < i
    · simp [h, h']
    · simp [h, h']

private theorem skew6_eq_of_skew (A : Matrix (Fin 6) (Fin 6) ℂ) (hA : Aᵀ = -A) :
    skew6 (fun p => A p.val.1 p.val.2) = A := by
  ext i j
  simp only [skew6, Matrix.of_apply]
  by_cases h : i < j
  · simp [h]
  · by_cases h' : j < i
    · simp only [dite_eq_right h, dite_eq_left h']
      have := congrFun (congrFun hA j) i
      simpa using this.symm
    · have hij : i = j := le_antisymm (not_lt.mp h') (not_lt.mp h)
      subst hij
      simp only [dite_eq_right h]
      have h0 := congrFun (congrFun hA i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h0
      have h2 : (2 : ℂ) * A i i = 0 := by linear_combination h0
      exact ((mul_eq_zero.mp h2).resolve_left (by norm_num)).symm

private def skew6Basis (p : Pair 6) : Matrix (Fin 6) (Fin 6) ℂ :=
  skew6 (fun q => if q = p then 1 else 0)

private theorem skew6_eq_sum_basis (α : Pair 6 → ℂ) :
    skew6 α = ∑ p : Pair 6, α p • skew6Basis p := by
  ext i j
  simp only [skew6, skew6Basis, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h : i < j
  · simp only [dite_eq_left h]
    rw [Finset.sum_eq_single (⟨(i, j), h⟩ : Pair 6)]
    · simp
    · intro q _ hq; simp [hq.symm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · by_cases h' : j < i
    · simp only [dite_eq_right h, dite_eq_left h']
      rw [Finset.sum_eq_single (⟨(j, i), h'⟩ : Pair 6)]
      · simp
      · intro q _ hq; simp [hq.symm]
      · intro h''; exact (h'' (Finset.mem_univ _)).elim
    · simp [h, h']

/-- Fast zero-allocation combinatorial sign of 6 indices: `±1` if pairwise distinct, `0` otherwise. -/
private def invSign6 (a0 a1 a2 a3 a4 a5 : Fin 6) : ℤ :=
  if a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨ a0 = a5 ∨
     a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨ a1 = a5 ∨
     a2 = a3 ∨ a2 = a4 ∨ a2 = a5 ∨
     a3 = a4 ∨ a3 = a5 ∨ a4 = a5 then 0
  else
    let odd : Bool :=
      decide (a1 < a0) ^^ decide (a2 < a0) ^^ decide (a3 < a0) ^^ decide (a4 < a0) ^^ decide (a5 < a0) ^^
      decide (a2 < a1) ^^ decide (a3 < a1) ^^ decide (a4 < a1) ^^ decide (a5 < a1) ^^
      decide (a3 < a2) ^^ decide (a4 < a2) ^^ decide (a5 < a2) ^^
      decide (a4 < a3) ^^ decide (a5 < a3) ^^ decide (a5 < a4)
    if odd then -1 else 1

private theorem invSign6_ne_zero_pw {a b c d e f : Fin 6} (h : invSign6 a b c d e f ≠ 0) :
    (a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ (e ≠ c ∧ e ≠ d) ∧ (f ≠ c ∧ f ≠ d) ∧
    (a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f) := by
  unfold invSign6 at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq; apply h; simp [heq])

private theorem bool_xor_sign (b₁ b₂ : Bool) :
    (if (b₁ ^^ b₂) then (-1 : ℤ) else 1) = (if b₁ then -1 else 1) * (if b₂ then -1 else 1) := by
  cases b₁ <;> cases b₂ <;> rfl

private theorem invSign6_eq_perm_sign (τ : Equiv.Perm (Fin 6)) :
    (invSign6 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
  have hZ : invSign6 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) = (Equiv.Perm.sign τ : ℤ) := by
    have hno_eq : ¬ (τ 0 = τ 1 ∨ τ 0 = τ 2 ∨ τ 0 = τ 3 ∨ τ 0 = τ 4 ∨ τ 0 = τ 5 ∨
        τ 1 = τ 2 ∨ τ 1 = τ 3 ∨ τ 1 = τ 4 ∨ τ 1 = τ 5 ∨
        τ 2 = τ 3 ∨ τ 2 = τ 4 ∨ τ 2 = τ 5 ∨
        τ 3 = τ 4 ∨ τ 3 = τ 5 ∨ τ 4 = τ 5) := by
      simp [τ.injective.eq_iff]
    unfold invSign6
    rw [ite_eq_right (fun h => (hno_eq h).elim)]
    let S : Finset (Fin 6 × Fin 6) := Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2)
    have hS : S = {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
                   (1, 2), (1, 3), (1, 4), (1, 5),
                   (2, 3), (2, 4), (2, 5),
                   (3, 4), (3, 5), (4, 5)} := by decide +kernel
    have hprod_bool : (if (decide (τ 1 < τ 0) ^^ decide (τ 2 < τ 0) ^^ decide (τ 3 < τ 0) ^^
          decide (τ 4 < τ 0) ^^ decide (τ 5 < τ 0) ^^ decide (τ 2 < τ 1) ^^
          decide (τ 3 < τ 1) ^^ decide (τ 4 < τ 1) ^^ decide (τ 5 < τ 1) ^^
          decide (τ 3 < τ 2) ^^ decide (τ 4 < τ 2) ^^ decide (τ 5 < τ 2) ^^
          decide (τ 4 < τ 3) ^^ decide (τ 5 < τ 3) ^^ decide (τ 5 < τ 4))
        then (-1 : ℤ) else 1) =
        ∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1 := by
      rw [hS]
      simp only [bool_xor_sign, decide_eq_true_eq]
      repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]
      dsimp only
      ac_rfl
    rw [hprod_bool]
    have hprod : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (Equiv.Perm.sign τ : ℤ) * (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hvand := Matrix.det_vandermonde (fun i : Fin 6 => (i.val : ℤ))
      have hvand_perm := Matrix.det_vandermonde (fun i : Fin 6 => ((τ i).val : ℤ))
      have hmat : Matrix.vandermonde (fun i : Fin 6 => ((τ i).val : ℤ)) =
          (Matrix.vandermonde (fun i : Fin 6 => (i.val : ℤ))).submatrix τ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_permute, hvand] at hvand_perm
      have hrew (f : Fin 6 → ℤ) :
          (∏ i : Fin 6, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
          ∏ p ∈ S, (f p.2 - f p.1) := by
        rw [hS, Fin.prod_univ_six]
        have h0 : Finset.Ioi (0 : Fin 6) = {1, 2, 3, 4, 5} := by decide
        have h1 : Finset.Ioi (1 : Fin 6) = {2, 3, 4, 5} := by decide
        have h2 : Finset.Ioi (2 : Fin 6) = {3, 4, 5} := by decide
        have h3 : Finset.Ioi (3 : Fin 6) = {4, 5} := by decide
        have h4 : Finset.Ioi (4 : Fin 6) = {5} := by decide
        have h5 : Finset.Ioi (5 : Fin 6) = ∅ := by decide
        rw [h0, h1, h2, h3, h4, h5]
        repeat rw [Finset.prod_insert (by decide)]
        simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
        ac_rfl
      rw [hrew, hrew] at hvand_perm
      exact hvand_perm.symm
    have hprod2 : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
          (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hflip : ∀ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ)) =
          (if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
            (if τ p.1 < τ p.2 then ((τ p.2 : ℤ) - (τ p.1 : ℤ)) else ((τ p.1 : ℤ) - (τ p.2 : ℤ))) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
        by_cases hτ : τ p.1 < τ p.2
        · have hng : ¬ τ p.2 < τ p.1 := not_lt.mpr (le_of_lt hτ)
          simp [hτ, hng]
        · have hgt : τ p.2 < τ p.1 := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
          simp [hτ, hgt]
      rw [Finset.prod_congr rfl hflip, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij
        (fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
          split_ifs with h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          dsimp only at heq
          split_ifs at heq with ha hb hb
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).1) (τ.injective (Prod.mk.inj heq).2)
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).2) (τ.injective (Prod.mk.inj heq).1))
        (fun q hq => by
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          by_cases h : τ.symm q.1 < τ.symm q.2
          · refine ⟨(τ.symm q.1, τ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
            simp [hqlt]
          · have hne : τ.symm q.1 ≠ τ.symm q.2 := fun he => ne_of_lt hqlt (τ.symm.injective he)
            have hgt : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
            refine ⟨(τ.symm q.2, τ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
            simp [not_lt.mpr (le_of_lt hqlt)])
        (fun p _ => by split_ifs <;> rfl)
    have hnz : (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      omega
    exact (mul_right_cancel₀ hnz (hprod.symm.trans hprod2)).symm
  exact_mod_cast hZ

private theorem triForm6_basis (p q r : Pair 6) :
    triForm6 (skew6Basis p) (skew6Basis q) (skew6Basis r) =
      (8 : ℂ) * (invSign6 p.val.1 p.val.2 q.val.1 q.val.2 r.val.1 r.val.2 : ℂ) := by
  classical
  let v : Fin 6 → Fin 6 := ![p.val.1, p.val.2, q.val.1, q.val.2, r.val.1, r.val.2]
  have hval (u : Pair 6) (x y : Fin 6) :
      skew6Basis u x y =
        if x = u.val.1 ∧ y = u.val.2 then 1
        else if x = u.val.2 ∧ y = u.val.1 then -1
        else 0 := by
    simp only [skew6Basis, skew6, Matrix.of_apply]
    by_cases h : x < y
    · simp only [dite_eq_left h]
      by_cases he : x = u.val.1 ∧ y = u.val.2
      · have heq : (⟨(x, y), h⟩ : Pair 6) = u := Subtype.ext (Prod.ext he.1 he.2)
        simp [he]
      · have hne : (⟨(x, y), h⟩ : Pair 6) ≠ u := fun hh =>
          he ⟨congrArg (fun z : Pair 6 => z.val.1) hh, congrArg (fun z : Pair 6 => z.val.2) hh⟩
        have hne2 : ¬ (x = u.val.2 ∧ y = u.val.1) := by
          rintro ⟨rfl, rfl⟩; exact not_lt.mpr (le_of_lt u.property) h
        simp [he, hne, hne2]
    · by_cases h' : y < x
      · simp only [dite_eq_right h, dite_eq_left h']
        have hne1 : ¬ (x = u.val.1 ∧ y = u.val.2) := by
          rintro ⟨rfl, rfl⟩; exact h u.property
        by_cases he : x = u.val.2 ∧ y = u.val.1
        · have hne_u : u.val.2 ≠ u.val.1 := ne_of_gt u.property
          simp [he, hne_u]
        · have hne : (⟨(y, x), h'⟩ : Pair 6) ≠ u := fun hh =>
            he ⟨congrArg (fun z : Pair 6 => z.val.2) hh, congrArg (fun z : Pair 6 => z.val.1) hh⟩
          simp [hne1, he, hne]
      · have hne1 : ¬ (x = u.val.1 ∧ y = u.val.2) := by
          rintro ⟨rfl, rfl⟩; exact h u.property
        have hne2 : ¬ (x = u.val.2 ∧ y = u.val.1) := by
          rintro ⟨rfl, rfl⟩; exact h' u.property
        simp [h, h', hne1, hne2]
  by_cases hinj : ∀ i j : Fin 6, i < j → v i ≠ v j
  · have hv_inj : Function.Injective v := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact (hinj i j h hij).elim
      · exact h
      · exact (hinj j i h hij.symm).elim
    let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective v ((Finite.injective_iff_bijective).mp hv_inj)
    have hτ : ∀ k : Fin 6, τ k = v k := fun _ => rfl
    have hsign_eq : (invSign6 p.val.1 p.val.2 q.val.1 q.val.2 r.val.1 r.val.2 : ℂ) =
        (Equiv.Perm.sign τ : ℂ) := by
      simpa [τ, v] using invSign6_eq_perm_sign τ
    rw [hsign_eq]
    unfold triForm6
    let H : Finset (Equiv.Perm (Fin 6)) :=
      Finset.univ.image fun b : Bool × Bool × Bool =>
        τ * (if b.1 then Equiv.swap 0 1 else 1) *
            (if b.2.1 then Equiv.swap 2 3 else 1) *
            (if b.2.2 then Equiv.swap 4 5 else 1)
    have hact (x y z : Bool) :
        let s : Equiv.Perm (Fin 6) :=
          (if x then Equiv.swap 0 1 else 1) * (if y then Equiv.swap 2 3 else 1) *
          (if z then Equiv.swap 4 5 else 1)
        s 0 = (if x then 1 else 0) ∧ s 1 = (if x then 0 else 1) ∧
        s 2 = (if y then 3 else 2) ∧ s 3 = (if y then 2 else 3) ∧
        s 4 = (if z then 5 else 4) ∧ s 5 = (if z then 4 else 5) := by
      revert x y z; decide +kernel
    have hsum_H : ∑ σ : Equiv.Perm (Fin 6),
        (Equiv.Perm.sign σ : ℂ) * skew6Basis p (σ 0) (σ 1) *
          skew6Basis q (σ 2) (σ 3) * skew6Basis r (σ 4) (σ 5) =
        ∑ σ ∈ H, (Equiv.Perm.sign σ : ℂ) * skew6Basis p (σ 0) (σ 1) *
          skew6Basis q (σ 2) (σ 3) * skew6Basis r (σ 4) (σ 5) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ H)
      intro σ _ hσ
      by_contra hne0
      have h1 : skew6Basis p (σ 0) (σ 1) ≠ 0 := by intro hz; apply hne0; simp [hz]
      have h2 : skew6Basis q (σ 2) (σ 3) ≠ 0 := by intro hz; apply hne0; simp [hz]
      have h3 : skew6Basis r (σ 4) (σ 5) ≠ 0 := by intro hz; apply hne0; simp [hz]
      rw [hval] at h1 h2 h3
      have hp' : (σ 0 = p.val.1 ∧ σ 1 = p.val.2) ∨ (σ 0 = p.val.2 ∧ σ 1 = p.val.1) := by
        split_ifs at h1 with a b
        · exact Or.inl a
        · exact Or.inr b
        · exact (h1 rfl).elim
      have hq' : (σ 2 = q.val.1 ∧ σ 3 = q.val.2) ∨ (σ 2 = q.val.2 ∧ σ 3 = q.val.1) := by
        split_ifs at h2 with a b
        · exact Or.inl a
        · exact Or.inr b
        · exact (h2 rfl).elim
      have hr' : (σ 4 = r.val.1 ∧ σ 5 = r.val.2) ∨ (σ 4 = r.val.2 ∧ σ 5 = r.val.1) := by
        split_ifs at h3 with a b
        · exact Or.inl a
        · exact Or.inr b
        · exact (h3 rfl).elim
      let b1 := decide (σ 0 = p.val.2)
      let b2 := decide (σ 2 = q.val.2)
      let b3 := decide (σ 4 = r.val.2)
      apply hσ
      refine Finset.mem_image.mpr ⟨(b1, b2, b3), Finset.mem_univ _, ?_⟩
      let s : Equiv.Perm (Fin 6) :=
        (if b1 then Equiv.swap 0 1 else 1) * (if b2 then Equiv.swap 2 3 else 1) *
        (if b3 then Equiv.swap 4 5 else 1)
      have ha := hact b1 b2 b3
      have hassoc : ((τ * if b1 = true then Equiv.swap 0 1 else 1) *
          if b2 = true then Equiv.swap 2 3 else 1) *
          (if b3 = true then Equiv.swap 4 5 else 1) = τ * s := by
        simp only [s, mul_assoc]
      rw [hassoc]
      apply Equiv.ext
      intro k
      rw [Equiv.Perm.mul_apply]
      have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      have hqne : q.val.1 ≠ q.val.2 := ne_of_lt q.property
      have hrne : r.val.1 ≠ r.val.2 := ne_of_lt r.property
      fin_cases k
      · change τ (s 0) = σ 0; rw [ha.1]; rcases hp' with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [b1, h0, hpne, hτ, v]
      · change τ (s 1) = σ 1; rw [ha.2.1]; rcases hp' with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [b1, h0, h1, hpne, hτ, v]
      · change τ (s 2) = σ 2; rw [ha.2.2.1]; rcases hq' with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [b2, h0, hqne, hτ, v]
      · change τ (s 3) = σ 3; rw [ha.2.2.2.1]; rcases hq' with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [b2, h0, h1, hqne, hτ, v]
      · change τ (s 4) = σ 4; rw [ha.2.2.2.2.1]; rcases hr' with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [b3, h0, hrne, hτ, v]
      · change τ (s 5) = σ 5; rw [ha.2.2.2.2.2]; rcases hr' with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [b3, h0, h1, hrne, hτ, v]
    rw [hsum_H]
    have hbij_img : ∀ b₁ ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
        ∀ b₂ ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
        τ * (if b₁.1 then Equiv.swap 0 1 else 1) *
            (if b₁.2.1 then Equiv.swap 2 3 else 1) *
            (if b₁.2.2 then Equiv.swap 4 5 else 1) =
        τ * (if b₂.1 then Equiv.swap 0 1 else 1) *
            (if b₂.2.1 then Equiv.swap 2 3 else 1) *
            (if b₂.2.2 then Equiv.swap 4 5 else 1) → b₁ = b₂ := by
      rintro ⟨a1, a2, a3⟩ _ ⟨c1, c2, c3⟩ _ heq
      let sa : Equiv.Perm (Fin 6) :=
        (if a1 then Equiv.swap 0 1 else 1) * (if a2 then Equiv.swap 2 3 else 1) *
        (if a3 then Equiv.swap 4 5 else 1)
      let sc : Equiv.Perm (Fin 6) :=
        (if c1 then Equiv.swap 0 1 else 1) * (if c2 then Equiv.swap 2 3 else 1) *
        (if c3 then Equiv.swap 4 5 else 1)
      have hmul : τ * sa = τ * sc := by simpa only [sa, sc, mul_assoc] using heq
      have hseq : sa = sc := mul_left_cancel hmul
      have h0 : sa 0 = sc 0 := congrArg (fun f : Equiv.Perm (Fin 6) => f 0) hseq
      have h2 : sa 2 = sc 2 := congrArg (fun f : Equiv.Perm (Fin 6) => f 2) hseq
      have h4 : sa 4 = sc 4 := congrArg (fun f : Equiv.Perm (Fin 6) => f 4) hseq
      rw [(hact a1 a2 a3).1, (hact c1 c2 c3).1] at h0
      rw [(hact a1 a2 a3).2.2.1, (hact c1 c2 c3).2.2.1] at h2
      rw [(hact a1 a2 a3).2.2.2.2.1, (hact c1 c2 c3).2.2.2.2.1] at h4
      have ha1 : a1 = c1 := by cases a1 <;> cases c1 <;> first | rfl | (simp at h0)
      have ha2 : a2 = c2 := by cases a2 <;> cases c2 <;> first | rfl | (simp at h2)
      have ha3 : a3 = c3 := by cases a3 <;> cases c3 <;> first | rfl | (simp at h4)
      exact Prod.ext ha1 (Prod.ext ha2 ha3)
    rw [Finset.sum_image hbij_img]
    have hterm : ∀ b : Bool × Bool × Bool,
        let σ := τ * (if b.1 then Equiv.swap 0 1 else 1) *
                     (if b.2.1 then Equiv.swap 2 3 else 1) *
                     (if b.2.2 then Equiv.swap 4 5 else 1)
        (Equiv.Perm.sign σ : ℂ) * skew6Basis p (σ 0) (σ 1) *
          skew6Basis q (σ 2) (σ 3) * skew6Basis r (σ 4) (σ 5) = (Equiv.Perm.sign τ : ℂ) := by
      rintro ⟨b1, b2, b3⟩
      have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      have hqne : q.val.1 ≠ q.val.2 := ne_of_lt q.property
      have hrne : r.val.1 ≠ r.val.2 := ne_of_lt r.property
      let s1 : Equiv.Perm (Fin 6) := if b1 then Equiv.swap 0 1 else 1
      let s2 : Equiv.Perm (Fin 6) := if b2 then Equiv.swap 2 3 else 1
      let s3 : Equiv.Perm (Fin 6) := if b3 then Equiv.swap 4 5 else 1
      let s : Equiv.Perm (Fin 6) := s1 * s2 * s3
      have ha := hact b1 b2 b3
      have hs1 : (Equiv.Perm.sign s1 : ℂ) * skew6Basis p (τ (s 0)) (τ (s 1)) = 1 := by
        rw [ha.1, ha.2.1]
        cases b1 <;> simp [s1, hval, hτ, v, hpne, hpne.symm]
      have hs2 : (Equiv.Perm.sign s2 : ℂ) * skew6Basis q (τ (s 2)) (τ (s 3)) = 1 := by
        rw [ha.2.2.1, ha.2.2.2.1]
        cases b2 <;> simp [s2, hval, hτ, v, hqne, hqne.symm]
      have hs3 : (Equiv.Perm.sign s3 : ℂ) * skew6Basis r (τ (s 4)) (τ (s 5)) = 1 := by
        rw [ha.2.2.2.2.1, ha.2.2.2.2.2]
        cases b3 <;> simp [s3, hval, hτ, v, hrne, hrne.symm]
      have hassoc : τ * s1 * s2 * s3 = τ * s := by simp only [s, mul_assoc]
      change (Equiv.Perm.sign (τ * s1 * s2 * s3) : ℂ) *
        skew6Basis p ((τ * s1 * s2 * s3) 0) ((τ * s1 * s2 * s3) 1) *
        skew6Basis q ((τ * s1 * s2 * s3) 2) ((τ * s1 * s2 * s3) 3) *
        skew6Basis r ((τ * s1 * s2 * s3) 4) ((τ * s1 * s2 * s3) 5) = _
      rw [hassoc]
      have hm (k : Fin 6) : (τ * s) k = τ (s k) := rfl
      simp only [hm, s, map_mul, Units.val_mul, Int.cast_mul]
      calc
        _ = (Equiv.Perm.sign τ : ℂ) *
            ((Equiv.Perm.sign s1 : ℂ) * skew6Basis p (τ (s 0)) (τ (s 1))) *
            ((Equiv.Perm.sign s2 : ℂ) * skew6Basis q (τ (s 2)) (τ (s 3))) *
            ((Equiv.Perm.sign s3 : ℂ) * skew6Basis r (τ (s 4)) (τ (s 5))) := by ring
        _ = (Equiv.Perm.sign τ : ℂ) := by rw [hs1, hs2, hs3]; ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ]
    norm_num
  · have hinv0 : invSign6 p.val.1 p.val.2 q.val.1 q.val.2 r.val.1 r.val.2 = 0 := by
      unfold invSign6
      have hex_eq : p.val.1 = p.val.2 ∨ p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 ∨ p.val.1 = r.val.1 ∨
          p.val.1 = r.val.2 ∨ p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 ∨ p.val.2 = r.val.1 ∨
          p.val.2 = r.val.2 ∨ q.val.1 = q.val.2 ∨ q.val.1 = r.val.1 ∨ q.val.1 = r.val.2 ∨
          q.val.2 = r.val.1 ∨ q.val.2 = r.val.2 ∨ r.val.1 = r.val.2 := by
        by_contra hno
        simp only [not_or] at hno
        rcases hno with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
        apply hinj; intro i j hij
        match i, j with
        | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03 | 0, 4 => exact h04 | 0, 5 => exact h05
        | 1, 2 => exact h12 | 1, 3 => exact h13 | 1, 4 => exact h14 | 1, 5 => exact h15
        | 2, 3 => exact h23 | 2, 4 => exact h24 | 2, 5 => exact h25
        | 3, 4 => exact h34 | 3, 5 => exact h35
        | 4, 5 => exact h45
        | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
        | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
          exact absurd hij (by decide)
      simp [hex_eq]
    rw [hinv0, Int.cast_zero, mul_zero]
    unfold triForm6
    apply Finset.sum_eq_zero
    intro σ _
    by_contra hne0
    have h1 : skew6Basis p (σ 0) (σ 1) ≠ 0 := by intro hz; apply hne0; simp [hz]
    have h2 : skew6Basis q (σ 2) (σ 3) ≠ 0 := by intro hz; apply hne0; simp [hz]
    have h3 : skew6Basis r (σ 4) (σ 5) ≠ 0 := by intro hz; apply hne0; simp [hz]
    rw [hval] at h1 h2 h3
    have hsurj : Function.Surjective (fun k : Fin 6 => σ.symm (v k)) := by
      intro m
      have hrng : ∀ y : Fin 6, ∃ k : Fin 6, v k = y := by
        intro y
        have hy : σ (σ.symm y) = y := σ.apply_symm_apply y
        generalize hm : σ.symm y = m
        rw [hm] at hy
        fin_cases m
        · split_ifs at h1 with a b
          · exact ⟨0, a.1.symm.trans hy⟩
          · exact ⟨1, b.1.symm.trans hy⟩
          · exact (h1 rfl).elim
        · split_ifs at h1 with a b
          · exact ⟨1, a.2.symm.trans hy⟩
          · exact ⟨0, b.2.symm.trans hy⟩
          · exact (h1 rfl).elim
        · split_ifs at h2 with a b
          · exact ⟨2, a.1.symm.trans hy⟩
          · exact ⟨3, b.1.symm.trans hy⟩
          · exact (h2 rfl).elim
        · split_ifs at h2 with a b
          · exact ⟨3, a.2.symm.trans hy⟩
          · exact ⟨2, b.2.symm.trans hy⟩
          · exact (h2 rfl).elim
        · split_ifs at h3 with a b
          · exact ⟨4, a.1.symm.trans hy⟩
          · exact ⟨5, b.1.symm.trans hy⟩
          · exact (h3 rfl).elim
        · split_ifs at h3 with a b
          · exact ⟨5, a.2.symm.trans hy⟩
          · exact ⟨4, b.2.symm.trans hy⟩
          · exact (h3 rfl).elim
      obtain ⟨k, hk⟩ := hrng (σ m)
      exact ⟨k, by dsimp only; rw [hk, Equiv.symm_apply_apply]⟩
    have hv_inj : Function.Injective v := by
      have h1' := (Finite.surjective_iff_bijective.mp hsurj).1
      intro i j hij
      exact h1' (congrArg σ.symm hij)
    exact hinj (fun i j hlt h => ne_of_lt hlt (hv_inj h))

private def pair6List : Fin 15 → Pair 6 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩,
    ⟨(0, 5), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
    ⟨(1, 5), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(2, 5), by decide⟩,
    ⟨(3, 4), by decide⟩, ⟨(3, 5), by decide⟩, ⟨(4, 5), by decide⟩]

private def pairEquiv6 : Pair 6 ≃ Fin 15 :=
  (Equiv.ofBijective pair6List (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · have h : ∀ i j : Fin 15, (pair6List i).val = (pair6List j).val → i = j := by decide +kernel
      intro i j hij
      exact h i j (congrArg Subtype.val hij)
    · rw [Fintype.card_fin, card_pair]; decide)).symm

private theorem pairEquiv6_symm_eq (i : Fin 15) : pairEquiv6.symm i = pair6List i := rfl

private theorem pairEquiv6_val (p : Pair 6) : (pairEquiv6 p).val = pairOrdinal 6 p := by
  have h : ∀ i : Fin 15, pairOrdinal 6 (pair6List i) = i.val := by decide +kernel
  have h1 := h (pairEquiv6 p)
  rw [← pairEquiv6_symm_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

private theorem skew6_pair6List (α : Point 15) (i : Fin 15) :
    skew6 (α ∘ pairEquiv6) (pair6List i).val.1 (pair6List i).val.2 = α i := by
  simp only [skew6, Matrix.of_apply, dite_eq_left (pair6List i).property, Function.comp_apply]
  exact congrArg α (pairEquiv6.apply_symm_apply i)

/-- The `15 × 15` pairing matrix `W6(α)` induced by `triForm6 (skew6 α) (skew6 β) (skew6 γ)`. -/
private def w6Matrix (α : Point 15) : Matrix (Fin 15) (Fin 15) ℂ :=
  Matrix.of fun i j =>
    ∑ k : Fin 15, α k *
      (invSign6 (pair6List k).val.1 (pair6List k).val.2
        (pair6List i).val.1 (pair6List i).val.2
        (pair6List j).val.1 (pair6List j).val.2 : ℂ)

private theorem triForm6_eq_w6Matrix (α β γ : Point 15) :
    triForm6 (skew6 (α ∘ pairEquiv6)) (skew6 (β ∘ pairEquiv6)) (skew6 (γ ∘ pairEquiv6)) =
      (8 : ℂ) * dotProduct β (w6Matrix α *ᵥ γ) := by
  have h1 : ∀ A B C, triForm6 (skew6 A) (skew6 B) (skew6 C) =
      ∑ p : Pair 6, ∑ q : Pair 6, ∑ r : Pair 6,
        A p * B q * C r * triForm6 (skew6Basis p) (skew6Basis q) (skew6Basis r) := by
    intro A B C
    rw [skew6_eq_sum_basis A, skew6_eq_sum_basis B, skew6_eq_sum_basis C]
    unfold triForm6
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hstep (σ : Equiv.Perm (Fin 6)) :
        (Equiv.Perm.sign σ : ℂ) * (∑ p, A p * skew6Basis p (σ 0) (σ 1)) *
          (∑ q, B q * skew6Basis q (σ 2) (σ 3)) * (∑ r, C r * skew6Basis r (σ 4) (σ 5)) =
        ∑ p, ∑ q, ∑ r, A p * B q * C r *
          ((Equiv.Perm.sign σ : ℂ) * skew6Basis p (σ 0) (σ 1) *
            skew6Basis q (σ 2) (σ 3) * skew6Basis r (σ 4) (σ 5)) := by
      have hp : (Equiv.Perm.sign σ : ℂ) * (∑ p, A p * skew6Basis p (σ 0) (σ 1)) =
          ∑ p, (Equiv.Perm.sign σ : ℂ) * (A p * skew6Basis p (σ 0) (σ 1)) := Finset.mul_sum _ _ _
      rw [hp, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      have hq : (Equiv.Perm.sign σ : ℂ) * (A p * skew6Basis p (σ 0) (σ 1)) *
          (∑ q, B q * skew6Basis q (σ 2) (σ 3)) =
          ∑ q, (Equiv.Perm.sign σ : ℂ) * (A p * skew6Basis p (σ 0) (σ 1)) *
            (B q * skew6Basis q (σ 2) (σ 3)) := Finset.mul_sum _ _ _
      rw [hq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]
  rw [h1]
  simp_rw [triForm6_basis]
  rw [← pairEquiv6.symm.sum_comp]
  simp_rw [← pairEquiv6.symm.sum_comp]
  have hcancel (k : Fin 15) : pairEquiv6 (pair6List k) = k := pairEquiv6.apply_symm_apply k
  simp only [dotProduct, Matrix.mulVec, w6Matrix, Matrix.of_apply, Function.comp_apply,
    pairEquiv6_symm_eq, hcancel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

private theorem w6Matrix_rank_congr (P : Matrix (Fin 6) (Fin 6) ℂ) (hP : P.det ≠ 0)
    (α α' : Point 15)
    (hcongr : Pᵀ * skew6 (α ∘ pairEquiv6) * P = skew6 (α' ∘ pairEquiv6)) :
    (w6Matrix α').rank = (w6Matrix α).rank := by
  let Tlin : Point 15 →ₗ[ℂ] Point 15 :=
    { toFun := fun β i => (Pᵀ * skew6 (β ∘ pairEquiv6) * P)
        (pair6List i).val.1 (pair6List i).val.2
      map_add' := fun x y => by
        funext i
        have hadd : skew6 ((x + y) ∘ pairEquiv6) = skew6 (x ∘ pairEquiv6) + skew6 (y ∘ pairEquiv6) := by
          ext a b; simp only [skew6, Matrix.add_apply, Matrix.of_apply, Function.comp_apply, Pi.add_apply]
          split_ifs <;> ring
        rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; rfl
      map_smul' := fun c x => by
        funext i
        have hsmul : skew6 ((c • x) ∘ pairEquiv6) = c • skew6 (x ∘ pairEquiv6) := by
          ext a b; simp only [skew6, Matrix.smul_apply, Matrix.of_apply, Function.comp_apply,
            Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
        rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]; rfl }
  have hTskew (β : Point 15) : skew6 (Tlin β ∘ pairEquiv6) = Pᵀ * skew6 (β ∘ pairEquiv6) * P := by
    have hsk : (Pᵀ * skew6 (β ∘ pairEquiv6) * P)ᵀ = -(Pᵀ * skew6 (β ∘ pairEquiv6) * P) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, skew6_transpose,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [← skew6_eq_of_skew _ hsk]
    congr 1; funext p
    simp only [Function.comp_apply, Tlin, LinearMap.coe_mk, AddHom.coe_mk, ← pairEquiv6_symm_eq,
      Equiv.symm_apply_apply]
  have hTinj : Function.Injective Tlin := by
    intro x y hxy
    have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
    have heq : Pᵀ * skew6 (x ∘ pairEquiv6) * P = Pᵀ * skew6 (y ∘ pairEquiv6) * P := by
      rw [← hTskew x, ← hTskew y, hxy]
    have hsk : skew6 (x ∘ pairEquiv6) = skew6 (y ∘ pairEquiv6) := by
      calc
        skew6 (x ∘ pairEquiv6)
            = (Pᵀ⁻¹ * Pᵀ) * skew6 (x ∘ pairEquiv6) * (P * P⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
                Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul, Matrix.mul_one]
        _ = Pᵀ⁻¹ * (Pᵀ * skew6 (x ∘ pairEquiv6) * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Pᵀ⁻¹ * (Pᵀ * skew6 (y ∘ pairEquiv6) * P) * P⁻¹ := by rw [heq]
        _ = (Pᵀ⁻¹ * Pᵀ) * skew6 (y ∘ pairEquiv6) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = skew6 (y ∘ pairEquiv6) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
                Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul, Matrix.mul_one]
    funext i
    have hi := congrFun (congrFun hsk (pair6List i).val.1) (pair6List i).val.2
    rw [skew6_pair6List, skew6_pair6List] at hi
    exact hi
  let Q : Matrix (Fin 15) (Fin 15) ℂ := Tlin.toMatrix'
  have hQ_det : Q.det ≠ 0 := by
    have hbij : Function.Bijective Tlin := ⟨hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩
    let eT : Point 15 ≃ₗ[ℂ] Point 15 := LinearEquiv.ofBijective Tlin hbij
    let Qinv : Matrix (Fin 15) (Fin 15) ℂ := eT.symm.toLinearMap.toMatrix'
    have hmul1 : Q * Qinv = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      simp only [Q, Qinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eT.apply_symm_apply v
    intro h0
    have hdet1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  have hmat : Qᵀ * w6Matrix α' * Q = P.det • w6Matrix α := by
    ext i j
    have heq := triForm6_congr P (skew6 (α ∘ pairEquiv6))
      (skew6 (Pi.single i 1 ∘ pairEquiv6)) (skew6 (Pi.single j 1 ∘ pairEquiv6))
    rw [hcongr, ← hTskew, ← hTskew, triForm6_eq_w6Matrix, triForm6_eq_w6Matrix] at heq
    have h8 : (8 : ℂ) ≠ 0 := by norm_num
    have hdot : dotProduct (Tlin (Pi.single i 1)) (w6Matrix α' *ᵥ Tlin (Pi.single j 1)) =
        P.det * dotProduct (Pi.single i 1) (w6Matrix α *ᵥ Pi.single j 1) := by
      apply mul_left_cancel₀ h8
      linear_combination heq
    have hQi : Tlin (Pi.single i 1) = Q *ᵥ Pi.single i 1 := (Tlin.toMatrix'_mulVec _).symm
    have hQj : Tlin (Pi.single j 1) = Q *ᵥ Pi.single j 1 := (Tlin.toMatrix'_mulVec _).symm
    rw [hQi, hQj] at hdot
    have hlhs : dotProduct (Q *ᵥ Pi.single i 1) (w6Matrix α' *ᵥ (Q *ᵥ Pi.single j 1)) =
        (Qᵀ * w6Matrix α' * Q) i j := by
      have h1 : dotProduct (Pi.single i (1 : ℂ)) ((Qᵀ * w6Matrix α' * Q) *ᵥ Pi.single j 1) =
          (Qᵀ * w6Matrix α' * Q) i j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (Pi.single i 1) Qᵀ, Matrix.vecMul_transpose]
    have hrhs : dotProduct (Pi.single i (1 : ℂ)) (w6Matrix α *ᵥ Pi.single j 1) = w6Matrix α i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hlhs, hrhs] at hdot
    simpa [Matrix.smul_apply, smul_eq_mul] using hdot
  have hr1 : (Qᵀ * w6Matrix α' * Q).rank = (w6Matrix α').rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hQ_det),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hQ_det)]
  have hr2 : (P.det • w6Matrix α).rank = (w6Matrix α).rank := by
    have hsm : P.det • w6Matrix α = Matrix.diagonal (fun _ => P.det) * w6Matrix α := by
      ext i j; simp [Matrix.diagonal_mul]
    rw [hsm, Matrix.rank_mul_eq_right_of_isUnit_det]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 15 hP)
  rw [← hr1, hmat, hr2]

private def stdSkew6Alpha (r : ℕ) : Point 15 :=
  fun i => stdSkew 6 r (pair6List i).val.1 (pair6List i).val.2

private theorem stdSkew6_eq (r : ℕ) :
    skew6 (stdSkew6Alpha r ∘ pairEquiv6) = stdSkew 6 r := by
  have hsk : (stdSkew 6 r)ᵀ = -stdSkew 6 r := by
    ext i j
    simp only [stdSkew, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  rw [← skew6_eq_of_skew (stdSkew 6 r) hsk]
  congr 1; funext p
  simp only [Function.comp_apply, stdSkew6Alpha, ← pairEquiv6_symm_eq, Equiv.symm_apply_apply]

/-- Exact rank of `w6Matrix (stdSkew6Alpha r)` for `r = 1, 2, 3` (`6, 10, 15`), obtained by
matching directly against `CCGlobalCIAndExcess.z410_all_orbits_rank`. -/
private theorem w6Matrix_std_rank (r : Fin 3) :
    (w6Matrix (stdSkew6Alpha (r.val + 1))).rank = z410OrbitRankLower r := by
  let revIdx : Fin 15 → Fin 15 := fun i => ⟨14 - i.val, by omega⟩
  let rowSign : Fin 15 → ℤ := fun i =>
    let p := pair6List (revIdx i)
    if (p.val.1.val + p.val.2.val - 1) % 2 = 1 then -1 else 1
  let stdSum (r : Fin 3) (i j : Fin 15) : ℤ :=
    let pi := pair6List (revIdx i)
    let pj := pair6List j
    invSign6 0 1 pi.val.1 pi.val.2 pj.val.1 pj.val.2 +
    (if 1 ≤ r.val then invSign6 2 3 pi.val.1 pi.val.2 pj.val.1 pj.val.2 else 0) +
    (if 2 ≤ r.val then invSign6 4 5 pi.val.1 pi.val.2 pj.val.1 pj.val.2 else 0)
  have hcheck : ∀ (r : Fin 3) (i j : Fin 15),
      stdSum r i j = rowSign i * z410OrbitMatrix r i j := by
    decide +kernel
  let M_Q : Matrix (Fin 15) (Fin 15) ℚ :=
    (z410OrbitMatrix r).map (Int.cast : ℤ → ℚ)
  let D_sign : Matrix (Fin 15) (Fin 15) ℂ := Matrix.diagonal (fun i => (rowSign i : ℂ))
  have hD_det : D_sign.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    dsimp only [rowSign]
    split_ifs <;> norm_num
  have hperm : (w6Matrix (stdSkew6Alpha (r.val + 1))).submatrix revIdx id =
      D_sign * (M_Q.map (Rat.cast : ℚ → ℂ)) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, w6Matrix, Matrix.of_apply, D_sign,
      Matrix.diagonal_mul, M_Q, Matrix.map_apply, Rat.cast_intCast]
    have hstd_val : ∀ k : Fin 15, stdSkew6Alpha (r.val + 1) k =
        if k = 0 then 1
        else if k = 9 ∧ 1 ≤ r.val then 1
        else if k = 14 ∧ 2 ≤ r.val then 1
        else 0 := by
      have hcond : ∀ (r : Fin 3) (k : Fin 15),
          let i := (pair6List k).val.1.val
          let j := (pair6List k).val.2.val
          (i < 2 * (r.val + 1) ∧ j < 2 * (r.val + 1) ∧ i % 2 = 0 ∧ j = i + 1) ↔
            (k = 0 ∨ (k = 9 ∧ 1 ≤ r.val) ∨ (k = 14 ∧ 2 ≤ r.val)) := by decide +kernel
      have hno : ∀ (r : Fin 3) (k : Fin 15),
          ¬ ((pair6List k).val.2.val % 2 = 0 ∧ (pair6List k).val.1.val = (pair6List k).val.2.val + 1) := by
        decide +kernel
      intro k
      dsimp only [stdSkew6Alpha, stdSkew, Matrix.of_apply]
      have hnot2 := hno r k
      by_cases hlt : (pair6List k).val.1.val < 2 * (r.val + 1) ∧ (pair6List k).val.2.val < 2 * (r.val + 1)
      · simp only [hlt, and_self, ite_true]
        by_cases hp : (pair6List k).val.1.val % 2 = 0 ∧ (pair6List k).val.2.val = (pair6List k).val.1.val + 1
        · simp only [hp, and_self, ite_true]
          have hor := (hcond r k).mp ⟨hlt.1, hlt.2, hp.1, hp.2⟩
          rcases hor with rfl | ⟨rfl, hr1⟩ | ⟨rfl, hr2⟩
          · rfl
          · simp only [show (9 : Fin 15) ≠ 0 by decide, ite_false, true_and, hr1, ite_true]
          · simp only [show (14 : Fin 15) ≠ 0 by decide, show (14 : Fin 15) ≠ 9 by decide,
              false_and, ite_false, true_and, hr2, ite_true]
        · simp only [hp, hnot2, ite_false]
          have hnor : ¬ (k = 0 ∨ (k = 9 ∧ 1 ≤ r.val) ∨ (k = 14 ∧ 2 ≤ r.val)) :=
            fun hor => hp (let h := (hcond r k).mpr hor; ⟨h.2.2.1, h.2.2.2⟩)
          simp only [not_or] at hnor
          simp only [hnor.1, hnor.2.1, hnor.2.2, ite_false]
      · simp only [hlt, ite_false]
        have hnor : ¬ (k = 0 ∨ (k = 9 ∧ 1 ≤ r.val) ∨ (k = 14 ∧ 2 ≤ r.val)) :=
          fun hor => hlt (let h := (hcond r k).mpr hor; ⟨h.1, h.2.1⟩)
        simp only [not_or] at hnor
        simp only [hnor.1, hnor.2.1, hnor.2.2, ite_false]
    simp_rw [hstd_val]
    have hsub3 : (∑ k : Fin 15,
        (if k = 0 then (1 : ℂ)
         else if k = 9 ∧ 1 ≤ r.val then 1
         else if k = 14 ∧ 2 ≤ r.val then 1
         else 0) *
        (invSign6 (pair6List k).val.1 (pair6List k).val.2
          (pair6List (revIdx i)).val.1 (pair6List (revIdx i)).val.2
          (pair6List j).val.1 (pair6List j).val.2 : ℂ)) = (stdSum r i j : ℂ) := by
      let S3 : Finset (Fin 15) := {0, 9, 14}
      rw [← Finset.sum_subset (Finset.subset_univ S3)]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        dsimp only [stdSum]
        have h0 : pair6List 0 = ⟨(0, 1), by decide⟩ := rfl
        have h9 : pair6List 9 = ⟨(2, 3), by decide⟩ := rfl
        have h14 : pair6List 14 = ⟨(4, 5), by decide⟩ := rfl
        simp only [h0, h9, h14, ite_true, show (9 : Fin 15) ≠ 0 by decide,
          show (9 : Fin 15) ≠ 14 by decide, show (14 : Fin 15) ≠ 0 by decide,
          show (14 : Fin 15) ≠ 9 by decide, ite_false,
          false_and, true_and, one_mul, Int.cast_add]
        split_ifs <;> simp [add_assoc]
      · intro k _ hk
        have h0 : k ≠ 0 := fun h => hk (by simp [S3, h])
        have h9 : k ≠ 9 := fun h => hk (by simp [S3, h])
        have h14 : k ≠ 14 := fun h => hk (by simp [S3, h])
        simp [h0, h9, h14]
    rw [hsub3]
    have hc := congrArg (Int.cast : ℤ → ℂ) (hcheck r i j)
    simpa [Int.cast_mul] using hc
  have hrev_bij : Function.Bijective revIdx := by
    refine Function.Involutive.bijective (fun i => by ext; dsimp only [revIdx]; omega)
  let eRev : Fin 15 ≃ Fin 15 := Equiv.ofBijective revIdx hrev_bij
  have hr_eq : (w6Matrix (stdSkew6Alpha (r.val + 1))).rank = (M_Q.map (Rat.cast : ℚ → ℂ)).rank := by
    have hsub : (w6Matrix (stdSkew6Alpha (r.val + 1))).submatrix eRev (Equiv.refl _) =
        D_sign * (M_Q.map (Rat.cast : ℚ → ℂ)) := hperm
    have hr1 : ((w6Matrix (stdSkew6Alpha (r.val + 1))).submatrix eRev (Equiv.refl _)).rank =
        (w6Matrix (stdSkew6Alpha (r.val + 1))).rank := by
      rw [Matrix.rank_submatrix]
    rw [← hr1, hsub, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hD_det)]
  rw [hr_eq, matrix_rank_map_ratCast M_Q]
  exact z410_all_orbits_rank r

/-- Krull dimension of the rank-2 locus in `Λ² ℂ⁶ ≅ ℂ¹⁵` is at most `9`. -/
private theorem skew6_rank2_krullDim_le :
    krullDim 15 {α : Point 15 | ∃ P : Matrix (Fin 6) (Fin 6) ℂ,
      P.det ≠ 0 ∧ Pᵀ * skew6 (α ∘ pairEquiv6) * P = stdSkew 6 1} ≤ 9 := by
  let S := {α : Point 15 | ∃ P : Matrix (Fin 6) (Fin 6) ℂ,
    P.det ≠ 0 ∧ Pᵀ * skew6 (α ∘ pairEquiv6) * P = stdSkew 6 1}
  apply krullDim_cover (fun p₀ : Pair 6 => {α ∈ S | α (pairEquiv6 p₀) ≠ 0})
  · intro α hα
    have ⟨P, _, hcongr⟩ := hα
    have hne : α ≠ 0 := by
      intro h0
      subst h0
      have hsk0 : skew6 ((0 : Point 15) ∘ pairEquiv6) = 0 := by
        ext i j; simp only [skew6, Matrix.of_apply, Matrix.zero_apply, Function.comp_apply, Pi.zero_apply]
        split_ifs <;> simp
      rw [hsk0, Matrix.mul_zero, Matrix.zero_mul] at hcongr
      have h01 := congrFun (congrFun hcongr 0) 1
      simp [stdSkew] at h01
    have hex : ∃ i : Fin 15, α i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨pairEquiv6.symm i, hα, by simp [hi]⟩
  · intro p₀
    let a := p₀.val.1
    let b := p₀.val.2
    have hab : a ≠ b := ne_of_lt p₀.property
    have hcard_u : Fintype.card {k : Fin 6 // k ≠ a ∧ k ≠ b} = 4 := by
      have h1 : Fintype.card {k : Fin 6 // k ≠ a ∧ k ≠ b} +
          Fintype.card {k : Fin 6 // ¬ (k ≠ a ∧ k ≠ b)} = 6 := by
        have h := Fintype.card_congr (Equiv.sumCompl (fun k : Fin 6 => k ≠ a ∧ k ≠ b))
        rw [Fintype.card_sum, Fintype.card_fin] at h
        exact h
      have h2 : Fintype.card {k : Fin 6 // ¬ (k ≠ a ∧ k ≠ b)} = 2 := by
        let f : Fin 2 → {k : Fin 6 // ¬ (k ≠ a ∧ k ≠ b)} :=
          ![⟨a, by simp⟩, ⟨b, by simp⟩]
        have hbij : Function.Bijective f := by
          refine ⟨fun i j hij => ?_, fun ⟨k, hk⟩ => ?_⟩
          · fin_cases i <;> fin_cases j <;> first | rfl | exact (hab (congrArg Subtype.val hij)).elim |
              exact (hab (congrArg Subtype.val hij).symm).elim
          · by_cases ha : k = a
            · exact ⟨0, Subtype.ext ha.symm⟩
            · have hb : k = b := by tauto
              exact ⟨1, Subtype.ext hb.symm⟩
        exact (Fintype.card_congr (Equiv.ofBijective f hbij)).symm.trans (Fintype.card_fin 2)
      omega
    have hcard_v : Fintype.card {k : Fin 6 // k ≠ a} = 5 := by
      have h1 : Fintype.card {k : Fin 6 // k ≠ a} + Fintype.card {k : Fin 6 // ¬ k ≠ a} = 6 := by
        have h := Fintype.card_congr (Equiv.sumCompl (fun k : Fin 6 => k ≠ a))
        rw [Fintype.card_sum, Fintype.card_fin] at h
        exact h
      have h2 : Fintype.card {k : Fin 6 // ¬ k ≠ a} = 1 := by
        have : Unique {k : Fin 6 // ¬ k ≠ a} :=
          { default := ⟨a, by simp⟩
            uniq := fun ⟨k, hk⟩ => Subtype.ext (not_ne_iff.mp hk) }
        exact Fintype.card_unique
      omega
    let eu : {k : Fin 6 // k ≠ a ∧ k ≠ b} ≃ Fin 4 := Fintype.equivFinOfCardEq hcard_u
    let ev : {k : Fin 6 // k ≠ a} ≃ Fin 5 := Fintype.equivFinOfCardEq hcard_v
    let uPoly (k : Fin 6) : CCZ412KrullTools.Poly 9 :=
      if h : k = a then 1
      else if h' : k = b then 0
      else X (Fin.castAdd 5 (eu ⟨k, h, h'⟩))
    let vPoly (k : Fin 6) : CCZ412KrullTools.Poly 9 :=
      if h : k = a then 0
      else X (Fin.natAdd 4 (ev ⟨k, h⟩))
    let F : Fin 15 → CCZ412KrullTools.Poly 9 := fun i =>
      let p := pair6List i
      uPoly p.val.1 * vPoly p.val.2 - vPoly p.val.1 * uPoly p.val.2
    have hsub : {α ∈ S | α (pairEquiv6 p₀) ≠ 0} ⊆ polyMap F '' (Set.univ : Set (Point 9)) := by
      rintro α ⟨⟨P, hP, hcongr⟩, hα0⟩
      let Q := P⁻¹
      have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
      have hPQ : Qᵀ * stdSkew 6 1 * Q = skew6 (α ∘ pairEquiv6) := by
        calc
          Qᵀ * stdSkew 6 1 * Q
              = Pᵀ⁻¹ * (Pᵀ * skew6 (α ∘ pairEquiv6) * P) * P⁻¹ := by
                rw [← hcongr, Matrix.transpose_nonsing_inv]
          _ = (Pᵀ⁻¹ * Pᵀ) * skew6 (α ∘ pairEquiv6) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
          _ = skew6 (α ∘ pairEquiv6) := by
                rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
                  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul, Matrix.mul_one]
      let u : Fin 6 → ℂ := fun k => Q 0 k
      let v : Fin 6 → ℂ := fun k => Q 1 k
      have hstd1 (x y : Fin 6) : stdSkew 6 1 x y =
          if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0 := by
        have hc1 : ∀ a b : Fin 6,
            (a.val < 2 ∧ b.val < 2 ∧ a.val % 2 = 0 ∧ b.val = a.val + 1) ↔ (a = 0 ∧ b = 1) := by
          decide +kernel
        have hc2 : ∀ a b : Fin 6,
            (a.val < 2 ∧ b.val < 2 ∧ b.val % 2 = 0 ∧ a.val = b.val + 1) ↔ (a = 1 ∧ b = 0) := by
          decide +kernel
        dsimp only [stdSkew, Matrix.of_apply]
        by_cases hlt : x.val < 2 * 1 ∧ y.val < 2 * 1
        · simp only [hlt, and_self, ite_true]
          have h1 : (x.val % 2 = 0 ∧ y.val = x.val + 1) ↔ (x = 0 ∧ y = 1) :=
            ⟨fun h => (hc1 x y).mp ⟨hlt.1, hlt.2, h.1, h.2⟩,
             fun h => let q := (hc1 x y).mpr h; ⟨q.2.2.1, q.2.2.2⟩⟩
          have h2 : (y.val % 2 = 0 ∧ x.val = y.val + 1) ↔ (x = 1 ∧ y = 0) :=
            ⟨fun h => (hc2 x y).mp ⟨hlt.1, hlt.2, h.1, h.2⟩,
             fun h => let q := (hc2 x y).mpr h; ⟨q.2.2.1, q.2.2.2⟩⟩
          simp only [h1, h2]
        · simp only [hlt, ite_false]
          have h1 : ¬ (x = 0 ∧ y = 1) := fun h => hlt (let q := (hc1 x y).mpr h; ⟨q.1, q.2.1⟩)
          have h2 : ¬ (x = 1 ∧ y = 0) := fun h => hlt (let q := (hc2 x y).mpr h; ⟨q.1, q.2.1⟩)
          simp only [h1, h2, ite_false]
      have hα_uv : ∀ i j : Fin 6, skew6 (α ∘ pairEquiv6) i j = u i * v j - v i * u j := by
        intro i j
        rw [← hPQ]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hstd1, Fin.sum_univ_six, u, v]
        norm_num
        ring
      let c := u a * v b - v a * u b
      have hc : c ≠ 0 := by
        have h1 := hα_uv a b
        have h2 : skew6 (α ∘ pairEquiv6) a b = α (pairEquiv6 p₀) := by
          have hp0 := skew6_pair6List α (pairEquiv6 p₀)
          rw [← pairEquiv6_symm_eq, Equiv.symm_apply_apply] at hp0
          exact hp0
        rw [h2] at h1
        dsimp only [c]
        rw [← h1]
        exact hα0
      let u' : Fin 6 → ℂ := fun k => (v b * u k - u b * v k) / c
      let v' : Fin 6 → ℂ := fun k => -v a * u k + u a * v k
      have hu'a : u' a = 1 := by
        dsimp only [u']
        rw [div_eq_iff hc]
        dsimp only [c]
        ring
      have hu'b : u' b = 0 := by
        dsimp only [u']
        rw [show v b * u b - u b * v b = 0 by ring, zero_div]
      have hv'a : v' a = 0 := by
        simp only [v']; ring
      have huv' : ∀ i j : Fin 6, u' i * v' j - v' i * u' j = u i * v j - v i * u j := by
        intro i j
        dsimp only [u', v']
        have hnum : ((v b * u i - u b * v i) * (-v a * u j + u a * v j) -
            (-v a * u i + u a * v i) * (v b * u j - u b * v j)) = c * (u i * v j - v i * u j) := by
          dsimp only [c]; ring
        calc
          (v b * u i - u b * v i) / c * (-v a * u j + u a * v j) -
              (-v a * u i + u a * v i) * ((v b * u j - u b * v j) / c)
              = ((v b * u i - u b * v i) * (-v a * u j + u a * v j) -
                  (-v a * u i + u a * v i) * (v b * u j - u b * v j)) / c := by ring
          _ = (c * (u i * v j - v i * u j)) / c := by rw [hnum]
          _ = u i * v j - v i * u j := mul_div_cancel_left₀ _ hc
      let t : Point 9 :=
        Fin.append (fun j : Fin 4 => u' (eu.symm j).val) (fun j : Fin 5 => v' (ev.symm j).val)
      refine ⟨t, Set.mem_univ _, ?_⟩
      funext i
      let p := pair6List i
      have heval_u (k : Fin 6) : aeval t (uPoly k) = u' k := by
        dsimp only [uPoly]
        by_cases hk : k = a
        · subst hk; simp [hu'a]
        · by_cases hk' : k = b
          · subst hk'; simp [hk, hu'b]
          · simp [hk, hk', t, Fin.append_left]
      have heval_v (k : Fin 6) : aeval t (vPoly k) = v' k := by
        dsimp only [vPoly]
        by_cases hk : k = a
        · subst hk; simp [hv'a]
        · simp [hk, t, Fin.append_right]
      simp only [polyMap, F, map_sub, map_mul, heval_u, heval_v, huv']
      exact (hα_uv p.val.1 p.val.2).symm.trans (skew6_pair6List α i)
    exact (krullDim_mono 15 hsub).trans ((krullDim_poly_image_le Set.univ F).trans (krullDim_le_ambient 9 Set.univ))

/-- Krull dimension of the rank-4 locus in `Λ² ℂ⁶ ≅ ℂ¹⁵` is at most `14`. -/
private theorem skew6_rank4_krullDim_le :
    krullDim 15 {α : Point 15 | ∃ P : Matrix (Fin 6) (Fin 6) ℂ,
      P.det ≠ 0 ∧ Pᵀ * skew6 (α ∘ pairEquiv6) * P = stdSkew 6 2} ≤ 14 := by
  let M_poly : Matrix (Fin 6) (Fin 6) (CCZ412KrullTools.Poly 15) :=
    Matrix.of fun i j =>
      if h : i < j then X (pairEquiv6 ⟨(i, j), h⟩)
      else if h' : j < i then -X (pairEquiv6 ⟨(j, i), h'⟩)
      else 0
  let pdet : CCZ412KrullTools.Poly 15 := M_poly.det
  have heval_det (α : Point 15) : MvPolynomial.eval α pdet = (skew6 (α ∘ pairEquiv6)).det := by
    rw [show pdet = M_poly.det from rfl, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, skew6, Matrix.of_apply,
      Function.comp_apply]
    split_ifs <;> simp
  have hpne : pdet ≠ 0 := by
    intro h0
    have h1 := heval_det (stdSkew6Alpha 3)
    rw [h0, map_zero, stdSkew6_eq 3] at h1
    have hsq : stdSkew 6 3 * stdSkew 6 3 = -(1 : Matrix (Fin 6) (Fin 6) ℂ) := by
      let S_Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j =>
        if i.val < 6 ∧ j.val < 6 then
          if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
          else if j.val % 2 = 0 ∧ i.val = j.val + 1 then -1
          else 0
        else 0
      have hZ : S_Z * S_Z = -(1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide +kernel
      have hcast : stdSkew 6 3 = (Int.castRingHom ℂ).mapMatrix S_Z := by
        ext i j; simp only [stdSkew, S_Z, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp
      rw [hcast, ← map_mul, hZ]
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply,
        eq_intCast, Int.cast_neg]
      split_ifs <;> simp
    have hdet_sq : (stdSkew 6 3).det * (stdSkew 6 3).det = 1 := by
      rw [← Matrix.det_mul, hsq, Matrix.det_neg, Matrix.det_one]
      norm_num
    rw [← h1, zero_mul] at hdet_sq
    exact zero_ne_one hdet_sq
  have hsub : {α : Point 15 | ∃ P : Matrix (Fin 6) (Fin 6) ℂ,
      P.det ≠ 0 ∧ Pᵀ * skew6 (α ∘ pairEquiv6) * P = stdSkew 6 2} ⊆
      {α : Point 15 | MvPolynomial.eval α pdet = 0} := by
    rintro α ⟨P, hP, hcongr⟩
    rw [Set.mem_ofPred_eq, heval_det]
    have hdet0 : (stdSkew 6 2).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero (5 : Fin 6) (fun j => by simp [stdSkew])
    have hm := congrArg Matrix.det hcongr
    simp only [Matrix.det_mul, Matrix.det_transpose, hdet0] at hm
    rcases mul_eq_zero.mp hm with h1 | hP0
    · rcases mul_eq_zero.mp h1 with hP0 | hA0
      · exact (hP hP0).elim
      · exact hA0
    · exact (hP hP0).elim
  exact (krullDim_mono 15 hsub).trans (krullDim_hypersurface_le pdet hpne)

/-- Formal complete-intersection Krull dimension equality for `Z(4,10)`:
`krullDim 90 (ccdZeroLocus 4 6) = 75`. -/
theorem z410_complete_intersection_krullDim :
    krullDim 90 (ccdZeroLocus 4 6) = 75 := by
  classical
  apply le_antisymm
  · -- Coordinate split `Point 90 ≃ₗ[ℂ] Point (45 + 45)` into `(u, v) = (u_0, u_1, u_2; v_0, v_1, v_2)`
    let pair4Idx : Fin 3 × Bool → Pair 4 := fun x =>
      match x with
      | (0, false) => ⟨(0, 1), by decide⟩
      | (1, false) => ⟨(0, 2), by decide⟩
      | (2, false) => ⟨(0, 3), by decide⟩
      | (0, true)  => ⟨(2, 3), by decide⟩
      | (1, true)  => ⟨(1, 3), by decide⟩
      | (2, true)  => ⟨(1, 2), by decide⟩
    let splitIdx : Fin 90 ≃ DoubleExc 4 6 :=
      let e1 : Fin 90 ≃ (Fin 3 × Bool) × Fin 15 :=
        { toFun := fun k =>
            if h : k.val < 45 then
              ((⟨k.val / 15, by omega⟩, false), ⟨k.val % 15, by omega⟩)
            else
              ((⟨(k.val - 45) / 15, by omega⟩, true), ⟨(k.val - 45) % 15, by omega⟩)
          invFun := fun x =>
            ⟨(if x.1.2 then 45 else 0) + 15 * x.1.1.val + x.2.val, by
              cases x.1.2 <;> have := x.1.1.isLt <;> have := x.2.isLt <;> simp <;> omega⟩
          left_inv := fun k => by
            apply Fin.ext
            by_cases h : k.val < 45 <;> simp [h] <;> omega
          right_inv := fun ⟨⟨a, b⟩, j⟩ => by
            have ha := a.isLt; have hj := j.isLt
            cases b
            · have hlt : (if false then 45 else 0) + 15 * a.val + j.val < 45 := by simp; omega
              dsimp only
              rw [dite_eq_left hlt]
              refine Prod.ext (Prod.ext (Fin.ext (by dsimp only; simp only [Bool.false_eq_true, ite_false, zero_add]; omega)) rfl)
                (Fin.ext (by dsimp only; simp only [Bool.false_eq_true, ite_false, zero_add]; omega))
            · have hge : ¬ ((if true then 45 else 0) + 15 * a.val + j.val < 45) := by simp; omega
              dsimp only
              rw [dite_eq_right hge]
              refine Prod.ext (Prod.ext (Fin.ext (by dsimp only; simp only [ite_true]; omega)) rfl)
                (Fin.ext (by dsimp only; simp only [ite_true]; omega)) }
      let ePair4 : Fin 3 × Bool ≃ Pair 4 := Equiv.ofBijective pair4Idx (by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
        · have hinj : Function.Injective pair4Idx := by decide +kernel
          exact hinj
        · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_pair]; decide)
      e1.trans (Equiv.prodCongr ePair4 pairEquiv6.symm)
    -- Sign adjustment on `v_1` (`a = 1, b = true`) so all 3 blocks share the same `+` sign
    let sign410 (k : Fin 90) : ℂ := if 60 ≤ k.val ∧ k.val < 75 then -1 else 1
    let coordEquiv : Point (Nat.choose 4 2 * Nat.choose 6 2) ≃ₗ[ℂ] Point (45 + 45) :=
      { toFun := fun x k => sign410 k * x (excIndexEquiv 4 6 (splitIdx k))
        invFun := fun y j =>
          let k := splitIdx.symm ((excIndexEquiv 4 6).symm j)
          sign410 k * y k
        map_add' := fun x y => by funext k; simp only [Pi.add_apply]; ring
        map_smul' := fun c x => by funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        left_inv := fun x => by
          funext j
          simp only [Equiv.apply_symm_apply, sign410]
          split_ifs <;> ring
        right_inv := fun y => by
          funext k
          simp only [Equiv.symm_apply_apply, sign410]
          split_ifs <;> ring }
    -- Block matrix `M410 u : Matrix (Fin 15) (Fin 45) ℂ` whose rows are the 15 CCD quadrics
    let blockU (u : Point 45) (a : Fin 3) : Point 15 :=
      fun j => u ⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
    let M410 (u : Point 45) : Matrix (Fin 15) (Fin 45) ℂ :=
      Matrix.of fun i j =>
        w6Matrix (blockU u ⟨j.val / 15, by omega⟩) i ⟨j.val % 15, by omega⟩
    -- Verify `coordEquiv '' ccdZeroLocus 4 6 ⊆ linearFiber Set.univ M410`
    have hquad_match : ∀ (u v : Point 45) (p : Fin 15),
        let y : Point (45 + 45) := Fin.append u v
        let x : Point (Nat.choose 4 2 * Nat.choose 6 2) := coordEquiv.symm y
        let Q : Quad4 6 := ⟨Finset.univ.filter (fun z : Fin 6 =>
          z ≠ (pair6List p).val.1 ∧ z ≠ (pair6List p).val.2), by
            have h1 : ∀ p : Fin 15, (Finset.univ.filter (fun z : Fin 6 =>
                z ≠ (pair6List p).val.1 ∧ z ≠ (pair6List p).val.2)).card = 4 := by decide +kernel
            exact h1 p⟩
        (M410 u *ᵥ v) p =
          (if ((pair6List p).val.1.val + (pair6List p).val.2.val - 1) % 2 = 1 then (-1 : ℂ) else 1) *
            MvPolynomial.eval (x ∘ excIndexEquiv 4 6)
              (ccdQuad ℂ 4 6 (orderedQuad idEmb4, Q)) := by
      intro u v p
      dsimp only
      let x := coordEquiv.symm (Fin.append u v)
      have hx_u (a : Fin 3) (j : Fin 15) :
          x (excIndexEquiv 4 6 (pair4Idx (a, false), pair6List j)) = blockU u a j := by
        let k : Fin 90 := ⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
        have hk : splitIdx k = (pair4Idx (a, false), pair6List j) := by
          simp only [splitIdx, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
            Prod.map, Equiv.ofBijective_apply, pairEquiv6_symm_eq]
          have hlt : k.val < 45 := by dsimp only [k]; have := a.isLt; have := j.isLt; omega
          simp only [dite_eq_left hlt]
          have hdiv : k.val / 15 = a.val := by dsimp only [k]; have := j.isLt; omega
          have hmod : k.val % 15 = j.val := by dsimp only [k]; have := j.isLt; omega
          exact congrArg₂ Prod.mk (congrArg pair4Idx (Prod.ext (Fin.ext hdiv) rfl))
            (congrArg pair6List (Fin.ext hmod))
        have hs : sign410 k = 1 := by
          dsimp only [sign410, k]; split_ifs with h
          · exfalso; have := a.isLt; have := j.isLt; omega
          · rfl
        have hy : Fin.append u v k = blockU u a j := by
          have hk_eq : k = Fin.castAdd 45 ⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩ :=
            Fin.ext rfl
          rw [hk_eq, Fin.append_left]
        change sign410 (splitIdx.symm ((excIndexEquiv 4 6).symm (excIndexEquiv 4 6 (pair4Idx (a, false), pair6List j)))) *
          Fin.append u v (splitIdx.symm ((excIndexEquiv 4 6).symm (excIndexEquiv 4 6 (pair4Idx (a, false), pair6List j)))) = _
        rw [Equiv.symm_apply_apply, ← hk, Equiv.symm_apply_apply, hs, one_mul, hy]
      have hx_v (a : Fin 3) (j : Fin 15) :
          x (excIndexEquiv 4 6 (pair4Idx (a, true), pair6List j)) =
            (if a = 1 then -1 else 1) * blockU v a j := by
        let k : Fin 90 := ⟨45 + 15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
        have hk : splitIdx k = (pair4Idx (a, true), pair6List j) := by
          simp only [splitIdx, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
            Prod.map, Equiv.ofBijective_apply, pairEquiv6_symm_eq]
          have hge : ¬ k.val < 45 := by dsimp only [k]; omega
          simp only [dite_eq_right hge]
          have hdiv : (k.val - 45) / 15 = a.val := by dsimp only [k]; have := j.isLt; omega
          have hmod : (k.val - 45) % 15 = j.val := by dsimp only [k]; have := j.isLt; omega
          exact congrArg₂ Prod.mk (congrArg pair4Idx (Prod.ext (Fin.ext hdiv) rfl))
            (congrArg pair6List (Fin.ext hmod))
        have hs : sign410 k = if a = 1 then -1 else 1 := by
          have hj := j.isLt
          have hcond : (60 ≤ 45 + 15 * a.val + j.val ∧ 45 + 15 * a.val + j.val < 75) ↔ a = 1 := by
            constructor
            · intro h; exact Fin.ext (by have := a.isLt; omega)
            · rintro rfl; change 60 ≤ 45 + 15 * 1 + j.val ∧ 45 + 15 * 1 + j.val < 75; omega
          simp only [sign410, k, hcond]
        have hy : Fin.append u v k = blockU v a j := by
          have hk_eq : k = Fin.natAdd 45 (⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩ : Fin 45) :=
            Fin.ext (by dsimp only [k, Fin.natAdd]; omega)
          rw [hk_eq, Fin.append_right]
        change sign410 (splitIdx.symm ((excIndexEquiv 4 6).symm (excIndexEquiv 4 6 (pair4Idx (a, true), pair6List j)))) *
          Fin.append u v (splitIdx.symm ((excIndexEquiv 4 6).symm (excIndexEquiv 4 6 (pair4Idx (a, true), pair6List j)))) = _
        rw [Equiv.symm_apply_apply, ← hk, Equiv.symm_apply_apply, hs, hy]
      let qEmb (p : Fin 15) : Fin 4 ↪o Fin 6 :=
        let i := (pair6List p).val.1
        let j : Fin 5 := ⟨(pair6List p).val.2.val - 1, by have := (pair6List p).val.2.isLt; omega⟩
        (Fin.succAboveOrderEmb j).trans (Fin.succAboveOrderEmb i)
      have hQcard : ∀ p : Fin 15, (Finset.univ.filter (fun z : Fin 6 =>
          z ≠ (pair6List p).val.1 ∧ z ≠ (pair6List p).val.2)).card = 4 := by decide +kernel
      have hQ_eq : (⟨Finset.univ.filter (fun z : Fin 6 =>
          z ≠ (pair6List p).val.1 ∧ z ≠ (pair6List p).val.2), hQcard p⟩ : Quad4 6) =
          orderedQuad (qEmb p) := by
        apply Subtype.ext
        ext z
        have h : ∀ (p : Fin 15) (z : Fin 6),
            (z ≠ (pair6List p).val.1 ∧ z ≠ (pair6List p).val.2) ↔
            ∃ t : Fin 4, qEmb p t = z := by decide +kernel
        simpa [orderedQuad] using h p z
      rw [hQ_eq, ← eval_rename (excIndexEquiv 4 6),
        show MvPolynomial.rename (excIndexEquiv 4 6)
            (ccdQuad ℂ 4 6 (orderedQuad idEmb4, orderedQuad (qEmb p))) =
          ccdPoly 4 6 (orderedQuad idEmb4, orderedQuad (qEmb p)) from rfl,
        ccdPoly_eq_sum_terms]
      have hlhs : (M410 u *ᵥ v) p =
          ∑ a : Fin 3, ∑ k : Fin 15, ∑ j : Fin 15,
            blockU u a k * blockU v a j *
              (invSign6 (pair6List k).val.1 (pair6List k).val.2
                (pair6List p).val.1 (pair6List p).val.2
                (pair6List j).val.1 (pair6List j).val.2 : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, M410, Matrix.of_apply, w6Matrix, Finset.sum_mul]
        let e45 : Fin 3 × Fin 15 ≃ Fin 45 :=
          { toFun := fun ⟨a, j⟩ => ⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
            invFun := fun m => (⟨m.val / 15, by omega⟩, ⟨m.val % 15, by omega⟩)
            left_inv := fun ⟨a, j⟩ => Prod.ext (Fin.ext (by dsimp only; have := j.isLt; omega))
              (Fin.ext (by dsimp only; have := j.isLt; omega))
            right_inv := fun m => Fin.ext (by dsimp only; omega) }
        rw [← e45.sum_comp, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _
        have hdiv : (e45 (a, j)).val / 15 = a.val := by dsimp only [e45, Equiv.coe_fn_mk]; have := j.isLt; omega
        have hmod : (e45 (a, j)).val % 15 = j.val := by dsimp only [e45, Equiv.coe_fn_mk]; have := j.isLt; omega
        have hba : (⟨(e45 (a, j)).val / 15, by omega⟩ : Fin 3) = a := Fin.ext hdiv
        have hbj : (⟨(e45 (a, j)).val % 15, by omega⟩ : Fin 15) = j := Fin.ext hmod
        rw [hba, hbj]
        have hvj : v (e45 (a, j)) = blockU v a j := rfl
        rw [hvj]
        ring
      have hterm_id (a b : Fin 3) (c : Bool) :
          let pf := quadFactors idEmb4 (qEmb p) a b c
          MvPolynomial.eval x (ccdPolyTerm idEmb4 (qEmb p) (a, b, c)) =
            (if b = 1 then (-1 : ℂ) else 1) *
              blockU u a (pairEquiv6 pf.1.2) * blockU v a (pairEquiv6 pf.2.2) := by
        have hpf : ∀ (p : Fin 15) (a b : Fin 3) (c : Bool),
            (quadFactors idEmb4 (qEmb p) a b c).1.1 = pair4Idx (a, false) ∧
            (quadFactors idEmb4 (qEmb p) a b c).2.1 = pair4Idx (a, true) := by decide +kernel
        dsimp only [ccdPolyTerm]
        have h1eq : (quadFactors idEmb4 (qEmb p) a b c).1 =
            (pair4Idx (a, false), pair6List (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).1.2)) :=
          Prod.ext (hpf p a b c).1 (by rw [← pairEquiv6_symm_eq, Equiv.symm_apply_apply])
        have h2eq : (quadFactors idEmb4 (qEmb p) a b c).2 =
            (pair4Idx (a, true), pair6List (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).2.2)) :=
          Prod.ext (hpf p a b c).2 (by rw [← pairEquiv6_symm_eq, Equiv.symm_apply_apply])
        have hval_eval : MvPolynomial.eval x
            (X (excIndexEquiv 4 6 (quadFactors idEmb4 (qEmb p) a b c).1) *
             X (excIndexEquiv 4 6 (quadFactors idEmb4 (qEmb p) a b c).2)) =
            (if a = 1 then -1 else 1) *
              blockU u a (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).1.2) *
              blockU v a (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).2.2) := by
          rw [map_mul, eval_X, eval_X, h1eq, h2eq, hx_u, hx_v]
          simp only [← pairEquiv6_symm_eq, Equiv.apply_symm_apply]
          ring
        have hsgn : (if (decide (a = 1) ^^ decide (b = 1)) = true then (-1 : ℂ) else 1) *
            (if a = 1 then -1 else 1) = (if b = 1 then -1 else 1) := by
          by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]
        by_cases hs : (decide (a = 1) ^^ decide (b = 1)) = true
        · simp only [hs, ite_true, map_neg, hval_eval]
          simp only [hs, ite_true] at hsgn
          linear_combination hsgn *
            (blockU u a (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).1.2) *
             blockU v a (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).2.2))
        · simp only [hs, Bool.false_eq_true, ite_false, hval_eval]
          simp only [hs, Bool.false_eq_true, ite_false] at hsgn
          linear_combination hsgn *
            (blockU u a (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).1.2) *
             blockU v a (pairEquiv6 (quadFactors idEmb4 (qEmb p) a b c).2.2))
      -- Fast match: only the 6 `(b, c)` pairs have nonzero `invSign6 k p j`!
      let fIdx (p : Fin 15) (b : Fin 3) (c : Bool) : Fin 15 × Fin 15 :=
        let pf := quadFactors idEmb4 (qEmb p) 0 b c
        (⟨pairOrdinal 6 pf.1.2, pairOrdinal_lt 6 pf.1.2⟩,
         ⟨pairOrdinal 6 pf.2.2, pairOrdinal_lt 6 pf.2.2⟩)
      have hfIdx_eq (b : Fin 3) (c : Bool) :
          fIdx p b c = (pairEquiv6 (quadFactors idEmb4 (qEmb p) 0 b c).1.2,
                        pairEquiv6 (quadFactors idEmb4 (qEmb p) 0 b c).2.2) := by
        exact Prod.ext (Fin.ext (pairEquiv6_val _).symm) (Fin.ext (pairEquiv6_val _).symm)
      have hf_inj : ∀ (p : Fin 15) (b₁ b₂ : Fin 3) (c₁ c₂ : Bool),
          fIdx p b₁ c₁ = fIdx p b₂ c₂ → b₁ = b₂ ∧ c₁ = c₂ := by decide +kernel
      have hf_val : ∀ (p : Fin 15) (b : Fin 3) (c : Bool),
          let kj := fIdx p b c
          invSign6 (pair6List kj.1).val.1 (pair6List kj.1).val.2
            (pair6List p).val.1 (pair6List p).val.2
            (pair6List kj.2).val.1 (pair6List kj.2).val.2 =
          (if ((pair6List p).val.1.val + (pair6List p).val.2.val - 1) % 2 = 1 then -1 else 1) *
            (if b = 1 then -1 else 1) := by decide +kernel
      have hfin4_split : ∀ (t0 t1 t2 t3 : Fin 4),
          t0 < t1 → t2 < t3 → t0 ≠ t2 → t0 ≠ t3 → t1 ≠ t2 → t1 ≠ t3 →
          ∃ b : Fin 3, ∃ c : Bool,
            ((quadFactors idEmb4 idEmb4 0 b c).1.2.val = (t0, t1)) ∧
            ((quadFactors idEmb4 idEmb4 0 b c).2.2.val = (t2, t3)) := by
        decide +kernel
      have hqEmb_surj (z : Fin 6) (h1 : z ≠ (pair6List p).val.1) (h2 : z ≠ (pair6List p).val.2) :
          ∃ t : Fin 4, qEmb p t = z := by
        have h : ∀ (p : Fin 15) (z : Fin 6),
            (z ≠ (pair6List p).val.1 ∧ z ≠ (pair6List p).val.2) →
            ∃ t : Fin 4, qEmb p t = z := by decide +kernel
        exact h p z ⟨h1, h2⟩
      rw [hlhs, map_sum, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      have hpf_indep : ∀ (a : Fin 3) (b : Fin 3) (c : Bool),
          (quadFactors idEmb4 (qEmb p) a b c).1.2 = (quadFactors idEmb4 (qEmb p) 0 b c).1.2 ∧
          (quadFactors idEmb4 (qEmb p) a b c).2.2 = (quadFactors idEmb4 (qEmb p) 0 b c).2.2 :=
        fun _ _ c => by cases c <;> exact ⟨rfl, rfl⟩
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let S6 : Finset (Fin 15 × Fin 15) := Finset.univ.image (fun bc : Fin 3 × Bool => fIdx p bc.1 bc.2)
      have hS6_inj : Set.InjOn (fun bc : Fin 3 × Bool => fIdx p bc.1 bc.2) (Finset.univ : Finset (Fin 3 × Bool)) := by
        rintro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
        have ⟨hb, hc⟩ := hf_inj p b₁ b₂ c₁ c₂ heq
        exact Prod.ext hb hc
      rw [← Finset.sum_subset (Finset.subset_univ S6)]
      · rw [Finset.sum_image hS6_inj]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        rintro ⟨b, c⟩ _
        have h1 := hterm_id a b c
        dsimp only at h1
        rw [h1, (hpf_indep a b c).1, (hpf_indep a b c).2]
        have hv := congrArg (Int.cast : ℤ → ℂ) (hf_val p b c)
        simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hv
        rw [hv, hfIdx_eq b c]
        ring
      · rintro ⟨k, j⟩ _ hnot
        have hz : invSign6 (pair6List k).val.1 (pair6List k).val.2
            (pair6List p).val.1 (pair6List p).val.2
            (pair6List j).val.1 (pair6List j).val.2 = 0 := by
          by_contra hne
          have ⟨⟨hk1p1, hk1p2⟩, ⟨hk2p1, hk2p2⟩, ⟨hj1p1, hj1p2⟩, ⟨hj2p1, hj2p2⟩,
                hk1j1, hk1j2, hk2j1, hk2j2⟩ := invSign6_ne_zero_pw hne
          obtain ⟨t0, ht0⟩ := hqEmb_surj (pair6List k).val.1 hk1p1 hk1p2
          obtain ⟨t1, ht1⟩ := hqEmb_surj (pair6List k).val.2 hk2p1 hk2p2
          obtain ⟨t2, ht2⟩ := hqEmb_surj (pair6List j).val.1 hj1p1 hj1p2
          obtain ⟨t3, ht3⟩ := hqEmb_surj (pair6List j).val.2 hj2p1 hj2p2
          have ht01 : t0 < t1 := (qEmb p).lt_iff_lt.mp (by rw [ht0, ht1]; exact (pair6List k).property)
          have ht23 : t2 < t3 := (qEmb p).lt_iff_lt.mp (by rw [ht2, ht3]; exact (pair6List j).property)
          have h02 : t0 ≠ t2 := fun h => hk1j1 (by rw [← ht0, ← ht2, h])
          have h03 : t0 ≠ t3 := fun h => hk1j2 (by rw [← ht0, ← ht3, h])
          have h12 : t1 ≠ t2 := fun h => hk2j1 (by rw [← ht1, ← ht2, h])
          have h13 : t1 ≠ t3 := fun h => hk2j2 (by rw [← ht1, ← ht3, h])
          obtain ⟨b, c, hbc1, hbc2⟩ := hfin4_split t0 t1 t2 t3 ht01 ht23 h02 h03 h12 h13
          apply hnot
          refine Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, ?_⟩
          rw [hfIdx_eq b c]
          have heq1 : (quadFactors idEmb4 (qEmb p) 0 b c).1.2 = pair6List k := by
            apply Subtype.ext
            have hm : (quadFactors idEmb4 (qEmb p) 0 b c).1.2.val =
                (qEmb p (quadFactors idEmb4 idEmb4 0 b c).1.2.val.1,
                 qEmb p (quadFactors idEmb4 idEmb4 0 b c).1.2.val.2) := by cases c <;> rfl
            rw [hm, hbc1]; exact Prod.ext ht0 ht1
          have heq2 : (quadFactors idEmb4 (qEmb p) 0 b c).2.2 = pair6List j := by
            apply Subtype.ext
            have hm : (quadFactors idEmb4 (qEmb p) 0 b c).2.2.val =
                (qEmb p (quadFactors idEmb4 idEmb4 0 b c).2.2.val.1,
                 qEmb p (quadFactors idEmb4 idEmb4 0 b c).2.2.val.2) := by cases c <;> rfl
            rw [hm, hbc2]; exact Prod.ext ht2 ht3
          rw [heq1, heq2, ← pairEquiv6_symm_eq, ← pairEquiv6_symm_eq,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hz, Int.cast_zero, mul_zero]
    -- Transport `krullDim 90 (ccdZeroLocus 4 6)` to `linearFiber Set.univ M410`
    have hsub_fib : coordEquiv '' ccdZeroLocus 4 6 ⊆ linearFiber (Set.univ : Set (Point 45)) M410 := by
      rintro y ⟨x, hx, rfl⟩
      let u : Point 45 := fun i => coordEquiv x (Fin.castAdd 45 i)
      let v : Point 45 := fun i => coordEquiv x (Fin.natAdd 45 i)
      have happ : Fin.append u v = coordEquiv x := by
        funext k
        cases k using Fin.addCases with
        | left i => rw [Fin.append_left]
        | right i => rw [Fin.append_right]
      refine ⟨u, Set.mem_univ _, v, ?_, happ⟩
      funext p
      have hm := hquad_match u v p
      dsimp only at hm
      rw [happ, LinearEquiv.symm_apply_apply] at hm
      rw [mem_ccdZeroLocus_iff] at hx
      rw [hm, hx, mul_zero]
      rfl
    -- Build the incidence cone `I_cone ⊆ Point (45 + 15)` and bound its dimension `≤ 36`
    let I_cone : Set (Point (45 + 15)) :=
      {z | let u : Point 45 := fun i => z (Fin.castAdd 15 i)
           let α : Point 15 := fun j => z (Fin.natAdd 45 j)
           α ≠ 0 ∧ (M410 u)ᵀ *ᵥ α = 0}
    -- Flip `(u, α)` to `(α, u)` via `flip45_15` so `I_cone` is a linear fiber over `α ≠ 0`
    let flip45_15 : Point (45 + 15) ≃ₗ[ℂ] Point (15 + 45) :=
      { toFun := fun z => Fin.append (fun j : Fin 15 => z (Fin.natAdd 45 j))
                                     (fun i : Fin 45 => z (Fin.castAdd 15 i))
        invFun := fun w => Fin.append (fun i : Fin 45 => w (Fin.natAdd 15 i))
                                      (fun j : Fin 15 => w (Fin.castAdd 45 j))
        map_add' := fun a b => by funext k; cases k using Fin.addCases <;> simp
        map_smul' := fun c a => by funext k; cases k using Fin.addCases <;> simp
        left_inv := fun z => by funext k; cases k using Fin.addCases <;> simp
        right_inv := fun w => by funext k; cases k using Fin.addCases <;> simp }
    let diagW6 (α : Point 15) : Matrix (Fin 45) (Fin 45) ℂ :=
      Matrix.of fun i j =>
        if i.val / 15 = j.val / 15 then w6Matrix α ⟨i.val % 15, by omega⟩ ⟨j.val % 15, by omega⟩
        else 0
    have hdiag_rank (α : Point 15) : (diagW6 α).rank = 3 * (w6Matrix α).rank := by
      let e : Fin 15 × Fin 3 ≃ Fin 45 :=
        { toFun := fun ⟨j, a⟩ => ⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
          invFun := fun m => (⟨m.val % 15, by omega⟩, ⟨m.val / 15, by omega⟩)
          left_inv := fun ⟨j, a⟩ => Prod.ext (Fin.ext (by dsimp only; have := j.isLt; omega))
            (Fin.ext (by dsimp only; have := j.isLt; omega))
          right_inv := fun m => Fin.ext (by dsimp only; omega) }
      have hsub_eq : (diagW6 α).submatrix e e =
          Matrix.blockDiagonal (fun _ : Fin 3 => w6Matrix α) := by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [Matrix.submatrix_apply, diagW6, Matrix.of_apply, Matrix.blockDiagonal_apply,
          e, Equiv.coe_fn_mk]
        have ha : (15 * a.val + i.val) / 15 = a.val := by have := i.isLt; omega
        have hb : (15 * b.val + j.val) / 15 = b.val := by have := j.isLt; omega
        have hi : (15 * a.val + i.val) % 15 = i.val := by have := i.isLt; omega
        have hj : (15 * b.val + j.val) % 15 = j.val := by have := j.isLt; omega
        by_cases hab : a = b
        · subst hab
          simp only [ha, hb, ite_true]
          have hi' : (⟨(15 * a.val + i.val) % 15, by omega⟩ : Fin 15) = i := Fin.ext hi
          have hj' : (⟨(15 * a.val + j.val) % 15, by omega⟩ : Fin 15) = j := Fin.ext hj
          rw [hi', hj']
        · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
          simp [ha, hb, hne, hab]
      rw [← Matrix.rank_submatrix (diagW6 α) e e, hsub_eq]
      let L := (Matrix.blockDiagonal (fun _ : Fin 3 => w6Matrix α)).mulVecLin
      have hker : Module.finrank ℂ (LinearMap.ker L) =
          3 * Module.finrank ℂ (LinearMap.ker (w6Matrix α).mulVecLin) := by
        let eqv : LinearMap.ker L ≃ₗ[ℂ] (Fin 3 → LinearMap.ker (w6Matrix α).mulVecLin) :=
          { toFun := fun ⟨v, hv⟩ a =>
              ⟨fun j => v (j, a), by
                rw [LinearMap.mem_ker] at hv ⊢
                funext i
                have hi := congrFun hv (i, a)
                simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.blockDiagonal_apply, Fintype.sum_prod_type] at hi
                rw [Finset.sum_comm, Finset.sum_eq_single a] at hi
                · simpa [Matrix.mulVec, dotProduct] using hi
                · intro b _ hba; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hba]
                · intro h; exact (h (Finset.mem_univ _)).elim⟩
            invFun := fun f =>
              ⟨fun ⟨j, a⟩ => (f a).val j, by
                rw [LinearMap.mem_ker]
                funext ⟨i, a⟩
                simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
                rw [Finset.sum_comm, Finset.sum_eq_single a]
                · simp only [ite_true]; exact congrFun (f a).property i
                · intro b _ hba; apply Finset.sum_eq_zero; intro j _; simp [Ne.symm hba]
                · intro h; exact (h (Finset.mem_univ _)).elim⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [LinearEquiv.finrank_eq eqv, Module.finrank_pi_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 := L.finrank_range_add_finrank_ker
      have h2 := (w6Matrix α).mulVecLin.finrank_range_add_finrank_ker
      change (Matrix.blockDiagonal (fun _ : Fin 3 => w6Matrix α)).rank + _ = _ at h1
      change (w6Matrix α).rank + _ = _ at h2
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
      rw [Module.finrank_pi, Fintype.card_fin] at h2
      rw [hker] at h1
      omega
    have hflip_sub : flip45_15 '' I_cone ⊆ linearFiber {α : Point 15 | α ≠ 0} diagW6 := by
      rintro w ⟨z, ⟨hα0, hmul⟩, rfl⟩
      let u : Point 45 := fun i => z (Fin.castAdd 15 i)
      let α : Point 15 := fun j => z (Fin.natAdd 45 j)
      refine ⟨α, hα0, u, ?_, rfl⟩
      funext i
      have hsymm_entry : ∀ a b c : Fin 15,
          invSign6 (pair6List a).val.1 (pair6List a).val.2
            (pair6List b).val.1 (pair6List b).val.2
            (pair6List c).val.1 (pair6List c).val.2 =
          invSign6 (pair6List c).val.1 (pair6List c).val.2
            (pair6List a).val.1 (pair6List a).val.2
            (pair6List b).val.1 (pair6List b).val.2 := by
        intro a b c
        have h1 := triForm6_swap12 (skew6Basis (pair6List a)) (skew6Basis (pair6List b))
          (skew6Basis (pair6List c))
        have h2 := triForm6_swap23 (skew6Basis (pair6List b)) (skew6Basis (pair6List a))
          (skew6Basis (pair6List c))
        have h3 := triForm6_swap12 (skew6Basis (pair6List b)) (skew6Basis (pair6List c))
          (skew6Basis (pair6List a))
        have h4 := triForm6_swap23 (skew6Basis (pair6List c)) (skew6Basis (pair6List b))
          (skew6Basis (pair6List a))
        have hcyc : triForm6 (skew6Basis (pair6List a)) (skew6Basis (pair6List b))
            (skew6Basis (pair6List c)) =
            triForm6 (skew6Basis (pair6List c)) (skew6Basis (pair6List a))
            (skew6Basis (pair6List b)) :=
          h1.trans (h2.trans (h3.trans h4))
        rw [triForm6_basis, triForm6_basis] at hcyc
        have h8 : (8 : ℂ) ≠ 0 := by norm_num
        exact_mod_cast mul_left_cancel₀ h8 hcyc
      have hi := congrFun hmul i
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct, diagW6, M410, Matrix.transpose_apply,
        Matrix.of_apply, w6Matrix, Finset.sum_mul]
      let a₀ : Fin 3 := ⟨i.val / 15, by omega⟩
      let i₀ : Fin 15 := ⟨i.val % 15, by omega⟩
      let e : Fin 3 × Fin 15 ≃ Fin 45 :=
        { toFun := fun ⟨a, j⟩ => ⟨15 * a.val + j.val, by have := a.isLt; have := j.isLt; omega⟩
          invFun := fun m => (⟨m.val / 15, by omega⟩, ⟨m.val % 15, by omega⟩)
          left_inv := fun ⟨a, j⟩ => Prod.ext (Fin.ext (by dsimp only; have := j.isLt; omega))
            (Fin.ext (by dsimp only; have := j.isLt; omega))
          right_inv := fun m => Fin.ext (by dsimp only; omega) }
      rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · have hdiv_all (j : Fin 15) : (e (a₀, j)).val / 15 = i.val / 15 := by
          dsimp only [e, Equiv.coe_fn_mk, a₀]; have := j.isLt; omega
        have hmod_all (j : Fin 15) : (⟨(e (a₀, j)).val % 15, by omega⟩ : Fin 15) = j :=
          Fin.ext (by dsimp only [e, Equiv.coe_fn_mk, a₀]; have := j.isLt; omega)
        simp only [hdiv_all, ite_true, hmod_all, Finset.sum_mul, blockU]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _
        have hs := congrArg (Int.cast : ℤ → ℂ) (hsymm_entry k i₀ j)
        change α k * (invSign6 _ _ _ _ _ _ : ℂ) * u (e (a₀, j)) =
          u (e (a₀, j)) * (invSign6 _ _ _ _ _ _ : ℂ) * α k
        rw [hs]
        ring
      · intro a _ ha
        apply Finset.sum_eq_zero; intro j _
        have hne : i.val / 15 ≠ (e (a, j)).val / 15 := by
          dsimp only [e, Equiv.coe_fn_mk]; have := j.isLt; intro h; exact ha (Fin.ext (by dsimp only [a₀]; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Stratify `α ≠ 0` by skew-6 rank `r ∈ {1, 2, 3}`
    let orbSet (r : Fin 3) : Set (Point 15) :=
      {α : Point 15 | ∃ P : Matrix (Fin 6) (Fin 6) ℂ,
        P.det ≠ 0 ∧ Pᵀ * skew6 (α ∘ pairEquiv6) * P = stdSkew 6 (r.val + 1)}
    have hdiag_poly : ∀ i j : Fin 45, ∃ p : CCZ412KrullTools.Poly 15,
        ∀ α, MvPolynomial.eval α p = diagW6 α i j := by
      intro i j
      by_cases hij : i.val / 15 = j.val / 15
      · refine ⟨∑ k : Fin 15, X k * C (invSign6 (pair6List k).val.1 (pair6List k).val.2
            (pair6List ⟨i.val % 15, by omega⟩).val.1 (pair6List ⟨i.val % 15, by omega⟩).val.2
            (pair6List ⟨j.val % 15, by omega⟩).val.1 (pair6List ⟨j.val % 15, by omega⟩).val.2 : ℂ), ?_⟩
        intro α
        simp [diagW6, hij, w6Matrix]
      · exact ⟨0, fun α => by simp [diagW6, hij]⟩
    have hK_bound : krullDim (45 + 15) I_cone ≤ 36 := by
      rw [← krullDim_linearEquiv_image flip45_15 I_cone]
      apply (krullDim_mono (15 + 45) hflip_sub).trans
      apply krullDim_cover (fun r : Fin 3 => linearFiber (orbSet r) diagW6)
      · rintro _ ⟨α, hα0, u, hu, rfl⟩
        obtain ⟨P, r, hP, hr, hcongr⟩ := exists_skew_congruence 6 (skew6 (α ∘ pairEquiv6))
          (skew6_transpose _)
        have hrpos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          subst hr0
          have hstd0 : stdSkew 6 0 = 0 := by ext i j; simp [stdSkew]
          rw [hstd0] at hcongr
          have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
          have hsk0 : skew6 (α ∘ pairEquiv6) = 0 := by
            calc
              skew6 (α ∘ pairEquiv6)
                  = (Pᵀ⁻¹ * Pᵀ) * skew6 (α ∘ pairEquiv6) * (P * P⁻¹) := by
                    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
                      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul, Matrix.mul_one]
              _ = Pᵀ⁻¹ * (Pᵀ * skew6 (α ∘ pairEquiv6) * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hcongr, Matrix.mul_zero, Matrix.zero_mul]
          apply hα0
          funext i
          have hp := congrFun (congrFun hsk0 (pair6List i).val.1) (pair6List i).val.2
          rw [skew6_pair6List] at hp
          exact hp
        exact ⟨⟨r - 1, by omega⟩, α, ⟨P, hP, by rwa [show r - 1 + 1 = r by omega]⟩, u, hu, rfl⟩
      · intro r
        have hrank_orb : ∀ α ∈ orbSet r, (diagW6 α).rank = 3 * z410OrbitRankLower r := by
          rintro α ⟨P, hP, hcongr⟩
          rw [hdiag_rank, ← w6Matrix_std_rank r]
          congr 1
          have hcongr' : Pᵀ * skew6 (α ∘ pairEquiv6) * P =
              skew6 (stdSkew6Alpha (r.val + 1) ∘ pairEquiv6) := by
            rw [hcongr, stdSkew6_eq (r.val + 1)]
          exact (w6Matrix_rank_congr P hP α (stdSkew6Alpha (r.val + 1)) hcongr').symm
        have hfib := linear_fiber_krullDim_le (orbSet r) diagW6 hdiag_poly
          (d := 45 - 3 * z410OrbitRankLower r) (Nat.sub_le _ _) (fun α hα => by
            rw [hrank_orb α hα]
            fin_cases r <;> decide)
        fin_cases r
        · dsimp only at hfib ⊢
          have hdim : krullDim 15 (orbSet ⟨0, by decide⟩) ≤ 9 := skew6_rank2_krullDim_le
          have hrk : z410OrbitRankLower ⟨0, by decide⟩ = 6 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim 15 (orbSet ⟨1, by decide⟩) ≤ 14 := skew6_rank4_krullDim_le
          have hrk : z410OrbitRankLower ⟨1, by decide⟩ = 10 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim 15 (orbSet ⟨2, by decide⟩) ≤ 15 := krullDim_le_ambient 15 _
          have hrk : z410OrbitRankLower ⟨2, by decide⟩ = 15 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
    have hM410_poly : ∀ i : Fin 15, ∀ j : Fin 45, ∃ p : CCZ412KrullTools.Poly 45,
        ∀ u, MvPolynomial.eval u p = M410 u i j := by
      intro i j
      refine ⟨∑ k : Fin 15, X ⟨15 * (j.val / 15) + k.val, by have := j.isLt; have := k.isLt; omega⟩ *
        C (invSign6 (pair6List k).val.1 (pair6List k).val.2
          (pair6List i).val.1 (pair6List i).val.2
          (pair6List ⟨j.val % 15, by omega⟩).val.1 (pair6List ⟨j.val % 15, by omega⟩).val.2 : ℂ), ?_⟩
      intro u
      simp [M410, w6Matrix, blockU]
    have hmain := linear_fiber_corank_bound (n := 45) (m := 45) (q := 15) (K := 36) (by omega)
      Set.univ M410 hM410_poly I_cone (fun u _ α hα0 hmul => ⟨by simpa using hα0, by
        simpa [I_cone] using hmul⟩) hK_bound
    have huniv : krullDim 45 (Set.univ : Set (Point 45)) ≤ 45 := krullDim_le_ambient 45 _
    have hle75 : krullDim (45 + 45) (linearFiber (Set.univ : Set (Point 45)) M410) ≤ 75 := by
      omega
    change krullDim (Nat.choose 4 2 * Nat.choose 6 2) (ccdZeroLocus 4 6) ≤ 75
    rw [← krullDim_linearEquiv_image coordEquiv (ccdZeroLocus 4 6)]
    exact (krullDim_mono (45 + 45) hsub_fib).trans hle75
  · exact ccdZeroLocus_krullDim_ge_expected 4 6

/-! ### Section 4C: `Z(5,10)` CI Krull equality via `GL_4 × GL_5` wedge stratification -/

private def pair4List : Fin 6 → Pair 4 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]

private def pairEquiv4 : Pair 4 ≃ Fin 6 :=
  (Equiv.ofBijective pair4List (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · have h : ∀ i j : Fin 6, (pair4List i).val = (pair4List j).val → i = j := by decide +kernel
      intro i j hij; exact h i j (congrArg Subtype.val hij)
    · rw [Fintype.card_fin, card_pair]; decide)).symm

private theorem pairEquiv4_symm_eq (i : Fin 6) : pairEquiv4.symm i = pair4List i := rfl

private theorem pairEquiv4_val (p : Pair 4) : (pairEquiv4 p).val = pairOrdinal 4 p := by
  have h : ∀ i : Fin 6, pairOrdinal 4 (pair4List i) = i.val := by decide +kernel
  have h1 := h (pairEquiv4 p)
  rw [← pairEquiv4_symm_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

private def pair5List : Fin 10 → Pair 5 :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
    ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩]

private def pairEquiv5 : Pair 5 ≃ Fin 10 :=
  (Equiv.ofBijective pair5List (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · have h : ∀ i j : Fin 10, (pair5List i).val = (pair5List j).val → i = j := by decide +kernel
      intro i j hij; exact h i j (congrArg Subtype.val hij)
    · rw [Fintype.card_fin, card_pair]; decide)).symm

private theorem pairEquiv5_symm_eq (i : Fin 10) : pairEquiv5.symm i = pair5List i := rfl

private theorem pairEquiv5_val (p : Pair 5) : (pairEquiv5 p).val = pairOrdinal 5 p := by
  have h : ∀ i : Fin 10, pairOrdinal 5 (pair5List i) = i.val := by decide +kernel
  have h1 := h (pairEquiv5 p)
  rw [← pairEquiv5_symm_eq, Equiv.symm_apply_apply] at h1
  exact h1.symm

/-- Fast combinatorial sign of 4 indices in `Fin 4`: `±1` if pairwise distinct, `0` otherwise. -/
private def invSign4 (a0 a1 a2 a3 : Fin 4) : ℤ :=
  if a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a1 = a2 ∨ a1 = a3 ∨ a2 = a3 then 0
  else
    let odd : Bool :=
      decide (a1 < a0) ^^ decide (a2 < a0) ^^ decide (a3 < a0) ^^
      decide (a2 < a1) ^^ decide (a3 < a1) ^^ decide (a3 < a2)
    if odd then -1 else 1

private theorem invSign4_eq_perm_sign (τ : Equiv.Perm (Fin 4)) :
    (invSign4 (τ 0) (τ 1) (τ 2) (τ 3) : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
  have hZ : invSign4 (τ 0) (τ 1) (τ 2) (τ 3) = (Equiv.Perm.sign τ : ℤ) := by
    have hno_eq : ¬ (τ 0 = τ 1 ∨ τ 0 = τ 2 ∨ τ 0 = τ 3 ∨ τ 1 = τ 2 ∨ τ 1 = τ 3 ∨ τ 2 = τ 3) := by
      simp [τ.injective.eq_iff]
    unfold invSign4
    rw [ite_eq_right (fun h => (hno_eq h).elim)]
    let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
    have hS : S = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide +kernel
    have hprod_bool : (if (decide (τ 1 < τ 0) ^^ decide (τ 2 < τ 0) ^^ decide (τ 3 < τ 0) ^^
          decide (τ 2 < τ 1) ^^ decide (τ 3 < τ 1) ^^ decide (τ 3 < τ 2))
        then (-1 : ℤ) else 1) =
        ∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1 := by
      rw [hS]
      simp only [bool_xor_sign, decide_eq_true_eq]
      repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]
      dsimp only
      ac_rfl
    rw [hprod_bool]
    have hprod : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (Equiv.Perm.sign τ : ℤ) * (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hvand := Matrix.det_vandermonde (fun i : Fin 4 => (i.val : ℤ))
      have hvand_perm := Matrix.det_vandermonde (fun i : Fin 4 => ((τ i).val : ℤ))
      have hmat : Matrix.vandermonde (fun i : Fin 4 => ((τ i).val : ℤ)) =
          (Matrix.vandermonde (fun i : Fin 4 => (i.val : ℤ))).submatrix τ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_permute, hvand] at hvand_perm
      have hrew (f : Fin 4 → ℤ) :
          (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
          ∏ p ∈ S, (f p.2 - f p.1) := by
        rw [hS, Fin.prod_univ_four]
        have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
        have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
        have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
        have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
        rw [h0, h1, h2, h3]
        repeat rw [Finset.prod_insert (by decide)]
        simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
        ac_rfl
      rw [hrew, hrew] at hvand_perm
      exact hvand_perm.symm
    have hprod2 : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
          (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hflip : ∀ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ)) =
          (if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
            (if τ p.1 < τ p.2 then ((τ p.2 : ℤ) - (τ p.1 : ℤ)) else ((τ p.1 : ℤ) - (τ p.2 : ℤ))) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
        by_cases hτ : τ p.1 < τ p.2
        · have hng : ¬ τ p.2 < τ p.1 := not_lt.mpr (le_of_lt hτ)
          simp [hτ, hng]
        · have hgt : τ p.2 < τ p.1 := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
          simp [hτ, hgt]
      rw [Finset.prod_congr rfl hflip, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij
        (fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
          split_ifs with h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          dsimp only at heq
          split_ifs at heq with ha hb hb
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).1) (τ.injective (Prod.mk.inj heq).2)
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).2) (τ.injective (Prod.mk.inj heq).1))
        (fun q hq => by
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          by_cases h : τ.symm q.1 < τ.symm q.2
          · refine ⟨(τ.symm q.1, τ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
            simp [hqlt]
          · have hne : τ.symm q.1 ≠ τ.symm q.2 := fun he => ne_of_lt hqlt (τ.symm.injective he)
            have hgt : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
            refine ⟨(τ.symm q.2, τ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
            simp [not_lt.mpr (le_of_lt hqlt)])
        (fun p _ => by split_ifs <;> rfl)
    have hnz : (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      omega
    exact (mul_right_cancel₀ hnz (hprod.symm.trans hprod2)).symm
  exact_mod_cast hZ

/-- Fast combinatorial sign of 5 indices in `Fin 5`: `±1` if pairwise distinct, `0` otherwise. -/
private def invSign5 (a0 a1 a2 a3 a4 : Fin 5) : ℤ :=
  if a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨
     a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨
     a2 = a3 ∨ a2 = a4 ∨ a3 = a4 then 0
  else
    let odd : Bool :=
      decide (a1 < a0) ^^ decide (a2 < a0) ^^ decide (a3 < a0) ^^ decide (a4 < a0) ^^
      decide (a2 < a1) ^^ decide (a3 < a1) ^^ decide (a4 < a1) ^^
      decide (a3 < a2) ^^ decide (a4 < a2) ^^ decide (a4 < a3)
    if odd then -1 else 1

private theorem invSign5_eq_perm_sign (τ : Equiv.Perm (Fin 5)) :
    (invSign5 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) : ℂ) = (Equiv.Perm.sign τ : ℂ) := by
  have hZ : invSign5 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) = (Equiv.Perm.sign τ : ℤ) := by
    have hno_eq : ¬ (τ 0 = τ 1 ∨ τ 0 = τ 2 ∨ τ 0 = τ 3 ∨ τ 0 = τ 4 ∨
        τ 1 = τ 2 ∨ τ 1 = τ 3 ∨ τ 1 = τ 4 ∨ τ 2 = τ 3 ∨ τ 2 = τ 4 ∨ τ 3 = τ 4) := by
      simp [τ.injective.eq_iff]
    unfold invSign5
    rw [ite_eq_right (fun h => (hno_eq h).elim)]
    let S : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2)
    have hS : S = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
      decide +kernel
    have hprod_bool : (if (decide (τ 1 < τ 0) ^^ decide (τ 2 < τ 0) ^^ decide (τ 3 < τ 0) ^^
          decide (τ 4 < τ 0) ^^ decide (τ 2 < τ 1) ^^ decide (τ 3 < τ 1) ^^
          decide (τ 4 < τ 1) ^^ decide (τ 3 < τ 2) ^^ decide (τ 4 < τ 2) ^^ decide (τ 4 < τ 3))
        then (-1 : ℤ) else 1) =
        ∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1 := by
      rw [hS]
      simp only [bool_xor_sign, decide_eq_true_eq]
      repeat rw [Finset.prod_insert (by decide)]
      rw [Finset.prod_singleton]
      dsimp only
      ac_rfl
    rw [hprod_bool]
    have hprod : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (Equiv.Perm.sign τ : ℤ) * (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hvand := Matrix.det_vandermonde (fun i : Fin 5 => (i.val : ℤ))
      have hvand_perm := Matrix.det_vandermonde (fun i : Fin 5 => ((τ i).val : ℤ))
      have hmat : Matrix.vandermonde (fun i : Fin 5 => ((τ i).val : ℤ)) =
          (Matrix.vandermonde (fun i : Fin 5 => (i.val : ℤ))).submatrix τ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hmat, Matrix.det_permute, hvand] at hvand_perm
      have hrew (f : Fin 5 → ℤ) :
          (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (f j - f i)) =
          ∏ p ∈ S, (f p.2 - f p.1) := by
        rw [hS, Fin.prod_univ_five]
        have h0 : Finset.Ioi (0 : Fin 5) = {1, 2, 3, 4} := by decide
        have h1 : Finset.Ioi (1 : Fin 5) = {2, 3, 4} := by decide
        have h2 : Finset.Ioi (2 : Fin 5) = {3, 4} := by decide
        have h3 : Finset.Ioi (3 : Fin 5) = {4} := by decide
        have h4 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
        rw [h0, h1, h2, h3, h4]
        repeat rw [Finset.prod_insert (by decide)]
        simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
        ac_rfl
      rw [hrew, hrew] at hvand_perm
      exact hvand_perm.symm
    have hprod2 : (∏ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ))) =
        (∏ p ∈ S, if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
          (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) := by
      have hflip : ∀ p ∈ S, ((τ p.2 : ℤ) - (τ p.1 : ℤ)) =
          (if τ p.2 < τ p.1 then (-1 : ℤ) else 1) *
            (if τ p.1 < τ p.2 then ((τ p.2 : ℤ) - (τ p.1 : ℤ)) else ((τ p.1 : ℤ) - (τ p.2 : ℤ))) := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
        by_cases hτ : τ p.1 < τ p.2
        · have hng : ¬ τ p.2 < τ p.1 := not_lt.mpr (le_of_lt hτ)
          simp [hτ, hng]
        · have hgt : τ p.2 < τ p.1 := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
          simp [hτ, hgt]
      rw [Finset.prod_congr rfl hflip, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_nbij
        (fun p => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt hlt (τ.injective h)
          split_ifs with h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hne.symm⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          dsimp only at heq
          split_ifs at heq with ha hb hb
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).1) (τ.injective (Prod.mk.inj heq).2)
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exfalso
            have e1 := τ.injective (Prod.mk.inj heq).1
            have e2 := τ.injective (Prod.mk.inj heq).2
            omega
          · exact Prod.ext (τ.injective (Prod.mk.inj heq).2) (τ.injective (Prod.mk.inj heq).1))
        (fun q hq => by
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          by_cases h : τ.symm q.1 < τ.symm q.2
          · refine ⟨(τ.symm q.1, τ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
            simp [hqlt]
          · have hne : τ.symm q.1 ≠ τ.symm q.2 := fun he => ne_of_lt hqlt (τ.symm.injective he)
            have hgt : τ.symm q.2 < τ.symm q.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
            refine ⟨(τ.symm q.2, τ.symm q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
            simp [not_lt.mpr (le_of_lt hqlt)])
        (fun p _ => by split_ifs <;> rfl)
    have hnz : (∏ p ∈ S, ((p.2 : ℤ) - (p.1 : ℤ))) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      omega
    exact (mul_right_cancel₀ hnz (hprod.symm.trans hprod2)).symm
  exact_mod_cast hZ

/-- Standard `4 × 5` rank-`r` matrix `diag(1, …, 1, 0, …)`. -/
private def stdMat45 (r : ℕ) : Matrix (Fin 4) (Fin 5) ℂ :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < r then 1 else 0

/-- Elementary `GL_4 × GL_5` equivalence normal form for any `4 × 5` complex matrix `A`. -/
private theorem exists_rect45_normal_form (A : Matrix (Fin 4) (Fin 5) ℂ) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ) (r : ℕ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ r ≤ 4 ∧ Pᵀ * A * Q = stdMat45 r := by
  classical
  let K := LinearMap.ker A.mulVecLin
  let R := LinearMap.range A.mulVecLin
  let r := A.rank
  have hr4 : r ≤ 4 := by simpa using Matrix.rank_le_card_height A
  have hr5 : r ≤ 5 := by omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
  have hrank_ker : r + Module.finrank ℂ K = 5 := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h
  have hdimK : Module.finrank ℂ K = 5 - r := by omega
  have hdimW : Module.finrank ℂ W = r := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [Module.finrank_pi, Fintype.card_fin] at h
    omega
  let bW : Module.Basis (Fin r) ℂ W := Module.finBasisOfFinrankEq ℂ W hdimW
  let bK : Module.Basis (Fin (5 - r)) ℂ K := Module.finBasisOfFinrankEq ℂ K hdimK
  let Q : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
    if h : j.val < r then (bW ⟨j.val, h⟩).val i else (bK ⟨j.val - r, by omega⟩).val i
  have hQ_det : Q.det ≠ 0 := by
    have hinj : Function.Injective Q.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let vW : W := ∑ j : Fin r, c ⟨j.val, by omega⟩ • bW j
      let vK : K := ∑ j : Fin (5 - r), c ⟨r + j.val, by omega⟩ • bK j
      have hsum : vW.val + vK.val = 0 := by
        funext i
        have hi := congrFun hc i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply] at hi
        have hsplit : ∑ j : Fin 5,
            (if h : j.val < r then (bW ⟨j.val, h⟩).val i else (bK ⟨j.val - r, by omega⟩).val i) * c j =
            (∑ j : Fin r, c ⟨j.val, by omega⟩ * (bW j).val i) +
            (∑ j : Fin (5 - r), c ⟨r + j.val, by omega⟩ * (bK j).val i) := by
          let e : Fin r ⊕ Fin (5 - r) ≃ Fin 5 :=
            { toFun := fun x => match x with
                | Sum.inl j => ⟨j.val, by omega⟩
                | Sum.inr j => ⟨r + j.val, by omega⟩
              invFun := fun j => if h : j.val < r then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - r, by omega⟩
              left_inv := fun x => by
                cases x with
                | inl j => simp [j.isLt]
                | inr j =>
                  have h : ¬ r + j.val < r := by omega
                  simp only [dite_eq_right h]
                  congr 1; exact Fin.ext (by dsimp only; omega)
              right_inv := fun j => by
                by_cases h : j.val < r
                · simp [h]
                · simp only [dite_eq_right h]; exact Fin.ext (by dsimp only; omega) }
          rw [← e.sum_comp, Fintype.sum_sum_type]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            simp only [e, Equiv.coe_fn_mk, j.isLt, dite_true, mul_comm]
          · apply Finset.sum_congr rfl; intro j _
            have hge : ¬ r + j.val < r := by omega
            simp only [e, Equiv.coe_fn_mk, dite_eq_right hge]
            have hsub : (⟨r + j.val - r, by omega⟩ : Fin (5 - r)) = j := Fin.ext (by dsimp only; omega)
            rw [hsub, mul_comm]
        rw [hsplit] at hi
        simpa [vW, vK, Finset.sum_apply, Submodule.coe_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
      have hvW0 : vW = 0 := by
        have hmem : vW.val ∈ K := by
          have : vW.val = -vK.val := eq_neg_of_add_eq_zero_left hsum
          rw [this]; exact K.neg_mem vK.property
        have hbot : vW.val ∈ K ⊓ W := ⟨hmem, vW.property⟩
        rw [hW.inf_eq_bot] at hbot
        exact Subtype.ext (by simpa using hbot)
      have hvK0 : vK = 0 := Subtype.ext (by
        have : vW.val = 0 := congrArg Subtype.val hvW0
        rw [this, zero_add] at hsum; exact hsum)
      funext j
      by_cases hj : j.val < r
      · have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hvW0 ⟨j.val, hj⟩
        simpa using h0
      · have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hvK0 ⟨j.val - r, by omega⟩
        have heq : (⟨r + (j.val - r), by omega⟩ : Fin 5) = j := Fin.ext (by dsimp only; omega)
        rwa [heq] at h0
    have hbij : Function.Bijective Q.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eQ := LinearEquiv.ofBijective Q.mulVecLin hbij
    let Qinv : Matrix (Fin 5) (Fin 5) ℂ := eQ.symm.toLinearMap.toMatrix'
    have hmul1 : Q * Qinv = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [Qinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eQ.apply_symm_apply v
    intro h0
    have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl R
  have hdimU' : Module.finrank ℂ U' = 4 - r := by
    have h := Submodule.finrank_add_eq_of_isCompl hU'
    rw [Module.finrank_pi, Fintype.card_fin] at h
    change r + Module.finrank ℂ U' = 4 at h
    omega
  let bU' : Module.Basis (Fin (4 - r)) ℂ U' := Module.finBasisOfFinrankEq ℂ U' hdimU'
  let P₀ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
    if h : j.val < r then (A *ᵥ (bW ⟨j.val, h⟩).val) i else (bU' ⟨j.val - r, by omega⟩).val i
  have hP₀_det : P₀.det ≠ 0 := by
    have hinj : Function.Injective P₀.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let vW : W := ∑ j : Fin r, c ⟨j.val, by omega⟩ • bW j
      let vR : Point 4 := A *ᵥ vW.val
      let vU : U' := ∑ j : Fin (4 - r), c ⟨r + j.val, by omega⟩ • bU' j
      have hvR_mem : vR ∈ R := ⟨vW.val, rfl⟩
      have hsum : vR + vU.val = 0 := by
        funext i
        have hi := congrFun hc i
        change ∑ j : Fin 4, P₀ i j * c j = 0 at hi
        simp only [P₀, Matrix.of_apply] at hi
        have hsplit : ∑ j : Fin 4,
            (if h : j.val < r then (A *ᵥ (bW ⟨j.val, h⟩).val) i else (bU' ⟨j.val - r, by omega⟩).val i) * c j =
            (∑ j : Fin r, c ⟨j.val, by omega⟩ * (A *ᵥ (bW j).val) i) +
            (∑ j : Fin (4 - r), c ⟨r + j.val, by omega⟩ * (bU' j).val i) := by
          let e : Fin r ⊕ Fin (4 - r) ≃ Fin 4 :=
            { toFun := fun x => match x with
                | Sum.inl j => ⟨j.val, by omega⟩
                | Sum.inr j => ⟨r + j.val, by omega⟩
              invFun := fun j => if h : j.val < r then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - r, by omega⟩
              left_inv := fun x => by
                cases x with
                | inl j => simp [j.isLt]
                | inr j =>
                  have h : ¬ r + j.val < r := by omega
                  simp only [dite_eq_right h]
                  congr 1; exact Fin.ext (by dsimp only; omega)
              right_inv := fun j => by
                by_cases h : j.val < r
                · simp [h]
                · simp only [dite_eq_right h]; exact Fin.ext (by dsimp only; omega) }
          rw [← e.sum_comp, Fintype.sum_sum_type]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            simp only [e, Equiv.coe_fn_mk, j.isLt, dite_true, mul_comm]
          · apply Finset.sum_congr rfl; intro j _
            have hge : ¬ r + j.val < r := by omega
            simp only [e, Equiv.coe_fn_mk, dite_eq_right hge]
            have hsub : (⟨r + j.val - r, by omega⟩ : Fin (4 - r)) = j := Fin.ext (by dsimp only; omega)
            rw [hsub, mul_comm]
        rw [hsplit] at hi
        have hvRi : vR i = ∑ j : Fin r, c ⟨j.val, by omega⟩ * (A *ᵥ (bW j).val) i := by
          have : A.mulVecLin vW.val = ∑ j : Fin r, c ⟨j.val, by omega⟩ • A.mulVecLin (bW j).val := by
            simp only [vW, Submodule.coe_sum, map_sum, SetLike.val_smul, map_smul]
          simpa [vR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun this i
        change vR i + vU.val i = 0
        rw [hvRi]
        simpa [vU, Finset.sum_apply, Submodule.coe_sum, Pi.smul_apply, smul_eq_mul] using hi
      have hvR0 : vR = 0 := by
        have hmem : vR ∈ U' := by
          have : vR = -vU.val := eq_neg_of_add_eq_zero_left hsum
          rw [this]; exact U'.neg_mem vU.property
        have hbot : vR ∈ R ⊓ U' := ⟨hvR_mem, hmem⟩
        rw [hU'.inf_eq_bot] at hbot
        simpa using hbot
      have hvW0 : vW = 0 := by
        have hmemK : vW.val ∈ K := hvR0
        have hbot : vW.val ∈ K ⊓ W := ⟨hmemK, vW.property⟩
        rw [hW.inf_eq_bot] at hbot
        exact Subtype.ext (by simpa using hbot)
      have hvU0 : vU = 0 := Subtype.ext (by rw [hvR0, zero_add] at hsum; exact hsum)
      funext j
      by_cases hj : j.val < r
      · have h0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hvW0 ⟨j.val, hj⟩
        simpa using h0
      · have h0 := Fintype.linearIndependent_iff.mp bU'.linearIndependent _ hvU0 ⟨j.val - r, by omega⟩
        have heq : (⟨r + (j.val - r), by omega⟩ : Fin 4) = j := Fin.ext (by dsimp only; omega)
        rwa [heq] at h0
    have hbij : Function.Bijective P₀.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eP := LinearEquiv.ofBijective P₀.mulVecLin hbij
    let Pinv : Matrix (Fin 4) (Fin 4) ℂ := eP.symm.toLinearMap.toMatrix'
    have hmul1 : P₀ * Pinv = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [Pinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eP.apply_symm_apply v
    intro h0
    have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hAQ : A * Q = P₀ * stdMat45 r := by
    ext i j
    simp only [Matrix.mul_apply, Q, P₀, stdMat45, Matrix.of_apply]
    by_cases hj : j.val < r
    · simp only [dite_eq_left hj]
      have hcol : ∑ x : Fin 5, A i x * (bW ⟨j.val, hj⟩).val x = (A *ᵥ (bW ⟨j.val, hj⟩).val) i := rfl
      rw [hcol]
      let j4 : Fin 4 := ⟨j.val, by omega⟩
      rw [Finset.sum_eq_single j4]
      · simp [j4, hj]
      · intro k _ hk
        have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [dite_eq_right hj]
      have hker0 : ∑ x : Fin 5, A i x * (bK ⟨j.val - r, by omega⟩).val x = 0 :=
        congrFun (bK ⟨j.val - r, by omega⟩).property i
      rw [hker0]
      symm
      apply Finset.sum_eq_zero; intro k _
      have hnot : ¬ (k.val = j.val ∧ k.val < r) := by omega
      simp [hnot]
  let P : Matrix (Fin 4) (Fin 4) ℂ := (P₀⁻¹)ᵀ
  have hP_det : P.det ≠ 0 := by
    rw [show P.det = (P₀⁻¹).det from Matrix.det_transpose _]
    have hmul : P₀ * P₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP₀_det)
    intro h0
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  refine ⟨P, Q, r, hP_det, hQ_det, hr4, ?_⟩
  have hPT : Pᵀ = P₀⁻¹ := Matrix.transpose_transpose P₀⁻¹
  rw [hPT, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP₀_det), Matrix.one_mul]

/-- Unpack `α : Point 20` as a `4 × 5` complex matrix. -/
private def mat45 (α : Point 20) : Matrix (Fin 4) (Fin 5) ℂ :=
  Matrix.of fun i j => α ⟨5 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Crude `U * V` factorization bound: the rank-`r` locus in `ℂ^(4 × 5)` has Krull dimension `≤ 9 * r`. -/
private theorem rect45_rank_krullDim_le (r : ℕ) (hr : r ≤ 4) :
    krullDim 20 {α : Point 20 | ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ Pᵀ * mat45 α * Q = stdMat45 r} ≤ 9 * r := by
  let F : Fin 20 → CCZ412KrullTools.Poly (9 * r) := fun m =>
    ∑ k : Fin r,
      X ⟨4 * k.val + m.val / 5, by have := k.isLt; have := m.isLt; omega⟩ *
      X ⟨4 * r + 5 * k.val + m.val % 5, by have := k.isLt; have := m.isLt; omega⟩
  have hsub : {α : Point 20 | ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ),
      P.det ≠ 0 ∧ Q.det ≠ 0 ∧ Pᵀ * mat45 α * Q = stdMat45 r} ⊆
      polyMap F '' (Set.univ : Set (Point (9 * r))) := by
    rintro α ⟨P, Q, hP, hQ, hcongr⟩
    have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
    have hA : mat45 α = Pᵀ⁻¹ * stdMat45 r * Q⁻¹ := by
      calc
        mat45 α = (Pᵀ⁻¹ * Pᵀ) * mat45 α * (Q * Q⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), Matrix.one_mul, Matrix.mul_one]
        _ = Pᵀ⁻¹ * (Pᵀ * mat45 α * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Pᵀ⁻¹ * stdMat45 r * Q⁻¹ := by rw [hcongr]
    let t : Point (9 * r) := fun idx =>
      if h : idx.val < 4 * r then
        Pᵀ⁻¹ ⟨idx.val % 4, by omega⟩ ⟨idx.val / 4, by omega⟩
      else
        Q⁻¹ ⟨(idx.val - 4 * r) / 5, by omega⟩ ⟨(idx.val - 4 * r) % 5, by omega⟩
    refine ⟨t, Set.mem_univ _, ?_⟩
    funext m
    let i : Fin 4 := ⟨m.val / 5, by omega⟩
    let j : Fin 5 := ⟨m.val % 5, by omega⟩
    have hm_eq : mat45 α i j = α m := by
      simp only [mat45, Matrix.of_apply, i, j]
      exact congrArg α (Fin.ext (by dsimp only; omega))
    rw [← hm_eq, hA]
    simp only [polyMap, F, map_sum, map_mul, aeval_X, Matrix.mul_apply, stdMat45, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcol : ∑ a : Fin 4, ∑ b : Fin 5,
        Pᵀ⁻¹ i a * (if a.val = b.val ∧ a.val < r then (1 : ℂ) else 0) * Q⁻¹ b j =
        ∑ k : Fin r, Pᵀ⁻¹ i ⟨k.val, by omega⟩ * Q⁻¹ ⟨k.val, by omega⟩ j := by
      let S_r : Finset (Fin 4) := Finset.univ.image (fun k : Fin r => (⟨k.val, by omega⟩ : Fin 4))
      rw [← Finset.sum_subset (Finset.subset_univ S_r)]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro k _
          let kb : Fin 5 := ⟨k.val, by omega⟩
          rw [Finset.sum_eq_single kb]
          · simp [kb, k.isLt]
          · intro b _ hbk
            have hne : k.val ≠ b.val := fun h => hbk (Fin.ext h.symm)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro a _ b _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _
        have hge : ¬ a.val < r := by
          intro hlt
          exact ha (Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    rw [hcol]
    apply Finset.sum_congr rfl; intro k _
    have hk1 : 4 * k.val + m.val / 5 < 4 * r := by have := k.isLt; have := m.isLt; omega
    have hk2 : ¬ (4 * r + 5 * k.val + m.val % 5 < 4 * r) := by omega
    simp only [t, dite_eq_left hk1, dite_eq_right hk2]
    have ha1 : (⟨(4 * k.val + m.val / 5) % 4, by omega⟩ : Fin 4) = i :=
      Fin.ext (by dsimp only [i]; have := m.isLt; omega)
    have ha2 : (⟨(4 * k.val + m.val / 5) / 4, by omega⟩ : Fin 4) = ⟨k.val, by omega⟩ :=
      Fin.ext (by dsimp only; have := m.isLt; omega)
    have hb1 : (⟨(4 * r + 5 * k.val + m.val % 5 - 4 * r) / 5, by omega⟩ : Fin 5) = ⟨k.val, by omega⟩ :=
      Fin.ext (by dsimp only; have := m.isLt; omega)
    have hb2 : (⟨(4 * r + 5 * k.val + m.val % 5 - 4 * r) % 5, by omega⟩ : Fin 5) = j :=
      Fin.ext (by dsimp only [j]; have := m.isLt; omega)
    rw [ha1, ha2, hb1, hb2]
  exact (krullDim_mono 20 hsub).trans ((krullDim_poly_image_le Set.univ F).trans (krullDim_le_ambient (9 * r) Set.univ))

/-- The `GL_4 × GL_5`-equivariant trilinear form `Ψ(A, X, Y)` governing `Z(5,10)`. -/
private def triForm510 (A : Matrix (Fin 4) (Fin 5) ℂ)
    (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
    (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
    (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
    A (σ 0) (τ 0) * Y (σ 1) (τ 1) (τ 2) * X (σ 2) (σ 3) (τ 3) (τ 4)

private theorem triForm510_congr (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
    (A : Matrix (Fin 4) (Fin 5) ℂ)
    (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
    (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) :
    triForm510 (Pᵀ * A * Q)
      (fun i j k l => ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
        P a i * P b j * Q c k * Q d l * X a b c d)
      (fun i j k => ∑ a : Fin 4, ∑ b : Fin 5, ∑ c : Fin 5,
        P a i * Q b j * Q c k * Y a b c) =
    P.det * Q.det * triForm510 A X Y := by
  classical
  have hentry (a : Fin 4) (b : Fin 5) :
      (Pᵀ * A * Q) a b = ∑ x : Fin 4, ∑ y : Fin 5, P x a * Q y b * A x y := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  have hdet_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n → Fin n) :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin n, M (idx k) (σ k)) =
      (Matrix.of fun k j => M (idx k) j).det := by
    rw [Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Equiv.inv_apply, map_inv, Matrix.of_apply]
    have hsgn : ((Equiv.Perm.sign σ)⁻¹ : ℤˣ) = Equiv.Perm.sign σ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsgn]
    congr 1
    rw [← Equiv.prod_comp σ (fun k => M (idx k) (σ⁻¹ k))]
    apply Finset.prod_congr rfl; intro i _
    simp
  have hexp (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) :
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
      (Pᵀ * A * Q) (σ 0) (τ 0) *
      (∑ a : Fin 4, ∑ b : Fin 5, ∑ c : Fin 5, P a (σ 1) * Q b (τ 1) * Q c (τ 2) * Y a b c) *
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
        P a (σ 2) * P b (σ 3) * Q c (τ 3) * Q d (τ 4) * X a b c d) =
      ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
        A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
        ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
        ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
    let e4 : (Fin 4 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
      { toFun := fun f => (f 0, f 1, f 2, f 3)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
        left_inv := fun f => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    let e5 : (Fin 5 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
      { toFun := fun g => (g 0, g 1, g 2, g 3, g 4)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
        left_inv := fun g => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [← e4.symm.sum_comp]
    simp_rw [← e5.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fin.prod_univ_four, Fin.prod_univ_five, e4, e5,
      Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hentry]
    -- Expand LHS step by step in exact order `f0, f1, f2, f3, g0, g1, g2, g3, g4`
    have hA1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ f0 : Fin 4, ∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) =
        ∑ f0 : Fin 4, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) := Finset.mul_sum _ _ _
    rw [hA1, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro f0 _
    have hY1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
        (∑ f1 : Fin 4, ∑ g1 : Fin 5, ∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) =
        ∑ f1 : Fin 4, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
          (∑ g1 : Fin 5, ∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) :=
      Finset.mul_sum _ _ _
    rw [hY1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro f1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro f3 _
    have hG0 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (∑ g0 : Fin 5, P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) =
        ∑ g0 : Fin 5, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) := Finset.mul_sum _ _ _
    rw [hG0, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g0 _
    have hG1 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
        (∑ g1 : Fin 5, ∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) =
        ∑ g1 : Fin 5, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
          (∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) := Finset.mul_sum _ _ _
    rw [hG1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g1 _
    have hG2 : (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
        (∑ g2 : Fin 5, P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) =
        ∑ g2 : Fin 5, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          (P f0 (σ 0) * Q g0 (τ 0) * A f0 g0) *
          (P f1 (σ 1) * Q g1 (τ 1) * Q g2 (τ 2) * Y f1 g1 g2) := Finset.mul_sum _ _ _
    rw [hG2, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g2 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g3 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g4 _
    ring
  unfold triForm510
  simp_rw [hexp]
  have hreord :
      (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
        ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
          A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
          ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
          ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k))) =
      ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
        A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
        (Matrix.of fun k j => P (f k) j).det *
        (Matrix.of fun k j => Q (g k) j).det := by
    calc
      (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
          ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
            A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
            ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
            ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)))
          = ∑ σ : Equiv.Perm (Fin 4), ∑ f : Fin 4 → Fin 4, ∑ τ : Equiv.Perm (Fin 5),
              ∑ g : Fin 5 → Fin 5,
                A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
                ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
                ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
            apply Finset.sum_congr rfl; intro σ _; rw [Finset.sum_comm]
      _ = ∑ f : Fin 4 → Fin 4, ∑ σ : Equiv.Perm (Fin 4), ∑ g : Fin 5 → Fin 5,
            ∑ τ : Equiv.Perm (Fin 5),
              A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
              ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
              ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro f _
            apply Finset.sum_congr rfl; intro σ _
            rw [Finset.sum_comm]
      _ = ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5, ∑ σ : Equiv.Perm (Fin 4),
            ∑ τ : Equiv.Perm (Fin 5),
              A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
              ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) *
              ((Equiv.Perm.sign τ : ℂ) * ∏ k : Fin 5, Q (g k) (τ k)) := by
            apply Finset.sum_congr rfl; intro f _; rw [Finset.sum_comm]
      _ = _ := by
            apply Finset.sum_congr rfl; intro f _
            apply Finset.sum_congr rfl; intro g _
            rw [← hdet_row P f, ← hdet_row Q g]
            have h1 : A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
                (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) =
                ∑ σ : Equiv.Perm (Fin 4),
                  A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
                  ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 4, P (f k) (σ k)) := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro σ _
            rw [Finset.mul_sum]
  rw [hreord]
  let inj4 : Finset (Fin 4 → Fin 4) := Finset.univ.filter Function.Injective
  let inj5 : Finset (Fin 5 → Fin 5) := Finset.univ.filter Function.Injective
  have hfilt4 : ∑ f : Fin 4 → Fin 4, ∑ g : Fin 5 → Fin 5,
      A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
      (Matrix.of fun k j => P (f k) j).det * (Matrix.of fun k j => Q (g k) j).det =
      ∑ f ∈ inj4, ∑ g ∈ inj5,
      A (f 0) (g 0) * Y (f 1) (g 1) (g 2) * X (f 2) (f 3) (g 3) (g 4) *
      (Matrix.of fun k j => P (f k) j).det * (Matrix.of fun k j => Q (g k) j).det := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun f : Fin 4 → Fin 4 => Function.Injective f) Finset.univ)]
    · apply Finset.sum_congr rfl; intro f _
      symm
      apply Finset.sum_subset (Finset.filter_subset (fun g : Fin 5 → Fin 5 => Function.Injective g) Finset.univ)
      intro g _ hng
      have hnot : ¬ Function.Injective g := by simpa [inj5] using hng
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hdet0 : (Matrix.of fun k j => Q (g k) j).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext j; simp [hab])
      rw [hdet0, mul_zero]
    · intro f _ hnf
      have hnot : ¬ Function.Injective f := by simpa [inj4] using hnf
      simp only [Function.Injective, not_forall] at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hdet0 : (Matrix.of fun k j => P (f k) j).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext j; simp [hab])
      apply Finset.sum_eq_zero; intro g _
      rw [hdet0, mul_zero, zero_mul]
  rw [hfilt4, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin 4) => (σ : Fin 4 → Fin 4))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    (fun f hf => ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2),
      Finset.mem_univ _, rfl⟩)
    (fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun τ : Equiv.Perm (Fin 5) => (τ : Fin 5 → Fin 5))
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.injective⟩)
    (fun τ₁ _ τ₂ _ h => Equiv.ext (congrFun h))
    (fun g hg => ⟨Equiv.ofBijective g ((Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hg).2),
      Finset.mem_univ _, rfl⟩)
    (fun τ _ => ?_)
  have hsubP : (Matrix.of fun k j => P (σ k) j) = P.submatrix σ id := rfl
  have hsubQ : (Matrix.of fun k j => Q (τ k) j) = Q.submatrix τ id := rfl
  have hdP : (P.submatrix σ id).det = (Equiv.Perm.sign σ : ℂ) * P.det := by
    simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute σ P
  have hdQ : (Q.submatrix τ id).det = (Equiv.Perm.sign τ : ℂ) * Q.det := by
    simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute τ Q
  rw [hsubP, hsubQ, hdP, hdQ]
  ring

private def xColIdx (p : Pair 4) (q : Pair 5) : Fin 60 :=
  ⟨10 * (pairEquiv4 p).val + (pairEquiv5 q).val,
    by have := (pairEquiv4 p).isLt; have := (pairEquiv5 q).isLt; omega⟩

private def yRowIdx (i : Fin 4) (q : Pair 5) : Fin 40 :=
  ⟨10 * (3 - i.val) + (9 - (pairEquiv5 q).val),
    by have := i.isLt; have := (pairEquiv5 q).isLt; omega⟩

private def skew45X (x : Point 60) : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ :=
  fun i j k l =>
    if hi : i < j then
      if hk : k < l then x (xColIdx ⟨(i, j), hi⟩ ⟨(k, l), hk⟩)
      else if hk' : l < k then -x (xColIdx ⟨(i, j), hi⟩ ⟨(l, k), hk'⟩)
      else 0
    else if hi' : j < i then
      if hk : k < l then -x (xColIdx ⟨(j, i), hi'⟩ ⟨(k, l), hk⟩)
      else if hk' : l < k then x (xColIdx ⟨(j, i), hi'⟩ ⟨(l, k), hk'⟩)
      else 0
    else 0

private def skew45Y (y : Point 40) : Fin 4 → Fin 5 → Fin 5 → ℂ :=
  fun i k l =>
    if hk : k < l then y (yRowIdx i ⟨(k, l), hk⟩)
    else if hk' : l < k then -y (yRowIdx i ⟨(l, k), hk'⟩)
    else 0

private theorem skew45X_eq_of_skew (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
    (h1 : ∀ i j k l, X j i k l = -X i j k l)
    (h2 : ∀ i j k l, X i j l k = -X i j k l) :
    skew45X (fun m => X (pair4List ⟨m.val / 10, by omega⟩).val.1
      (pair4List ⟨m.val / 10, by omega⟩).val.2
      (pair5List ⟨m.val % 10, by omega⟩).val.1
      (pair5List ⟨m.val % 10, by omega⟩).val.2) = X := by
  have hd1 (i : Fin 4) (k l : Fin 5) : X i i k l = 0 := by
    have h := h1 i i k l
    have h2' : (2 : ℂ) * X i i k l = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hd2 (i j : Fin 4) (k : Fin 5) : X i j k k = 0 := by
    have h := h2 i j k k
    have h2' : (2 : ℂ) * X i j k k = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hidx (p : Pair 4) (q : Pair 5) :
      pair4List ⟨(xColIdx p q).val / 10, by omega⟩ = p ∧
      pair5List ⟨(xColIdx p q).val % 10, by omega⟩ = q := by
    have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 q).isLt
    constructor
    · have hdiv : (⟨(xColIdx p q).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
        Fin.ext (by dsimp only [xColIdx]; omega)
      rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
    · have hmod : (⟨(xColIdx p q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
        Fin.ext (by dsimp only [xColIdx]; omega)
      rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
  funext i j k l
  simp only [skew45X]
  by_cases hi : i < j
  · simp only [dite_eq_left hi]
    by_cases hk : k < l
    · simp only [dite_eq_left hk, (hidx ⟨(i, j), hi⟩ ⟨(k, l), hk⟩).1, (hidx ⟨(i, j), hi⟩ ⟨(k, l), hk⟩).2]
    · by_cases hk' : l < k
      · simp only [dite_eq_right hk, dite_eq_left hk',
          (hidx ⟨(i, j), hi⟩ ⟨(l, k), hk'⟩).1, (hidx ⟨(i, j), hi⟩ ⟨(l, k), hk'⟩).2]
        rw [h2 i j k l, neg_neg]
      · have hkl : k = l := le_antisymm (not_lt.mp hk') (not_lt.mp hk)
        subst hkl; simp only [dite_eq_right hk]; exact (hd2 i j k).symm
  · by_cases hi' : j < i
    · simp only [dite_eq_right hi, dite_eq_left hi']
      by_cases hk : k < l
      · simp only [dite_eq_left hk, (hidx ⟨(j, i), hi'⟩ ⟨(k, l), hk⟩).1, (hidx ⟨(j, i), hi'⟩ ⟨(k, l), hk⟩).2]
        rw [h1 i j k l, neg_neg]
      · by_cases hk' : l < k
        · simp only [dite_eq_right hk, dite_eq_left hk',
            (hidx ⟨(j, i), hi'⟩ ⟨(l, k), hk'⟩).1, (hidx ⟨(j, i), hi'⟩ ⟨(l, k), hk'⟩).2]
          rw [h1 i j l k, h2 i j k l, neg_neg]
        · have hkl : k = l := le_antisymm (not_lt.mp hk') (not_lt.mp hk)
          subst hkl; simp only [dite_eq_right hk]; exact (hd2 i j k).symm
    · have hij : i = j := le_antisymm (not_lt.mp hi') (not_lt.mp hi)
      subst hij; simp only [dite_eq_right hi]; exact (hd1 i k l).symm

private theorem skew45Y_eq_of_skew (Y : Fin 4 → Fin 5 → Fin 5 → ℂ)
    (h2 : ∀ i k l, Y i l k = -Y i k l) :
    skew45Y (fun m => Y ⟨3 - m.val / 10, by omega⟩
      (pair5List ⟨9 - m.val % 10, by omega⟩).val.1
      (pair5List ⟨9 - m.val % 10, by omega⟩).val.2) = Y := by
  have hd (i : Fin 4) (k : Fin 5) : Y i k k = 0 := by
    have h := h2 i k k
    have h2' : (2 : ℂ) * Y i k k = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hidx (i : Fin 4) (q : Pair 5) :
      (⟨3 - (yRowIdx i q).val / 10, by omega⟩ : Fin 4) = i ∧
      pair5List ⟨9 - (yRowIdx i q).val % 10, by omega⟩ = q := by
    have hi := i.isLt; have hq := (pairEquiv5 q).isLt
    constructor
    · exact Fin.ext (by dsimp only [yRowIdx]; omega)
    · have hmod : (⟨9 - (yRowIdx i q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
        Fin.ext (by dsimp only [yRowIdx]; omega)
      rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
  funext i k l
  simp only [skew45Y]
  by_cases hk : k < l
  · simp only [dite_eq_left hk, (hidx i ⟨(k, l), hk⟩).1, (hidx i ⟨(k, l), hk⟩).2]
  · by_cases hk' : l < k
    · simp only [dite_eq_right hk, dite_eq_left hk', (hidx i ⟨(l, k), hk'⟩).1, (hidx i ⟨(l, k), hk'⟩).2]
      rw [h2 i k l, neg_neg]
    · have hkl : k = l := le_antisymm (not_lt.mp hk') (not_lt.mp hk)
      subst hkl; simp only [dite_eq_right hk]; exact (hd i k).symm

/-- Pairing matrix `W510(α) : Matrix (Fin 40) (Fin 60) ℂ` induced by `triForm510`. -/
private def w510Matrix (α : Point 20) : Matrix (Fin 40) (Fin 60) ℂ :=
  Matrix.of fun i j =>
    ∑ h0 : Fin 4, ∑ v0 : Fin 5,
      α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
      (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
        (pair4List ⟨j.val / 10, by omega⟩).val.1
        (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
      (invSign5 v0
        (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
        (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
        (pair5List ⟨j.val % 10, by omega⟩).val.1
        (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)

private theorem perm4_sum_basis (h0 yh : Fin 4) (p : Pair 4) :
    (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
      (if σ 0 = h0 then (1 : ℂ) else 0) *
      (if σ 1 = yh then (1 : ℂ) else 0) *
      (if σ 2 = p.val.1 ∧ σ 3 = p.val.2 then (1 : ℂ)
       else if σ 2 = p.val.2 ∧ σ 3 = p.val.1 then -1 else 0)) =
    (2 : ℂ) * (invSign4 h0 yh p.val.1 p.val.2 : ℂ) := by
  classical
  let v : Fin 4 → Fin 4 := ![h0, yh, p.val.1, p.val.2]
  by_cases hinj : Function.Injective v
  · let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective v ((Finite.injective_iff_bijective).mp hinj)
    have hτ : ∀ k : Fin 4, τ k = v k := fun _ => rfl
    rw [show (invSign4 h0 yh p.val.1 p.val.2 : ℂ) = (Equiv.Perm.sign τ : ℂ) by
      simpa [τ, v] using invSign4_eq_perm_sign τ]
    let H : Finset (Equiv.Perm (Fin 4)) := {τ, τ * Equiv.swap 2 3}
    have hne_sw : τ ≠ τ * Equiv.swap (2 : Fin 4) 3 := by
      intro h; have h2 : τ 2 = (τ * Equiv.swap (2 : Fin 4) 3) 2 := congrArg (fun f : Equiv.Perm (Fin 4) => f 2) h
      have hs2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
      rw [Equiv.Perm.mul_apply, hs2] at h2
      have := τ.injective h2; simp at this
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · rw [Finset.sum_insert (by simp [hne_sw]), Finset.sum_singleton]
      have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      have hsw_sgn : (Equiv.Perm.sign (Equiv.swap (2 : Fin 4) 3) : ℂ) = -1 := by
        rw [Equiv.Perm.sign_swap (by decide)]; norm_num
      have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
      have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
      have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
      have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
      simp only [map_mul, Units.val_mul, Int.cast_mul, hsw_sgn, Equiv.Perm.mul_apply,
        h0, h1, h2, h3, hτ, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ite_true, hpne, hpne.symm, and_self, ite_false]
      ring
    · intro σ _ hσ
      by_contra hne0
      have h0 : σ 0 = h0 := by by_contra hc; apply hne0; simp [hc]
      have h1 : σ 1 = yh := by by_contra hc; apply hne0; simp [hc]
      have h23 : (σ 2 = p.val.1 ∧ σ 3 = p.val.2) ∨ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := by
        by_contra hc; push Not at hc
        apply hne0
        have ha : ¬ (σ 2 = p.val.1 ∧ σ 3 = p.val.2) := fun h => hc.1 h.1 h.2
        have hb : ¬ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := fun h => hc.2 h.1 h.2
        simp [ha, hb]
      apply hσ
      rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hseq : σ = τ := by
          apply Equiv.ext; intro k; fin_cases k <;> simp [hτ, v, h0, h1, h2, h3]
        simp [H, hseq]
      · have hseq : σ = τ * Equiv.swap 2 3 := by
          apply Equiv.ext; intro k
          fin_cases k <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, hτ, v, h0, h1, h2, h3]
        simp [H, hseq]
  · have hinv0 : invSign4 h0 yh p.val.1 p.val.2 = 0 := by
      unfold invSign4
      have hex : h0 = yh ∨ h0 = p.val.1 ∨ h0 = p.val.2 ∨ yh = p.val.1 ∨ yh = p.val.2 ∨ p.val.1 = p.val.2 := by
        by_contra hno
        simp only [not_or] at hno
        rcases hno with ⟨h01, h02, h03, h12, h13, h23⟩
        apply hinj; intro i j hij
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
        | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
        | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
        | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
        | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
        | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
        | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
      simp [hex]
    rw [hinv0, Int.cast_zero, mul_zero]
    apply Finset.sum_eq_zero; intro σ _
    by_contra hne0
    have h0 : σ 0 = h0 := by by_contra hc; apply hne0; simp [hc]
    have h1 : σ 1 = yh := by by_contra hc; apply hne0; simp [hc]
    have h23 : (σ 2 = p.val.1 ∧ σ 3 = p.val.2) ∨ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := by
      by_contra hc; push Not at hc
      apply hne0
      have ha : ¬ (σ 2 = p.val.1 ∧ σ 3 = p.val.2) := fun h => hc.1 h.1 h.2
      have hb : ¬ (σ 2 = p.val.2 ∧ σ 3 = p.val.1) := fun h => hc.2 h.1 h.2
      simp [ha, hb]
    apply hinj
    have hsurj : Function.Surjective (fun k : Fin 4 => σ.symm (v k)) := by
      intro m
      have hrng : ∀ y : Fin 4, ∃ k : Fin 4, v k = y := by
        intro y
        have hy : σ (σ.symm y) = y := σ.apply_symm_apply y
        generalize hm : σ.symm y = m'
        rw [hm] at hy
        fin_cases m'
        · exact ⟨0, h0.symm.trans hy⟩
        · exact ⟨1, h1.symm.trans hy⟩
        · rcases h23 with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact ⟨2, h2.symm.trans hy⟩
          · exact ⟨3, h2.symm.trans hy⟩
        · rcases h23 with ⟨_, h3⟩ | ⟨_, h3⟩
          · exact ⟨3, h3.symm.trans hy⟩
          · exact ⟨2, h3.symm.trans hy⟩
      obtain ⟨k, hk⟩ := hrng (σ m)
      exact ⟨k, by dsimp only; rw [hk, Equiv.symm_apply_apply]⟩
    have h1' := (Finite.surjective_iff_bijective.mp hsurj).1
    intro i j hij; exact h1' (congrArg σ.symm hij)

private theorem perm5_sum_basis (v0 : Fin 5) (p q : Pair 5) :
    (∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℂ) *
      (if τ 0 = v0 then (1 : ℂ) else 0) *
      (if τ 1 = p.val.1 ∧ τ 2 = p.val.2 then (1 : ℂ)
       else if τ 1 = p.val.2 ∧ τ 2 = p.val.1 then -1 else 0) *
      (if τ 3 = q.val.1 ∧ τ 4 = q.val.2 then (1 : ℂ)
       else if τ 3 = q.val.2 ∧ τ 4 = q.val.1 then -1 else 0)) =
    (4 : ℂ) * (invSign5 v0 p.val.1 p.val.2 q.val.1 q.val.2 : ℂ) := by
  classical
  let v : Fin 5 → Fin 5 := ![v0, p.val.1, p.val.2, q.val.1, q.val.2]
  by_cases hinj : Function.Injective v
  · let τ₀ : Equiv.Perm (Fin 5) := Equiv.ofBijective v ((Finite.injective_iff_bijective).mp hinj)
    have hτ : ∀ k : Fin 5, τ₀ k = v k := fun _ => rfl
    rw [show (invSign5 v0 p.val.1 p.val.2 q.val.1 q.val.2 : ℂ) = (Equiv.Perm.sign τ₀ : ℂ) by
      simpa [τ₀, v] using invSign5_eq_perm_sign τ₀]
    let sOf (b1 b2 : Bool) : Equiv.Perm (Fin 5) :=
      (if b1 then Equiv.swap 1 2 else 1) * (if b2 then Equiv.swap 3 4 else 1)
    have hact (b1 b2 : Bool) :
        sOf b1 b2 0 = 0 ∧
        sOf b1 b2 1 = (if b1 then 2 else 1) ∧ sOf b1 b2 2 = (if b1 then 1 else 2) ∧
        sOf b1 b2 3 = (if b2 then 4 else 3) ∧ sOf b1 b2 4 = (if b2 then 3 else 4) := by
      revert b1 b2; decide +kernel
    let H : Finset (Equiv.Perm (Fin 5)) :=
      Finset.univ.image fun b : Bool × Bool => τ₀ * sOf b.1 b.2
    have hbij : Set.InjOn (fun b : Bool × Bool => τ₀ * sOf b.1 b.2) (Finset.univ : Finset (Bool × Bool)) := by
      rintro ⟨a1, a2⟩ _ ⟨c1, c2⟩ _ heq
      have hseq : sOf a1 a2 = sOf c1 c2 := mul_left_cancel heq
      have h1 : sOf a1 a2 1 = sOf c1 c2 1 := congrArg (fun f : Equiv.Perm (Fin 5) => f 1) hseq
      have h3 : sOf a1 a2 3 = sOf c1 c2 3 := congrArg (fun f : Equiv.Perm (Fin 5) => f 3) hseq
      rw [(hact a1 a2).2.1, (hact c1 c2).2.1] at h1
      rw [(hact a1 a2).2.2.2.1, (hact c1 c2).2.2.2.1] at h3
      have ha1 : a1 = c1 := by cases a1 <;> cases c1 <;> first | rfl | (simp at h1)
      have ha2 : a2 = c2 := by cases a2 <;> cases c2 <;> first | rfl | (simp at h3)
      exact Prod.ext ha1 ha2
    rw [← Finset.sum_subset (Finset.subset_univ H)]
    · rw [Finset.sum_image hbij]
      have hterm : ∀ b : Bool × Bool,
          (Equiv.Perm.sign (τ₀ * sOf b.1 b.2) : ℂ) *
          (if (τ₀ * sOf b.1 b.2) 0 = v0 then (1 : ℂ) else 0) *
          (if (τ₀ * sOf b.1 b.2) 1 = p.val.1 ∧ (τ₀ * sOf b.1 b.2) 2 = p.val.2 then (1 : ℂ)
           else if (τ₀ * sOf b.1 b.2) 1 = p.val.2 ∧ (τ₀ * sOf b.1 b.2) 2 = p.val.1 then -1 else 0) *
          (if (τ₀ * sOf b.1 b.2) 3 = q.val.1 ∧ (τ₀ * sOf b.1 b.2) 4 = q.val.2 then (1 : ℂ)
           else if (τ₀ * sOf b.1 b.2) 3 = q.val.2 ∧ (τ₀ * sOf b.1 b.2) 4 = q.val.1 then -1 else 0) =
          (Equiv.Perm.sign τ₀ : ℂ) := by
        rintro ⟨b1, b2⟩
        have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        have hqne : q.val.1 ≠ q.val.2 := ne_of_lt q.property
        have ha := hact b1 b2
        have hm (k : Fin 5) : (τ₀ * sOf b1 b2) k = τ₀ (sOf b1 b2 k) := rfl
        simp only [hm, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]
        cases b1 <;> cases b2 <;>
          simp [sOf, map_mul, hτ, v, hpne, hpne.symm, hqne, hqne.symm]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ]
      norm_num
    · intro τ _ hτmem
      by_contra hne0
      have h0 : τ 0 = v0 := by by_contra hc; apply hne0; simp [hc]
      have hp' : (τ 1 = p.val.1 ∧ τ 2 = p.val.2) ∨ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := by
        by_contra hc; push Not at hc; apply hne0
        have ha : ¬ (τ 1 = p.val.1 ∧ τ 2 = p.val.2) := fun h => hc.1 h.1 h.2
        have hb : ¬ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := fun h => hc.2 h.1 h.2
        simp [ha, hb]
      have hq' : (τ 3 = q.val.1 ∧ τ 4 = q.val.2) ∨ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := by
        by_contra hc; push Not at hc; apply hne0
        have ha : ¬ (τ 3 = q.val.1 ∧ τ 4 = q.val.2) := fun h => hc.1 h.1 h.2
        have hb : ¬ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := fun h => hc.2 h.1 h.2
        simp [ha, hb]
      let b1 := decide (τ 1 = p.val.2)
      let b2 := decide (τ 3 = q.val.2)
      apply hτmem
      refine Finset.mem_image.mpr ⟨(b1, b2), Finset.mem_univ _, ?_⟩
      apply Equiv.ext; intro k
      rw [Equiv.Perm.mul_apply]
      have ha := hact b1 b2
      have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      have hqne : q.val.1 ≠ q.val.2 := ne_of_lt q.property
      fin_cases k
      · change τ₀ (sOf b1 b2 0) = τ 0; rw [ha.1]; simp [hτ, v, h0]
      · change τ₀ (sOf b1 b2 1) = τ 1; rw [ha.2.1]; rcases hp' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [b1, h1, hpne, hτ, v]
      · change τ₀ (sOf b1 b2 2) = τ 2; rw [ha.2.2.1]; rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [b1, h1, h2, hpne, hτ, v]
      · change τ₀ (sOf b1 b2 3) = τ 3; rw [ha.2.2.2.1]; rcases hq' with ⟨h3, _⟩ | ⟨h3, _⟩ <;> simp [b2, h3, hqne, hτ, v]
      · change τ₀ (sOf b1 b2 4) = τ 4; rw [ha.2.2.2.2]; rcases hq' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [b2, h3, h4, hqne, hτ, v]
  · have hinv0 : invSign5 v0 p.val.1 p.val.2 q.val.1 q.val.2 = 0 := by
      unfold invSign5
      have hex : v0 = p.val.1 ∨ v0 = p.val.2 ∨ v0 = q.val.1 ∨ v0 = q.val.2 ∨
          p.val.1 = p.val.2 ∨ p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 ∨
          p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 ∨ q.val.1 = q.val.2 := by
        by_contra hno
        simp only [not_or] at hno
        rcases hno with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
        apply hinj; intro i j hij
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
        | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
        | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
        | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
        | 0, 4 => exact (h04 hij).elim | 4, 0 => exact (h04 hij.symm).elim
        | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
        | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
        | 1, 4 => exact (h14 hij).elim | 4, 1 => exact (h14 hij.symm).elim
        | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
        | 2, 4 => exact (h24 hij).elim | 4, 2 => exact (h24 hij.symm).elim
        | 3, 4 => exact (h34 hij).elim | 4, 3 => exact (h34 hij.symm).elim
      simp [hex]
    rw [hinv0, Int.cast_zero, mul_zero]
    apply Finset.sum_eq_zero; intro τ _
    by_contra hne0
    have h0 : τ 0 = v0 := by by_contra hc; apply hne0; simp [hc]
    have hp' : (τ 1 = p.val.1 ∧ τ 2 = p.val.2) ∨ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := by
      by_contra hc; push Not at hc; apply hne0
      have ha : ¬ (τ 1 = p.val.1 ∧ τ 2 = p.val.2) := fun h => hc.1 h.1 h.2
      have hb : ¬ (τ 1 = p.val.2 ∧ τ 2 = p.val.1) := fun h => hc.2 h.1 h.2
      simp [ha, hb]
    have hq' : (τ 3 = q.val.1 ∧ τ 4 = q.val.2) ∨ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := by
      by_contra hc; push Not at hc; apply hne0
      have ha : ¬ (τ 3 = q.val.1 ∧ τ 4 = q.val.2) := fun h => hc.1 h.1 h.2
      have hb : ¬ (τ 3 = q.val.2 ∧ τ 4 = q.val.1) := fun h => hc.2 h.1 h.2
      simp [ha, hb]
    apply hinj
    have hsurj : Function.Surjective (fun k : Fin 5 => τ.symm (v k)) := by
      intro m
      have hrng : ∀ y : Fin 5, ∃ k : Fin 5, v k = y := by
        intro y
        have hy : τ (τ.symm y) = y := τ.apply_symm_apply y
        generalize hm : τ.symm y = m'
        rw [hm] at hy
        fin_cases m'
        · exact ⟨0, h0.symm.trans hy⟩
        · rcases hp' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ⟨1, h1.symm.trans hy⟩
          · exact ⟨2, h1.symm.trans hy⟩
        · rcases hp' with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact ⟨2, h2.symm.trans hy⟩
          · exact ⟨1, h2.symm.trans hy⟩
        · rcases hq' with ⟨h3, _⟩ | ⟨h3, _⟩
          · exact ⟨3, h3.symm.trans hy⟩
          · exact ⟨4, h3.symm.trans hy⟩
        · rcases hq' with ⟨_, h4⟩ | ⟨_, h4⟩
          · exact ⟨4, h4.symm.trans hy⟩
          · exact ⟨3, h4.symm.trans hy⟩
      obtain ⟨k, hk⟩ := hrng (τ m)
      exact ⟨k, by dsimp only; rw [hk, Equiv.symm_apply_apply]⟩
    have h1' := (Finite.surjective_iff_bijective.mp hsurj).1
    intro i j hij; exact h1' (congrArg τ.symm hij)

private theorem triForm510_eq_w510Matrix (α : Point 20) (x : Point 60) (y : Point 40) :
    triForm510 (mat45 α) (skew45X x) (skew45Y y) =
      (8 : ℂ) * dotProduct y (w510Matrix α *ᵥ x) := by
  -- Express `mat45 α`, `skew45Y y`, `skew45X x` as linear combinations of basis elements
  have hA (a : Fin 4) (b : Fin 5) :
      mat45 α a b = ∑ h0 : Fin 4, ∑ v0 : Fin 5,
        α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
        (if a = h0 then (1 : ℂ) else 0) * (if b = v0 then (1 : ℂ) else 0) := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [mat45]
      · intro v0 _ hv; simp [Ne.symm hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h0 _ hh; apply Finset.sum_eq_zero; intro v0 _; simp [Ne.symm hh]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hY (a : Fin 4) (k l : Fin 5) :
      skew45Y y a k l = ∑ i : Fin 40,
        y i * (if a = ⟨3 - i.val / 10, by omega⟩ then (1 : ℂ) else 0) *
        (let p := pair5List ⟨9 - i.val % 10, by omega⟩
         if k = p.val.1 ∧ l = p.val.2 then (1 : ℂ)
         else if k = p.val.2 ∧ l = p.val.1 then -1 else 0) := by
    let e40 : Fin 4 × Pair 5 ≃ Fin 40 :=
      { toFun := fun ⟨r, p⟩ => yRowIdx r p
        invFun := fun i => (⟨3 - i.val / 10, by omega⟩, pair5List ⟨9 - i.val % 10, by omega⟩)
        left_inv := fun ⟨r, p⟩ => by
          have hr := r.isLt; have hp := (pairEquiv5 p).isLt
          refine Prod.ext (Fin.ext (by dsimp only [yRowIdx]; omega)) ?_
          dsimp only
          have hmod : (⟨9 - (yRowIdx r p).val % 10, by omega⟩ : Fin 10) = pairEquiv5 p :=
            Fin.ext (by dsimp only [yRowIdx]; omega)
          rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
        right_inv := fun i => by
          have hi := i.isLt
          apply Fin.ext
          dsimp only [yRowIdx]
          have h5 : (pairEquiv5 (pair5List ⟨9 - i.val % 10, by omega⟩)).val = 9 - i.val % 10 := by
            rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
          rw [h5]; omega }
    rw [← e40.sum_comp, Fintype.sum_prod_type]
    have hidx_eq (r : Fin 4) (p : Pair 5) :
        (⟨3 - (yRowIdx r p).val / 10, by omega⟩ : Fin 4) = r ∧
        pair5List ⟨9 - (yRowIdx r p).val % 10, by omega⟩ = p := by
      have hr := r.isLt; have hp := (pairEquiv5 p).isLt
      refine ⟨Fin.ext (by dsimp only [yRowIdx]; omega), ?_⟩
      have hmod : (⟨9 - (yRowIdx r p).val % 10, by omega⟩ : Fin 10) = pairEquiv5 p :=
        Fin.ext (by dsimp only [yRowIdx]; omega)
      rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
    simp only [e40, Equiv.coe_fn_mk, (hidx_eq _ _).1, (hidx_eq _ _).2]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, mul_one, skew45Y]
      by_cases hk : k < l
      · simp only [dite_eq_left hk]
        rw [Finset.sum_eq_single (⟨(k, l), hk⟩ : Pair 5)]
        · simp
        · intro p _ hp
          have h1 : ¬ (k = p.val.1 ∧ l = p.val.2) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h1.symm h2.symm))
          have h2 : ¬ (k = p.val.2 ∧ l = p.val.1) := fun ⟨h1, h2⟩ => by
            have := p.property; rw [← h1, ← h2] at this; exact not_lt.mpr (le_of_lt hk) this
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hk' : l < k
        · simp only [dite_eq_right hk, dite_eq_left hk']
          rw [Finset.sum_eq_single (⟨(l, k), hk'⟩ : Pair 5)]
          · have hne : k ≠ l := ne_of_gt hk'
            simp [hne]
          · intro p _ hp
            have h1 : ¬ (k = p.val.1 ∧ l = p.val.2) := fun ⟨h1, h2⟩ => by
              have := p.property; rw [← h1, ← h2] at this; exact hk this
            have h2 : ¬ (k = p.val.2 ∧ l = p.val.1) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h2.symm h1.symm))
            simp [h1, h2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [dite_eq_right hk, dite_eq_right hk']
          symm; apply Finset.sum_eq_zero; intro p _
          have h1 : ¬ (k = p.val.1 ∧ l = p.val.2) := fun ⟨h1, h2⟩ => hk (h1.symm ▸ h2.symm ▸ p.property)
          have h2 : ¬ (k = p.val.2 ∧ l = p.val.1) := fun ⟨h1, h2⟩ => hk' (h1.symm ▸ h2.symm ▸ p.property)
          simp [h1, h2]
    · intro r _ hr; apply Finset.sum_eq_zero; intro p _; simp [Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hX (a b : Fin 4) (k l : Fin 5) :
      skew45X x a b k l = ∑ j : Fin 60,
        x j *
        (let p := pair4List ⟨j.val / 10, by omega⟩
         if a = p.val.1 ∧ b = p.val.2 then (1 : ℂ)
         else if a = p.val.2 ∧ b = p.val.1 then -1 else 0) *
        (let q := pair5List ⟨j.val % 10, by omega⟩
         if k = q.val.1 ∧ l = q.val.2 then (1 : ℂ)
         else if k = q.val.2 ∧ l = q.val.1 then -1 else 0) := by
    let e60 : Pair 4 × Pair 5 ≃ Fin 60 :=
      { toFun := fun ⟨p, q⟩ => xColIdx p q
        invFun := fun j => (pair4List ⟨j.val / 10, by omega⟩, pair5List ⟨j.val % 10, by omega⟩)
        left_inv := fun ⟨p, q⟩ => by
          have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 q).isLt
          refine Prod.ext ?_ ?_
          · dsimp only
            have hdiv : (⟨(xColIdx p q).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
          · dsimp only
            have hmod : (⟨(xColIdx p q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
        right_inv := fun j => by
          have hj := j.isLt
          apply Fin.ext; dsimp only [xColIdx]
          have h4 : (pairEquiv4 (pair4List ⟨j.val / 10, by omega⟩)).val = j.val / 10 := by
            rw [← pairEquiv4_symm_eq, Equiv.apply_symm_apply]
          have h5 : (pairEquiv5 (pair5List ⟨j.val % 10, by omega⟩)).val = j.val % 10 := by
            rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
          rw [h4, h5]; omega }
    rw [← e60.sum_comp, Fintype.sum_prod_type]
    have hidx_eq (p : Pair 4) (q : Pair 5) :
        pair4List ⟨(xColIdx p q).val / 10, by omega⟩ = p ∧
        pair5List ⟨(xColIdx p q).val % 10, by omega⟩ = q := by
      have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 q).isLt
      constructor
      · have hdiv : (⟨(xColIdx p q).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
          Fin.ext (by dsimp only [xColIdx]; omega)
        rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
      · have hmod : (⟨(xColIdx p q).val % 10, by omega⟩ : Fin 10) = pairEquiv5 q :=
          Fin.ext (by dsimp only [xColIdx]; omega)
        rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
    simp only [e60, Equiv.coe_fn_mk, (hidx_eq _ _).1, (hidx_eq _ _).2, skew45X]
    have hv_sum (c : Pair 5 → ℂ) :
        (∑ q : Pair 5, c q *
          (if k = q.val.1 ∧ l = q.val.2 then (1 : ℂ)
           else if k = q.val.2 ∧ l = q.val.1 then -1 else 0)) =
        (if hk : k < l then c ⟨(k, l), hk⟩
         else if hk' : l < k then -c ⟨(l, k), hk'⟩ else 0) := by
      by_cases hk : k < l
      · simp only [dite_eq_left hk]
        rw [Finset.sum_eq_single (⟨(k, l), hk⟩ : Pair 5)]
        · simp
        · intro q _ hq
          have h1 : ¬ (k = q.val.1 ∧ l = q.val.2) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1.symm h2.symm))
          have h2 : ¬ (k = q.val.2 ∧ l = q.val.1) := fun ⟨h1, h2⟩ => by
            have := q.property; rw [← h1, ← h2] at this; exact not_lt.mpr (le_of_lt hk) this
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · by_cases hk' : l < k
        · simp only [dite_eq_right hk, dite_eq_left hk']
          rw [Finset.sum_eq_single (⟨(l, k), hk'⟩ : Pair 5)]
          · have hne : k ≠ l := ne_of_gt hk'; simp [hne]
          · intro q _ hq
            have h1 : ¬ (k = q.val.1 ∧ l = q.val.2) := fun ⟨h1, h2⟩ => by
              have := q.property; rw [← h1, ← h2] at this; exact hk this
            have h2 : ¬ (k = q.val.2 ∧ l = q.val.1) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h2.symm h1.symm))
            simp [h1, h2]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [dite_eq_right hk, dite_eq_right hk']
          apply Finset.sum_eq_zero; intro q _
          have h1 : ¬ (k = q.val.1 ∧ l = q.val.2) := fun ⟨h1, h2⟩ => hk (h1.symm ▸ h2.symm ▸ q.property)
          have h2 : ¬ (k = q.val.2 ∧ l = q.val.1) := fun ⟨h1, h2⟩ => hk' (h1.symm ▸ h2.symm ▸ q.property)
          simp [h1, h2]
    by_cases hi : a < b
    · simp only [dite_eq_left hi]
      rw [Finset.sum_eq_single (⟨(a, b), hi⟩ : Pair 4)]
      · simpa using (hv_sum (fun q => x (xColIdx ⟨(a, b), hi⟩ q))).symm
      · intro p _ hp
        apply Finset.sum_eq_zero; intro q _
        have h1 : ¬ (a = p.val.1 ∧ b = p.val.2) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h1.symm h2.symm))
        have h2 : ¬ (a = p.val.2 ∧ b = p.val.1) := fun ⟨h1, h2⟩ => by
          have := p.property; rw [← h1, ← h2] at this; exact not_lt.mpr (le_of_lt hi) this
        simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hi' : b < a
      · simp only [dite_eq_right hi, dite_eq_left hi']
        rw [Finset.sum_eq_single (⟨(b, a), hi'⟩ : Pair 4)]
        · have hne : a ≠ b := ne_of_gt hi'
          have hv := hv_sum (fun q => -x (xColIdx ⟨(b, a), hi'⟩ q))
          have hv' : (∑ q : Pair 5,
              x (xColIdx ⟨(b, a), hi'⟩ q) * (-1 : ℂ) *
              (if k = q.val.1 ∧ l = q.val.2 then (1 : ℂ)
               else if k = q.val.2 ∧ l = q.val.1 then -1 else 0)) =
              (if hk : k < l then -x (xColIdx ⟨(b, a), hi'⟩ ⟨(k, l), hk⟩)
               else if hk' : l < k then x (xColIdx ⟨(b, a), hi'⟩ ⟨(l, k), hk'⟩) else 0) := by
            convert hv using 2
            · ring
            · split_ifs <;> ring
          simpa [hne] using hv'.symm
        · intro p _ hp
          apply Finset.sum_eq_zero; intro q _
          have h1 : ¬ (a = p.val.1 ∧ b = p.val.2) := fun ⟨h1, h2⟩ => by
            have := p.property; rw [← h1, ← h2] at this; exact hi this
          have h2 : ¬ (a = p.val.2 ∧ b = p.val.1) := fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h2.symm h1.symm))
          simp [h1, h2]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [dite_eq_right hi, dite_eq_right hi']
        symm; apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro q _
        have h1 : ¬ (a = p.val.1 ∧ b = p.val.2) := fun ⟨h1, h2⟩ => hi (h1.symm ▸ h2.symm ▸ p.property)
        have h2 : ¬ (a = p.val.2 ∧ b = p.val.1) := fun ⟨h1, h2⟩ => hi' (h1.symm ▸ h2.symm ▸ p.property)
        simp [h1, h2]
  -- Expand RHS `(8 : ℂ) * dotProduct y (w510Matrix α *ᵥ x)` using `perm4_sum_basis` and `perm5_sum_basis`
  symm
  simp only [dotProduct, Matrix.mulVec, w510Matrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  let F (i : Fin 40) (j : Fin 60) (h0 : Fin 4) (v0 : Fin 5)
      (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) : ℂ :=
    y i * x j * α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
    ((Equiv.Perm.sign σ : ℂ) *
      (if σ 0 = h0 then (1 : ℂ) else 0) *
      (if σ 1 = ⟨3 - i.val / 10, by omega⟩ then (1 : ℂ) else 0) *
      (if σ 2 = (pair4List ⟨j.val / 10, by omega⟩).val.1 ∧ σ 3 = (pair4List ⟨j.val / 10, by omega⟩).val.2 then (1 : ℂ)
       else if σ 2 = (pair4List ⟨j.val / 10, by omega⟩).val.2 ∧ σ 3 = (pair4List ⟨j.val / 10, by omega⟩).val.1 then -1 else 0)) *
    ((Equiv.Perm.sign τ : ℂ) *
      (if τ 0 = v0 then (1 : ℂ) else 0) *
      (if τ 1 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 ∧ τ 2 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.2 then (1 : ℂ)
       else if τ 1 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.2 ∧ τ 2 = (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 then -1 else 0) *
      (if τ 3 = (pair5List ⟨j.val % 10, by omega⟩).val.1 ∧ τ 4 = (pair5List ⟨j.val % 10, by omega⟩).val.2 then (1 : ℂ)
       else if τ 3 = (pair5List ⟨j.val % 10, by omega⟩).val.2 ∧ τ 4 = (pair5List ⟨j.val % 10, by omega⟩).val.1 then -1 else 0))
  have hrhs : (∑ i : Fin 40, ∑ j : Fin 60, ∑ h0 : Fin 4, ∑ v0 : Fin 5,
      (8 : ℂ) * (y i * (α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
        (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
          (pair4List ⟨j.val / 10, by omega⟩).val.1
          (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
        (invSign5 v0
          (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
          (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
          (pair5List ⟨j.val % 10, by omega⟩).val.1
          (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) * x j))) =
      ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5),
        ∑ i : Fin 40, ∑ j : Fin 60, ∑ h0 : Fin 4, ∑ v0 : Fin 5, F i j h0 v0 σ τ := by
    have hinner (i : Fin 40) (j : Fin 60) (h0 : Fin 4) (v0 : Fin 5) :
        (8 : ℂ) * (y i * (α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
          (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) * x j)) =
        ∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 5), F i j h0 v0 σ τ := by
      have hp4 := perm4_sum_basis h0 ⟨3 - i.val / 10, by omega⟩ (pair4List ⟨j.val / 10, by omega⟩)
      have hp5 := perm5_sum_basis v0 (pair5List ⟨9 - i.val % 10, by omega⟩) (pair5List ⟨j.val % 10, by omega⟩)
      have hfac : (8 : ℂ) * (y i * (α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
          (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) * x j)) =
          y i * x j * α ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
          ((2 : ℂ) * (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ)) *
          ((4 : ℂ) * (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)) := by ring
      rw [hfac, ← hp4, ← hp5]
      rw [Finset.mul_sum (s := Finset.univ (α := Equiv.Perm (Fin 4))), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro σ _
      rw [Finset.mul_sum]
    simp_rw [hinner]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 60)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 40)) (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 4)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 60)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 40)) (t := Finset.univ (α := Equiv.Perm (Fin 5)))]
  rw [hrhs]
  unfold triForm510
  apply Finset.sum_congr rfl; intro σ _
  apply Finset.sum_congr rfl; intro τ _
  rw [hA (σ 0) (τ 0), hY (σ 1) (τ 1) (τ 2), hX (σ 2) (σ 3) (τ 3) (τ 4)]
  symm
  dsimp only
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 40)), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 60))]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 4)), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro h0 _
  rw [Finset.mul_sum (s := Finset.univ (α := Fin 5)), Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro v0 _
  dsimp only [F]
  ring

/-- `GL_4 × GL_5` rank invariance of `w510Matrix α`. -/
private theorem w510Matrix_rank_congr (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (α α' : Point 20)
    (hcongr : Pᵀ * mat45 α * Q = mat45 α') :
    (w510Matrix α').rank = (w510Matrix α).rank := by
  let actX (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
      (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ) : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ :=
    fun i j k l => ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
      P a i * P b j * Q c k * Q d l * X a b c d
  let actY (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ)
      (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) : Fin 4 → Fin 5 → Fin 5 → ℂ :=
    fun i k l => ∑ a : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5, P a i * Q c k * Q d l * Y a c d
  have hactX_skew (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ)
      (h1 : ∀ a b c d, X b a c d = -X a b c d) (h2 : ∀ a b c d, X a b d c = -X a b c d) :
      (∀ i j k l, actX P Q X j i k l = -actX P Q X i j k l) ∧
      (∀ i j k l, actX P Q X i j l k = -actX P Q X i j k l) := by
    constructor
    · intro i j k l
      simp only [actX, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [h1 a b c d]; ring
    · intro i j k l
      simp only [actX, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [h2 a b c d]; ring
  have hactY_skew (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) (h2 : ∀ a c d, Y a d c = -Y a c d) :
      ∀ i k l, actY P Q Y i l k = -actY P Q Y i k l := by
    intro i k l
    simp only [actY, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    rw [h2 a c d]; ring
  have hskewX (x : Point 60) :
      (∀ a b c d, skew45X x b a c d = -skew45X x a b c d) ∧
      (∀ a b c d, skew45X x a b d c = -skew45X x a b c d) := by
    constructor
    · intro a b c d; simp only [skew45X]
      by_cases h : a < b
      · have h' : ¬ b < a := not_lt.mpr (le_of_lt h)
        simp only [dite_eq_left h, dite_eq_right h']; split_ifs <;> ring
      · by_cases h' : b < a
        · simp only [dite_eq_right h, dite_eq_left h']; split_ifs <;> ring
        · simp [h, h']
    · intro a b c d; simp only [skew45X]
      by_cases hi : a < b
      · simp only [dite_eq_left hi]
        by_cases hk : c < d
        · have hk' : ¬ d < c := not_lt.mpr (le_of_lt hk)
          simp [hk, hk']
        · by_cases hk' : d < c <;> simp [hk, hk']
      · by_cases hi' : b < a
        · simp only [dite_eq_right hi, dite_eq_left hi']
          by_cases hk : c < d
          · have hk' : ¬ d < c := not_lt.mpr (le_of_lt hk)
            simp [hk, hk']
          · by_cases hk' : d < c <;> simp [hk, hk']
        · simp [hi, hi']
  have hskewY (y : Point 40) : ∀ a c d, skew45Y y a d c = -skew45Y y a c d := by
    intro a c d; simp only [skew45Y]
    by_cases hk : c < d
    · have hk' : ¬ d < c := not_lt.mpr (le_of_lt hk)
      simp [hk, hk']
    · by_cases hk' : d < c <;> simp [hk, hk']
  have hactX_comp (P₁ P₂ : Matrix (Fin 4) (Fin 4) ℂ) (Q₁ Q₂ : Matrix (Fin 5) (Fin 5) ℂ)
      (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ) :
      actX P₂ Q₂ (actX P₁ Q₁ X) = actX (P₁ * P₂) (Q₁ * Q₂) X := by
    funext i j k l
    simp only [actX, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    -- Reorder sums cleanly via `Fintype.sum_prod_type` on `(Fin 4 × Fin 4 × Fin 5 × Fin 5)`
    let lhsF (u v : Fin 4 × Fin 4 × Fin 5 × Fin 5) : ℂ :=
      P₂ u.1 i * P₂ u.2.1 j * Q₂ u.2.2.1 k * Q₂ u.2.2.2 l *
      (P₁ v.1 u.1 * P₁ v.2.1 u.2.1 * Q₁ v.2.2.1 u.2.2.1 * Q₁ v.2.2.2 u.2.2.2 * X v.1 v.2.1 v.2.2.1 v.2.2.2)
    have hL : (∑ a, ∑ b, ∑ c, ∑ d, ∑ a', ∑ b', ∑ c', ∑ d',
        P₂ a i * P₂ b j * Q₂ c k * Q₂ d l * (P₁ a' a * P₁ b' b * Q₁ c' c * Q₁ d' d * X a' b' c' d')) =
        ∑ u : Fin 4 × Fin 4 × Fin 5 × Fin 5, ∑ v : Fin 4 × Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
    have hR : (∑ a', ∑ b', ∑ c', ∑ d',
        (∑ a, P₁ a' a * P₂ a i) * (∑ b, P₁ b' b * P₂ b j) *
        (∑ c, Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) * X a' b' c' d') =
        ∑ v : Fin 4 × Fin 4 × Fin 5 × Fin 5, ∑ u : Fin 4 × Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      have hb : P₁ a' a * P₂ a i * (∑ b, P₁ b' b * P₂ b j) = ∑ b, P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) :=
        Finset.mul_sum _ _ _
      rw [hb, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      have hc : P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (∑ c, Q₁ c' c * Q₂ c k) =
          ∑ c, P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (Q₁ c' c * Q₂ c k) := Finset.mul_sum _ _ _
      rw [hc, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      have hd : P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) =
          ∑ d, P₁ a' a * P₂ a i * (P₁ b' b * P₂ b j) * (Q₁ c' c * Q₂ c k) * (Q₁ d' d * Q₂ d l) :=
        Finset.mul_sum _ _ _
      rw [hd, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      ring
    simpa only [Finset.mul_sum, Finset.sum_mul] using (hL.trans (Finset.sum_comm.trans hR.symm))
  have hactX_one (X : Fin 4 → Fin 4 → Fin 5 → Fin 5 → ℂ) : actX 1 1 X = X := by
    funext i j k l
    simp only [actX, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single l]
          · simp
          · intro d _ hd; simp [hd]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb; apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro d _; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hactY_comp (P₁ P₂ : Matrix (Fin 4) (Fin 4) ℂ) (Q₁ Q₂ : Matrix (Fin 5) (Fin 5) ℂ)
      (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) :
      actY P₂ Q₂ (actY P₁ Q₁ Y) = actY (P₁ * P₂) (Q₁ * Q₂) Y := by
    funext i k l
    simp only [actY, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    let lhsF (u v : Fin 4 × Fin 5 × Fin 5) : ℂ :=
      P₂ u.1 i * Q₂ u.2.1 k * Q₂ u.2.2 l * (P₁ v.1 u.1 * Q₁ v.2.1 u.2.1 * Q₁ v.2.2 u.2.2 * Y v.1 v.2.1 v.2.2)
    have hL : (∑ a, ∑ c, ∑ d, ∑ a', ∑ c', ∑ d',
        P₂ a i * Q₂ c k * Q₂ d l * (P₁ a' a * Q₁ c' c * Q₁ d' d * Y a' c' d')) =
        ∑ u : Fin 4 × Fin 5 × Fin 5, ∑ v : Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
    have hR : (∑ a', ∑ c', ∑ d',
        (∑ a, P₁ a' a * P₂ a i) * (∑ c, Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) * Y a' c' d') =
        ∑ v : Fin 4 × Fin 5 × Fin 5, ∑ u : Fin 4 × Fin 5 × Fin 5, lhsF u v := by
      simp only [Fintype.sum_prod_type, lhsF]
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      have hc : P₁ a' a * P₂ a i * (∑ c, Q₁ c' c * Q₂ c k) = ∑ c, P₁ a' a * P₂ a i * (Q₁ c' c * Q₂ c k) :=
        Finset.mul_sum _ _ _
      rw [hc, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro c _
      have hd : P₁ a' a * P₂ a i * (Q₁ c' c * Q₂ c k) * (∑ d, Q₁ d' d * Q₂ d l) =
          ∑ d, P₁ a' a * P₂ a i * (Q₁ c' c * Q₂ c k) * (Q₁ d' d * Q₂ d l) := Finset.mul_sum _ _ _
      rw [hd, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _
      ring
    simpa only [Finset.mul_sum, Finset.sum_mul] using (hL.trans (Finset.sum_comm.trans hR.symm))
  have hactY_one (Y : Fin 4 → Fin 5 → Fin 5 → ℂ) : actY 1 1 Y = Y := by
    funext i k l
    simp only [actY, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro d _ hd; simp [hd]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc; apply Finset.sum_eq_zero; intro d _; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let TX : Point 60 →ₗ[ℂ] Point 60 :=
    { toFun := fun x j => actX P Q (skew45X x)
        (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2
        (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2
      map_add' := fun x₁ x₂ => by
        funext j
        have hadd : ∀ a b c d, skew45X (x₁ + x₂) a b c d = skew45X x₁ a b c d + skew45X x₂ a b c d := by
          intro a b c d; simp only [skew45X, Pi.add_apply]; split_ifs <;> ring
        simp only [actX, hadd, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c x => by
        funext j
        have hsm : ∀ a b c' d, skew45X (c • x) a b c' d = c * skew45X x a b c' d := by
          intro a b c' d; simp only [skew45X, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        simp only [actX, hsm, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c' _; apply Finset.sum_congr rfl; intro d _; ring }
  let TY : Point 40 →ₗ[ℂ] Point 40 :=
    { toFun := fun y i => actY P Q (skew45Y y)
        ⟨3 - i.val / 10, by omega⟩
        (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
      map_add' := fun y₁ y₂ => by
        funext i
        have hadd : ∀ a c d, skew45Y (y₁ + y₂) a c d = skew45Y y₁ a c d + skew45Y y₂ a c d := by
          intro a c d; simp only [skew45Y, Pi.add_apply]; split_ifs <;> ring
        simp only [actY, hadd, mul_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun c y => by
        funext i
        have hsm : ∀ a c' d, skew45Y (c • y) a c' d = c * skew45Y y a c' d := by
          intro a c' d; simp only [skew45Y, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
        simp only [actY, hsm, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro c' _
        apply Finset.sum_congr rfl; intro d _; ring }
  have hTX_eq (x : Point 60) : skew45X (TX x) = actX P Q (skew45X x) :=
    skew45X_eq_of_skew (actX P Q (skew45X x))
      (hactX_skew _ (hskewX x).1 (hskewX x).2).1 (hactX_skew _ (hskewX x).1 (hskewX x).2).2
  have hTY_eq (y : Point 40) : skew45Y (TY y) = actY P Q (skew45Y y) :=
    skew45Y_eq_of_skew (actY P Q (skew45Y y)) (hactY_skew _ (hskewY y))
  have hTX_inj : Function.Injective TX := by
    intro x₁ x₂ h
    have hact : actX P Q (skew45X x₁) = actX P Q (skew45X x₂) := by rw [← hTX_eq x₁, ← hTX_eq x₂, h]
    have hinv := congrArg (actX P⁻¹ Q⁻¹) hact
    rw [hactX_comp, hactX_comp, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), hactX_one, hactX_one] at hinv
    funext j
    let p := pair4List ⟨j.val / 10, by omega⟩
    let q := pair5List ⟨j.val % 10, by omega⟩
    have hj := congrFun (congrFun (congrFun (congrFun hinv p.val.1) p.val.2) q.val.1) q.val.2
    have hcol : xColIdx ⟨(p.val.1, p.val.2), p.property⟩ ⟨(q.val.1, q.val.2), q.property⟩ = j := by
      apply Fin.ext; dsimp only [xColIdx]
      have h4 : (pairEquiv4 p).val = j.val / 10 := by dsimp only [p]; rw [← pairEquiv4_symm_eq, Equiv.apply_symm_apply]
      have h5 : (pairEquiv5 q).val = j.val % 10 := by dsimp only [q]; rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
      change 10 * (pairEquiv4 p).val + (pairEquiv5 q).val = j.val
      rw [h4, h5]; omega
    simp only [skew45X, dite_eq_left p.property, dite_eq_left q.property, hcol] at hj
    exact hj
  have hTY_inj : Function.Injective TY := by
    intro y₁ y₂ h
    have hact : actY P Q (skew45Y y₁) = actY P Q (skew45Y y₂) := by rw [← hTY_eq y₁, ← hTY_eq y₂, h]
    have hinv := congrArg (actY P⁻¹ Q⁻¹) hact
    rw [hactY_comp, hactY_comp, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), hactY_one, hactY_one] at hinv
    funext i
    let r : Fin 4 := ⟨3 - i.val / 10, by omega⟩
    let q := pair5List ⟨9 - i.val % 10, by omega⟩
    have hi := congrFun (congrFun (congrFun hinv r) q.val.1) q.val.2
    have hrow : yRowIdx r ⟨(q.val.1, q.val.2), q.property⟩ = i := by
      apply Fin.ext; dsimp only [yRowIdx, r]
      have h5 : (pairEquiv5 q).val = 9 - i.val % 10 := by
        dsimp only [q]; rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
      change 10 * (3 - (3 - i.val / 10)) + (9 - (pairEquiv5 q).val) = i.val
      rw [h5]; have := i.isLt; omega
    simp only [skew45Y, dite_eq_left q.property, hrow] at hi
    exact hi
  let MX : Matrix (Fin 60) (Fin 60) ℂ := TX.toMatrix'
  let MY : Matrix (Fin 40) (Fin 40) ℂ := TY.toMatrix'
  have hMX_det : MX.det ≠ 0 := by
    let eX := LinearEquiv.ofBijective TX ⟨hTX_inj, LinearMap.injective_iff_surjective.mp hTX_inj⟩
    let MXinv : Matrix (Fin 60) (Fin 60) ℂ := eX.symm.toLinearMap.toMatrix'
    have hmul1 : MX * MXinv = 1 := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      simp only [MX, MXinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eX.apply_symm_apply v
    intro h0; have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  have hMY_det : MY.det ≠ 0 := by
    let eY := LinearEquiv.ofBijective TY ⟨hTY_inj, LinearMap.injective_iff_surjective.mp hTY_inj⟩
    let MYinv : Matrix (Fin 40) (Fin 40) ℂ := eY.symm.toLinearMap.toMatrix'
    have hmul1 : MY * MYinv = 1 := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
      simp only [MY, MYinv, Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix',
        Matrix.toLin'_one, LinearMap.id_apply]
      exact eY.apply_symm_apply v
    intro h0; have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  have hmat : MYᵀ * w510Matrix α' * MX = (P.det * Q.det) • w510Matrix α := by
    ext i j
    have heq := triForm510_congr P Q (mat45 α) (skew45X (Pi.single j 1)) (skew45Y (Pi.single i 1))
    change triForm510 (Pᵀ * mat45 α * Q) (actX P Q (skew45X (Pi.single j 1)))
      (actY P Q (skew45Y (Pi.single i 1))) = _ at heq
    rw [hcongr, ← hTX_eq, ← hTY_eq, triForm510_eq_w510Matrix, triForm510_eq_w510Matrix] at heq
    have h8 : (8 : ℂ) ≠ 0 := by norm_num
    have hdot : dotProduct (TY (Pi.single i 1)) (w510Matrix α' *ᵥ TX (Pi.single j 1)) =
        P.det * Q.det * dotProduct (Pi.single i 1) (w510Matrix α *ᵥ Pi.single j 1) := by
      apply mul_left_cancel₀ h8
      linear_combination heq
    have hYi : TY (Pi.single i 1) = MY *ᵥ Pi.single i 1 := (TY.toMatrix'_mulVec _).symm
    have hXj : TX (Pi.single j 1) = MX *ᵥ Pi.single j 1 := (TX.toMatrix'_mulVec _).symm
    rw [hYi, hXj] at hdot
    have hlhs : dotProduct (MY *ᵥ Pi.single i 1) (w510Matrix α' *ᵥ (MX *ᵥ Pi.single j 1)) =
        (MYᵀ * w510Matrix α' * MX) i j := by
      have h1 : dotProduct (Pi.single i (1 : ℂ)) ((MYᵀ * w510Matrix α' * MX) *ᵥ Pi.single j 1) =
          (MYᵀ * w510Matrix α' * MX) i j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Pi.single i 1) MYᵀ, Matrix.vecMul_transpose]
    have hrhs : dotProduct (Pi.single i (1 : ℂ)) (w510Matrix α *ᵥ Pi.single j 1) = w510Matrix α i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hlhs, hrhs] at hdot
    simpa [Matrix.smul_apply, smul_eq_mul] using hdot
  have hr1 : (MYᵀ * w510Matrix α' * MX).rank = (w510Matrix α').rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hMX_det),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hMY_det)]
  have hr2 : ((P.det * Q.det) • w510Matrix α).rank = (w510Matrix α).rank := by
    let D40 : Matrix (Fin 40) (Fin 40) ℂ := Matrix.diagonal (fun _ : Fin 40 => P.det * Q.det)
    have hsm : (P.det * Q.det) • w510Matrix α = D40 * w510Matrix α := by
      ext i j; simp [D40, Matrix.diagonal_mul]
    rw [hsm, Matrix.rank_mul_eq_right_of_isUnit_det]
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 40 (mul_ne_zero hP hQ))
  rw [← hr1, hmat, hr2]

private def stdMat45Alpha (r : ℕ) : Point 20 :=
  fun m => stdMat45 r ⟨m.val / 5, by omega⟩ ⟨m.val % 5, by omega⟩

private theorem mat45_stdMat45Alpha (r : ℕ) : mat45 (stdMat45Alpha r) = stdMat45 r := by
  ext i j
  simp only [mat45, stdMat45Alpha, stdMat45, Matrix.of_apply]
  have hi := i.isLt; have hj := j.isLt
  have hdiv : (5 * i.val + j.val) / 5 = i.val := by omega
  have hmod : (5 * i.val + j.val) % 5 = j.val := by omega
  simp [hdiv, hmod]

/-- Exact rank of `w510Matrix (stdMat45Alpha (r + 1))` (`18, 27, 34, 40`), matched via
factored hole/virtual wedge signs against `CCGlobalCIAndExcess.z510_all_orbits_rank`. -/
private theorem w510Matrix_std_rank (r : Fin 4) :
    (w510Matrix (stdMat45Alpha (r.val + 1))).rank = z510OrbitRankLower r := by
  let hMask2 : Fin 6 → ℕ := ![3, 5, 9, 6, 10, 12]
  let hMask3 : Fin 4 → ℕ := ![7, 11, 13, 14]
  let vMask2 : Fin 10 → ℕ := ![3, 5, 9, 17, 6, 10, 18, 12, 20, 24]
  let vMask3 : Fin 10 → ℕ := ![7, 11, 19, 13, 21, 25, 14, 22, 26, 28]
  let onePrec (pair lower : ℕ) : Bool :=
    let f := pair &&& lower
    f != 0 && f != pair
  let hWedge (k ih : Fin 4) (jh : Fin 6) : ℤ :=
    let h := hMask2 jh; let H := hMask3 ih; let bit := 1 <<< k.val
    if (h &&& H) == h && (H ^^^ h) == bit then
      if onePrec h (bit - 1) then -1 else 1
    else 0
  let vWedge (k : Fin 4) (iv jv : Fin 10) : ℤ :=
    let v := vMask2 jv; let V := vMask3 iv; let bit := 1 <<< k.val
    if (v &&& V) == v && (V ^^^ v) == bit then
      if onePrec v (bit - 1) then -1 else 1
    else 0
  let rowSignH (ih : Fin 4) : ℤ := if ih.val % 2 = 1 then -1 else 1
  let rowSignV (iv : Fin 10) : ℤ :=
    let p := pair5List ⟨9 - iv.val, by omega⟩
    if (p.val.1.val + p.val.2.val - 1) % 2 = 1 then -1 else 1
  let rowSign (i : Fin 40) : ℤ := rowSignH ⟨i.val / 10, by omega⟩ * rowSignV ⟨i.val % 10, by omega⟩
  have hcheckH : ∀ (k ih : Fin 4) (jh : Fin 6),
      invSign4 k ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 =
      rowSignH ih * hWedge k ih jh := by decide +kernel
  have hcheckV : ∀ (k : Fin 4) (iv jv : Fin 10),
      invSign5 k.castSucc (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
        (pair5List jv).val.1 (pair5List jv).val.2 =
      rowSignV iv * vWedge k iv jv := by decide +kernel
  -- For each `(ih, jh)`, at most one `k : Fin 4` has `H ^^^ h = 1 <<< k`
  have hbit_unique : ∀ (ih : Fin 4) (jh : Fin 6),
      let h := hMask2 jh; let H := hMask3 ih
      ((h &&& H) != h → ∀ k : Fin 4, hWedge k ih jh = 0) ∧
      ((h &&& H) == h → ∃ k₀ : Fin 4, (H ^^^ h) = (1 <<< k₀.val) ∧
        ∀ k : Fin 4, k ≠ k₀ → hWedge k ih jh = 0) := by decide +kernel
  have hprod_eq (i : Fin 40) (j : Fin 60) :
      (∑ k : Fin 4, if k.val ≤ r.val then
        hWedge k ⟨i.val / 10, by omega⟩ ⟨j.val / 10, by omega⟩ *
        vWedge k ⟨i.val % 10, by omega⟩ ⟨j.val % 10, by omega⟩ else 0) =
      z510WedgeMatrix (r.val + 1) i j := by
    let ih : Fin 4 := ⟨i.val / 10, by omega⟩
    let jh : Fin 6 := ⟨j.val / 10, by omega⟩
    let iv : Fin 10 := ⟨i.val % 10, by omega⟩
    let jv : Fin 10 := ⟨j.val % 10, by omega⟩
    have hm_eq : z510WedgeMatrix (r.val + 1) i j =
        let h := hMask2 jh; let v := vMask2 jv; let H := hMask3 ih; let V := vMask3 iv
        let added := H ^^^ h
        if (h &&& H) == h && (v &&& V) == v && (V ^^^ v) == added && added < (1 <<< (r.val + 1)) then
          if onePrec h (added - 1) ^^ onePrec v (added - 1) then -1 else 1
        else 0 := by
      have hh2 : ∀ t : Fin 6, (#[3, 5, 9, 6, 10, 12] : Array ℕ)[t.val]! = hMask2 t := by decide
      have hh3 : ∀ t : Fin 4, (#[7, 11, 13, 14] : Array ℕ)[t.val]! = hMask3 t := by decide
      have hv2 : ∀ t : Fin 10, (#[3, 5, 9, 17, 6, 10, 18, 12, 20, 24] : Array ℕ)[t.val]! = vMask2 t := by decide
      have hv3 : ∀ t : Fin 10, (#[7, 11, 19, 13, 21, 25, 14, 22, 26, 28] : Array ℕ)[t.val]! = vMask3 t := by decide
      change (let h := (#[3, 5, 9, 6, 10, 12] : Array ℕ)[jh.val]!;
              let v := (#[3, 5, 9, 17, 6, 10, 18, 12, 20, 24] : Array ℕ)[jv.val]!;
              let H := (#[7, 11, 13, 14] : Array ℕ)[ih.val]!;
              let V := (#[7, 11, 19, 13, 21, 25, 14, 22, 26, 28] : Array ℕ)[iv.val]!;
              let added := H ^^^ h;
              if (h &&& H) == h && (v &&& V) == v && (V ^^^ v) == added && added < (1 <<< (r.val + 1)) then
                if onePrec h (added - 1) ^^ onePrec v (added - 1) then -1 else 1
              else 0) = _
      rw [hh2 jh, hv2 jv, hh3 ih, hv3 iv]
    rw [hm_eq]
    by_cases hsub : ((hMask2 jh &&& hMask3 ih) == hMask2 jh) = true
    · obtain ⟨k₀, hbit, hzero⟩ := (hbit_unique ih jh).2 hsub
      rw [Finset.sum_eq_single k₀]
      · have hlt_iff : ∀ (a b : Fin 4), ((1 <<< a.val) < (1 <<< (b.val + 1))) ↔ a.val ≤ b.val := by
          decide +kernel
        dsimp only [hWedge, vWedge]
        rw [hbit, hsub]
        by_cases hkr : k₀.val ≤ r.val
        · have hlt : (1 <<< k₀.val) < (1 <<< (r.val + 1)) := (hlt_iff k₀ r).mpr hkr
          simp only [hkr, ite_true, beq_self_eq_true, Bool.true_and, decide_eq_true hlt, Bool.and_true]
          by_cases hv : ((vMask2 jv &&& vMask3 iv) == vMask2 jv && (vMask3 iv ^^^ vMask2 jv) == (1 <<< k₀.val)) = true
          · rw [hv]
            simp only [ite_true]
            cases onePrec (hMask2 jh) ((1 <<< k₀.val) - 1) <;>
              cases onePrec (vMask2 jv) ((1 <<< k₀.val) - 1) <;> rfl
          · simp only [Bool.not_eq_true] at hv
            rw [hv]; simp
        · have hnlt : ¬ ((1 <<< k₀.val) < (1 <<< (r.val + 1))) := fun h => hkr ((hlt_iff k₀ r).mp h)
          simp [hkr, hnlt]
      · intro k _ hk; rw [hzero k hk, zero_mul, ite_self]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hne : ((hMask2 jh &&& hMask3 ih) != hMask2 jh) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq; exact hsub (beq_iff_eq.mpr heq)
      have hz := (hbit_unique ih jh).1 hne
      simp only [Bool.not_eq_true] at hsub
      simp only [hsub, Bool.false_and, Bool.false_eq_true, ite_false]
      apply Finset.sum_eq_zero; intro k _
      rw [hz k, zero_mul, ite_self]
  let M_Q : Matrix (Fin 40) (Fin 60) ℚ := (z510OrbitMatrix r).map (Int.cast : ℤ → ℚ)
  let D_sign : Matrix (Fin 40) (Fin 40) ℂ := Matrix.diagonal (fun i => (rowSign i : ℂ))
  have hD_det : D_sign.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    dsimp only [rowSign, rowSignH, rowSignV]
    split_ifs <;> norm_num
  have hmat_eq : w510Matrix (stdMat45Alpha (r.val + 1)) = D_sign * (M_Q.map (Rat.cast : ℚ → ℂ)) := by
    ext i j
    have horb : z510OrbitMatrix r = z510WedgeMatrix (r.val + 1) := by fin_cases r <;> rfl
    simp only [w510Matrix, Matrix.of_apply, D_sign, Matrix.diagonal_mul, M_Q, horb,
      Matrix.map_apply, Rat.cast_intCast]
    have hstd_entry (h0 : Fin 4) (v0 : Fin 5) :
        stdMat45Alpha (r.val + 1) ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ =
        if h0.val = v0.val ∧ h0.val ≤ r.val then 1 else 0 := by
      simp only [stdMat45Alpha, stdMat45, Matrix.of_apply]
      have hdiv : (5 * h0.val + v0.val) / 5 = h0.val := by have := v0.isLt; omega
      have hmod : (5 * h0.val + v0.val) % 5 = v0.val := by have := v0.isLt; omega
      simp only [hdiv, hmod]
      by_cases h : h0.val = v0.val ∧ h0.val ≤ r.val
      · have h' : h0.val = v0.val ∧ h0.val < r.val + 1 := ⟨h.1, by omega⟩
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ (h0.val = v0.val ∧ h0.val < r.val + 1) := by omega
        rw [ite_eq_right (fun x => (h' x).elim), ite_eq_right (fun x => (h x).elim)]
    simp_rw [hstd_entry]
    have hcollapse : (∑ h0 : Fin 4, ∑ v0 : Fin 5,
        (if h0.val = v0.val ∧ h0.val ≤ r.val then (1 : ℂ) else 0) *
        (invSign4 h0 ⟨3 - i.val / 10, by omega⟩
          (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
        (invSign5 v0
          (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
          (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)) =
        ∑ k : Fin 4, if k.val ≤ r.val then
          (invSign4 k ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 k.castSucc
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ) else 0 := by
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_eq_single k.castSucc]
      · simp only [Fin.val_castSucc, true_and]; split_ifs <;> simp
      · intro v0 _ hv0
        have hne : k.val ≠ v0.val := fun h => hv0 (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcollapse, ← hprod_eq i j]
    simp only [rowSign, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [hcheckH k ⟨i.val / 10, by omega⟩ ⟨j.val / 10, by omega⟩,
        hcheckV k ⟨i.val % 10, by omega⟩ ⟨j.val % 10, by omega⟩]
    split_ifs
    · simp only [Int.cast_mul]; ring
    · simp
  rw [hmat_eq, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hD_det),
    matrix_rank_map_ratCast M_Q]
  exact z510_all_orbits_rank r

/-- Formal complete-intersection Krull dimension equality for `Z(5,10)`:
`krullDim 100 (ccdZeroLocus 5 5) = 75`. -/
theorem z510_complete_intersection_krullDim :
    krullDim 100 (ccdZeroLocus 5 5) = 75 := by
  classical
  apply le_antisymm
  · -- Coordinate equivalence `Point 100 ≃ₗ[ℂ] Point (60 + 40)` splitting `(x : Point 60, y : Point 40)`
    let xEmb55 (j : Fin 60) : DoubleExc 5 5 :=
      let p := pair4List ⟨j.val / 10, by omega⟩
      let q := pair5List ⟨j.val % 10, by omega⟩
      (⟨(p.val.1.castSucc, p.val.2.castSucc), p.property⟩, q)
    let yEmb55 (i : Fin 40) : DoubleExc 5 5 :=
      let r : Fin 4 := ⟨3 - i.val / 10, by omega⟩
      let q := pair5List ⟨9 - i.val % 10, by omega⟩
      (⟨(r.castSucc, ⟨4, by decide⟩), r.isLt⟩, q)
    let splitIdx : Fin (60 + 40) ≃ DoubleExc 5 5 :=
      { toFun := fun k =>
          if h : k.val < 60 then xEmb55 ⟨k.val, h⟩
          else yEmb55 ⟨k.val - 60, by omega⟩
        invFun := fun e =>
          if h : e.1.val.2.val < 4 then
            let p : Pair 4 := ⟨(⟨e.1.val.1.val, lt_trans e.1.property h⟩, ⟨e.1.val.2.val, h⟩), e.1.property⟩
            ⟨(xColIdx p e.2).val, by have := (xColIdx p e.2).isLt; omega⟩
          else
            let r : Fin 4 := ⟨e.1.val.1.val, lt_of_lt_of_le e.1.property (Nat.le_of_lt_succ e.1.val.2.isLt)⟩
            ⟨60 + (yRowIdx r e.2).val, by have := (yRowIdx r e.2).isLt; omega⟩
        left_inv := fun k => by
          by_cases hk : k.val < 60
          · simp only [dite_eq_left hk]
            have hlt4 : (xEmb55 ⟨k.val, hk⟩).1.val.2.val < 4 :=
              (pair4List ⟨k.val / 10, by omega⟩).val.2.isLt
            simp only [dite_eq_left hlt4]
            apply Fin.ext
            dsimp only [xColIdx, xEmb55]
            simp only [Fin.val_castSucc]
            have hp : (⟨(⟨(pair4List ⟨k.val / 10, by omega⟩).val.1.val, _⟩,
                ⟨(pair4List ⟨k.val / 10, by omega⟩).val.2.val, _⟩), _⟩ : Pair 4) =
                pair4List ⟨k.val / 10, by omega⟩ := rfl
            have h4 : (pairEquiv4 (pair4List ⟨k.val / 10, by omega⟩)).val = k.val / 10 := by
              rw [← pairEquiv4_symm_eq, Equiv.apply_symm_apply]
            have h5 : (pairEquiv5 (pair5List ⟨k.val % 10, by omega⟩)).val = k.val % 10 := by
              rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
            rw [hp, h4, h5]; omega
          · simp only [dite_eq_right hk]
            have hge4 : ¬ (yEmb55 ⟨k.val - 60, by omega⟩).1.val.2.val < 4 := by
              dsimp only [yEmb55]; omega
            simp only [dite_eq_right hge4]
            apply Fin.ext
            dsimp only [yRowIdx, yEmb55]
            simp only [Fin.val_castSucc]
            have h5 : (pairEquiv5 (pair5List ⟨9 - (k.val - 60) % 10, by omega⟩)).val =
                9 - (k.val - 60) % 10 := by
              rw [← pairEquiv5_symm_eq, Equiv.apply_symm_apply]
            rw [h5]; have := k.isLt; omega
        right_inv := fun e => by
          by_cases h : e.1.val.2.val < 4
          · simp only [dite_eq_left h]
            let p : Pair 4 := ⟨(⟨e.1.val.1.val, lt_trans e.1.property h⟩, ⟨e.1.val.2.val, h⟩), e.1.property⟩
            have hlt60 : (xColIdx p e.2).val < 60 := (xColIdx p e.2).isLt
            change (if h' : (xColIdx p e.2).val < 60 then xEmb55 ⟨(xColIdx p e.2).val, h'⟩
              else yEmb55 ⟨(xColIdx p e.2).val - 60, by omega⟩) = e
            rw [dite_eq_left hlt60]
            have hp := (pairEquiv4 p).isLt; have hq := (pairEquiv5 e.2).isLt
            have hdiv : (⟨(xColIdx p e.2).val / 10, by omega⟩ : Fin 6) = pairEquiv4 p :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            have hmod : (⟨(xColIdx p e.2).val % 10, by omega⟩ : Fin 10) = pairEquiv5 e.2 :=
              Fin.ext (by dsimp only [xColIdx]; omega)
            refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
            · dsimp only [xEmb55]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]; rfl
            · dsimp only [xEmb55]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]; rfl
            · dsimp only [xEmb55]; rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
          · simp only [dite_eq_right h]
            let r : Fin 4 := ⟨e.1.val.1.val, lt_of_lt_of_le e.1.property (Nat.le_of_lt_succ e.1.val.2.isLt)⟩
            have hge60 : ¬ 60 + (yRowIdx r e.2).val < 60 := by omega
            change (if h' : 60 + (yRowIdx r e.2).val < 60 then xEmb55 ⟨60 + (yRowIdx r e.2).val, h'⟩
              else yEmb55 ⟨60 + (yRowIdx r e.2).val - 60, by have := (yRowIdx r e.2).isLt; omega⟩) = e
            rw [dite_eq_right hge60]
            have hr := r.isLt; have hq := (pairEquiv5 e.2).isLt
            have hmod : (⟨9 - (60 + (yRowIdx r e.2).val - 60) % 10, by omega⟩ : Fin 10) = pairEquiv5 e.2 :=
              Fin.ext (by dsimp only [yRowIdx]; omega)
            refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
            · dsimp only [yEmb55]; apply Fin.ext; simp only [Fin.val_castSucc]; dsimp only [yRowIdx, r] at hr ⊢; omega
            · dsimp only [yEmb55]; apply Fin.ext; change 4 = e.1.val.2.val; have := e.1.val.2.isLt; omega
            · dsimp only [yEmb55]; rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply] }
    let coordEquiv : Point (Nat.choose 5 2 * Nat.choose 5 2) ≃ₗ[ℂ] Point (60 + 40) :=
      { toFun := fun z k => z (excIndexEquiv 5 5 (splitIdx k))
        invFun := fun w j => w (splitIdx.symm ((excIndexEquiv 5 5).symm j))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun z => by funext j; simp
        right_inv := fun w => by funext k; simp }
    -- Bilinear matrix `M510 (x : Point 60) : Matrix (Fin 20) (Fin 40) ℂ`
    let M510 (x : Point 60) : Matrix (Fin 20) (Fin 40) ℂ :=
      Matrix.of fun m i =>
        ∑ j : Fin 60, x j *
          (invSign4 ⟨m.val / 5, by omega⟩ ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1
            (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
          (invSign5 ⟨m.val % 5, by omega⟩
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1
            (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)
    -- Show `coordEquiv '' ccdZeroLocus 5 5 ⊆ linearFiber (ccdZeroLocus 4 5) M510`
    have hsub_fib : coordEquiv '' ccdZeroLocus 5 5 ⊆
        linearFiber (ccdZeroLocus 4 5 : Set (Point 60)) M510 := by
      rintro w ⟨z, hz, rfl⟩
      let x : Point 60 := fun j => coordEquiv z (Fin.castAdd 40 j)
      let y : Point 40 := fun i => coordEquiv z (Fin.natAdd 60 i)
      have happ : Fin.append x y = coordEquiv z := by
        funext k; cases k using Fin.addCases with
        | left j => rw [Fin.append_left]
        | right i => rw [Fin.append_right]
      -- Base `x ∈ ccdZeroLocus 4 5`
      have hx_base : (x : Point (Nat.choose 4 2 * Nat.choose 5 2)) ∈ ccdZeroLocus 4 5 := by
        let x45 : Point (Nat.choose 4 2 * Nat.choose 5 2) := x
        change x45 ∈ ccdZeroLocus 4 5
        rw [mem_ccdZeroLocus_iff] at hz ⊢
        rintro ⟨hq, vq⟩
        have hq_eq : hq = orderedQuad idEmb4 := by
          apply Subtype.ext
          exact (Finset.eq_univ_of_card hq.val hq.property).trans
            (Finset.eq_univ_of_card _ (orderedQuad idEmb4).property).symm
        let V : Fin 4 ↪o Fin 5 := vq.val.orderEmbOfFin vq.property
        have hvq_eq : vq = orderedQuad V := by
          apply Subtype.ext
          simp [orderedQuad, V]
        rw [hq_eq, hvq_eq]
        let baseH : Fin 4 ↪o Fin 5 := Fin.castLEOrderEmb (by decide)
        have hbase_eval : MvPolynomial.eval z (ccdPoly 5 5 (orderedQuad baseH, orderedQuad V)) = 0 := by
          rw [ccdPoly, eval_rename]; exact hz (orderedQuad baseH, orderedQuad V)
        rw [← eval_rename (excIndexEquiv 4 5),
          show MvPolynomial.rename (excIndexEquiv 4 5) (ccdQuad ℂ 4 5 (orderedQuad idEmb4, orderedQuad V)) =
            ccdPoly 4 5 (orderedQuad idEmb4, orderedQuad V) from rfl,
          ccdPoly_eq_sum_terms]
        rw [ccdPoly_eq_sum_terms] at hbase_eval
        rw [← hbase_eval, map_sum, map_sum]
        apply Finset.sum_congr rfl; intro t _
        have hqf (e : DoubleExc 4 5) :
            x45 (excIndexEquiv 4 5 e) =
              z (excIndexEquiv 5 5 (⟨(e.1.val.1.castSucc, e.1.val.2.castSucc), e.1.property⟩, e.2)) := by
          let j : Fin 60 := ⟨(excIndexEquiv 4 5 e).val, (excIndexEquiv 4 5 e).isLt⟩
          have hsp : splitIdx (Fin.castAdd 40 j) =
              (⟨(e.1.val.1.castSucc, e.1.val.2.castSucc), e.1.property⟩, e.2) := by
            have hlt60 : (Fin.castAdd 40 j).val < 60 := j.isLt
            simp only [splitIdx, Equiv.coe_fn_mk, dite_eq_left hlt60, xEmb55]
            have hval : j.val = pairOrdinal 4 e.1 * 10 + pairOrdinal 5 e.2 := by
              dsimp only [j]; rw [excIndexEquiv_val, excIndex_eq]; rfl
            have h1 : pairOrdinal 4 e.1 < 6 := pairOrdinal_lt 4 e.1
            have h2 : pairOrdinal 5 e.2 < 10 := pairOrdinal_lt 5 e.2
            have hdiv : (⟨j.val / 10, by omega⟩ : Fin 6) = pairEquiv4 e.1 :=
              Fin.ext (by dsimp only; rw [pairEquiv4_val]; omega)
            have hmod : (⟨j.val % 10, by omega⟩ : Fin 10) = pairEquiv5 e.2 :=
              Fin.ext (by dsimp only; rw [pairEquiv5_val]; omega)
            refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
            · simp only [Fin.val_castAdd]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
            · simp only [Fin.val_castAdd]; rw [hdiv, ← pairEquiv4_symm_eq, Equiv.symm_apply_apply]
            · simp only [Fin.val_castAdd]; rw [hmod, ← pairEquiv5_symm_eq, Equiv.symm_apply_apply]
          change coordEquiv z (Fin.castAdd 40 j) = z (excIndexEquiv 5 5 _)
          simp only [coordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hsp]
        have hpair :
            (quadFactors baseH V t.1 t.2.1 t.2.2).1 =
              (⟨((quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.1.val.1.castSucc,
                 (quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.1.val.2.castSucc),
                (quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.1.property⟩,
               (quadFactors idEmb4 V t.1 t.2.1 t.2.2).1.2) ∧
            (quadFactors baseH V t.1 t.2.1 t.2.2).2 =
              (⟨((quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.1.val.1.castSucc,
                 (quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.1.val.2.castSucc),
                (quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.1.property⟩,
               (quadFactors idEmb4 V t.1 t.2.1 t.2.2).2.2) := by
          rcases t with ⟨a, b, c⟩
          cases c <;> constructor <;> rfl
        dsimp only [ccdPolyTerm]
        split_ifs
        · simp only [map_neg, map_mul, eval_X, hpair.1, hpair.2, hqf]
        · simp only [map_mul, eval_X, hpair.1, hpair.2, hqf]
      refine ⟨x, hx_base, y, ?_, happ⟩
      -- Mixed quadrics `M510 x *ᵥ y = 0`
      funext m
      let h0 : Fin 4 := ⟨m.val / 5, by omega⟩
      let v0 : Fin 5 := ⟨m.val % 5, by omega⟩
      let hEmb : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb h0.castSucc
      let vEmb : Fin 4 ↪o Fin 5 := Fin.succAboveOrderEmb v0
      have hquad0 : MvPolynomial.eval (z ∘ excIndexEquiv 5 5)
          (ccdQuad ℂ 5 5 (orderedQuad hEmb, orderedQuad vEmb)) = 0 :=
        (mem_ccdZeroLocus_iff z).mp hz (orderedQuad hEmb, orderedQuad vEmb)
      -- Show `(M510 x *ᵥ y) m = (-1)^(h0 + v0) * eval (z ∘ excIndexEquiv 5 5) (ccdQuad ℂ 5 5 (orderedQuad hEmb, orderedQuad vEmb))`
      have hmatch : (M510 x *ᵥ y) m =
          (if (h0.val + v0.val) % 2 = 1 then (-1 : ℂ) else 1) *
            MvPolynomial.eval (z ∘ excIndexEquiv 5 5)
              (ccdQuad ℂ 5 5 (orderedQuad hEmb, orderedQuad vEmb)) := by
        rw [← eval_rename (excIndexEquiv 5 5),
          show MvPolynomial.rename (excIndexEquiv 5 5) (ccdQuad ℂ 5 5 (orderedQuad hEmb, orderedQuad vEmb)) =
            ccdPoly 5 5 (orderedQuad hEmb, orderedQuad vEmb) from rfl,
          ccdPoly_eq_sum_terms]
        -- Helper: for each `(a, b, c)`, evaluate `ccdPolyTerm hEmb vEmb (a, b, c)` at `z` in terms of `x` and `y`
        let firstPair : Fin 3 → Pair 4 :=
          ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩]
        let secondPair : Fin 3 → Pair 4 :=
          ![⟨(2, 3), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 2), by decide⟩]
        let embedPair {n : ℕ} (f : Fin 4 ↪o Fin n) (p : Pair 4) : Pair n :=
          ⟨(f p.val.1, f p.val.2), f.strictMono p.property⟩
        let holePair (h0 : Fin 4) (a : Fin 3) : Fin 4 × Fin 6 :=
          let H := Fin.succAboveOrderEmb h0.castSucc
          let p1 := embedPair H (firstPair a)
          let p2 := embedPair H (secondPair a)
          if h : p1.val.2.val < 4 then
            let p1' : Pair 4 := ⟨(⟨p1.val.1.val, lt_trans p1.property h⟩, ⟨p1.val.2.val, h⟩), p1.property⟩
            (⟨p2.val.1.val, lt_of_lt_of_le p2.property (Nat.le_of_lt_succ p2.val.2.isLt)⟩,
             ⟨pairOrdinal 4 p1', pairOrdinal_lt 4 p1'⟩)
          else
            have hp2lt : p2.val.2.val < 4 := by
              have hlt : ∀ (h0 : Fin 4) (a : Fin 3),
                let H := Fin.succAboveOrderEmb h0.castSucc
                (embedPair H (firstPair a)).val.2.val < 4 ∨ (embedPair H (secondPair a)).val.2.val < 4 := by
                decide +kernel
              exact (hlt h0 a).resolve_left h
            let p2' : Pair 4 := ⟨(⟨p2.val.1.val, lt_trans p2.property hp2lt⟩, ⟨p2.val.2.val, hp2lt⟩), p2.property⟩
            (⟨p1.val.1.val, lt_of_lt_of_le p1.property (Nat.le_of_lt_succ p1.val.2.isLt)⟩,
             ⟨pairOrdinal 4 p2', pairOrdinal_lt 4 p2'⟩)
        let virtPairSw (v0 : Fin 5) (sw : Bool) (b : Fin 3) (c : Bool) : Fin 10 × Fin 10 :=
          let V := Fin.succAboveOrderEmb v0
          let p1 := embedPair V (if c then secondPair b else firstPair b)
          let p2 := embedPair V (if c then firstPair b else secondPair b)
          if sw then
            (⟨pairOrdinal 5 p2, pairOrdinal_lt 5 p2⟩,
             ⟨pairOrdinal 5 p1, pairOrdinal_lt 5 p1⟩)
          else
            (⟨pairOrdinal 5 p1, pairOrdinal_lt 5 p1⟩,
             ⟨pairOrdinal 5 p2, pairOrdinal_lt 5 p2⟩)
        let holeSw (h0 : Fin 4) (a : Fin 3) : Bool :=
          decide ((embedPair (Fin.succAboveOrderEmb h0.castSucc) (firstPair a)).val.2.val < 4)
        let virtPair (v0 : Fin 5) (h0 : Fin 4) (a b : Fin 3) (c : Bool) : Fin 10 × Fin 10 :=
          virtPairSw v0 (holeSw h0 a) b c
        have hterm_eval (a b : Fin 3) (c : Bool) :
            let hp := holePair h0 a
            let vp := virtPair v0 h0 a b c
            let i : Fin 40 := ⟨10 * (3 - hp.1.val) + (9 - vp.1.val), by have := hp.1.isLt; have := vp.1.isLt; omega⟩
            let j : Fin 60 := ⟨10 * hp.2.val + vp.2.val, by have := hp.2.isLt; have := vp.2.isLt; omega⟩
            MvPolynomial.eval z (ccdPolyTerm hEmb vEmb (a, b, c)) =
              (if (decide (a = 1) ^^ decide (b = 1)) = true then (-1 : ℂ) else 1) * x j * y i := by
          dsimp only [ccdPolyTerm]
          have hfactors :
              let hp := holePair h0 a
              let vp := virtPair v0 h0 a b c
              let i : Fin 40 := ⟨10 * (3 - hp.1.val) + (9 - vp.1.val), by have := hp.1.isLt; have := vp.1.isLt; omega⟩
              let j : Fin 60 := ⟨10 * hp.2.val + vp.2.val, by have := hp.2.isLt; have := vp.2.isLt; omega⟩
              ((quadFactors hEmb vEmb a b c).1 = xEmb55 j ∧ (quadFactors hEmb vEmb a b c).2 = yEmb55 i) ∨
              ((quadFactors hEmb vEmb a b c).1 = yEmb55 i ∧ (quadFactors hEmb vEmb a b c).2 = xEmb55 j) := by
            have hall : ∀ (h0 : Fin 4) (v0 : Fin 5) (a b : Fin 3) (c : Bool),
                let H := Fin.succAboveOrderEmb h0.castSucc
                let V := Fin.succAboveOrderEmb v0
                let hp := holePair h0 a
                let vp := virtPair v0 h0 a b c
                let i : Fin 40 := ⟨10 * (3 - hp.1.val) + (9 - vp.1.val), by have := hp.1.isLt; have := vp.1.isLt; omega⟩
                let j : Fin 60 := ⟨10 * hp.2.val + vp.2.val, by have := hp.2.isLt; have := vp.2.isLt; omega⟩
                ((quadFactors H V a b c).1 = xEmb55 j ∧ (quadFactors H V a b c).2 = yEmb55 i) ∨
                ((quadFactors H V a b c).1 = yEmb55 i ∧ (quadFactors H V a b c).2 = xEmb55 j) := by
              decide +kernel
            exact hall h0 v0 a b c
          have hxz (j : Fin 60) : z (excIndexEquiv 5 5 (xEmb55 j)) = x j := by
            have hsp : splitIdx (Fin.castAdd 40 j) = xEmb55 j := by
              have hlt : (Fin.castAdd 40 j).val < 60 := j.isLt
              simp only [splitIdx, Equiv.coe_fn_mk, dite_eq_left hlt]; rfl
            change z (excIndexEquiv 5 5 (xEmb55 j)) = z (excIndexEquiv 5 5 (splitIdx (Fin.castAdd 40 j)))
            rw [hsp]
          have hyz (i : Fin 40) : z (excIndexEquiv 5 5 (yEmb55 i)) = y i := by
            have hsp : splitIdx (Fin.natAdd 60 i) = yEmb55 i := by
              have hge : ¬ (Fin.natAdd 60 i).val < 60 := by simp [Fin.natAdd]
              simp only [splitIdx, Equiv.coe_fn_mk, dite_eq_right hge]
              congr 1; exact Fin.ext (by dsimp only [Fin.natAdd]; omega)
            change z (excIndexEquiv 5 5 (yEmb55 i)) = z (excIndexEquiv 5 5 (splitIdx (Fin.natAdd 60 i)))
            rw [hsp]
          rcases hfactors with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · split_ifs <;> simp only [map_neg, map_mul, eval_X, h1, h2, hxz, hyz] <;> ring
          · split_ifs <;> simp only [map_neg, map_mul, eval_X, h1, h2, hxz, hyz] <;> ring
        -- Factor the `M510 x *ᵥ y` sum over `(i, j)` into hole `(ih, jh)` × virtual `(iv, jv)`!
        let fHole (h0 : Fin 4) (a : Fin 3) : Fin 4 × Fin 6 :=
          let hp := holePair h0 a
          (⟨3 - hp.1.val, by omega⟩, hp.2)
        have hfHole_inj : ∀ (h0 : Fin 4) (a₁ a₂ : Fin 3), fHole h0 a₁ = fHole h0 a₂ → a₁ = a₂ := by
          decide +kernel
        have hfHole_val : ∀ (h0 : Fin 4) (a : Fin 3),
            let p := fHole h0 a
            invSign4 h0 ⟨3 - p.1.val, by omega⟩ (pair4List p.2).val.1 (pair4List p.2).val.2 =
            (if h0.val % 2 = 1 then -1 else 1) * (if a = 1 then -1 else 1) := by decide +kernel
        have hfHole_supp : ∀ (h0 ih : Fin 4) (jh : Fin 6),
            invSign4 h0 ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 ≠ 0 →
            ∃ a : Fin 3, fHole h0 a = (ih, jh) := by decide +kernel
        let fVirtSw (v0 : Fin 5) (sw : Bool) (b : Fin 3) (c : Bool) : Fin 10 × Fin 10 :=
          let vp := virtPairSw v0 sw b c
          (⟨9 - vp.1.val, by omega⟩, vp.2)
        have hfVirt_inj : ∀ (v0 : Fin 5) (sw : Bool) (b₁ b₂ : Fin 3) (c₁ c₂ : Bool),
            fVirtSw v0 sw b₁ c₁ = fVirtSw v0 sw b₂ c₂ → b₁ = b₂ ∧ c₁ = c₂ := by decide +kernel
        have hfVirt_val : ∀ (v0 : Fin 5) (sw : Bool) (b : Fin 3) (c : Bool),
            let q := fVirtSw v0 sw b c
            invSign5 v0 (pair5List ⟨9 - q.1.val, by omega⟩).val.1 (pair5List ⟨9 - q.1.val, by omega⟩).val.2
              (pair5List q.2).val.1 (pair5List q.2).val.2 =
            (if v0.val % 2 = 1 then -1 else 1) * (if b = 1 then -1 else 1) := by decide +kernel
        have hfVirt_supp : ∀ (v0 : Fin 5) (sw : Bool) (iv jv : Fin 10),
            invSign5 v0 (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
              (pair5List jv).val.1 (pair5List jv).val.2 ≠ 0 →
            ∃ b : Fin 3, ∃ c : Bool, fVirtSw v0 sw b c = (iv, jv) := by decide +kernel
        -- Rewrite LHS `(M510 x *ᵥ y) m` as sum over `ih, jh, iv, jv`
        let e40 : Fin 4 × Fin 10 ≃ Fin 40 :=
          { toFun := fun ⟨ih, iv⟩ => ⟨10 * ih.val + iv.val, by have := ih.isLt; have := iv.isLt; omega⟩
            invFun := fun i => (⟨i.val / 10, by omega⟩, ⟨i.val % 10, by omega⟩)
            left_inv := fun ⟨ih, iv⟩ => Prod.ext (Fin.ext (by dsimp only; have := iv.isLt; omega))
              (Fin.ext (by dsimp only; have := iv.isLt; omega))
            right_inv := fun i => Fin.ext (by dsimp only; omega) }
        let e60 : Fin 6 × Fin 10 ≃ Fin 60 :=
          { toFun := fun ⟨jh, jv⟩ => ⟨10 * jh.val + jv.val, by have := jh.isLt; have := jv.isLt; omega⟩
            invFun := fun j => (⟨j.val / 10, by omega⟩, ⟨j.val % 10, by omega⟩)
            left_inv := fun ⟨jh, jv⟩ => Prod.ext (Fin.ext (by dsimp only; have := jv.isLt; omega))
              (Fin.ext (by dsimp only; have := jv.isLt; omega))
            right_inv := fun j => Fin.ext (by dsimp only; omega) }
        have hlhs_exp : (M510 x *ᵥ y) m =
            ∑ ih : Fin 4, ∑ jh : Fin 6,
              (invSign4 h0 ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 : ℂ) *
              (∑ iv : Fin 10, ∑ jv : Fin 10,
                (invSign5 v0 (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
                  (pair5List jv).val.1 (pair5List jv).val.2 : ℂ) *
                x (e60 (jh, jv)) * y (e40 (ih, iv))) := by
          simp only [Matrix.mulVec, dotProduct, M510, Matrix.of_apply, Finset.sum_mul]
          rw [← e40.sum_comp, Fintype.sum_prod_type]
          simp_rw [← e60.sum_comp, Fintype.sum_prod_type]
          have h40_div (ih : Fin 4) (iv : Fin 10) : (⟨(e40 (ih, iv)).val / 10, by omega⟩ : Fin 4) = ih :=
            Fin.ext (by dsimp only [e40, Equiv.coe_fn_mk]; have := iv.isLt; omega)
          have h40_mod (ih : Fin 4) (iv : Fin 10) : (⟨(e40 (ih, iv)).val % 10, by omega⟩ : Fin 10) = iv :=
            Fin.ext (by dsimp only [e40, Equiv.coe_fn_mk]; have := iv.isLt; omega)
          have h60_div (jh : Fin 6) (jv : Fin 10) : (⟨(e60 (jh, jv)).val / 10, by omega⟩ : Fin 6) = jh :=
            Fin.ext (by dsimp only [e60, Equiv.coe_fn_mk]; have := jv.isLt; omega)
          have h60_mod (jh : Fin 6) (jv : Fin 10) : (⟨(e60 (jh, jv)).val % 10, by omega⟩ : Fin 10) = jv :=
            Fin.ext (by dsimp only [e60, Equiv.coe_fn_mk]; have := jv.isLt; omega)
          apply Finset.sum_congr rfl; intro ih _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro jh _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro iv _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro jv _
          have hd40 : (e40 (ih, iv)).val / 10 = ih.val := congrArg Fin.val (h40_div ih iv)
          have hm40 : (e40 (ih, iv)).val % 10 = iv.val := congrArg Fin.val (h40_mod ih iv)
          have hd60 : (e60 (jh, jv)).val / 10 = jh.val := congrArg Fin.val (h60_div jh jv)
          have hm60 : (e60 (jh, jv)).val % 10 = jv.val := congrArg Fin.val (h60_mod jh jv)
          simp only [hd40, hm40, hd60, hm60]
          ring
        rw [hlhs_exp, map_sum, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        -- Collapse the outer `Fin 4 × Fin 6` sum to the 3 terms `a : Fin 3`
        rw [← Fintype.sum_prod_type']
        let S3 : Finset (Fin 4 × Fin 6) := Finset.univ.image (fHole h0)
        rw [← Finset.sum_subset (Finset.subset_univ S3)]
        · rw [Finset.sum_image (fun a₁ _ a₂ _ h => hfHole_inj h0 a₁ a₂ h), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          -- Collapse the inner `Fin 10 × Fin 10` sum to the 6 terms `(b, c) : Fin 3 × Bool`
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          let S6 : Finset (Fin 10 × Fin 10) := Finset.univ.image (fun bc : Fin 3 × Bool => fVirtSw v0 (holeSw h0 a) bc.1 bc.2)
          rw [← Finset.sum_subset (Finset.subset_univ S6)]
          · rw [Finset.sum_image (by
              rintro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ h
              have ⟨hb, hc⟩ := hfVirt_inj v0 (holeSw h0 a) b₁ b₂ c₁ c₂ h
              exact Prod.ext hb hc)]
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; rintro ⟨b, c⟩ _
            have hvH := congrArg (Int.cast : ℤ → ℂ) (hfHole_val h0 a)
            have hvV := congrArg (Int.cast : ℤ → ℂ) (hfVirt_val v0 (holeSw h0 a) b c)
            simp only [Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg, Int.cast_one] at hvH hvV
            have hte := hterm_eval a b c
            dsimp only at hte
            rw [hvH, hvV, hte]
            have h60_eq : e60 ((fHole h0 a).2, (fVirtSw v0 (holeSw h0 a) b c).2) =
                ⟨10 * (holePair h0 a).2.val + (virtPair v0 h0 a b c).2.val,
                  by have := (holePair h0 a).2.isLt; have := (virtPair v0 h0 a b c).2.isLt; omega⟩ := rfl
            have h40_eq : e40 ((fHole h0 a).1, (fVirtSw v0 (holeSw h0 a) b c).1) =
                ⟨10 * (3 - (holePair h0 a).1.val) + (9 - (virtPair v0 h0 a b c).1.val),
                  by have := (holePair h0 a).1.isLt; have := (virtPair v0 h0 a b c).1.isLt; omega⟩ := rfl
            rw [h60_eq, h40_eq]
            have hsgn_eq :
                ((if h0.val % 2 = 1 then (-1 : ℂ) else 1) * (if a = 1 then -1 else 1)) *
                ((if v0.val % 2 = 1 then (-1 : ℂ) else 1) * (if b = 1 then -1 else 1)) =
                (if (h0.val + v0.val) % 2 = 1 then (-1 : ℂ) else 1) *
                (if (decide (a = 1) ^^ decide (b = 1)) = true then (-1 : ℂ) else 1) := by
              have hmod : (h0.val + v0.val) % 2 = 1 ↔ ¬ (h0.val % 2 = 1 ↔ v0.val % 2 = 1) := by omega
              by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
                by_cases hh : h0.val % 2 = 1 <;> by_cases hv : v0.val % 2 = 1 <;>
                simp [hmod, ha, hb, hh, hv]
            linear_combination hsgn_eq * (x ⟨10 * (holePair h0 a).2.val + (virtPair v0 h0 a b c).2.val, _⟩ *
              y ⟨10 * (3 - (holePair h0 a).1.val) + (9 - (virtPair v0 h0 a b c).1.val), _⟩)
          · rintro ⟨iv, jv⟩ _ hnot
            have hz : invSign5 v0 (pair5List ⟨9 - iv.val, by omega⟩).val.1 (pair5List ⟨9 - iv.val, by omega⟩).val.2
                (pair5List jv).val.1 (pair5List jv).val.2 = 0 := by
              by_contra hne
              obtain ⟨b, c, hbc⟩ := hfVirt_supp v0 (holeSw h0 a) iv jv hne
              exact hnot (Finset.mem_image.mpr ⟨(b, c), Finset.mem_univ _, hbc⟩)
            rw [hz, Int.cast_zero, zero_mul, zero_mul]
        · rintro ⟨ih, jh⟩ _ hnot
          have hz : invSign4 h0 ⟨3 - ih.val, by omega⟩ (pair4List jh).val.1 (pair4List jh).val.2 = 0 := by
            by_contra hne
            obtain ⟨a, ha⟩ := hfHole_supp h0 ih jh hne
            exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          rw [hz, Int.cast_zero, zero_mul]
      rw [hmatch, hquad0, mul_zero]; rfl
    -- Build the incidence cone `I_cone ⊆ Point (60 + 20)` and bound its dimension `≤ 55`
    let I_cone : Set (Point (60 + 20)) :=
      {z | let x : Point 60 := fun j => z (Fin.castAdd 20 j)
           let α : Point 20 := fun m => z (Fin.natAdd 60 m)
           α ≠ 0 ∧ (M510 x)ᵀ *ᵥ α = 0}
    let flip60_20 : Point (60 + 20) ≃ₗ[ℂ] Point (20 + 60) :=
      { toFun := fun z => Fin.append (fun m : Fin 20 => z (Fin.natAdd 60 m))
                                     (fun j : Fin 60 => z (Fin.castAdd 20 j))
        invFun := fun w => Fin.append (fun j : Fin 60 => w (Fin.natAdd 20 j))
                                      (fun m : Fin 20 => w (Fin.castAdd 60 m))
        map_add' := fun a b => by funext k; cases k using Fin.addCases <;> simp
        map_smul' := fun c a => by funext k; cases k using Fin.addCases <;> simp
        left_inv := fun z => by funext k; cases k using Fin.addCases <;> simp
        right_inv := fun w => by funext k; cases k using Fin.addCases <;> simp }
    have hflip_sub : flip60_20 '' I_cone ⊆ linearFiber {α : Point 20 | α ≠ 0} w510Matrix := by
      rintro w ⟨z, ⟨hα0, hmul⟩, rfl⟩
      let x : Point 60 := fun j => z (Fin.castAdd 20 j)
      let α : Point 20 := fun m => z (Fin.natAdd 60 m)
      refine ⟨α, hα0, x, ?_, rfl⟩
      funext i
      have hi := congrFun hmul i
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct, w510Matrix, M510, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul]
      let e20 : Fin 4 × Fin 5 ≃ Fin 20 :=
        { toFun := fun ⟨h0, v0⟩ => ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩
          invFun := fun m => (⟨m.val / 5, by omega⟩, ⟨m.val % 5, by omega⟩)
          left_inv := fun ⟨h0, v0⟩ => Prod.ext (Fin.ext (by dsimp only; have := v0.isLt; omega))
            (Fin.ext (by dsimp only; have := v0.isLt; omega))
          right_inv := fun m => Fin.ext (by dsimp only; omega) }
      symm
      rw [← e20.sum_comp, Fintype.sum_prod_type]
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)) (t := Finset.univ (α := Fin 60))]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro h0 _
      apply Finset.sum_congr rfl; intro v0 _
      have hdiv : (e20 (h0, v0)).val / 5 = h0.val := by dsimp only [e20, Equiv.coe_fn_mk]; have := v0.isLt; omega
      have hmod : (e20 (h0, v0)).val % 5 = v0.val := by dsimp only [e20, Equiv.coe_fn_mk]; have := v0.isLt; omega
      simp only [hdiv, hmod, Fin.eta]
      dsimp only [x, α, e20, Equiv.coe_fn_mk]
      ring
    -- Stratify `α ≠ 0` by `4 × 5` matrix rank `r ∈ {1, 2, 3, 4}`
    let orbSet (r : Fin 4) : Set (Point 20) :=
      {α : Point 20 | ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (Q : Matrix (Fin 5) (Fin 5) ℂ),
        P.det ≠ 0 ∧ Q.det ≠ 0 ∧ Pᵀ * mat45 α * Q = stdMat45 (r.val + 1)}
    have hw510_poly : ∀ (i : Fin 40) (j : Fin 60), ∃ p : CCZ412KrullTools.Poly 20,
        ∀ α, MvPolynomial.eval α p = w510Matrix α i j := by
      intro i j
      refine ⟨∑ h0 : Fin 4, ∑ v0 : Fin 5,
        X ⟨5 * h0.val + v0.val, by have := h0.isLt; have := v0.isLt; omega⟩ *
        C ((invSign4 h0 ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
           (invSign5 v0
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)), ?_⟩
      intro α
      simp only [map_sum, map_mul, eval_X, eval_C, w510Matrix, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro h0 _; apply Finset.sum_congr rfl; intro v0 _; ring
    have hK_bound : krullDim (60 + 20) I_cone ≤ 55 := by
      rw [← krullDim_linearEquiv_image flip60_20 I_cone]
      apply (krullDim_mono (20 + 60) hflip_sub).trans
      apply krullDim_cover (fun r : Fin 4 => linearFiber (orbSet r) w510Matrix)
      · rintro _ ⟨α, hα0, x, hx, rfl⟩
        obtain ⟨P, Q, r, hP, hQ, hr4, hcongr⟩ := exists_rect45_normal_form (mat45 α)
        have hrpos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          subst hr0
          have hstd0 : stdMat45 0 = 0 := by ext i j; simp [stdMat45]
          rw [hstd0] at hcongr
          have hPT_det : Pᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hP
          have hm0 : mat45 α = 0 := by
            calc
              mat45 α = (Pᵀ⁻¹ * Pᵀ) * mat45 α * (Q * Q⁻¹) := by
                rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPT_det),
                  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), Matrix.one_mul, Matrix.mul_one]
              _ = Pᵀ⁻¹ * (Pᵀ * mat45 α * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hcongr, Matrix.mul_zero, Matrix.zero_mul]
          apply hα0; funext m
          have hm := congrFun (congrFun hm0 ⟨m.val / 5, by omega⟩) ⟨m.val % 5, by omega⟩
          simp only [mat45, Matrix.of_apply, Matrix.zero_apply] at hm
          have hidx : (⟨5 * (m.val / 5) + m.val % 5, by omega⟩ : Fin 20) = m :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at hm
        exact ⟨⟨r - 1, by omega⟩, α, ⟨P, Q, hP, hQ, by rwa [show r - 1 + 1 = r by omega]⟩, x, hx, rfl⟩
      · intro r
        have hrank_orb : ∀ α ∈ orbSet r, (w510Matrix α).rank = z510OrbitRankLower r := by
          rintro α ⟨P, Q, hP, hQ, hcongr⟩
          rw [← w510Matrix_std_rank r]
          have hcongr' : Pᵀ * mat45 α * Q = mat45 (stdMat45Alpha (r.val + 1)) := by
            rw [hcongr, mat45_stdMat45Alpha]
          exact (w510Matrix_rank_congr P Q hP hQ α (stdMat45Alpha (r.val + 1)) hcongr').symm
        have hfib := linear_fiber_krullDim_le (orbSet r) w510Matrix hw510_poly
          (d := 60 - z510OrbitRankLower r) (Nat.sub_le _ _) (fun α hα => by
            rw [hrank_orb α hα]
            fin_cases r <;> decide)
        fin_cases r
        · dsimp only at hfib ⊢
          have hdim : krullDim 20 (orbSet ⟨0, by decide⟩) ≤ 9 := rect45_rank_krullDim_le 1 (by omega)
          have hrk : z510OrbitRankLower ⟨0, by decide⟩ = 18 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim 20 (orbSet ⟨1, by decide⟩) ≤ 18 := rect45_rank_krullDim_le 2 (by omega)
          have hrk : z510OrbitRankLower ⟨1, by decide⟩ = 27 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim 20 (orbSet ⟨2, by decide⟩) ≤ 20 := krullDim_le_ambient 20 _
          have hrk : z510OrbitRankLower ⟨2, by decide⟩ = 34 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
        · dsimp only at hfib ⊢
          have hdim : krullDim 20 (orbSet ⟨3, by decide⟩) ≤ 20 := krullDim_le_ambient 20 _
          have hrk : z510OrbitRankLower ⟨3, by decide⟩ = 40 := rfl
          rw [hrk] at hfib; exact hfib.trans (by omega)
    have hM510_poly : ∀ (m : Fin 20) (i : Fin 40), ∃ p : CCZ412KrullTools.Poly 60,
        ∀ x, MvPolynomial.eval x p = M510 x m i := by
      intro m i
      refine ⟨∑ j : Fin 60, X j *
        C ((invSign4 ⟨m.val / 5, by omega⟩ ⟨3 - i.val / 10, by omega⟩
            (pair4List ⟨j.val / 10, by omega⟩).val.1 (pair4List ⟨j.val / 10, by omega⟩).val.2 : ℂ) *
           (invSign5 ⟨m.val % 5, by omega⟩
            (pair5List ⟨9 - i.val % 10, by omega⟩).val.1 (pair5List ⟨9 - i.val % 10, by omega⟩).val.2
            (pair5List ⟨j.val % 10, by omega⟩).val.1 (pair5List ⟨j.val % 10, by omega⟩).val.2 : ℂ)), ?_⟩
      intro x
      simp only [map_sum, map_mul, eval_X, eval_C, M510, Matrix.of_apply]
      apply Finset.sum_congr rfl; intro j _; ring
    have hmain := linear_fiber_corank_bound (n := 60) (m := 40) (q := 20) (K := 55) (by omega)
      (ccdZeroLocus 4 5 : Set (Point 60)) M510 hM510_poly I_cone (fun x _ α hα0 hmul => ⟨by simpa using hα0, by
        simpa [I_cone] using hmul⟩) hK_bound
    have hbase55 : krullDim 60 (ccdZeroLocus 4 5 : Set (Point 60)) = 55 :=
      z49_complete_intersection_krullDim
    have hle75 : krullDim (60 + 40) (linearFiber (ccdZeroLocus 4 5 : Set (Point 60)) M510) ≤ 75 := by
      rw [hbase55] at hmain; omega
    change krullDim (Nat.choose 5 2 * Nat.choose 5 2) (ccdZeroLocus 5 5) ≤ 75
    rw [← krullDim_linearEquiv_image coordEquiv (ccdZeroLocus 5 5)]
    exact (krullDim_mono (60 + 40) hsub_fib).trans hle75
  · exact ccdZeroLocus_krullDim_ge_expected 5 5


end

end W4_CoupledCluster.CCGeneralCCDBreakdown
