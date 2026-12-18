import Conjectures.CoupledCluster.Stage10Closure.Prerequisites.CCGeneralCCDBreakdown

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Matrix MvPolynomial
open W4_CoupledCluster.CCResolventDegree W4_CoupledCluster.CCGlobalCIAndExcess
open W4_CoupledCluster.CCGeneralCCDBreakdown W4_CoupledCluster.CCZ412KrullTools
open W4_CoupledCluster.CCZ412CoordBridge hiding ccdZeroLocus
open W4_CoupledCluster.CCZ412CompleteIntersection

namespace W4_CoupledCluster.Stage10Closure

noncomputable section

private def oldIndex : DoubleExc 4 7 ≃ Fin 126 := excIndexEquiv 4 7

private def splitIndex (e : DoubleExc 4 8) : Fin (126 + 42) :=
  if h : e.2.val.2.val < 7 then
    Fin.castAdd 42 (oldIndex (e.1, ⟨(⟨e.2.val.1, lt_trans e.2.property h⟩,
      ⟨e.2.val.2, h⟩), e.2.property⟩))
  else
    Fin.natAdd 126 (finProdFinEquiv (m := 6) (n := 7)
      (pairEquiv 4 e.1, ⟨e.2.val.1, by have := e.2.property; omega⟩))

private theorem disjoint_slots (a : Fin 126) (b : Fin 42) : a.castAdd 42 ≠ b.natAdd 126 := by
  intro he
  have h : a.val = 126 + b.val := congrArg Fin.val he
  omega

private def slotEquiv : DoubleExc 4 8 ≃ Fin (126 + 42) :=
  Equiv.ofBijective splitIndex (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨a, ⟨⟨i,j⟩, hij⟩⟩ ⟨b, ⟨⟨k,l⟩, hkl⟩⟩ he
      simp only [splitIndex] at he
      split_ifs at he with hj hl hl
      · have h := (oldIndex).injective (Fin.castAdd_injective _ _ he)
        simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext h.1 (Subtype.ext (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)))
      · exact (disjoint_slots _ _ he).elim
      · exact (disjoint_slots _ _ he.symm).elim
      · have h := (finProdFinEquiv (m := 6) (n := 7)).injective (Fin.natAdd_injective 42 126 he)
        have ha : pairEquiv 4 a = pairEquiv 4 b := congrArg Prod.fst h
        have hi : i.val = k.val := congrArg (fun z => z.2.val) h
        exact Prod.ext ((pairEquiv 4).injective ha)
          (Subtype.ext (Prod.ext (Fin.ext hi) (show j = l by omega)))
    · rw [card_doubleExc, Fintype.card_fin]
      decide)

private def joinCoords : Point (126 + 42) ≃ₗ[ℂ] (DoubleExc 4 8 → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ slotEquiv

private def join (x : Point 126) (y : Point 42) : DoubleExc 4 8 → ℂ :=
  joinCoords (Fin.append x y)

private def liftPair (p : Pair 7) : Pair 8 :=
  ⟨(p.val.1.castSucc, p.val.2.castSucc), p.property⟩

private theorem join_old (x : Point 126) (y : Point 42) (e : DoubleExc 4 7) :
    join x y (e.1, liftPair e.2) = x (oldIndex e) := by
  change Fin.append x y (splitIndex _) = _
  have h : splitIndex (e.1, liftPair e.2) = Fin.castAdd 42 (oldIndex e) := by
    unfold splitIndex
    split
    · rfl
    · exact absurd e.2.val.2.isLt (by assumption)
  rw [h, Fin.append_left]

private def factors (i : Fin 70) (a b : Fin 3) (c : Bool) :=
  quadFactors (d := 4) (RelEmbedding.refl _) (rowEmbedding i) a b c

private def row (i : Fin 70) (t : DoubleExc 4 8 → ℂ) :=
  ∑ a, ∑ b, pairedTerm a b fun c => t (factors i a b c).1 * t (factors i a b c).2

private theorem row_eq (i : Fin 70) (t : DoubleExc 4 8 → ℂ) :
    eval t (ccdQuad ℂ 4 8 (z412RowEquiv i)) = row i t := by
  rw [ccdQuad_eq_quadSum, quadSum_row]
  simp only [row, pairedTerm, factors, map_sum, apply_ite (eval t), map_neg, map_add,
    map_mul, eval_X]

private abbrev NewRow := {i : Fin 70 // bridgeRowDigit i 3 = 7}

private theorem card_new : Fintype.card NewRow = 35 := by decide +kernel

private def oldEmb (i : Fin 70) (h : bridgeRowDigit i 3 ≠ 7) : Fin 4 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono (fun j => ⟨(rowEmbedding i j).val, by
    have hl := (rowEmbedding i).monotone (Fin.le_last j)
    change rowEmbedding i j ≤ bridgeRowDigit i 3 at hl
    omega⟩) (fun _ _ hlt => (rowEmbedding i).strictMono hlt)

private theorem old_row_zero (i : Fin 70) (h : bridgeRowDigit i 3 ≠ 7)
    (x : Point 126) (hx : x ∈ ccdZeroLocus 4 7) (y : Point 42) :
    row i (join x y) = 0 := by
  let H : Fin 4 ↪o Fin 4 := RelEmbedding.refl _
  let V := oldEmb i h
  let q := (orderedQuad H, orderedQuad V)
  have he := (mem_ccdZeroLocus_iff (d := 4) (v := 7) x).mp hx q
  have hq (f : DoubleExc 4 7 → DoubleExc 4 7 → MvPolynomial (DoubleExc 4 7) ℂ) :
      quadSum q f = ∑ a, ∑ b, pairedTerm a b (fun c =>
        let e := quadFactors H V a b c
        f e.1 e.2) := by
    change quadSumOn ((orderedQuad H).val.orderEmbOfFin (orderedQuad H).property)
      ((orderedQuad V).val.orderEmbOfFin (orderedQuad V).property) f = _
    rw [orderedQuad_order, orderedQuad_order]
    simp only [Fin.sum_univ_three]
    rfl
  rw [ccdQuad_eq_quadSum, hq] at he
  simp only [pairedTerm, map_sum, apply_ite (eval _), map_neg, map_add, map_mul,
    eval_X] at he
  have hterm (a b : Fin 3) (c : Bool) :
      join x y (factors i a b c).1 * join x y (factors i a b c).2 =
        x (oldIndex (quadFactors H V a b c).1) *
          x (oldIndex (quadFactors H V a b c).2) := by
    rw [← join_old x y, ← join_old x y]
    cases c <;> rfl
  unfold row pairedTerm
  simp only [hterm]
  exact he

private theorem new_factor :
    ∀ (i : Fin 70), bridgeRowDigit i 3 = 7 → ∀ (a b : Fin 3) (c : Bool),
      let e := factors i a b c
      (e.1.2.val.2.val < 7 ∧ ¬e.2.2.val.2.val < 7) ∨
      (¬e.1.2.val.2.val < 7 ∧ e.2.2.val.2.val < 7) := by decide +kernel

private def mixedTerm (x : Point 126) (p q : DoubleExc 4 8)
    (hm : (p.2.val.2.val < 7 ∧ ¬q.2.val.2.val < 7) ∨
      (¬p.2.val.2.val < 7 ∧ q.2.val.2.val < 7)) :
    Point 42 →ₗ[ℂ] ℂ where
  toFun y := join x y p * join x y q
  map_add' y z := by
    change Fin.append x (y+z) (splitIndex _) * Fin.append x (y+z) (splitIndex _) =
      Fin.append x y (splitIndex _) * Fin.append x y (splitIndex _) +
      Fin.append x z (splitIndex _) * Fin.append x z (splitIndex _)
    rcases hm with ⟨h,k⟩ | ⟨h,k⟩ <;>
      simp [splitIndex, h, k, mul_add, add_mul]
  map_smul' t y := by
    change join x (t • y) p * join x (t • y) q = t * (join x y p * join x y q)
    have hj (v : Point 42) (e : DoubleExc 4 8) : join x v e = Fin.append x v (splitIndex e) := rfl
    simp only [hj]
    rcases hm with ⟨h,k⟩ | ⟨h,k⟩ <;>
      simp only [splitIndex, h, k, dite_true, dite_false, Fin.append_left,
        Fin.append_right, Pi.smul_apply, smul_eq_mul] <;> ring

private def newTerm (x : Point 126) (i : NewRow) (a b : Fin 3) (c : Bool) :=
  mixedTerm x (factors i a b c).1 (factors i a b c).2 (new_factor i i.property a b c)

private def offPlane (x : Point 126) : Matrix NewRow (Fin 42) ℂ :=
  (LinearMap.pi fun i : NewRow =>
    ∑ a, ∑ b, pairedTerm a b (newTerm x i a b)).toMatrix'

private theorem offPlane_apply (x : Point 126) (y : Point 42) (i : NewRow) :
    (offPlane x *ᵥ y) i = row i (join x y) := by
  rw [offPlane, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.pi_apply, LinearMap.sum_apply, pairedTerm, row]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> rfl

private def toCCD : Point (126 + 42) ≃ₗ[ℂ] Point 168 :=
  joinCoords.trans (LinearEquiv.funCongrLeft ℂ ℂ (excIndexEquiv 4 8).symm)

private theorem fiber_subset :
    toCCD '' linearFiber (ccdZeroLocus 4 7) offPlane ⊆ ccdZeroLocus 4 8 := by
  rintro _ ⟨_, ⟨x,hx,y,hy,rfl⟩,rfl⟩
  apply (mem_ccdZeroLocus_iff (d := 4) (v := 8) _).mpr
  rintro q
  obtain ⟨i,rfl⟩ := z412RowEquiv.surjective q
  have ht : toCCD (Fin.append x y) ∘ excIndexEquiv 4 8 = join x y := by
    funext e
    change join x y ((excIndexEquiv 4 8).symm (excIndexEquiv 4 8 e)) = _
    rw [Equiv.symm_apply_apply]
  erw [ht, row_eq]
  by_cases h : bridgeRowDigit i 3 = 7
  · exact (offPlane_apply x y ⟨i,h⟩).symm.trans (congrFun hy ⟨i,h⟩)
  · exact old_row_zero i h x hx y

theorem z411_projection_bound :
    krullDim 126 (ccdZeroLocus 4 7) + 7 ≤ krullDim 168 (ccdZeroLocus 4 8) := by
  have hn : (ccdZeroLocus 4 7).Nonempty := by
    refine ⟨0, fun q => ?_⟩
    rw [← aeval_eq_eval]
    exact ccdPoly_eval_zero 4 7 q
  have hf := linear_fiber_krullDim_ge (n := 126) (d := 7) (ccdZeroLocus 4 7) offPlane hn
    (fun x _ => by
      have h := (offPlane x).rank_le_card_height
      rw [card_new] at h
      omega)
  apply hf.trans
  rw [← krullDim_linearEquiv_image toCCD]
  exact krullDim_mono 168 fiber_subset

theorem z412_dimension_transport :
    krullDim 168 (ccdZeroLocus 4 8) = zeroDim z412ZeroLocus := by
  let e := (ccdCoordinates ℂ).trans (LinearEquiv.funCongrLeft ℂ ℂ (excIndexEquiv 4 8).symm)
  have him : e '' (flatten412 '' z412ZeroLocus) = ccdZeroLocus 4 8 := by
    rw [flatten412_image_z412ZeroLocus]
    ext x
    obtain ⟨t,rfl⟩ := e.surjective x
    rw [e.injective.mem_set_image, z412ZeroSet_iff_ccdZeroLocus, mem_ccdZeroLocus_iff]
    have h : e t ∘ excIndexEquiv 4 8 = ccdCoordinates ℂ t := by
      funext u
      change ccdCoordinates ℂ t ((excIndexEquiv 4 8).symm (excIndexEquiv 4 8 u)) = _
      rw [Equiv.symm_apply_apply]
    rw [h]
    rfl
  rw [← him]
  exact krullDim_linearEquiv_image e _

end

end W4_CoupledCluster.Stage10Closure
