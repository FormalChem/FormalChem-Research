module

public import FormalChemResearch.CoupledCluster.Incidence.Orientation
public import FormalChemResearch.CoupledCluster.Boundary.Linearization
public import FormalChemResearch.CoupledCluster.Segre

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Ordered.Projection
open Matrix MvPolynomial Incidence
open CCSD (krullDim krullDim_mono)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def digits : Fin 70 → Fin 4 → Fin 8 :=
  #v[![0, 1, 2, 3],
      ![0, 1, 2, 4],
      ![0, 1, 2, 5],
      ![0, 1, 2, 6],
      ![0, 1, 2, 7],
      ![0, 1, 3, 4],
      ![0, 1, 3, 5],
      ![0, 1, 3, 6],
      ![0, 1, 3, 7],
      ![0, 1, 4, 5],
      ![0, 1, 4, 6],
      ![0, 1, 4, 7],
      ![0, 1, 5, 6],
      ![0, 1, 5, 7],
      ![0, 1, 6, 7],
      ![0, 2, 3, 4],
      ![0, 2, 3, 5],
      ![0, 2, 3, 6],
      ![0, 2, 3, 7],
      ![0, 2, 4, 5],
      ![0, 2, 4, 6],
      ![0, 2, 4, 7],
      ![0, 2, 5, 6],
      ![0, 2, 5, 7],
      ![0, 2, 6, 7],
      ![0, 3, 4, 5],
      ![0, 3, 4, 6],
      ![0, 3, 4, 7],
      ![0, 3, 5, 6],
      ![0, 3, 5, 7],
      ![0, 3, 6, 7],
      ![0, 4, 5, 6],
      ![0, 4, 5, 7],
      ![0, 4, 6, 7],
      ![0, 5, 6, 7],
      ![1, 2, 3, 4],
      ![1, 2, 3, 5],
      ![1, 2, 3, 6],
      ![1, 2, 3, 7],
      ![1, 2, 4, 5],
      ![1, 2, 4, 6],
      ![1, 2, 4, 7],
      ![1, 2, 5, 6],
      ![1, 2, 5, 7],
      ![1, 2, 6, 7],
      ![1, 3, 4, 5],
      ![1, 3, 4, 6],
      ![1, 3, 4, 7],
      ![1, 3, 5, 6],
      ![1, 3, 5, 7],
      ![1, 3, 6, 7],
      ![1, 4, 5, 6],
      ![1, 4, 5, 7],
      ![1, 4, 6, 7],
      ![1, 5, 6, 7],
      ![2, 3, 4, 5],
      ![2, 3, 4, 6],
      ![2, 3, 4, 7],
      ![2, 3, 5, 6],
      ![2, 3, 5, 7],
      ![2, 3, 6, 7],
      ![2, 4, 5, 6],
      ![2, 4, 5, 7],
      ![2, 4, 6, 7],
      ![2, 5, 6, 7],
      ![3, 4, 5, 6],
      ![3, 4, 5, 7],
      ![3, 4, 6, 7],
      ![3, 5, 6, 7],
      ![4, 5, 6, 7]].get

def rowEmbedding (i : Fin 70) : Fin 4 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono (digits i)
    (fun {a b} h => (show ∀ k a b, a < b → digits k a < digits k b by decide +kernel) i a b h)

def label (i : Fin 70) : QuadExc 4 8 :=
  (quadOfEmb (RelEmbedding.refl _), quadOfEmb (rowEmbedding i))

theorem cover : Function.Surjective label := by
  refine ((Fintype.bijective_iff_injective_and_card label).mpr ⟨?_, ?_⟩).2
  · have h : ∀ i j, quadOfEmb (rowEmbedding i) = quadOfEmb (rowEmbedding j) → i = j := by
      decide +kernel
    exact fun i j e => h i j (congrArg Prod.snd e)
  · rw [Fintype.card_fin, card_quadExc]; decide

def pairedTerm {M : Type*} [Add M] [Neg M] (a b : Fin 3) (f : Bool → M) :=
  if decide (a=1) ^^ decide (b=1) then -(f false + f true) else f false + f true

private abbrev oldIndex : DoubleExc 4 7 ≃ Fin 126 := excIndexEquiv 4 7

private def splitIndex (e : DoubleExc 4 8) : Fin (126 + 42) :=
  if h : e.2.val.2.val < 7 then
    Fin.castAdd 42 (oldIndex (e.1, ⟨(⟨e.2.val.1, lt_trans e.2.property h⟩,
      ⟨e.2.val.2, h⟩), e.2.property⟩))
  else
    Fin.natAdd 126 (finProdFinEquiv (m := 6) (n := 7)
      (pairEquiv4 e.1, ⟨e.2.val.1, by have := e.2.property; omega⟩))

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
        have ha : pairEquiv4 a = pairEquiv4 b := congrArg Prod.fst h
        have hi : i.val = k.val := congrArg (fun z => z.2.val) h
        exact Prod.ext ((pairEquiv4).injective ha)
          (Subtype.ext (Prod.ext (Fin.ext hi) (show j = l by omega)))
    · rw [card_doubleExc, Fintype.card_fin]
      decide)

private def joinCoords : Point (126 + 42) ≃ₗ[ℂ] (DoubleExc 4 8 → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ slotEquiv

private def join (x : Point 126) (y : Point 42) : DoubleExc 4 8 → ℂ :=
  joinCoords (Fin.append x y)

private def liftPair (p : Pair 7) : Pair 8 :=
  mkPair p.val.1.castSucc p.val.2.castSucc p.property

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
    eval t (ccdQuad ℂ 4 8 (label i)) = row i t := by
  simp only [label, ccdQuad, quadEmb_ofEmb, quadraticTerm, signed, row, factors,
    pairedTerm, quadFactors, map_sum, map_add, map_mul, apply_ite (eval t), map_neg, eval_X,
    Bool.false_eq_true, ↓reduceIte]

private abbrev NewRow := {i : Fin 70 // digits i 3 = 7}

private theorem card_new : Fintype.card NewRow = 35 := by decide +kernel

private def oldEmb (i : Fin 70) (h : digits i 3 ≠ 7) : Fin 4 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono (fun j => ⟨(rowEmbedding i j).val, by
    have hl := (rowEmbedding i).monotone (Fin.le_last j)
    change rowEmbedding i j ≤ digits i 3 at hl
    omega⟩) (fun _ _ hlt => (rowEmbedding i).strictMono hlt)

private theorem old_row_zero (i : Fin 70) (h : digits i 3 ≠ 7)
    (x : Point 126) (hx : x ∈ ccdZeroLocus 4 7) (y : Point 42) :
    row i (join x y) = 0 := by
  let H : Fin 4 ↪o Fin 4 := RelEmbedding.refl _
  let V := oldEmb i h
  let q := (quadOfEmb H, quadOfEmb V)
  have he := (mem_ccdZeroLocus_iff (d := 4) (v := 7) x).mp hx q
  rw [ccdQuad, show q = (quadOfEmb H, quadOfEmb V) from rfl] at he
  simp only [quadEmb_ofEmb, quadraticTerm, signed, map_sum, map_add, map_mul,
    apply_ite (eval _), map_neg, eval_X] at he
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
    ∀ (i : Fin 70), digits i 3 = 7 → ∀ (a b : Fin 3) (c : Bool),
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
  obtain ⟨i,rfl⟩ := cover q
  have ht : toCCD (Fin.append x y) ∘ excIndexEquiv 4 8 = join x y := by
    funext e
    change join x y ((excIndexEquiv 4 8).symm (excIndexEquiv 4 8 e)) = _
    rw [Equiv.symm_apply_apply]
  erw [ht, row_eq]
  by_cases h : digits i 3 = 7
  · exact (offPlane_apply x y ⟨i,h⟩).symm.trans (congrFun hy ⟨i,h⟩)
  · exact old_row_zero i h x hx y

theorem z411_projection_bound :
    krullDim (ccdZeroLocus 4 7) + 7 ≤ krullDim (ccdZeroLocus 4 8) := by
  have hn : (ccdZeroLocus 4 7).Nonempty := by
    refine ⟨0, (mem_ccdZeroLocus_iff _).mpr fun q => ?_⟩
    simpa only [aeval_eq_eval, ccdPoly, eval_rename] using ccdPoly_eval_zero 4 7 q
  have hf := linear_fiber_krullDim_ge (n := 126) (d := 7) (ccdZeroLocus 4 7) offPlane hn
    (fun x _ => by
      have h := (offPlane x).rank_le_card_height
      rw [card_new] at h
      omega)
  apply hf.trans
  rw [← krullDim_linearEquiv_image toCCD]
  exact krullDim_mono fiber_subset

theorem z411_of_z412 (h : krullDim (ccdZeroLocus 4 8) ≤ 98) :
    krullDim (ccdZeroLocus 4 7) = 91 ∧
    ∑ k ∈ Finset.range 127, Segre.delta (Segre.sigma 35) k = 93*2^35-1 ∧
    (93:ℤ)*2^35-1 = 3195455668223 := by
  refine ⟨le_antisymm ?_ (expected 4 7), Segre.z411_sum⟩
  have := z411_projection_bound
  omega

end FormalChemResearch.CoupledCluster.Ordered.Projection
