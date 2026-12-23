import Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.Endpoint
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace RefinedBMV.Phase7

open Matrix Finset
open scoped ComplexOrder MatrixOrder BigOperators

noncomputable section

def detMinor (B : Three) (S : Finset (Fin 3)) : ℂ :=
  (B.submatrix (fun i : S => i.1) (fun j : S => j.1)).det

lemma detMinor_neg (A : Three) (S : Finset (Fin 3)) :
    detMinor (-A) S = (-1 : ℂ) ^ S.card * detMinor A S := by
  unfold detMinor
  have h : (-A).submatrix (fun i : S => i.1) (fun j : S => j.1)
      = -(A.submatrix (fun i : S => i.1) (fun j : S => j.1)) := by
    ext i j; rfl
  rw [h, Matrix.det_neg]
  simp [Fintype.card_coe]

lemma det_one_sub_eq_sum_minors (A : Three) :
    (1 - A).det = ∑ S : Finset (Fin 3), (-1 : ℂ) ^ S.card * detMinor A S := by
  let M : Three := -A
  let P : Polynomial ℂ := ((Polynomial.X : Polynomial ℂ) • M.map (Polynomial.C (R := ℂ)) + (1 : Three).map (Polynomial.C (R := ℂ))).det
  have hdeg : P.natDegree ≤ 3 := by
    exact le_trans (Polynomial.natDegree_det_X_add_C_le M (1 : Three)) (by simp)
  have heval : P.eval 1 = (1 - A).det := by
    change (Polynomial.evalRingHom (1 : ℂ)) P = (1 - A).det
    unfold P
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, M, hij, sub_eq_add_neg, add_comm]
  have hcoeffsum : P.eval 1 = ∑ k ∈ Finset.range 4, P.coeff k := by
    have hlt : P.natDegree < 4 := by omega
    rw [Polynomial.eval_eq_sum_range' hlt]
    apply Finset.sum_congr rfl
    intro k hk
    simp
  have hcoeff (k : ℕ) : P.coeff k =
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinor M S := by
    have h := Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k
    have hP : P = (1 + (Polynomial.X : Polynomial ℂ) • M.map (Polynomial.C (R := ℂ))).det := by
      simp [P, add_comm]
    rw [hP]
    simpa [detMinor] using h
  have hterm (k : ℕ) : P.coeff k = (-1 : ℂ) ^ k *
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinor A S := by
    rw [hcoeff k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hneg : detMinor M S = (-1 : ℂ) ^ S.card * detMinor A S := by
      dsimp [M]; exact detMinor_neg A S
    rw [hneg, hcard]
  have hsum_card : ∑ k ∈ Finset.range 4, (-1 : ℂ) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinor A S
      = ∑ S : Finset (Fin 3), (-1 : ℂ) ^ S.card * detMinor A S := by
    have hmap : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 3))), S.card ∈ Finset.range 4 := by
      intro S hS
      rw [Finset.mem_range]
      have hle : S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ S)
      simp at hle ⊢; omega
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin 3))))
      (t := Finset.range 4) (g := Finset.card)
      (f := fun S : Finset (Fin 3) => (-1 : ℂ) ^ S.card * detMinor A S) hmap
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro k hk
    have hfilter : ((Finset.univ : Finset (Finset (Fin 3))).filter (fun S => S.card = k))
        = (Finset.univ : Finset (Fin 3)).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.2⟩
    rw [hfilter]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  calc (1 - A).det = P.eval 1 := heval.symm
    _ = ∑ k ∈ Finset.range 4, P.coeff k := hcoeffsum
    _ = ∑ k ∈ Finset.range 4, (-1 : ℂ) ^ k *
          ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinor A S := by
        apply Finset.sum_congr rfl; intro k hk; exact hterm k
    _ = ∑ S : Finset (Fin 3), (-1 : ℂ) ^ S.card * detMinor A S := hsum_card

abbrev Idx (k : Fin 3 → ℕ) := Σ i : Fin 3, Fin (k i)
def wordCount {k : Fin 3 → ℕ} (w : Idx k → Fin 3) (j : Fin 3) : ℕ :=
  ∑ a : Idx k, if w a = j then 1 else 0
def wordCoeff (B : Three) (k : Fin 3 → ℕ) : ℂ :=
  ∑ w : Idx k → Fin 3,
    if (∀ j, wordCount w j = k j) then ∏ a : Idx k, B (w a) (a.1) else 0

def subInd (k : Fin 3 → ℕ) (S : Finset (Fin 3)) : Fin 3 → ℕ :=
  fun i => if i ∈ S then k i - 1 else k i
def isNew (k : Fin 3 → ℕ) (S : Finset (Fin 3)) (a : Idx k) : Prop :=
  a.1 ∈ S ∧ a.2.val = k a.1 - 1
noncomputable def newSet (k : Fin 3 → ℕ) (S : Finset (Fin 3)) : Finset (Idx k) := by
  classical exact Finset.univ.filter (isNew k S)
noncomputable def oldSet (k : Fin 3 → ℕ) (S : Finset (Fin 3)) : Finset (Idx k) :=
  Finset.univ \ newSet k S
lemma mem_newSet {k : Fin 3 → ℕ} {S : Finset (Fin 3)} {a : Idx k} :
    a ∈ newSet k S ↔ isNew k S a := by classical simp [newSet]
lemma mem_oldSet {k : Fin 3 → ℕ} {S : Finset (Fin 3)} {a : Idx k} :
    a ∈ oldSet k S ↔ a ∉ newSet k S := by simp [oldSet]
lemma mem_oldSet' {k : Fin 3 → ℕ} {S : Finset (Fin 3)} {a : Idx k} :
    a ∈ oldSet k S ↔ ¬ isNew k S a := by
  classical rw [mem_oldSet, mem_newSet]
def embFin (k : Fin 3 → ℕ) (S : Finset (Fin 3)) (i : Fin 3) :
    Fin (subInd k S i) → Fin (k i) :=
  fun x => ⟨x.val, by
    have hle : subInd k S i ≤ k i := by unfold subInd; split_ifs <;> omega
    omega⟩
def embIdx (k : Fin 3 → ℕ) (S : Finset (Fin 3)) (a : Idx (subInd k S)) : Idx k :=
  ⟨a.1, embFin k S a.1 a.2⟩

lemma embIdx_notNew (k : Fin 3 → ℕ) (S : Finset (Fin 3)) (a : Idx (subInd k S)) :
    ¬ isNew k S (embIdx k S a) := by
  unfold isNew embIdx embFin
  intro h
  have hlt := a.2.isLt
  by_cases hi : a.1 ∈ S
  · simp only [subInd, hi, if_true] at hlt
    have hval : a.2.val = k a.1 - 1 := h.2
    omega
  · exact hi h.1

noncomputable def oldEquiv (k : Fin 3 → ℕ) (S : Finset (Fin 3)) :
    Idx (subInd k S) ≃ {a : Idx k // a ∈ oldSet k S} :=
  { toFun := fun a => ⟨embIdx k S a, by
      rw [mem_oldSet]
      intro hmem
      exact embIdx_notNew k S a ((mem_newSet).mp hmem)⟩
    invFun := fun b =>
      let a := b.1
      ⟨a.1, ⟨a.2.val, by
        have hnot : ¬ isNew k S a := (mem_oldSet').mp b.2
        by_cases hi : a.1 ∈ S
        · have hne : a.2.val ≠ k a.1 - 1 := by
            intro he; exact hnot ⟨hi, he⟩
          have hlt : a.2.val < k a.1 := a.2.isLt
          simp only [subInd, hi, if_true]; omega
        · have hlt : a.2.val < k a.1 := a.2.isLt
          simp only [subInd, hi, if_false]; omega⟩⟩
    left_inv := by
      intro a
      apply Sigma.ext rfl
      exact heq_of_eq (Fin.ext rfl)
    right_inv := by
      intro b
      apply Subtype.ext
      apply Sigma.ext rfl
      exact heq_of_eq (Fin.ext rfl) }

noncomputable def newEquiv (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) : S ≃ {a : Idx k // a ∈ newSet k S} :=
  { toFun := fun i =>
      ⟨⟨i.1, ⟨k i.1 - 1, by have := hS i.1 i.2; omega⟩⟩, by
        classical
        rw [mem_newSet]
        exact ⟨i.2, rfl⟩⟩
    invFun := fun a => ⟨a.1.1, by classical exact ((mem_newSet).mp a.2).1⟩
    left_inv := by
      intro i
      apply Subtype.ext
      rfl
    right_inv := by
      intro a
      apply Subtype.ext
      rw [Sigma.mk.inj_iff]
      refine ⟨rfl, heq_of_eq (Fin.ext ?_)⟩
      have hnew := (mem_newSet).mp a.2
      exact hnew.2.symm }

noncomputable def extendWord (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S) (w' : Idx (subInd k S) → Fin 3)
    (a : Idx k) : Fin 3 := by
  classical
  exact if h : a ∈ newSet k S then
    σ ⟨a.1, ((mem_newSet).mp h).1⟩
  else
    w' ((oldEquiv k S).symm ⟨a, (mem_oldSet).mpr h⟩)

lemma sum_perm_indicator (S : Finset (Fin 3)) (σ : Equiv.Perm S) (j : Fin 3) :
    (∑ i : S, if (σ i : Fin 3) = j then 1 else 0) = if j ∈ S then 1 else 0 := by
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    let i0 : S := σ.symm ⟨j, hj⟩
    have hσi0 : (σ i0 : Fin 3) = j := by
      have : σ i0 = (⟨j, hj⟩ : S) := by
        dsimp [i0]; simp
      exact congrArg Subtype.val this
    rw [Finset.sum_eq_single i0]
    · simp [hσi0]
    · intro i _ hne
      have hne' : (σ i : Fin 3) ≠ j := by
        intro h
        have hsub : σ i = (⟨j, hj⟩ : S) := Subtype.ext h
        have : i = σ.symm ⟨j, hj⟩ := by rw [← hsub]; simp
        exact hne this
      simp [hne']
    · intro h; simp at h
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    have hne : (σ i : Fin 3) ≠ j := by
      intro h
      exact hj (by simpa [h] using (σ i).2)
    simp [hne]

lemma wordCount_extend (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S) (w' : Idx (subInd k S) → Fin 3)
    (j : Fin 3) :
    wordCount (extendWord k S hS σ w') j = wordCount w' j + (if j ∈ S then 1 else 0) := by
  classical
  unfold wordCount
  let f : Idx k → ℕ := fun a => if extendWord k S hS σ w' a = j then 1 else 0
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Idx k)))
    (p := fun a => a ∈ newSet k S) (f := f)
  have hfil_new : (Finset.univ.filter (fun a : Idx k => a ∈ newSet k S)) = newSet k S := by
    ext a; simp
  have hfil_old : (Finset.univ.filter (fun a : Idx k => ¬ a ∈ newSet k S)) = oldSet k S := by
    ext a; simp [oldSet]
  have hnew_sum : (∑ a ∈ newSet k S, f a) = (if j ∈ S then 1 else 0) := by
    rw [Finset.sum_subtype (newSet k S) (fun a => Iff.rfl) f]
    have h := Fintype.sum_equiv (newEquiv k S hS)
      (fun i : S => if (σ i : Fin 3) = j then 1 else 0)
      (fun a : {a : Idx k // a ∈ newSet k S} => f a.1)
      (fun i => by
        unfold f
        congr 2
        unfold extendWord
        have hmem : ((newEquiv k S hS i).1) ∈ newSet k S := (newEquiv k S hS i).2
        simp only [dif_pos hmem]
        congr 2)
    rw [← h]
    exact sum_perm_indicator S σ j
  have hold_sum : (∑ a ∈ oldSet k S, f a) = wordCount w' j := by
    rw [Finset.sum_subtype (oldSet k S) (fun a => Iff.rfl) f]
    have h := Fintype.sum_equiv (oldEquiv k S)
      (fun a' : Idx (subInd k S) => if w' a' = j then 1 else 0)
      (fun a : {a : Idx k // a ∈ oldSet k S} => f a.1)
      (fun a' => by
        unfold f
        congr 2
        unfold extendWord
        have hmem : (oldEquiv k S a').1 ∉ newSet k S := by
          have := (oldEquiv k S a').2
          rwa [mem_oldSet] at this
        simp only [dif_neg hmem]
        congr 2)
    rw [← h]
    rfl
  calc
    (∑ a : Idx k, f a) = (∑ a ∈ newSet k S, f a) + (∑ a ∈ oldSet k S, f a) := by
      rw [← hsplit, hfil_new, hfil_old]
    _ = (if j ∈ S then 1 else 0) + wordCount w' j := by rw [hnew_sum, hold_sum]
    _ = wordCount w' j + (if j ∈ S then 1 else 0) := by omega
namespace Rec

lemma wordCoeff_eq_sum_valid (B : Three) (k : Fin 3 → ℕ) :
    wordCoeff B k = ∑ w : {w : Idx k → Fin 3 // ∀ j, wordCount w j = k j},
      ∏ a : Idx k, B (w.1 a) (a.1) := by
  classical
  unfold wordCoeff
  let p : (Idx k → Fin 3) → Prop := fun w => ∀ j, wordCount w j = k j
  have hsub : (∑ w : {w : Idx k → Fin 3 // p w}, ∏ a : Idx k, B (w.1 a) (a.1))
      = ∑ w ∈ (Finset.univ.filter p), ∏ a : Idx k, B (w a) (a.1) := by
    rw [Finset.sum_subtype (p := p) (s := Finset.univ.filter p) (fun x => by simp [p]) (fun w => ∏ a : Idx k, B (w a) (a.1))]
  rw [hsub]
  rw [Finset.sum_filter]

lemma extendWord_valid (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S)
    (w' : {w : Idx (subInd k S) → Fin 3 // ∀ j, wordCount w j = subInd k S j}) :
    ∀ j, wordCount (extendWord k S hS σ w'.1) j = k j := by
  intro j
  rw [wordCount_extend]
  have hw := w'.2 j
  by_cases hj : j ∈ S
  · have hle : 1 ≤ k j := hS j hj
    simp [subInd, hj] at hw
    simp [hj, hw]
    omega
  · simp [subInd, hj] at hw
    simp [hj, hw]

end Rec

namespace Rec

def newCopy (k : Fin 3 → ℕ) (i : Fin 3) (hi : 1 ≤ k i) : Idx k :=
  ⟨i, ⟨k i - 1, by omega⟩⟩

lemma newCopy_mem_newSet (k : Fin 3 → ℕ) (S : Finset (Fin 3)) (i : Fin 3) (hi : 1 ≤ k i) :
    newCopy k i hi ∈ newSet k S ↔ i ∈ S := by
  classical
  rw [mem_newSet]
  unfold isNew newCopy
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, rfl⟩

abbrev validWord (k : Fin 3 → ℕ) :=
  {w : Idx k → Fin 3 // ∀ j, wordCount w j = k j}

noncomputable def Aword (k : Fin 3 → ℕ) (w : Idx k → Fin 3) : Three :=
  fun i j => if h : 1 ≤ k j then (if w (newCopy k j h) = i then 1 else 0) else 0

end Rec

namespace Rec

lemma detMinor_eq_sum (B : Three) (S : Finset (Fin 3)) :
    detMinor B S = ∑ σ : Equiv.Perm S, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : S, B (σ i).1 i.1 := by
  classical
  unfold detMinor
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  congr 2

end Rec

namespace Rec

lemma prod_extendWord (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S) (w' : Idx (subInd k S) → Fin 3)
    (B : Three) :
    (∏ a : Idx k, B (extendWord k S hS σ w' a) (a.1)) =
      (∏ i : S, B (σ i).1 i.1) *
        (∏ a' : Idx (subInd k S), B (w' a') (a'.1)) := by
  classical
  let f : Idx k → ℂ := fun a => B (extendWord k S hS σ w' a) (a.1)
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (Idx k)))
    (p := fun a => a ∈ newSet k S) (f := f)
  have hfil_new : (Finset.univ.filter (fun a : Idx k => a ∈ newSet k S)) = newSet k S := by
    ext a; simp
  have hfil_old : (Finset.univ.filter (fun a : Idx k => ¬ a ∈ newSet k S)) = oldSet k S := by
    ext a; simp [oldSet]
  have hnew_prod : (∏ a ∈ newSet k S, f a) = (∏ i : S, B (σ i).1 i.1) := by
    rw [Finset.prod_subtype (newSet k S) (fun a => Iff.rfl) f]
    have h := Fintype.prod_equiv (newEquiv k S hS)
      (fun i : S => B (σ i).1 i.1)
      (fun a : {a : Idx k // a ∈ newSet k S} => f a.1)
      (fun i => by
        dsimp [f]
        unfold extendWord
        have hmem : ((newEquiv k S hS i).1) ∈ newSet k S := (newEquiv k S hS i).2
        simp only [dif_pos hmem]
        congr 1)
    exact h.symm
  have hold_prod : (∏ a ∈ oldSet k S, f a) =
      (∏ a' : Idx (subInd k S), B (w' a') (a'.1)) := by
    rw [Finset.prod_subtype (oldSet k S) (fun a => Iff.rfl) f]
    have h := Fintype.prod_equiv (oldEquiv k S)
      (fun a' : Idx (subInd k S) => B (w' a') (a'.1))
      (fun a : {a : Idx k // a ∈ oldSet k S} => f a.1)
      (fun a' => by
        dsimp [f]
        unfold extendWord
        have hmem : (oldEquiv k S a').1 ∉ newSet k S := by
          have := (oldEquiv k S a').2
          rwa [mem_oldSet] at this
        simp only [dif_neg hmem]
        congr 1)
    exact h.symm
  calc
    (∏ a : Idx k, f a) = (∏ a ∈ newSet k S, f a) * (∏ a ∈ oldSet k S, f a) := by
      rw [← hsplit, hfil_new, hfil_old]
    _ = (∏ i : S, B (σ i).1 i.1) *
        (∏ a' : Idx (subInd k S), B (w' a') (a'.1)) := by rw [hnew_prod, hold_prod]

end Rec

namespace Rec

abbrev SubS (k : Fin 3 → ℕ) :=
  {S : Finset (Fin 3) // ∀ i ∈ S, 1 ≤ k i}

abbrev Triple (k : Fin 3 → ℕ) :=
  Σ S : SubS k, Equiv.Perm S.1 × validWord (subInd k S.1)

noncomputable def extendTriple (k : Fin 3 → ℕ) (t : Triple k) : validWord k :=
  ⟨extendWord k t.1.1 t.1.2 t.2.1 t.2.2.1,
    extendWord_valid k t.1.1 t.1.2 t.2.1 t.2.2⟩

noncomputable def tripleTerm (B : Three) (k : Fin 3 → ℕ) (t : Triple k) : ℂ :=
  (-1 : ℂ) ^ t.1.1.card * ((Equiv.Perm.sign t.2.1 : ℤ) : ℂ) *
    ∏ a : Idx k, B ((extendTriple k t).1 a) (a.1)

lemma recurrence_expand (B : Three) (k : Fin 3 → ℕ) :
    (∑ S : Finset (Fin 3),
      if hS : ∀ i ∈ S, 1 ≤ k i then
        (-1 : ℂ) ^ S.card * detMinor B S * wordCoeff B (subInd k S) else 0)
    = ∑ t : Triple k, tripleTerm B k t := by
  classical
  -- convert sum over subsets to sum over SubS
  have hsub : (∑ S : Finset (Fin 3),
      if hS : ∀ i ∈ S, 1 ≤ k i then
        (-1 : ℂ) ^ S.card * detMinor B S * wordCoeff B (subInd k S) else 0)
      = ∑ S : SubS k,
        (-1 : ℂ) ^ S.1.card * detMinor B S.1 * wordCoeff B (subInd k S.1) := by
    let p : Finset (Fin 3) → Prop := fun S => ∀ i ∈ S, 1 ≤ k i
    let f : Finset (Fin 3) → ℂ := fun S =>
      (-1 : ℂ) ^ S.card * detMinor B S * wordCoeff B (subInd k S)
    have h1 : (∑ S : Finset (Fin 3), if p S then f S else 0)
        = ∑ S ∈ (Finset.univ.filter p), f S := by
      rw [Finset.sum_filter]
    have h2 : (∑ S ∈ (Finset.univ.filter p), f S) = ∑ S : SubS k, f S.1 := by
      rw [Finset.sum_subtype (p := p) (s := Finset.univ.filter p) (fun S => by simp [p]) f]
    exact h1.trans h2
  rw [hsub]
  -- expand detMinor and wordCoeff
  have hterm : ∀ S : SubS k,
      (-1 : ℂ) ^ S.1.card * detMinor B S.1 * wordCoeff B (subInd k S.1)
      = ∑ σ : Equiv.Perm S.1, ∑ w' : validWord (subInd k S.1),
          (-1 : ℂ) ^ S.1.card * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Idx k, B (extendWord k S.1 S.2 σ w'.1 a) (a.1) := by
    intro S
    rw [detMinor_eq_sum, wordCoeff_eq_sum_valid]
    rw [show (-1 : ℂ) ^ S.1.card * ∑ σ : Equiv.Perm S.1,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : S.1, B (σ i).1 i.1
        = ∑ σ : Equiv.Perm S.1, (-1 : ℂ) ^ S.1.card *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : S.1, B (σ i).1 i.1) from
        Finset.mul_sum _ _ _]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w' _
    rw [prod_extendWord k S.1 S.2 σ w'.1 B]
    ring
  calc
    (∑ S : SubS k, (-1 : ℂ) ^ S.1.card * detMinor B S.1 * wordCoeff B (subInd k S.1))
      = ∑ S : SubS k, ∑ σ : Equiv.Perm S.1, ∑ w' : validWord (subInd k S.1),
          (-1 : ℂ) ^ S.1.card * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Idx k, B (extendWord k S.1 S.2 σ w'.1 a) (a.1) := by
        apply Finset.sum_congr rfl; intro S _; exact hterm S
    _ = ∑ t : Triple k, tripleTerm B k t := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro S _
        rw [Fintype.sum_prod_type]
        rfl

end Rec

namespace Rec

noncomputable def restrictOld (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (w : Idx k → Fin 3) : Idx (subInd k S) → Fin 3 :=
  fun a => w (embIdx k S a)

lemma restrictOld_extendWord (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S) (w' : Idx (subInd k S) → Fin 3) :
    restrictOld k S (extendWord k S hS σ w') = w' := by
  funext a
  unfold restrictOld
  have hnot : embIdx k S a ∉ newSet k S := by
    rw [mem_newSet]
    exact embIdx_notNew k S a
  unfold extendWord
  simp only [dif_neg hnot]
  have hsymm : (oldEquiv k S).symm ⟨embIdx k S a, by
      rw [mem_oldSet]; exact hnot⟩ = a := by
    apply (oldEquiv k S).injective
    apply Subtype.ext
    rfl
  rw [hsymm]

lemma newCopy_eq_of_mem_newSet (k : Fin 3 → ℕ) (S : Finset (Fin 3)) {a : Idx k}
    (ha : a ∈ newSet k S) :
    a = newCopy k a.1 (by
      have := (mem_newSet).mp ha
      have h1 := this.1
      -- need 1 ≤ k a.1 from a.2.isLt and val = k-1? Wait if k=0 impossible
      have hval := this.2
      have hlt := a.2.isLt
      omega) := by
  classical
  cases a with
  | mk i x =>
    unfold newCopy
    rw [Sigma.mk.inj_iff]
    refine ⟨rfl, heq_of_eq (Fin.ext ?_)⟩
    have hval := ((mem_newSet).mp ha).2
    exact hval

lemma extendWord_restrictOld (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S) (w : Idx k → Fin 3)
    (hcompat : ∀ i : S, w (newCopy k i.1 (hS i.1 i.2)) = (σ i : Fin 3)) :
    extendWord k S hS σ (restrictOld k S w) = w := by
  funext a
  by_cases hnew : a ∈ newSet k S
  · let i0 : S := ⟨a.1, ((mem_newSet).mp hnew).1⟩
    have hle : 1 ≤ k a.1 := hS a.1 i0.2
    unfold extendWord
    simp only [dif_pos hnew]
    change (σ i0 : Fin 3) = w a
    rw [← hcompat i0]
    have haeq : a = newCopy k a.1 hle := newCopy_eq_of_mem_newSet k S hnew
    exact congrArg w haeq.symm
  · unfold extendWord
    simp only [dif_neg hnew]
    unfold restrictOld
    have hmem : embIdx k S ((oldEquiv k S).symm ⟨a, by rw [mem_oldSet]; exact hnew⟩) = a := by
      have h := (oldEquiv k S).apply_symm_apply ⟨a, by rw [mem_oldSet]; exact hnew⟩
      exact congrArg Subtype.val h
    exact congrArg (fun x => w x) hmem

end Rec

namespace Rec

lemma wordCount_restrictOld_eq_subInd (k : Fin 3 → ℕ) (S : Finset (Fin 3))
    (hS : ∀ i ∈ S, 1 ≤ k i) (σ : Equiv.Perm S) (w : Idx k → Fin 3)
    (hw : ∀ j, wordCount w j = k j)
    (hcompat : ∀ i : S, w (newCopy k i.1 (hS i.1 i.2)) = (σ i : Fin 3)) :
    ∀ j, wordCount (restrictOld k S w) j = subInd k S j := by
  have hext : extendWord k S hS σ (restrictOld k S w) = w :=
    extendWord_restrictOld k S hS σ w hcompat
  intro j
  have hwc := wordCount_extend k S hS σ (restrictOld k S w) j
  rw [hext, hw j] at hwc
  by_cases hj : j ∈ S
  · simp only [subInd, if_pos hj]
    simp only [hj, if_true] at hwc
    have hle : 1 ≤ k j := hS j hj
    omega
  · simp only [subInd, if_neg hj]
    simp only [hj, if_false] at hwc
    exact hwc.symm

end Rec

namespace Rec

abbrev Compat (k : Fin 3 → ℕ) (w : validWord k) (S : SubS k) :=
  {σ : Equiv.Perm S.1 // ∀ i : S.1, w.1 (newCopy k i.1 (S.2 i.1 i.2)) = (σ i : Fin 3)}

lemma newCopy_mem_newSet' (k : Fin 3 → ℕ) (S : Finset (Fin 3)) (i : Fin 3)
    (hi : 1 ≤ k i) (hiS : i ∈ S) : newCopy k i hi ∈ newSet k S := by
  classical
  rw [mem_newSet]
  exact ⟨hiS, rfl⟩

noncomputable def fiberEquiv (k : Fin 3 → ℕ) (w : validWord k) :
    {t : Triple k // extendTriple k t = w} ≃ Σ S : SubS k, Compat k w S :=
  { toFun := fun t =>
      let S := t.1.1
      let σ := t.1.2.1
      let w' := t.1.2.2
      let hw := t.2
      ⟨S, ⟨σ, by
        intro i
        have hext : extendWord k S.1 S.2 σ w'.1 = w.1 := by
          simpa [extendTriple] using congrArg Subtype.val hw
        have hmem : newCopy k i.1 (S.2 i.1 i.2) ∈ newSet k S.1 :=
          newCopy_mem_newSet' k S.1 i.1 (S.2 i.1 i.2) i.2
        have hfun := congrFun hext (newCopy k i.1 (S.2 i.1 i.2))
        rw [← hfun]
        unfold extendWord
        rw [dif_pos hmem]
        congr 2⟩⟩
    invFun := fun a =>
      let S := a.1
      let σ := a.2.1
      let hcompat := a.2.2
      let w' : validWord (subInd k S.1) :=
        ⟨restrictOld k S.1 w.1,
          wordCount_restrictOld_eq_subInd k S.1 S.2 σ w.1 w.2 hcompat⟩
      ⟨⟨S, σ, w'⟩, by
        apply Subtype.ext
        apply extendWord_restrictOld k S.1 S.2 σ w.1 hcompat⟩
    left_inv := by
      intro t
      apply Subtype.ext
      rcases t with ⟨t, ht⟩
      rcases t with ⟨S, σ, w'⟩
      dsimp only
      rw [Sigma.mk.inj_iff]
      refine ⟨rfl, heq_of_eq ?_⟩
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        have hext : extendWord k S.1 S.2 σ w'.1 = w.1 := congrArg Subtype.val ht
        calc
          restrictOld k S.1 w.1 = restrictOld k S.1 (extendWord k S.1 S.2 σ w'.1) := by rw [hext]
          _ = w'.1 := restrictOld_extendWord k S.1 S.2 σ w'.1
    right_inv := by
      intro a
      rcases a with ⟨S, σ, hcompat⟩
      dsimp only }

end Rec

namespace Rec

lemma Aword_prod (k : Fin 3 → ℕ) (w : Idx k → Fin 3) (S : SubS k)
    (σ : Equiv.Perm S.1) :
    (∏ i : S.1, Aword k w (σ i).1 i.1) =
      if (∀ i : S.1, w (newCopy k i.1 (S.2 i.1 i.2)) = (σ i : Fin 3)) then 1 else 0 := by
  classical
  have hfactor : ∀ i : S.1, Aword k w (σ i).1 i.1 =
      if w (newCopy k i.1 (S.2 i.1 i.2)) = (σ i : Fin 3) then 1 else 0 := by
    intro i
    unfold Aword
    simp only [S.2 i.1 i.2, dif_pos, true_and]
  simp_rw [hfactor]
  rw [Finset.prod_boole]
  simp

lemma sum_compat_sign (k : Fin 3 → ℕ) (w : validWord k) (S : SubS k) :
    (∑ c : Compat k w S, ((Equiv.Perm.sign c.1 : ℤ) : ℂ)) =
      detMinor (Aword k w.1) S.1 := by
  classical
  rw [detMinor_eq_sum]
  let p : Equiv.Perm S.1 → Prop := fun σ =>
    ∀ i : S.1, w.1 (newCopy k i.1 (S.2 i.1 i.2)) = (σ i : Fin 3)
  have hP : ∀ σ : Equiv.Perm S.1,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : S.1, Aword k w.1 (σ i).1 i.1)
      = if p σ then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0 := by
    intro σ
    rw [Aword_prod]
    split_ifs <;> simp [p]
  simp_rw [hP]
  rw [← Finset.sum_filter]
  haveI : Fintype {σ : Equiv.Perm S.1 // p σ} := Subtype.fintype p
  have hsub := @Finset.sum_subtype (Equiv.Perm S.1) ℂ Complex.instAddCommMonoid
    p (Subtype.fintype p) (Finset.univ.filter p) (fun σ => by simp [p])
    (fun σ : Equiv.Perm S.1 => ((Equiv.Perm.sign σ : ℤ) : ℂ))
  exact hsub.symm

lemma fiber_sum (B : Three) (k : Fin 3 → ℕ) (w : validWord k) :
    (∑ t : {t : Triple k // extendTriple k t = w}, tripleTerm B k t.1)
    = (∏ a : Idx k, B (w.1 a) (a.1)) *
      (∑ S : SubS k, (-1 : ℂ) ^ S.1.card * detMinor (Aword k w.1) S.1) := by
  classical
  let g : (Σ S : SubS k, Compat k w S) → ℂ := fun a =>
    (-1 : ℂ) ^ a.1.1.card * ((Equiv.Perm.sign a.2.1 : ℤ) : ℂ) *
      ∏ x : Idx k, B (w.1 x) (x.1)
  have hsum : (∑ t : {t : Triple k // extendTriple k t = w}, tripleTerm B k t.1)
      = ∑ a : (Σ S : SubS k, Compat k w S), g a := by
    rw [Fintype.sum_equiv (fiberEquiv k w) (fun t => tripleTerm B k t.1) g]
    intro t
    have ht : extendTriple k t.1 = w := t.2
    dsimp [g]
    unfold tripleTerm
    rw [ht]
    rfl
  rw [hsum, Fintype.sum_sigma]
  calc
    (∑ S : SubS k, ∑ c : Compat k w S,
        (-1 : ℂ) ^ S.1.card * ((Equiv.Perm.sign c.1 : ℤ) : ℂ) *
          ∏ x : Idx k, B (w.1 x) (x.1))
      = ∑ S : SubS k, (∏ x : Idx k, B (w.1 x) (x.1)) *
          ((-1 : ℂ) ^ S.1.card *
            ∑ c : Compat k w S, ((Equiv.Perm.sign c.1 : ℤ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
    _ = ∑ S : SubS k, (∏ x : Idx k, B (w.1 x) (x.1)) *
          ((-1 : ℂ) ^ S.1.card * detMinor (Aword k w.1) S.1) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [sum_compat_sign k w S]
    _ = (∏ x : Idx k, B (w.1 x) (x.1)) *
          ∑ S : SubS k, (-1 : ℂ) ^ S.1.card * detMinor (Aword k w.1) S.1 := by
        rw [Finset.mul_sum]

end Rec

namespace Rec

lemma detMinor_Aword_eq_zero_of_not_hS (k : Fin 3 → ℕ) (w : Idx k → Fin 3)
    (S : Finset (Fin 3)) (hS : ¬ ∀ i ∈ S, 1 ≤ k i) :
    detMinor (Aword k w) S = 0 := by
  classical
  have hnotall : ∃ i ∈ S, ¬ 1 ≤ k i := by
    push_neg at hS
    obtain ⟨i, hiS, hik⟩ := hS
    exact ⟨i, hiS, by omega⟩
  obtain ⟨i, hiS, hik⟩ := hnotall
  let i0 : S := ⟨i, hiS⟩
  unfold detMinor
  apply Matrix.det_eq_zero_of_column_eq_zero i0
  intro j
  dsimp [i0]
  unfold Aword
  simp [hik]

lemma sum_subS_eq_det (k : Fin 3 → ℕ) (w : Idx k → Fin 3) :
    (∑ S : SubS k, (-1 : ℂ) ^ S.1.card * detMinor (Aword k w) S.1)
    = (1 - Aword k w).det := by
  classical
  rw [det_one_sub_eq_sum_minors]
  let p : Finset (Fin 3) → Prop := fun S => ∀ i ∈ S, 1 ≤ k i
  let f : Finset (Fin 3) → ℂ := fun S => (-1 : ℂ) ^ S.card * detMinor (Aword k w) S
  have hzero : ∀ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => ¬ p S)), f S = 0 := by
    intro S hS
    have hp : ¬ p S := (Finset.mem_filter.mp hS).2
    simp only [f]
    rw [detMinor_Aword_eq_zero_of_not_hS k w S hp, mul_zero]
  have hsplit : (∑ S : Finset (Fin 3), f S)
      = ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin 3) => p S)), f S := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin 3)))) (p := p) (f := f)]
    rw [Finset.sum_eq_zero hzero]
    simp
  have hsub := @Finset.sum_subtype (Finset (Fin 3)) ℂ Complex.instAddCommMonoid
    p (Subtype.fintype p) (Finset.univ.filter p) (fun S => by simp [p]) f
  rw [hsplit, hsub]

end Rec

namespace Rec

lemma Aword_col_sum (k : Fin 3 → ℕ) (w : validWord k) {j : Fin 3} (hj : 1 ≤ k j) :
    (∑ i : Fin 3, Aword k w.1 i j * (if 1 ≤ k i then (1 : ℂ) else 0)) = 1 := by
  classical
  let lab := w.1 (newCopy k j hj)
  have hpos : 1 ≤ wordCount w.1 lab := by
    unfold wordCount
    have hmem : newCopy k j hj ∈ (Finset.univ : Finset (Idx k)) := Finset.mem_univ _
    have hnonneg : ∀ a ∈ (Finset.univ : Finset (Idx k)),
        0 ≤ (if w.1 a = lab then (1 : ℕ) else 0) := by
      intro a _; split_ifs <;> omega
    have hterm : (if w.1 (newCopy k j hj) = lab then (1 : ℕ) else 0) = 1 := by
      simp [lab]
    calc
      1 = (if w.1 (newCopy k j hj) = lab then (1 : ℕ) else 0) := hterm.symm
      _ ≤ ∑ a : Idx k, if w.1 a = lab then (1 : ℕ) else 0 :=
        Finset.single_le_sum hnonneg hmem
  have hlab : 1 ≤ k lab := by
    have hw := w.2 lab
    omega
  have hA : ∀ i : Fin 3, Aword k w.1 i j = if lab = i then 1 else 0 := by
    intro i
    unfold Aword
    simp [hj, lab]
  simp_rw [hA]
  rw [Finset.sum_eq_single lab]
  · simp [hlab]
  · intro i _ hne
    have hne' : lab ≠ i := fun h => hne h.symm
    simp [hne']
  · intro h; simp at h

lemma det_one_sub_Aword_eq_zero (k : Fin 3 → ℕ) (w : validWord k)
    (hk : k ≠ fun _ : Fin 3 => 0) :
    (1 - Aword k w.1).det = 0 := by
  classical
  let I := Finset.univ.filter (fun i : Fin 3 => 1 ≤ k i)
  have hI : I.Nonempty := by
    by_contra h
    apply hk
    funext i
    have hi : i ∉ I := by
      intro hmem
      exact h ⟨i, hmem⟩
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  let v : Fin 3 → ℂ := fun i => if i ∈ I then 1 else 0
  have hvne : v ≠ 0 := by
    intro h
    obtain ⟨i, hiI⟩ := hI
    have := congrFun h i
    simp [v, hiI] at this
  have hAcol : (Aword k w.1)ᵀ *ᵥ v = v := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases hj : 1 ≤ k j
    · have hvj : v j = 1 := by simp [v, I, hj]
      rw [hvj]
      have hsum := Aword_col_sum k w hj
      simpa [v, I] using hsum
    · have hvj : v j = 0 := by simp [v, I, hj]
      rw [hvj]
      apply Finset.sum_eq_zero
      intro i _
      have h0 : Aword k w.1 i j = 0 := by
        unfold Aword
        simp [hj]
      simp [h0]
  have hker : ((1 - Aword k w.1)ᵀ) *ᵥ v = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
      Matrix.one_mulVec, hAcol, sub_self]
  have hdetT : ((1 - Aword k w.1)ᵀ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hker⟩
  rw [← Matrix.det_transpose]
  exact hdetT

end Rec

namespace Rec

lemma wordCoeff_zero (B : Three) : wordCoeff B (fun _ : Fin 3 => (0 : ℕ)) = 1 := by
  classical
  have hempty : IsEmpty (Idx (fun _ : Fin 3 => (0 : ℕ))) := by
    constructor; rintro ⟨i, a⟩; exact Fin.elim0 a
  haveI : Unique (Idx (fun _ : Fin 3 => (0 : ℕ)) → Fin 3) :=
    { default := fun a => isEmptyElim a
      uniq := fun f => funext fun a => isEmptyElim a }
  rw [wordCoeff]
  rw [Fintype.sum_unique]
  simp [wordCount]

lemma recurrence_zero (B : Three) (k : Fin 3 → ℕ) :
    (∑ S : Finset (Fin 3),
      if hS : ∀ i ∈ S, 1 ≤ k i then
        (-1 : ℂ) ^ S.card * detMinor B S * wordCoeff B (subInd k S) else 0)
    = if k = (fun _ : Fin 3 => (0 : ℕ)) then 1 else 0 := by
  classical
  by_cases hk : k = (fun _ : Fin 3 => (0 : ℕ))
  · subst k
    rw [if_pos rfl]
    rw [Finset.sum_eq_single ∅]
    · have hsub : subInd (fun _ : Fin 3 => (0 : ℕ)) ∅ = (fun _ : Fin 3 => (0 : ℕ)) := by
        funext i; simp [subInd]
      simp [detMinor, hsub, wordCoeff_zero]
    · intro S _ hS
      have hnot : ¬ (∀ i ∈ S, 1 ≤ (fun _ : Fin 3 => (0 : ℕ)) i) := by
        intro h
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hle := h i hi
        simp at hle
      rw [dif_neg hnot]
    · intro h; simp at h
  · rw [if_neg hk]
    rw [recurrence_expand B k]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Triple k)))
      (t := (Finset.univ : Finset (validWord k)))
      (g := extendTriple k)
      (fun t _ => Finset.mem_univ _)
      (fun t => tripleTerm B k t)
    rw [← hfiber]
    apply Finset.sum_eq_zero
    intro w _
    have hinner : (∑ t ∈ (Finset.univ : Finset (Triple k)).filter (fun t => extendTriple k t = w),
        tripleTerm B k t)
        = (∏ a : Idx k, B (w.1 a) (a.1)) *
          (∑ S : SubS k, (-1 : ℂ) ^ S.1.card * detMinor (Aword k w.1) S.1) := by
      have hsub := @Finset.sum_subtype (Triple k) ℂ Complex.instAddCommMonoid
        (fun t : Triple k => extendTriple k t = w) (Subtype.fintype _)
        ((Finset.univ : Finset (Triple k)).filter (fun t => extendTriple k t = w))
        (fun t => by simp) (fun t => tripleTerm B k t)
      rw [hsub]
      exact fiber_sum B k w
    rw [hinner, sum_subS_eq_det k w.1, det_one_sub_Aword_eq_zero k w hk, mul_zero]

end Rec

namespace Rec

abbrev BlockA (k : Fin 3 → ℕ) (w : validWord k) (j : Fin 3) :=
  {a : Idx k // w.1 a = j}

abbrev BlockB (k : Fin 3 → ℕ) (j : Fin 3) :=
  {a : Idx k // a.1 = j}

lemma card_BlockA (k : Fin 3 → ℕ) (w : validWord k) (j : Fin 3) :
    Fintype.card (BlockA k w j) = k j := by
  classical
  have h := w.2 j
  unfold wordCount at h
  rw [← h, Fintype.card_subtype, Finset.card_filter]

lemma card_BlockB (k : Fin 3 → ℕ) (j : Fin 3) :
    Fintype.card (BlockB k j) = k j := by
  classical
  let e : BlockB k j ≃ Fin (k j) :=
    { toFun := fun a => a.2 ▸ a.1.2
      invFun := fun x => ⟨⟨j, x⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨i, x⟩, hi⟩
        cases hi
        rfl
      right_inv := by
        intro x
        rfl }
  rw [Fintype.card_congr e]
  simp

noncomputable def wordPerm (k : Fin 3 → ℕ) (w : validWord k) : Idx k ≃ Idx k :=
  let eA : Idx k ≃ (Σ j : Fin 3, BlockA k w j) :=
    { toFun := fun a => ⟨w.1 a, ⟨a, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := by intro a; rfl
      right_inv := by
        rintro ⟨j, ⟨b, hb⟩⟩
        cases hb
        rfl }
  let eB : (Σ j : Fin 3, BlockB k j) ≃ Idx k :=
    { toFun := fun x => x.2.1
      invFun := fun a => ⟨a.1, ⟨a, rfl⟩⟩
      left_inv := by
        rintro ⟨j, ⟨b, hb⟩⟩
        cases hb
        rfl
      right_inv := by intro a; rfl }
  let eMid : (Σ j : Fin 3, BlockA k w j) ≃ (Σ j : Fin 3, BlockB k j) :=
    Equiv.sigmaCongrRight fun j =>
      Fintype.equivOfCardEq (by rw [card_BlockA, card_BlockB])
  eA.trans (eMid.trans eB)

lemma wordPerm_first (k : Fin 3 → ℕ) (w : validWord k) (a : Idx k) :
    (wordPerm k w a).1 = w.1 a := by
  classical
  unfold wordPerm
  simp only [Equiv.trans_apply]
  change (Fintype.equivOfCardEq (by rw [card_BlockA, card_BlockB] :
      Fintype.card (BlockA k w (w.1 a)) = Fintype.card (BlockB k (w.1 a)))
      ⟨a, rfl⟩).1.1 = w.1 a
  exact (Fintype.equivOfCardEq (by rw [card_BlockA, card_BlockB] :
      Fintype.card (BlockA k w (w.1 a)) = Fintype.card (BlockB k (w.1 a)))
      ⟨a, rfl⟩).2

lemma card_permFiber (k : Fin 3 → ℕ) (w : validWord k) :
    Fintype.card {σ : Equiv.Perm (Idx k) // ∀ a, (σ a).1 = w.1 a}
      = ∏ j : Fin 3, Nat.factorial (k j) := by
  classical
  let f : Idx k → Fin 3 := fun a => a.1
  let e1 : {σ : Equiv.Perm (Idx k) // ∀ a, (σ a).1 = w.1 a}
      ≃ {σ : Equiv.Perm (Idx k) // f ∘ σ = w.1} :=
    Equiv.subtypeEquivRight (fun σ => by
      constructor
      · intro h; funext a; exact h a
      · intro h a; exact congrFun h a)
  let τ : Idx k ≃ Idx k := wordPerm k w
  have hτ : f ∘ τ = w.1 := by
    funext b
    exact wordPerm_first k w b
  have hw : w.1 ∘ τ.symm = f := by
    funext a
    have h := congrFun hτ (τ.symm a)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  let e2 : {σ : Equiv.Perm (Idx k) // f ∘ σ = w.1}
      ≃ {g : Equiv.Perm (Idx k) // f ∘ g = f} :=
    { toFun := fun σ =>
        ⟨σ.1 * τ.symm, by
          funext a
          change f (σ.1 (τ.symm a)) = f a
          have h := congrFun σ.2 (τ.symm a)
          simp only [Function.comp_apply] at h
          rw [h]
          exact congrFun hw a⟩
      invFun := fun g =>
        ⟨g.1 * τ, by
          funext a
          change f (g.1 (τ a)) = w.1 a
          have h := congrFun g.2 (τ a)
          simp only [Function.comp_apply] at h
          rw [h]
          exact congrFun hτ a⟩
      left_inv := by
        intro σ
        apply Subtype.ext
        apply Equiv.ext
        intro a
        simp [Equiv.Perm.mul_apply]
      right_inv := by
        intro g
        apply Subtype.ext
        apply Equiv.ext
        intro a
        simp [Equiv.Perm.mul_apply] }
  have hcard1 : Fintype.card {σ : Equiv.Perm (Idx k) // ∀ a, (σ a).1 = w.1 a}
      = Fintype.card {g : Equiv.Perm (Idx k) // f ∘ g = f} := by
    rw [Fintype.card_congr e1, Fintype.card_congr e2]
  rw [hcard1, DomMulAct.stabilizer_card f]
  apply Finset.prod_congr rfl
  intro j _
  have hBj : Fintype.card {a : Idx k // f a = j} = k j := by
    have := card_BlockB k j
    simpa [BlockB, f] using this
  rw [hBj]

end Rec

namespace Rec

def matK (B : Three) (k : Fin 3 → ℕ) : Matrix (Idx k) (Idx k) ℂ :=
  fun a b => B (a.1) (b.1)

lemma permToWord_valid (k : Fin 3 → ℕ) (σ : Equiv.Perm (Idx k)) :
    ∀ j, wordCount (fun a => (σ a).1) j = k j := by
  classical
  intro j
  unfold wordCount
  have hsum := Equiv.sum_comp σ (fun b : Idx k => if b.1 = j then (1 : ℕ) else 0)
  change (∑ a : Idx k, if (σ a).1 = j then (1 : ℕ) else 0) = k j
  rw [hsum]
  have hcard := card_BlockB k j
  rw [← hcard, Fintype.card_subtype]
  rw [Finset.card_filter]

noncomputable def permToWord (k : Fin 3 → ℕ) (σ : Equiv.Perm (Idx k)) : validWord k :=
  ⟨fun a => (σ a).1, permToWord_valid k σ⟩

lemma permanent_eq_factorial_mul_wordCoeff (B : Three) (k : Fin 3 → ℕ) :
    (matK B k).permanent =
      ((∏ j : Fin 3, Nat.factorial (k j) : ℕ) : ℂ) * wordCoeff B k := by
  classical
  rw [Matrix.permanent, wordCoeff_eq_sum_valid]
  change (∑ σ : Equiv.Perm (Idx k), ∏ a : Idx k, B ((σ a).1) (a.1))
      = ((∏ j : Fin 3, Nat.factorial (k j) : ℕ) : ℂ) *
          ∑ w : validWord k, ∏ a : Idx k, B (w.1 a) (a.1)
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Idx k))))
    (t := (Finset.univ : Finset (validWord k)))
    (g := permToWord k)
    (fun σ _ => Finset.mem_univ _)
    (fun σ => ∏ a : Idx k, B ((σ a).1) (a.1))
  rw [← hfiber]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hinner : (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Idx k))).filter
        (fun σ => permToWord k σ = w),
        ∏ a : Idx k, B ((σ a).1) (a.1))
      = ((∏ j : Fin 3, Nat.factorial (k j) : ℕ) : ℂ) *
          ∏ a : Idx k, B (w.1 a) (a.1) := by
    let e : {σ : Equiv.Perm (Idx k) // permToWord k σ = w}
        ≃ {σ : Equiv.Perm (Idx k) // ∀ a, (σ a).1 = w.1 a} :=
      Equiv.subtypeEquivRight (fun σ => by
        constructor
        · intro h a
          have hf : (fun a => (σ a).1) = w.1 := congrArg Subtype.val h
          exact congrFun hf a
        · intro h
          apply Subtype.ext
          funext a
          exact h a)
    have hsum1 : (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Idx k))).filter
          (fun σ => permToWord k σ = w),
          ∏ a : Idx k, B ((σ a).1) (a.1))
        = ∑ σ : {σ : Equiv.Perm (Idx k) // permToWord k σ = w},
            ∏ a : Idx k, B ((σ.1 a).1) (a.1) := by
      have hsub := @Finset.sum_subtype (Equiv.Perm (Idx k)) ℂ Complex.instAddCommMonoid
        (fun σ : Equiv.Perm (Idx k) => permToWord k σ = w) (Subtype.fintype _)
        ((Finset.univ : Finset (Equiv.Perm (Idx k))).filter (fun σ => permToWord k σ = w))
        (fun σ => by simp) (fun σ => ∏ a : Idx k, B ((σ a).1) (a.1))
      exact hsub
    rw [hsum1, Fintype.sum_equiv e (fun σ : {σ : Equiv.Perm (Idx k) // permToWord k σ = w} =>
        ∏ a : Idx k, B ((σ.1 a).1) (a.1))
        (fun σ : {σ : Equiv.Perm (Idx k) // ∀ a, (σ a).1 = w.1 a} =>
          ∏ a : Idx k, B (w.1 a) (a.1))
        (fun σ => by
          have hf : (fun a => (σ.1 a).1) = w.1 := congrArg Subtype.val σ.2
          apply Finset.prod_congr rfl
          intro a _
          rw [congrFun hf a])]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc := card_permFiber k w
    rw [hc]
  exact hinner

end Rec

namespace TensorLemma
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def M (v : ι → Fin 3 → ℂ) : Matrix ι ι ℂ := fun a b => ∑ l : Fin 3, v a l * star (v b l)
def T (v : ι → Fin 3 → ℂ) (w : ι → Fin 3) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∏ a : ι, v (σ a) (w a)

lemma sum_perm_prod_eq (M : Matrix ι ι ℂ) :
    (∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∏ a : ι, M (σ a) (τ a))
      = (Fintype.card ι).factorial * M.permanent := by
  classical
  have hinner : ∀ σ : Equiv.Perm ι,
      (∑ τ : Equiv.Perm ι, ∏ a : ι, M (σ a) (τ a))
      = ∑ π : Equiv.Perm ι, ∏ b : ι, M b (π b) := by
    intro σ
    let e : Equiv.Perm ι ≃ Equiv.Perm ι :=
      { toFun := fun τ => τ * σ.symm
        invFun := fun π => π * σ
        left_inv := by
          intro τ
          apply Equiv.ext
          intro a
          simp [Equiv.Perm.mul_apply]
        right_inv := by
          intro π
          apply Equiv.ext
          intro a
          simp [Equiv.Perm.mul_apply] }
    rw [Fintype.sum_equiv e (fun τ => ∏ a, M (σ a) (τ a))
      (fun π => ∏ b, M b (π b)) ?_]
    intro τ
    have hcomp : ∏ a : ι, M (σ a) (τ a) = ∏ b : ι, M b ((τ * σ.symm) b) := by
      rw [← Equiv.prod_comp σ (fun b => M b ((τ * σ.symm) b))]
      apply Finset.prod_congr rfl
      intro a _
      have h : (τ * σ.symm) (σ a) = τ a := by
        simp [Equiv.Perm.mul_apply]
      rw [h]
    simpa [e] using hcomp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm]
  congr 1
  rw [← Matrix.permanent_transpose]
  unfold Matrix.permanent
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.prod_congr rfl
  intro b _
  rfl

lemma tensor_norm (v : ι → Fin 3 → ℂ) :
    ((∑ w : ι → Fin 3, Complex.normSq (T v w)) : ℂ) =
      (Fintype.card ι).factorial * (M v).permanent := by
  classical
  have h1 : ((∑ w : ι → Fin 3, Complex.normSq (T v w)) : ℂ)
      = ∑ w : ι → Fin 3, T v w * star (T v w) := by
    apply Finset.sum_congr rfl
    intro w _
    exact (Complex.mul_conj (T v w)).symm
  rw [h1]
  have hconj : ∀ w : ι → Fin 3,
      star (T v w) = ∑ τ : Equiv.Perm ι, ∏ a : ι, star (v (τ a) (w a)) := by
    intro w
    unfold T
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [star_prod]
  simp_rw [hconj]
  have hdist : ∀ w : ι → Fin 3,
      (∑ σ : Equiv.Perm ι, ∏ a, v (σ a) (w a)) *
        (∑ τ : Equiv.Perm ι, ∏ a, star (v (τ a) (w a)))
      = ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
          ∏ a : ι, (v (σ a) (w a) * star (v (τ a) (w a))) := by
    intro w
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Finset.prod_mul_distrib]
  simp only [T]
  simp_rw [hdist]
  have hswap1 : (∑ w : ι → Fin 3, ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      ∏ a : ι, (v (σ a) (w a) * star (v (τ a) (w a))))
      = ∑ σ : Equiv.Perm ι, ∑ w : ι → Fin 3, ∑ τ : Equiv.Perm ι,
      ∏ a : ι, (v (σ a) (w a) * star (v (τ a) (w a))) := by
    rw [Finset.sum_comm]
  rw [hswap1]
  have hswap2 : ∀ σ : Equiv.Perm ι,
      (∑ w : ι → Fin 3, ∑ τ : Equiv.Perm ι,
        ∏ a : ι, (v (σ a) (w a) * star (v (τ a) (w a))))
      = ∑ τ : Equiv.Perm ι, ∑ w : ι → Fin 3,
        ∏ a : ι, (v (σ a) (w a) * star (v (τ a) (w a))) := by
    intro σ; rw [Finset.sum_comm]
  simp_rw [hswap2]
  have hprod : ∀ σ τ : Equiv.Perm ι,
      (∑ w : ι → Fin 3, ∏ a : ι, (v (σ a) (w a) * star (v (τ a) (w a))))
      = ∏ a : ι, M v (σ a) (τ a) := by
    intro σ τ
    exact (Fintype.prod_sum (f := fun a l => v (σ a) l * star (v (τ a) l))).symm
  simp_rw [hprod]
  exact sum_perm_prod_eq (M v)

end TensorLemma


namespace Rec

lemma wordCoeff_psd_nonneg (B : Three) (hB : B.PosSemidef) (k : Fin 3 → ℕ) :
    0 ≤ (wordCoeff B k).re ∧ (wordCoeff B k).im = 0 := by
  classical
  let G : Three := CFC.sqrt B
  have hGnonneg : 0 ≤ G := CFC.sqrt_nonneg B
  have hGpsd : G.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hGnonneg
  have hGherm : G.IsHermitian := hGpsd.isHermitian
  have hGG : G * G = B := by
    have := CFC.sqrt_mul_sqrt_self B hB.nonneg
    simpa [G] using this
  let v : Idx k → Fin 3 → ℂ := fun a l => G a.1 l
  have hM : TensorLemma.M v = matK B k := by
    ext a b
    unfold TensorLemma.M matK
    change (∑ l : Fin 3, v a l * star (v b l)) = B a.1 b.1
    dsimp [v]
    have hstar : ∀ i j, (starRingEnd ℂ) (G i j) = G j i := by
      intro i j
      have h := congrFun (congrFun hGherm.eq j) i
      simpa [Matrix.conjTranspose_apply] using h
    rw [← hGG, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [hstar b.1 l]
  let S : ℝ := ∑ w : Idx k → Fin 3, Complex.normSq (TensorLemma.T v w)
  have hS : 0 ≤ S := Finset.sum_nonneg fun w _ => Complex.normSq_nonneg _
  have hSc : (S : ℂ) = ∑ w : Idx k → Fin 3, (Complex.normSq (TensorLemma.T v w) : ℂ) := by
    simp [S, Complex.ofReal_sum]
  have htensor := TensorLemma.tensor_norm v
  rw [hM, permanent_eq_factorial_mul_wordCoeff B k] at htensor
  let D : ℕ := (Fintype.card (Idx k)).factorial * ∏ j : Fin 3, Nat.factorial (k j)
  have hDpos : 0 < D := by
    dsimp [D]
    exact Nat.mul_pos (Nat.factorial_pos _)
      (Finset.prod_pos fun j _ => Nat.factorial_pos _)
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDpos)
  have htensor' : (D : ℂ) * wordCoeff B k = (S : ℂ) := by
    rw [hSc, htensor]
    have hDcast : ((D : ℕ) : ℂ) = ((Fintype.card (Idx k)).factorial : ℂ) *
        ((∏ j : Fin 3, Nat.factorial (k j) : ℕ) : ℂ) := by
      simp [D, Nat.cast_mul, Nat.cast_prod]
    rw [hDcast]
    ring
  have hword : wordCoeff B k = ((S / (D : ℝ)) : ℂ) := by
    apply mul_left_cancel₀ hDne
    rw [htensor']
    have hDrealne : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDpos)
    change (S : ℂ) = (D : ℂ) * ((S / (D : ℝ)) : ℂ)
    rw [show (D : ℂ) = ((D : ℝ) : ℂ) by simp]
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
    rw [Complex.ofReal_inj]
    field_simp [hDrealne]
  constructor
  · rw [hword]
    simpa using div_nonneg hS (Nat.cast_nonneg D)
  · rw [hword]
    simp

end Rec

abbrev Idx3 := Fin 3 → ℕ
noncomputable def toFinsupp (k : Idx3) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm k
@[simp] lemma toFinsupp_apply (k : Idx3) (i : Fin 3) : toFinsupp k i = k i := rfl
lemma toFinsupp_inj : Function.Injective toFinsupp := by
  intro a b h
  have h' := congrArg (fun f : Fin 3 →₀ ℕ => (Finsupp.equivFunOnFinite f : Fin 3 → ℕ)) h
  simpa [toFinsupp] using h'

def box (k : Idx3) : Finset Idx3 :=
  Fintype.piFinset (fun i : Fin 3 => Finset.range (k i + 1))

lemma mem_box {k a : Idx3} : a ∈ box k ↔ ∀ i, a i ≤ k i := by
  simp [box, Fintype.mem_piFinset]

lemma coeff_mul_eq_seriesMul (p q : MvPolynomial (Fin 3) ℂ) (k : Idx3) :
    (p * q).coeff (toFinsupp k) =
      ∑ a ∈ box k, p.coeff (toFinsupp a) * q.coeff (toFinsupp (fun i => k i - a i)) := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hbij := Finset.sum_bij
    (s := Finset.HasAntidiagonal.antidiagonal (toFinsupp k))
    (t := box k)
    (i := fun x _ => (Finsupp.equivFunOnFinite x.1 : Idx3))
    (f := fun x => p.coeff x.1 * q.coeff x.2)
    (g := fun a => p.coeff (toFinsupp a) * q.coeff (toFinsupp (fun i => k i - a i)))
    (by
      intro x hx
      have hsum : x.1 + x.2 = toFinsupp k := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      rw [mem_box]
      intro i
      have hle : x.1 i ≤ (toFinsupp k) i := by
        rw [← hsum]
        exact Nat.le_add_right _ _
      simpa using hle)
    (by
      intro x1 hx1 x2 hx2 heq
      apply Prod.ext
      · apply Finsupp.ext
        intro i
        have := congrFun heq i
        simpa using this
      · have h1 : x1.1 + x1.2 = toFinsupp k :=
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hx1)
        have h2 : x2.1 + x2.2 = toFinsupp k :=
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hx2)
        have hfirst : x1.1 = x2.1 := by
          apply Finsupp.ext
          intro i
          have := congrFun heq i
          simpa using this
        rw [hfirst] at h1
        exact add_left_cancel (h1.trans h2.symm))
    (by
      intro a ha
      refine ⟨(toFinsupp a, toFinsupp (fun i => k i - a i)), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        apply Finsupp.ext
        intro i
        simp only [Finsupp.add_apply, toFinsupp_apply]
        have hle : a i ≤ k i := (mem_box.mp ha) i
        omega
      · change (Finsupp.equivFunOnFinite (toFinsupp a) : Idx3) = a
        exact Equiv.apply_symm_apply Finsupp.equivFunOnFinite a)
    (by
      intro x hx
      have hsum : x.1 + x.2 = toFinsupp k :=
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      change p.coeff x.1 * q.coeff x.2 =
        p.coeff (toFinsupp (Finsupp.equivFunOnFinite x.1 : Idx3)) *
        q.coeff (toFinsupp (fun i => k i - (Finsupp.equivFunOnFinite x.1 : Idx3) i))
      have hfirst : toFinsupp (Finsupp.equivFunOnFinite x.1 : Idx3) = x.1 := by
        exact Equiv.symm_apply_apply Finsupp.equivFunOnFinite x.1
      have hsecond : toFinsupp (fun i => k i - (Finsupp.equivFunOnFinite x.1 : Idx3) i) = x.2 := by
        apply Finsupp.ext
        intro i
        have h := congrArg (fun f : Fin 3 →₀ ℕ => f i) hsum
        simp only [Finsupp.add_apply, toFinsupp_apply] at h
        simp only [toFinsupp_apply]
        change k i - x.1 i = x.2 i
        omega
      rw [hfirst, hsecond])
  rw [← hbij]



namespace SeriesAux

def totalDeg (k : Fin 3 → ℕ) : ℕ := ∑ i, k i

def seriesMul (f g : (Fin 3 → ℕ) → ℂ) (k : Fin 3 → ℕ) : ℂ :=
  ∑ a ∈ box k, f a * g (fun i => k i - a i)

def delta0 : (Fin 3 → ℕ) → ℂ := fun k => if k = (fun _ : Fin 3 => (0 : ℕ)) then 1 else 0

def detCoeff (B : Three) (k : Fin 3 → ℕ) : ℂ :=
  ∑ S : Finset (Fin 3),
    if (∀ i, k i = if i ∈ S then 1 else 0) then
      (-1 : ℂ) ^ S.card * detMinor B S else 0

lemma sub_indicator_eq_subInd {k : Fin 3 → ℕ} (S : Finset (Fin 3)) :
    (fun i => k i - (if i ∈ S then 1 else 0)) = subInd k S := by
  funext i
  by_cases hi : i ∈ S <;> simp [subInd, hi]

lemma seriesMul_detCoeff_wordCoeff (B : Three) (k : Fin 3 → ℕ) :
    seriesMul (detCoeff B) (wordCoeff B) k = delta0 k := by
  classical
  unfold delta0
  rw [← Rec.recurrence_zero B k]
  unfold seriesMul detCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : ∀ i ∈ S, 1 ≤ k i
  · rw [dif_pos hS]
    let a0 : Fin 3 → ℕ := fun i => if i ∈ S then 1 else 0
    have ha0 : a0 ∈ box k := by
      rw [mem_box]
      intro i
      by_cases hi : i ∈ S
      · simp [a0, hi, hS i hi]
      · simp [a0, hi]
    rw [Finset.sum_eq_single a0]
    · have hcond : (∀ i, a0 i = if i ∈ S then 1 else 0) := fun _ => rfl
      rw [if_pos hcond]
      congr 2
      exact sub_indicator_eq_subInd (k := k) S
    · intro a _ hne
      have hnot : ¬ (∀ i, a i = if i ∈ S then 1 else 0) := by
        intro h
        exact hne (funext h)
      rw [if_neg hnot, zero_mul]
    · intro h; exact absurd ha0 h
  · rw [dif_neg hS]
    apply Finset.sum_eq_zero
    intro a ha
    have hnot : ¬ (∀ i, a i = if i ∈ S then 1 else 0) := by
      intro h
      apply hS
      intro i hi
      have hle : a i ≤ k i := (mem_box.mp ha) i
      have hai : a i = 1 := by simp [h i, hi]
      omega
    rw [if_neg hnot, zero_mul]

end SeriesAux

namespace SeriesAux

noncomputable def toSeries (f : (Fin 3 → ℕ) → ℂ) : MvPowerSeries (Fin 3) ℂ :=
  fun d => f (Finsupp.equivFunOnFinite d)

lemma toSeries_apply (f : (Fin 3 → ℕ) → ℂ) (d : Fin 3 →₀ ℕ) :
    toSeries f d = f (Finsupp.equivFunOnFinite d) := rfl

lemma toSeries_toFinsupp (f : (Fin 3 → ℕ) → ℂ) (k : Fin 3 → ℕ) :
    toSeries f (toFinsupp k) = f k := by
  simp [toSeries, toFinsupp]

lemma toSeries_injective : Function.Injective toSeries := by
  intro f g h
  funext k
  have := congrFun h (toFinsupp k)
  simpa [toSeries_toFinsupp] using this

lemma coeff_mul_toSeries (f g : (Fin 3 → ℕ) → ℂ) (k : Fin 3 → ℕ) :
    MvPowerSeries.coeff (toFinsupp k) (toSeries f * toSeries g) = seriesMul f g k := by
  classical
  rw [MvPowerSeries.coeff_mul]
  unfold seriesMul
  have hbij := Finset.sum_bij
    (s := Finset.HasAntidiagonal.antidiagonal (toFinsupp k))
    (t := box k)
    (i := fun x _ => (Finsupp.equivFunOnFinite x.1 : Fin 3 → ℕ))
    (f := fun x => MvPowerSeries.coeff x.1 (toSeries f) *
      MvPowerSeries.coeff x.2 (toSeries g))
    (g := fun a => f a * g (fun i => k i - a i))
    (by
      intro x hx
      have hsum : x.1 + x.2 = toFinsupp k := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      rw [mem_box]
      intro i
      have hle : x.1 i ≤ (toFinsupp k) i := by
        rw [← hsum]
        exact Nat.le_add_right _ _
      simpa using hle)
    (by
      intro x1 hx1 x2 hx2 heq
      apply Prod.ext
      · apply Finsupp.ext
        intro i
        have := congrFun heq i
        simpa using this
      · have h1 : x1.1 + x1.2 = toFinsupp k :=
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hx1)
        have h2 : x2.1 + x2.2 = toFinsupp k :=
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hx2)
        have hfirst : x1.1 = x2.1 := by
          apply Finsupp.ext
          intro i
          have := congrFun heq i
          simpa using this
        rw [hfirst] at h1
        exact add_left_cancel (h1.trans h2.symm))
    (by
      intro a ha
      refine ⟨(toFinsupp a, toFinsupp (fun i => k i - a i)), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        apply Finsupp.ext
        intro i
        simp only [Finsupp.add_apply, toFinsupp_apply]
        have hle : a i ≤ k i := (mem_box.mp ha) i
        omega
      · change (Finsupp.equivFunOnFinite (toFinsupp a) : Fin 3 → ℕ) = a
        exact Equiv.apply_symm_apply Finsupp.equivFunOnFinite a)
    (by
      intro x hx
      have hsum : x.1 + x.2 = toFinsupp k :=
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
      change MvPowerSeries.coeff x.1 (toSeries f) * MvPowerSeries.coeff x.2 (toSeries g) =
        f (Finsupp.equivFunOnFinite x.1) *
        g (fun i => k i - (Finsupp.equivFunOnFinite x.1 : Fin 3 → ℕ) i)
      have hfirst : toFinsupp (Finsupp.equivFunOnFinite x.1 : Fin 3 → ℕ) = x.1 := by
        exact Equiv.symm_apply_apply Finsupp.equivFunOnFinite x.1
      have hsecond : toFinsupp (fun i => k i - (Finsupp.equivFunOnFinite x.1 : Fin 3 → ℕ) i) = x.2 := by
        apply Finsupp.ext
        intro i
        have h := congrArg (fun f : Fin 3 →₀ ℕ => f i) hsum
        simp only [Finsupp.add_apply, toFinsupp_apply] at h
        simp only [toFinsupp_apply]
        change k i - x.1 i = x.2 i
        omega
      have hc1 : MvPowerSeries.coeff x.1 (toSeries f) = f (Finsupp.equivFunOnFinite x.1) := by
        rw [← hfirst]; exact toSeries_toFinsupp f _
      have hc2 : MvPowerSeries.coeff x.2 (toSeries g) = g (Finsupp.equivFunOnFinite x.2) := by
        rw [← hsecond]; exact toSeries_toFinsupp g _
      rw [hc1, hc2]
      congr 2
      funext i
      have h := congrArg (fun f : Fin 3 →₀ ℕ => f i) hsum
      simp only [Finsupp.add_apply, toFinsupp_apply] at h
      simp only [Finsupp.equivFunOnFinite_apply]
      omega)
  exact hbij

lemma toSeries_seriesMul (f g : (Fin 3 → ℕ) → ℂ) :
    toSeries (seriesMul f g) = toSeries f * toSeries g := by
  funext d
  let k : Fin 3 → ℕ := Finsupp.equivFunOnFinite d
  have hd : toFinsupp k = d := Equiv.symm_apply_apply Finsupp.equivFunOnFinite d
  have h := coeff_mul_toSeries f g k
  rw [hd] at h
  change seriesMul f g k = (toSeries f * toSeries g) d
  rw [← h]
  rfl

lemma toSeries_add (f g : (Fin 3 → ℕ) → ℂ) :
    toSeries (f + g) = toSeries f + toSeries g := rfl
lemma toSeries_sub (f g : (Fin 3 → ℕ) → ℂ) :
    toSeries (f - g) = toSeries f - toSeries g := rfl
lemma toSeries_neg (f : (Fin 3 → ℕ) → ℂ) :
    toSeries (-f) = -toSeries f := rfl
lemma toSeries_smul (c : ℂ) (f : (Fin 3 → ℕ) → ℂ) :
    toSeries (c • f) = c • toSeries f := rfl
lemma toSeries_zero : toSeries (0 : (Fin 3 → ℕ) → ℂ) = 0 := rfl

lemma seriesMul_comm (f g : (Fin 3 → ℕ) → ℂ) : seriesMul f g = seriesMul g f := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_seriesMul, mul_comm]

lemma seriesMul_assoc (f g h : (Fin 3 → ℕ) → ℂ) :
    seriesMul (seriesMul f g) h = seriesMul f (seriesMul g h) := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_seriesMul, toSeries_seriesMul, toSeries_seriesMul, mul_assoc]

lemma seriesMul_add_left (f g h : (Fin 3 → ℕ) → ℂ) :
    seriesMul (f + g) h = seriesMul f h + seriesMul g h := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_add, toSeries_add, toSeries_seriesMul, toSeries_seriesMul, add_mul]

lemma seriesMul_add_right (f g h : (Fin 3 → ℕ) → ℂ) :
    seriesMul f (g + h) = seriesMul f g + seriesMul f h := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_add, toSeries_add, toSeries_seriesMul, toSeries_seriesMul, mul_add]

lemma seriesMul_sub_left (f g h : (Fin 3 → ℕ) → ℂ) :
    seriesMul (f - g) h = seriesMul f h - seriesMul g h := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_sub, toSeries_sub, toSeries_seriesMul, toSeries_seriesMul, sub_mul]

lemma seriesMul_sub_right (f g h : (Fin 3 → ℕ) → ℂ) :
    seriesMul f (g - h) = seriesMul f g - seriesMul f h := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_sub, toSeries_sub, toSeries_seriesMul, toSeries_seriesMul, mul_sub]

lemma seriesMul_smul_left (c : ℂ) (f g : (Fin 3 → ℕ) → ℂ) :
    seriesMul (c • f) g = c • seriesMul f g := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_smul, toSeries_smul, toSeries_seriesMul, smul_mul_assoc]

lemma seriesMul_zero_left (g : (Fin 3 → ℕ) → ℂ) :
    seriesMul 0 g = 0 := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_zero, zero_mul]

lemma toSeries_delta0 : toSeries delta0 = 1 := by
  funext d
  have h : (Finsupp.equivFunOnFinite d : Fin 3 → ℕ) = 0 ↔ d = 0 := by
    constructor
    · intro hd
      apply Finsupp.ext
      intro i
      have := congrFun hd i
      simpa using this
    · intro hd
      subst hd
      funext i
      simp
  change (if (Finsupp.equivFunOnFinite d : Fin 3 → ℕ) = 0 then (1 : ℂ) else 0) =
    MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 3) ℂ)
  rw [MvPowerSeries.coeff_one]
  simp [h]


def euler (f : (Fin 3 → ℕ) → ℂ) (k : Fin 3 → ℕ) : ℂ :=
  (totalDeg k : ℂ) * f k

def e111 : (Fin 3 → ℕ) → ℂ := fun k => if k = (fun _ : Fin 3 => 1) then 1 else 0

lemma euler_add (f g : (Fin 3 → ℕ) → ℂ) :
    euler (f + g) = euler f + euler g := by
  funext k; simp [euler, mul_add]

lemma euler_sub (f g : (Fin 3 → ℕ) → ℂ) :
    euler (f - g) = euler f - euler g := by
  funext k; simp [euler, mul_sub]

lemma euler_neg (f : (Fin 3 → ℕ) → ℂ) :
    euler (-f) = -euler f := by
  funext k; simp [euler]

lemma euler_smul (c : ℂ) (f : (Fin 3 → ℕ) → ℂ) :
    euler (c • f) = c • euler f := by
  funext k; simp [euler]; ring

lemma totalDeg_sub_add {k a : Fin 3 → ℕ} (ha : a ∈ box k) :
    totalDeg a + totalDeg (fun i => k i - a i) = totalDeg k := by
  unfold totalDeg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hle : a i ≤ k i := (mem_box.mp ha) i
  omega

lemma euler_seriesMul (f g : (Fin 3 → ℕ) → ℂ) :
    euler (seriesMul f g) = seriesMul (euler f) g + seriesMul f (euler g) := by
  funext k
  simp only [euler, seriesMul, Pi.add_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hdeg := totalDeg_sub_add ha
  have hcast : (totalDeg k : ℂ) = (totalDeg a : ℂ) + (totalDeg (fun i => k i - a i) : ℂ) := by
    exact_mod_cast hdeg.symm
  rw [hcast]
  ring

lemma euler_e111 : euler e111 = (3 : ℂ) • e111 := by
  funext k
  unfold euler e111
  by_cases hk : k = (fun _ : Fin 3 => 1)
  · subst hk
    simp [totalDeg]
  · simp [hk]

lemma real_nonneg_mul {z w : ℂ} (hz : 0 ≤ z.re ∧ z.im = 0) (hw : 0 ≤ w.re ∧ w.im = 0) :
    0 ≤ (z * w).re ∧ (z * w).im = 0 := by
  constructor
  · rw [Complex.mul_re, hz.2, hw.2]; simp; exact mul_nonneg hz.1 hw.1
  · rw [Complex.mul_im, hz.2, hw.2]; simp

lemma real_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, 0 ≤ (f i).re ∧ (f i).im = 0) :
    0 ≤ (∑ i ∈ s, f i).re ∧ (∑ i ∈ s, f i).im = 0 := by
  constructor
  · rw [Complex.re_sum]; exact Finset.sum_nonneg fun i hi => (hf i hi).1
  · rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i hi => (hf i hi).2

def IsRealNonneg (f : (Fin 3 → ℕ) → ℂ) : Prop :=
  ∀ k, 0 ≤ (f k).re ∧ (f k).im = 0

lemma IsRealNonneg.mul {f g : (Fin 3 → ℕ) → ℂ}
    (hf : IsRealNonneg f) (hg : IsRealNonneg g) : IsRealNonneg (seriesMul f g) := by
  intro k
  unfold seriesMul
  apply real_nonneg_sum
  intro a _
  exact real_nonneg_mul (hf a) (hg _)

lemma IsRealNonneg.eulerMap {f : (Fin 3 → ℕ) → ℂ} (hf : IsRealNonneg f) :
    IsRealNonneg (euler f) := by
  intro k
  unfold euler
  exact real_nonneg_mul ⟨Nat.cast_nonneg _, by simp⟩ (hf k)

lemma IsRealNonneg.e111Map : IsRealNonneg e111 := by
  intro k
  unfold e111
  by_cases hk : k = (fun _ : Fin 3 => 1)
  · simp [hk]
  · simp [hk]

lemma IsRealNonneg.delta0Map : IsRealNonneg delta0 := by
  intro k
  unfold delta0
  by_cases hk : k = (fun _ : Fin 3 => 0)
  · simp [hk]
  · simp [hk]

lemma IsRealNonneg.add {f g : (Fin 3 → ℕ) → ℂ}
    (hf : IsRealNonneg f) (hg : IsRealNonneg g) : IsRealNonneg (f + g) := by
  intro k
  have := hf k; have := hg k
  constructor
  · simp [Complex.add_re]; linarith
  · simp [Complex.add_im]; linarith

lemma IsRealNonneg.smul {f : (Fin 3 → ℕ) → ℂ} {c : ℂ}
    (hc : 0 ≤ c.re ∧ c.im = 0) (hf : IsRealNonneg f) : IsRealNonneg (c • f) := by
  intro k
  simp only [Pi.smul_apply, smul_eq_mul]
  exact real_nonneg_mul hc (hf k)

lemma IsRealNonneg.zero : IsRealNonneg (0 : (Fin 3 → ℕ) → ℂ) := by
  intro k; simp

end SeriesAux

open SeriesAux

namespace PolyPart

open Matrix Finset
open scoped BigOperators

variable {R : Type*} [CommRing R]

def detMinorG (B : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) : R :=
  (B.submatrix (fun i : S => i.1) (fun j : S => j.1)).det

lemma detMinorG_neg (A : Matrix (Fin 3) (Fin 3) R) (S : Finset (Fin 3)) :
    detMinorG (-A) S = (-1 : R) ^ S.card * detMinorG A S := by
  unfold detMinorG
  have h : (-A).submatrix (fun i : S => i.1) (fun j : S => j.1)
      = -(A.submatrix (fun i : S => i.1) (fun j : S => j.1)) := by
    ext i j; rfl
  rw [h, Matrix.det_neg]
  simp [Fintype.card_coe]

lemma det_one_sub_eq_sum_minors_gen (A : Matrix (Fin 3) (Fin 3) R) :
    (1 - A).det = ∑ S : Finset (Fin 3), (-1 : R) ^ S.card * detMinorG A S := by
  let M : Matrix (Fin 3) (Fin 3) R := -A
  let P : Polynomial R :=
    ((Polynomial.X : Polynomial R) • M.map (Polynomial.C (R := R)) +
      (1 : Matrix (Fin 3) (Fin 3) R).map (Polynomial.C (R := R))).det
  have hdeg : P.natDegree ≤ 3 := by
    exact le_trans (Polynomial.natDegree_det_X_add_C_le M (1 : Matrix (Fin 3) (Fin 3) R)) (by simp)
  have heval : P.eval 1 = (1 - A).det := by
    change (Polynomial.evalRingHom (1 : R)) P = (1 - A).det
    unfold P
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, M, hij, sub_eq_add_neg, add_comm]
  have hcoeffsum : P.eval 1 = ∑ k ∈ Finset.range 4, P.coeff k := by
    have hlt : P.natDegree < 4 := by omega
    rw [Polynomial.eval_eq_sum_range' hlt]
    apply Finset.sum_congr rfl
    intro k hk
    simp
  have hcoeff (k : ℕ) : P.coeff k =
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinorG M S := by
    have h := Matrix.coeff_det_one_add_X_smul_eq_sum_minors M k
    have hP : P = (1 + (Polynomial.X : Polynomial R) • M.map (Polynomial.C (R := R))).det := by
      simp [P, add_comm]
    rw [hP]
    simpa [detMinorG] using h
  have hterm (k : ℕ) : P.coeff k = (-1 : R) ^ k *
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinorG A S := by
    rw [hcoeff k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hneg : detMinorG M S = (-1 : R) ^ S.card * detMinorG A S := by
      dsimp [M]; exact detMinorG_neg A S
    rw [hneg, hcard]
  have hsum_card : ∑ k ∈ Finset.range 4, (-1 : R) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinorG A S
      = ∑ S : Finset (Fin 3), (-1 : R) ^ S.card * detMinorG A S := by
    have hmap : ∀ S ∈ (Finset.univ : Finset (Finset (Fin 3))), S.card ∈ Finset.range 4 := by
      intro S hS
      rw [Finset.mem_range]
      have hle : S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_card (Finset.subset_univ S)
      simp at hle ⊢; omega
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin 3))))
      (t := Finset.range 4) (g := Finset.card)
      (f := fun S : Finset (Fin 3) => (-1 : R) ^ S.card * detMinorG A S) hmap
    rw [← hfiber]
    apply Finset.sum_congr rfl
    intro k hk
    have hfilter : ((Finset.univ : Finset (Finset (Fin 3))).filter (fun S => S.card = k))
        = (Finset.univ : Finset (Fin 3)).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.2⟩
    rw [hfilter]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  calc (1 - A).det = P.eval 1 := heval.symm
    _ = ∑ k ∈ Finset.range 4, P.coeff k := hcoeffsum
    _ = ∑ k ∈ Finset.range 4, (-1 : R) ^ k *
          ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, detMinorG A S := by
        apply Finset.sum_congr rfl; intro k hk; exact hterm k
    _ = ∑ S : Finset (Fin 3), (-1 : R) ^ S.card * detMinorG A S := hsum_card

end PolyPart

namespace MvDet

abbrev R := MvPolynomial (Fin 3) ℂ

def Mpoly (B : Three) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => MvPolynomial.C (B i j) * MvPolynomial.X i

lemma Mpoly_submatrix (B : Three) (S : Finset (Fin 3)) :
    (Mpoly B).submatrix (fun i : S => i.1) (fun j : S => j.1) =
      Matrix.diagonal (fun i : S => MvPolynomial.X i.1) *
        (B.submatrix (fun i : S => i.1) (fun j : S => j.1)).map
          (MvPolynomial.C : ℂ →+* R) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Mpoly, Matrix.diagonal_apply, Matrix.map_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro k _ hk
    have hik : i ≠ k := fun h => hk h.symm
    simp [hik]
  · intro h; simp at h

lemma detMinorG_Mpoly (B : Three) (S : Finset (Fin 3)) :
    PolyPart.detMinorG (Mpoly B) S =
      (∏ i ∈ S, MvPolynomial.X (R := ℂ) i) * MvPolynomial.C (detMinor B S) := by
  unfold PolyPart.detMinorG detMinor
  rw [Mpoly_submatrix]
  rw [Matrix.det_mul, Matrix.det_diagonal]
  have hmap : ((B.submatrix (fun i : S => i.1) (fun j : S => j.1)).map
      (MvPolynomial.C : ℂ →+* R)).det =
      MvPolynomial.C ((B.submatrix (fun i : S => i.1) (fun j : S => j.1)).det) := by
    exact (RingHom.map_det (MvPolynomial.C : ℂ →+* R)
      (B.submatrix (fun i : S => i.1) (fun j : S => j.1))).symm
  rw [hmap]
  congr 1
  rw [Finset.prod_coe_sort (s := S) (f := fun i => MvPolynomial.X (R := ℂ) i)]

lemma detPoly_eq (B : Three) :
    (1 - Mpoly B).det =
      ∑ S : Finset (Fin 3), MvPolynomial.C ((-1 : ℂ) ^ S.card * detMinor B S) *
        ∏ i ∈ S, MvPolynomial.X (R := ℂ) i := by
  have h := PolyPart.det_one_sub_eq_sum_minors_gen (Mpoly B)
  rw [h]
  apply Finset.sum_congr rfl
  intro S _
  rw [detMinorG_Mpoly B S]
  have hcast : ((-1 : R) ^ S.card) = MvPolynomial.C ((-1 : ℂ) ^ S.card) := by
    have h1 : (-1 : R) = MvPolynomial.C (-1 : ℂ) := by simp
    rw [h1, ← map_pow]
  rw [hcast]
  have hrw : MvPolynomial.C ((-1 : ℂ) ^ S.card) *
      ((∏ i ∈ S, MvPolynomial.X (R := ℂ) i) * MvPolynomial.C (detMinor B S))
      = (MvPolynomial.C ((-1 : ℂ) ^ S.card) * MvPolynomial.C (detMinor B S)) *
        (∏ i ∈ S, MvPolynomial.X (R := ℂ) i) := by ring
  rw [hrw, ← map_mul]

lemma toFinsupp_eq_indicator_iff (S : Finset (Fin 3)) (k : Fin 3 → ℕ) :
    toFinsupp k = Finsupp.indicator S (fun _ _ => 1) ↔
      ∀ i, k i = if i ∈ S then 1 else 0 := by
  constructor
  · intro h i
    have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
    simpa [toFinsupp, Finsupp.indicator_of_mem, Finsupp.indicator_of_notMem] using this
  · intro h
    apply Finsupp.ext
    intro i
    simp [toFinsupp, Finsupp.indicator_of_mem, Finsupp.indicator_of_notMem, h i]

lemma toFinsupp_eq_indicator_iff' (S : Finset (Fin 3)) (f : Fin 3 → ℕ) (k : Fin 3 → ℕ) :
    toFinsupp k = Finsupp.indicator S (fun i _ => f i) ↔
      ∀ i, k i = if i ∈ S then f i else 0 := by
  constructor
  · intro h i
    have := congrArg (fun g : Fin 3 →₀ ℕ => g i) h
    simpa [toFinsupp, Finsupp.indicator_of_mem, Finsupp.indicator_of_notMem] using this
  · intro h
    apply Finsupp.ext
    intro i
    simp [toFinsupp, Finsupp.indicator_of_mem, Finsupp.indicator_of_notMem, h i]

lemma coeff_prod_X (S : Finset (Fin 3)) (k : Fin 3 → ℕ) :
    (∏ i ∈ S, MvPolynomial.X (R := ℂ) i).coeff (toFinsupp k) =
      if k = (fun i => if i ∈ S then 1 else 0) then 1 else 0 := by
  classical
  have h := MvPolynomial.coeff_prod_X_pow (R := ℂ) (toFinsupp k) (fun _ => 1) S
  have hsimp : (∏ i ∈ S, (MvPolynomial.X (R := ℂ) i) ^ (1 : ℕ)) =
      ∏ i ∈ S, MvPolynomial.X (R := ℂ) i := by simp
  rw [hsimp] at h
  rw [h]
  have hind : Finsupp.indicator S (fun i (_ : i ∈ S) => (1 : ℕ)) =
      Finsupp.indicator S (fun _ _ => 1) := rfl
  rw [hind]
  by_cases hk : k = (fun i => if i ∈ S then 1 else 0)
  · rw [if_pos hk]
    rw [if_pos]
    exact (toFinsupp_eq_indicator_iff S k).mpr (fun i => congrFun hk i)
  · rw [if_neg hk]
    rw [if_neg]
    intro hh
    exact hk (funext ((toFinsupp_eq_indicator_iff S k).mp hh))

lemma coeff_detPoly (B : Three) (k : Fin 3 → ℕ) :
    ((1 - Mpoly B).det).coeff (toFinsupp k) = detCoeff B k := by
  rw [detPoly_eq]
  unfold detCoeff
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.coeff_C_mul, coeff_prod_X]
  by_cases hk : (∀ i, k i = if i ∈ S then 1 else 0)
  · have hfun : k = (fun i => if i ∈ S then 1 else 0) := funext hk
    rw [if_pos hfun, if_pos hk, mul_one]
  · have hfun : k ≠ (fun i => if i ∈ S then 1 else 0) := by
      intro h; exact hk (fun i => congrFun h i)
    rw [if_neg hfun, if_neg hk, mul_zero]

end MvDet

namespace MvDet

lemma degree_toFinsupp (k : Fin 3 → ℕ) : (toFinsupp k).degree = totalDeg k := by
  rw [Finsupp.degree_eq_sum]
  simp [toFinsupp, totalDeg]

lemma Mpoly_entry_homogeneous (B : Three) (i j : Fin 3) :
    (Mpoly B i j).IsHomogeneous 1 := by
  unfold Mpoly
  exact MvPolynomial.isHomogeneous_C_mul_X (B i j) i

lemma Mpoly_pow_entry_homogeneous (B : Three) (m : ℕ) (i j : Fin 3) :
    (((Mpoly B) ^ m) i j).IsHomogeneous m := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
      exact MvPolynomial.isHomogeneous_one (σ := Fin 3) (R := ℂ)
    · simp [hij]
      exact MvPolynomial.isHomogeneous_zero (σ := Fin 3) (R := ℂ) 0
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun k => (((Mpoly B) ^ m) i k) * Mpoly B k j) (m + 1)
      (fun k _ => (ih i k).mul (Mpoly_entry_homogeneous B k j))

lemma trace_pow_homogeneous (B : Three) (m : ℕ) :
    ((Mpoly B) ^ m).trace.IsHomogeneous m := by
  unfold Matrix.trace
  exact MvPolynomial.IsHomogeneous.sum Finset.univ
    (fun i => (((Mpoly B) ^ m) i i)) m
    (fun i _ => Mpoly_pow_entry_homogeneous B m i i)

def trPoly (B : Three) (m : ℕ) : R := ((Mpoly B) ^ m).trace

def Qpath (B : Three) (k : Fin 3 → ℕ) : ℂ :=
  (∑ j ∈ Finset.range (totalDeg k), trPoly B (j + 1)).coeff (toFinsupp k)

lemma Qpath_eq_coeff (B : Three) (k : Fin 3 → ℕ) (hm : 1 ≤ totalDeg k) :
    Qpath B k = (trPoly B (totalDeg k)).coeff (toFinsupp k) := by
  unfold Qpath
  rw [MvPolynomial.coeff_sum]
  have hfind : totalDeg k - 1 ∈ Finset.range (totalDeg k) := by
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (totalDeg k - 1)]
  · have hsub : totalDeg k - 1 + 1 = totalDeg k := by omega
    rw [hsub]
  · intro j hj hne
    have hjlt : j < totalDeg k := Finset.mem_range.mp hj
    have hne' : totalDeg k ≠ j + 1 := by omega
    have h0 := (trace_pow_homogeneous B (j + 1)).coeff_eq_zero
      (d := toFinsupp k) (by rw [degree_toFinsupp]; exact hne')
    exact h0
  · intro h; exact absurd hfind h

end MvDet

namespace MvDet

private theorem sum_cons_R {S V : Type*} [AddCommMonoid S] [Fintype V] {k : ℕ}
    (f : (Fin (k+1) → V) → S) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → V, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem prod_entry_R (k : ℕ)
    (M : Fin (k+1) → Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (List.ofFn M).prod i j =
      ∑ p : Fin k → Fin 3,
        ∏ t, M t (Fin.cons (α := fun _ => Fin 3) i p t)
          (Fin.snoc (α := fun _ => Fin 3) p j t) := by
  induction k generalizing i with
  | zero => simp [List.ofFn_succ, Fin.snoc, Fin.cons]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_cons_R]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp

lemma trace_prod_path_R {m : ℕ} (hm : 1 ≤ m)
    (M : Fin m → Matrix (Fin 3) (Fin 3) R) :
    (List.ofFn M).prod.trace =
      ∑ p : Fin m → Fin 3, ∏ j : Fin m, M j (p j) (p (finRotate m j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.trace, sum_cons_R]
  apply Finset.sum_congr rfl
  intro i _
  simpa [Matrix.diag, Fin.snoc_eq_cons_rotate] using prod_entry_R k M i i

lemma trPoly_eq_paths (B : Three) (m : ℕ) (hm : 1 ≤ m) :
    trPoly B m =
      ∑ p : Fin m → Fin 3, ∏ j : Fin m, Mpoly B (p j) (p (finRotate m j)) := by
  unfold trPoly
  rw [show ((Mpoly B) ^ m) = (List.ofFn (fun _ : Fin m => Mpoly B)).prod by
    simp [List.ofFn_const, List.prod_replicate]]
  exact trace_prod_path_R hm (fun _ => Mpoly B)

def wordContent {m : ℕ} (p : Fin m → Fin 3) : Fin 3 → ℕ :=
  fun i => ∑ j : Fin m, if p j = i then 1 else 0

def pathSum (B : Three) (k : Fin 3 → ℕ) : ℂ :=
  ∑ p : Fin (totalDeg k) → Fin 3,
    if wordContent p = k then pathWeight B p else 0

lemma prod_X_eq_content {m : ℕ} (p : Fin m → Fin 3) :
    (∏ j : Fin m, MvPolynomial.X (R := ℂ) (p j)) =
      ∏ i : Fin 3, (MvPolynomial.X (R := ℂ) i) ^ (wordContent p i) := by
  rw [← Finset.prod_fiberwise' (s := Finset.univ) (g := p)
    (f := fun i : Fin 3 => MvPolynomial.X (R := ℂ) i)]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_const, Finset.card_filter]
  rfl

lemma coeff_prod_Mpoly (B : Three) {m : ℕ} (p : Fin m → Fin 3) (k : Fin 3 → ℕ) :
    (∏ j : Fin m, Mpoly B (p j) (p (finRotate m j))).coeff (toFinsupp k) =
      if wordContent p = k then pathWeight B p else 0 := by
  classical
  have hprod : (∏ j : Fin m, Mpoly B (p j) (p (finRotate m j))) =
      MvPolynomial.C (∏ j : Fin m, B (p j) (p (finRotate m j))) *
        (∏ j : Fin m, MvPolynomial.X (R := ℂ) (p j)) := by
    simp only [Mpoly, Finset.prod_mul_distrib, ← map_prod]
  rw [hprod, prod_X_eq_content]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
  have hcond : toFinsupp k = Finsupp.indicator Finset.univ (fun i (_ : i ∈ Finset.univ) => wordContent p i) ↔
      wordContent p = k := by
    rw [toFinsupp_eq_indicator_iff' (S := Finset.univ) (f := wordContent p)]
    constructor
    · intro h
      funext i
      have := h i
      simpa using this.symm
    · intro h i
      simpa using (congrFun h i).symm
  rw [if_congr hcond rfl rfl]
  by_cases hk : wordContent p = k
  · rw [if_pos hk, if_pos hk, mul_one, pathWeight_rotate B p]
  · rw [if_neg hk, if_neg hk, mul_zero]

lemma coeff_trPoly_eq_pathSum (B : Three) (k : Fin 3 → ℕ) (hm : 1 ≤ totalDeg k) :
    (trPoly B (totalDeg k)).coeff (toFinsupp k) = pathSum B k := by
  rw [trPoly_eq_paths B (totalDeg k) hm, MvPolynomial.coeff_sum]
  unfold pathSum
  apply Finset.sum_congr rfl
  intro p _
  exact coeff_prod_Mpoly B p k

end MvDet

namespace MvDet

noncomputable def e01 : Fin 2 ≃ ({0, 1} : Finset (Fin 3)) where
  toFun := fun i => if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
  invFun := fun x => if (x : Fin 3) = 0 then 0 else 1
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro x; fin_cases x <;> simp

noncomputable def e02 : Fin 2 ≃ ({0, 2} : Finset (Fin 3)) where
  toFun := fun i => if i = 0 then ⟨0, by simp⟩ else ⟨2, by simp⟩
  invFun := fun x => if (x : Fin 3) = 0 then 0 else 1
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro x; fin_cases x <;> simp

noncomputable def e12 : Fin 2 ≃ ({1, 2} : Finset (Fin 3)) where
  toFun := fun i => if i = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩
  invFun := fun x => if (x : Fin 3) = 1 then 0 else 1
  left_inv := by intro i; fin_cases i <;> simp
  right_inv := by intro x; fin_cases x <;> simp

lemma detMinor01 (B : Three) :
    detMinor B {0, 1} = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
  unfold detMinor
  rw [← Matrix.det_submatrix_equiv_self e01]
  have h : (B.submatrix (fun i : ({0, 1} : Finset (Fin 3)) => i.1)
      (fun j : ({0, 1} : Finset (Fin 3)) => j.1)).submatrix e01 e01
      = !![B 0 0, B 0 1; B 1 0, B 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e01]
  rw [h, Matrix.det_fin_two]
  simp

lemma detMinor02 (B : Three) :
    detMinor B {0, 2} = B 0 0 * B 2 2 - B 0 2 * B 2 0 := by
  unfold detMinor
  rw [← Matrix.det_submatrix_equiv_self e02]
  have h : (B.submatrix (fun i : ({0, 2} : Finset (Fin 3)) => i.1)
      (fun j : ({0, 2} : Finset (Fin 3)) => j.1)).submatrix e02 e02
      = !![B 0 0, B 0 2; B 2 0, B 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e02]
  rw [h, Matrix.det_fin_two]
  simp

lemma detMinor12 (B : Three) :
    detMinor B {1, 2} = B 1 1 * B 2 2 - B 1 2 * B 2 1 := by
  unfold detMinor
  rw [← Matrix.det_submatrix_equiv_self e12]
  have h : (B.submatrix (fun i : ({1, 2} : Finset (Fin 3)) => i.1)
      (fun j : ({1, 2} : Finset (Fin 3)) => j.1)).submatrix e12 e12
      = !![B 1 1, B 1 2; B 2 1, B 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e12]
  rw [h, Matrix.det_fin_two]
  simp

noncomputable def eUniv : Fin 3 ≃ (Finset.univ : Finset (Fin 3)) where
  toFun i := ⟨i, by simp⟩
  invFun x := x.1
  left_inv := by intro i; rfl
  right_inv := by intro x; apply Subtype.ext; rfl

lemma detMinor_univ (B : Three) : detMinor B Finset.univ = B.det := by
  unfold detMinor
  rw [← Matrix.det_submatrix_equiv_self eUniv]
  have h : (B.submatrix (fun i : (Finset.univ : Finset (Fin 3)) => i.1)
      (fun j : (Finset.univ : Finset (Fin 3)) => j.1)).submatrix eUniv eUniv = B := by
    ext i j; simp [eUniv]
  rw [h]

end MvDet

namespace SeriesAux

def negEulerDet (B : Three) (k : Fin 3 → ℕ) : ℂ :=
  -(totalDeg k : ℂ) * detCoeff B k

end SeriesAux

namespace MvDet

def negEulerPoly (B : Three) : R :=
  ∑ S : Finset (Fin 3),
    MvPolynomial.C (-(S.card : ℂ) * ((-1 : ℂ) ^ S.card * detMinor B S)) *
      ∏ i ∈ S, MvPolynomial.X (R := ℂ) i

lemma totalDeg_indicator (S : Finset (Fin 3)) :
    totalDeg (fun i => if i ∈ S then (1 : ℕ) else 0) = S.card := by
  unfold totalDeg
  rw [← Finset.card_filter (s := Finset.univ) (p := fun i => i ∈ S)]
  congr 1
  ext i
  simp

lemma coeff_negEulerPoly (B : Three) (k : Fin 3 → ℕ) :
    (negEulerPoly B).coeff (toFinsupp k) = SeriesAux.negEulerDet B k := by
  unfold negEulerPoly SeriesAux.negEulerDet SeriesAux.detCoeff
  rw [MvPolynomial.coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.coeff_C_mul, coeff_prod_X]
  by_cases hk : (∀ i, k i = if i ∈ S then 1 else 0)
  · have hfun : k = (fun i => if i ∈ S then 1 else 0) := funext hk
    have hdeg : totalDeg k = S.card := by
      rw [hfun]; exact totalDeg_indicator S
    rw [if_pos hfun, if_pos hk]
    have hdegc : (totalDeg k : ℂ) = (S.card : ℂ) := by exact_mod_cast hdeg
    rw [hdegc]
    ring
  · have hfun : k ≠ (fun i => if i ∈ S then 1 else 0) := by
      intro h; exact hk (fun i => congrFun h i)
    rw [if_neg hfun, if_neg hk, mul_zero, mul_zero]

lemma sum_univ_finsets_fin3 (f : Finset (Fin 3) → R) :
    (∑ S : Finset (Fin 3), f S) =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  classical
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  simp
  ring

lemma detMinor_empty (B : Three) : detMinor B ∅ = 1 := by
  unfold detMinor; simp

lemma detMinor_singleton0 (B : Three) : detMinor B {0} = B 0 0 := by
  unfold detMinor; simp

lemma detMinor_singleton1 (B : Three) : detMinor B {1} = B 1 1 := by
  unfold detMinor; simp

lemma detMinor_singleton2 (B : Three) : detMinor B {2} = B 2 2 := by
  unfold detMinor; simp

lemma trace_adjugate_eq (B : Three) :
    ((1 - Mpoly B).adjugate).trace = 3 * (1 - Mpoly B).det + negEulerPoly B := by
  rw [Matrix.adjugate_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [detPoly_eq]
  rw [sum_univ_finsets_fin3 (fun S => MvPolynomial.C ((-1 : ℂ) ^ S.card * detMinor B S) *
    ∏ i ∈ S, MvPolynomial.X (R := ℂ) i)]
  unfold negEulerPoly
  rw [sum_univ_finsets_fin3 (fun S => MvPolynomial.C (-(S.card : ℂ) * ((-1 : ℂ) ^ S.card * detMinor B S)) * ∏ i ∈ S, MvPolynomial.X (R := ℂ) i)]
  simp [Mpoly, detMinor01, detMinor02, detMinor12, detMinor_univ,
    detMinor_empty, detMinor_singleton0, detMinor_singleton1, detMinor_singleton2,
    Matrix.sub_apply, Matrix.one_apply]
  have h2 : (MvPolynomial.C (2 : ℂ) : R) = 2 := map_natCast (MvPolynomial.C : ℂ →+* R) 2
  have h3 : (MvPolynomial.C (3 : ℂ) : R) = 3 := map_natCast (MvPolynomial.C : ℂ →+* R) 3
  simp only [h2, h3]
  ring_nf

end MvDet

namespace MvDet

def Ssum (B : Three) (N : ℕ) : R := ∑ j ∈ Finset.range N, trPoly B (j + 1)

lemma coeff_Ssum_eq_Qpath (B : Three) (k : Fin 3 → ℕ) (N : ℕ) (hN : totalDeg k ≤ N) :
    (Ssum B N).coeff (toFinsupp k) = Qpath B k := by
  unfold Ssum Qpath
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j hj hnot
  have hjge : totalDeg k ≤ j := by
    rw [Finset.mem_range] at hnot
    omega
  have hne : (toFinsupp k).degree ≠ j + 1 := by
    rw [degree_toFinsupp]; omega
  exact (trace_pow_homogeneous B (j + 1)).coeff_eq_zero hne

lemma totalDeg_sub_le {k a : Fin 3 → ℕ} (ha : a ∈ box k) :
    totalDeg (fun i => k i - a i) ≤ totalDeg k := by
  unfold totalDeg
  apply Finset.sum_le_sum
  intro i _
  have hle := (mem_box.mp ha) i
  omega

def MinDeg (p : R) (d : ℕ) : Prop :=
  ∀ m : Fin 3 →₀ ℕ, m.degree < d → p.coeff m = 0

lemma MinDeg.add {p q : R} {d : ℕ} (hp : MinDeg p d) (hq : MinDeg q d) :
    MinDeg (p + q) d := by
  intro m hm
  rw [MvPolynomial.coeff_add, hp m hm, hq m hm, add_zero]

lemma MinDeg.sum {ι : Type*} (s : Finset ι) (p : ι → R) {d : ℕ}
    (h : ∀ i ∈ s, MinDeg (p i) d) : MinDeg (∑ i ∈ s, p i) d := by
  intro m hm
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi m hm

lemma MinDeg.mul_left {p q : R} {d : ℕ} (hq : MinDeg q d) : MinDeg (p * q) d := by
  intro m hm
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hdeg : x.2.degree ≤ m.degree := by
    have h := congrArg Finsupp.degree hsum
    simp only [map_add] at h
    rw [← h]
    exact Nat.le_add_left _ _
  have hlt : x.2.degree < d := lt_of_le_of_lt hdeg hm
  rw [hq x.2 hlt, mul_zero]

lemma MinDeg.of_homogeneous {p : R} {d : ℕ} (hp : p.IsHomogeneous d) : MinDeg p d := by
  intro m hm
  exact hp.coeff_eq_zero (ne_of_lt hm)

lemma trace_mul_Mpow_minDeg (B : Three) (N : ℕ) :
    MinDeg (((1 - Mpoly B).adjugate * (Mpoly B) ^ (N + 1)).trace) (N + 1) := by
  unfold Matrix.trace
  apply MinDeg.sum
  intro i _
  simp only [Matrix.diag_apply]
  rw [Matrix.mul_apply]
  apply MinDeg.sum
  intro k _
  exact MinDeg.mul_left (MinDeg.of_homogeneous (Mpoly_pow_entry_homogeneous B (N + 1) k i))

lemma coeff_trace_mul_Mpow_eq_zero (B : Three) (k : Fin 3 → ℕ) :
    (((1 - Mpoly B).adjugate * (Mpoly B) ^ (totalDeg k + 1)).trace).coeff (toFinsupp k) = 0 := by
  apply trace_mul_Mpow_minDeg B (totalDeg k) (toFinsupp k)
  rw [degree_toFinsupp]
  omega

lemma adjugate_mul_sub_pow (B : Three) (N : ℕ) :
    (1 - Mpoly B).adjugate * (1 - (Mpoly B) ^ (N + 1)) =
      (1 - Mpoly B).det • (∑ j ∈ Finset.range (N + 1), (Mpoly B) ^ j) := by
  set M := Mpoly B
  set A := 1 - M
  have hgeom : A * (∑ j ∈ Finset.range (N + 1), M ^ j) = 1 - M ^ (N + 1) := by
    induction N with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      rw [Matrix.mul_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hpow : A * M ^ (N + 1) = M ^ (N + 1) - M ^ (N + 1 + 1) := by
        rw [show A = 1 - M from rfl, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
      rw [hpow]
      rw [show 1 - M ^ (N + 1) + (M ^ (N + 1) - M ^ (N + 1 + 1)) =
        1 - M ^ (N + 1 + 1) by abel]
  calc A.adjugate * (1 - M ^ (N + 1))
      = A.adjugate * (A * ∑ j ∈ Finset.range (N + 1), M ^ j) := by rw [hgeom]
    _ = (A.adjugate * A) * ∑ j ∈ Finset.range (N + 1), M ^ j := by rw [Matrix.mul_assoc]
    _ = (A.det • (1 : Matrix (Fin 3) (Fin 3) R)) * ∑ j ∈ Finset.range (N + 1), M ^ j := by
        rw [Matrix.adjugate_mul]
    _ = A.det • (1 * ∑ j ∈ Finset.range (N + 1), M ^ j) := by
        rw [Matrix.smul_mul]
    _ = A.det • ∑ j ∈ Finset.range (N + 1), M ^ j := by rw [Matrix.one_mul]

end MvDet

namespace MvDet

lemma trace_sumPow (B : Three) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (Mpoly B) ^ j).trace = 3 + Ssum B N := by
  rw [Matrix.trace_sum, Finset.sum_range_succ']
  have h0 : ((Mpoly B) ^ 0).trace = 3 := by
    simp only [pow_zero, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [h0, add_comm (∑ k ∈ Finset.range N, ((Mpoly B) ^ (k + 1)).trace)]
  rfl

lemma trace_adjugate_geom (B : Three) (N : ℕ) :
    ((1 - Mpoly B).adjugate).trace -
      ((1 - Mpoly B).adjugate * (Mpoly B) ^ (N + 1)).trace =
      (1 - Mpoly B).det * (3 + Ssum B N) := by
  have h := congrArg Matrix.trace (adjugate_mul_sub_pow B N)
  rw [Matrix.trace_smul] at h
  have hleft : ((1 - Mpoly B).adjugate * (1 - (Mpoly B) ^ (N + 1))).trace =
      ((1 - Mpoly B).adjugate).trace -
        ((1 - Mpoly B).adjugate * (Mpoly B) ^ (N + 1)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  rw [hleft, trace_sumPow, smul_eq_mul] at h
  exact h

end MvDet

namespace MvDet

lemma coeff_det_mul_Ssum (B : Three) (k : Fin 3 → ℕ) (N : ℕ) (hN : totalDeg k ≤ N) :
    ((1 - Mpoly B).det * (3 + Ssum B N)).coeff (toFinsupp k) =
      3 * SeriesAux.detCoeff B k +
        SeriesAux.seriesMul (SeriesAux.detCoeff B) (Qpath B) k := by
  have h3 : (3 : R) = MvPolynomial.C (3 : ℂ) :=
    (map_natCast (MvPolynomial.C : ℂ →+* R) 3).symm
  rw [mul_add, MvPolynomial.coeff_add, mul_comm ((1 - Mpoly B).det) (3 : R), h3,
    MvPolynomial.coeff_C_mul, coeff_detPoly]
  congr 1
  rw [coeff_mul_eq_seriesMul]
  unfold SeriesAux.seriesMul
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff_detPoly, coeff_Ssum_eq_Qpath B (fun i => k i - a i) N
    (le_trans (totalDeg_sub_le ha) hN)]

lemma coeff_trace_adjugate (B : Three) (k : Fin 3 → ℕ) :
    (((1 - Mpoly B).adjugate).trace).coeff (toFinsupp k) =
      3 * SeriesAux.detCoeff B k + SeriesAux.negEulerDet B k := by
  rw [trace_adjugate_eq, MvPolynomial.coeff_add]
  have h3 : (3 : R) = MvPolynomial.C ((3 : ℕ) : ℂ) :=
    (map_natCast (MvPolynomial.C : ℂ →+* R) 3).symm
  rw [h3, MvPolynomial.coeff_C_mul, coeff_detPoly, coeff_negEulerPoly]
  norm_num

end MvDet

namespace MvDet

lemma seriesMul_detCoeff_Qpath (B : Three) (k : Fin 3 → ℕ) :
    SeriesAux.seriesMul (SeriesAux.detCoeff B) (Qpath B) k = SeriesAux.negEulerDet B k := by
  let N := totalDeg k
  have hgeom := trace_adjugate_geom B N
  have h := congrArg (fun p : R => p.coeff (toFinsupp k)) hgeom
  rw [MvPolynomial.coeff_sub, coeff_trace_mul_Mpow_eq_zero B k, sub_zero] at h
  rw [coeff_trace_adjugate, coeff_det_mul_Ssum B k N (le_refl _)] at h
  exact (add_left_cancel h).symm

lemma seriesMul_detCoeff_Qpath_fun (B : Three) :
    SeriesAux.seriesMul (SeriesAux.detCoeff B) (Qpath B) = SeriesAux.negEulerDet B := by
  funext k
  exact seriesMul_detCoeff_Qpath B k

end MvDet

namespace SeriesAux

lemma seriesMul_delta0_left (f : (Fin 3 → ℕ) → ℂ) : seriesMul delta0 f = f := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_delta0, one_mul]

lemma seriesMul_delta0_right (f : (Fin 3 → ℕ) → ℂ) : seriesMul f delta0 = f := by
  rw [seriesMul_comm, seriesMul_delta0_left]

lemma seriesMul_detCoeff_wordCoeff_fun (B : Three) :
    seriesMul (detCoeff B) (wordCoeff B) = delta0 := by
  funext k
  exact seriesMul_detCoeff_wordCoeff B k

end SeriesAux

namespace MvDet

lemma seriesMul_negEulerDet_wordCoeff (B : Three) :
    SeriesAux.seriesMul (SeriesAux.negEulerDet B) (wordCoeff B) = Qpath B := by
  calc SeriesAux.seriesMul (SeriesAux.negEulerDet B) (wordCoeff B)
      = SeriesAux.seriesMul (SeriesAux.seriesMul (SeriesAux.detCoeff B) (Qpath B)) (wordCoeff B) := by
          rw [seriesMul_detCoeff_Qpath_fun]
    _ = SeriesAux.seriesMul (SeriesAux.detCoeff B)
          (SeriesAux.seriesMul (Qpath B) (wordCoeff B)) :=
          SeriesAux.seriesMul_assoc _ _ _
    _ = SeriesAux.seriesMul (SeriesAux.detCoeff B)
          (SeriesAux.seriesMul (wordCoeff B) (Qpath B)) := by
          rw [SeriesAux.seriesMul_comm (Qpath B) (wordCoeff B)]
    _ = SeriesAux.seriesMul (SeriesAux.seriesMul (SeriesAux.detCoeff B) (wordCoeff B)) (Qpath B) := by
          rw [← SeriesAux.seriesMul_assoc]
    _ = SeriesAux.seriesMul SeriesAux.delta0 (Qpath B) := by
          rw [SeriesAux.seriesMul_detCoeff_wordCoeff_fun]
    _ = Qpath B := SeriesAux.seriesMul_delta0_left (Qpath B)

end MvDet

namespace MvDet

lemma sameData_symm {B D : Three} (h : sameData B D) : sameData D B :=
  ⟨fun i => (h.1 i).symm, fun i j => (h.2 i j).symm⟩

lemma diag_eq_sameData {B D : Three} (hB : B.IsHermitian) (hD : D.IsHermitian)
    (h : sameData B D) (i : Fin 3) : B i i = D i i := by
  rw [diag_real hB i, diag_real hD i, h.1 i]

lemma pair_product_eq_sameData {B D : Three} (hB : B.IsHermitian) (hD : D.IsHermitian)
    (h : sameData B D) (i j : Fin 3) : B i j * B j i = D i j * D j i := by
  rw [pair_norm B hB i j, pair_norm D hD i j, h.2 i j]

lemma herm_det_im {B : Three} (hB : B.IsHermitian) : B.det.im = 0 := by
  have hstar : star B.det = B.det := by
    rw [← Matrix.det_conjTranspose, hB.eq]
  exact Complex.conj_eq_iff_im.mp hstar

lemma det_sub_sameData {B D : Three} (hB : B.IsHermitian) (hD : D.IsHermitian)
    (h : sameData B D) :
    B.det - D.det = (((2 * (reTriple B - reTriple D)) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.ofReal_re, det_re hB, det_re hD]
    have hd : ∀ i, (B i i).re = (D i i).re := fun i => (h.1 i).symm
    have hn : ∀ i j, ‖B i j‖ = ‖D i j‖ := fun i j => (h.2 i j).symm
    simp only [diagProd, sigma, hd, hn]
    ring
  · rw [Complex.sub_im, Complex.ofReal_im, herm_det_im hB, herm_det_im hD, sub_zero]

lemma card_012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide

lemma prod_X_012 :
    (∏ i ∈ ({0, 1, 2} : Finset (Fin 3)), MvPolynomial.X (σ := Fin 3) (R := ℂ) i) =
      (MvPolynomial.X (σ := Fin 3) (R := ℂ) 0 : R) *
        (MvPolynomial.X (σ := Fin 3) (R := ℂ) 1 : R) *
          (MvPolynomial.X (σ := Fin 3) (R := ℂ) 2 : R) := by
  have h : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [h, Fin.prod_univ_three]

lemma detMinor_012 (B : Three) : detMinor B {0, 1, 2} = B.det := by
  have h : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [h, detMinor_univ]

lemma detPoly_diff (B D : Three) (hB : B.IsHermitian) (hD : D.IsHermitian)
    (h : sameData B D) :
    (1 - Mpoly B).det - (1 - Mpoly D).det =
      - (MvPolynomial.C (((2 * (reTriple B - reTriple D)) : ℝ) : ℂ) *
        (MvPolynomial.X (R := ℂ) 0 * MvPolynomial.X (R := ℂ) 1 *
          MvPolynomial.X (R := ℂ) 2)) := by
  rw [detPoly_eq B, detPoly_eq D]
  rw [sum_univ_finsets_fin3 (fun S => MvPolynomial.C ((-1 : ℂ) ^ S.card * detMinor B S) *
    ∏ i ∈ S, MvPolynomial.X (R := ℂ) i)]
  rw [sum_univ_finsets_fin3 (fun S => MvPolynomial.C ((-1 : ℂ) ^ S.card * detMinor D S) *
    ∏ i ∈ S, MvPolynomial.X (R := ℂ) i)]
  simp only [detMinor_empty, detMinor_singleton0, detMinor_singleton1, detMinor_singleton2,
    detMinor01, detMinor02, detMinor12, detMinor_012,
    diag_eq_sameData hB hD h 0, diag_eq_sameData hB hD h 1, diag_eq_sameData hB hD h 2,
    pair_product_eq_sameData hB hD h 0 1, pair_product_eq_sameData hB hD h 0 2,
    pair_product_eq_sameData hB hD h 1 2]
  have hBdet : B.det = D.det + (((2 * (reTriple B - reTriple D)) : ℝ) : ℂ) := by
    have hh := det_sub_sameData hB hD h
    rw [sub_eq_iff_eq_add, add_comm] at hh
    exact hh
  rw [hBdet]
  simp only [card_012, prod_X_012]
  have hneg3 : ((-1 : ℂ) ^ 3) = -1 := by norm_num
  simp only [hneg3, map_mul, map_add, map_neg, map_sub, map_one]
  ring

lemma coeff_X012 (k : Fin 3 → ℕ) :
    ((MvPolynomial.X (σ := Fin 3) (R := ℂ) 0 : R) *
      (MvPolynomial.X (σ := Fin 3) (R := ℂ) 1 : R) *
      (MvPolynomial.X (σ := Fin 3) (R := ℂ) 2 : R)).coeff (toFinsupp k) = SeriesAux.e111 k := by
  have hprod : ((MvPolynomial.X (σ := Fin 3) (R := ℂ) 0 : R) *
      (MvPolynomial.X (σ := Fin 3) (R := ℂ) 1 : R) *
      (MvPolynomial.X (σ := Fin 3) (R := ℂ) 2 : R)) =
      ∏ i ∈ (Finset.univ : Finset (Fin 3)), (MvPolynomial.X (σ := Fin 3) (R := ℂ) i : R) := by
    rw [Fin.prod_univ_three]
  rw [hprod, coeff_prod_X]
  unfold SeriesAux.e111
  by_cases hk : k = (fun _ : Fin 3 => 1)
  · have hfun : k = (fun i => if i ∈ (Finset.univ : Finset (Fin 3)) then 1 else 0) := by
      funext i; simp [hk]
    rw [if_pos hfun, if_pos hk]
  · have hfun : k ≠ (fun i => if i ∈ (Finset.univ : Finset (Fin 3)) then 1 else 0) := by
      intro h; apply hk; funext i; have := congrFun h i; simpa using this
    rw [if_neg hfun, if_neg hk]

lemma detCoeff_sub_sameData (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    SeriesAux.detCoeff B - SeriesAux.detCoeff D =
      - (((2 * (reTriple B - reTriple D)) : ℝ) : ℂ) • SeriesAux.e111 := by
  funext k
  have hp := congrArg (fun p : R => p.coeff (toFinsupp k)) (detPoly_diff B D hB.1 hD.1 h)
  rw [MvPolynomial.coeff_sub, coeff_detPoly, coeff_detPoly] at hp
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hp, MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul, coeff_X012]
  ring

end MvDet

namespace SeriesAux

def seriesPow (f : (Fin 3 → ℕ) → ℂ) : ℕ → ((Fin 3 → ℕ) → ℂ)
  | 0 => delta0
  | r + 1 => seriesMul (seriesPow f r) f

@[simp] lemma seriesPow_zero (f : (Fin 3 → ℕ) → ℂ) : seriesPow f 0 = delta0 := rfl
@[simp] lemma seriesPow_succ (f : (Fin 3 → ℕ) → ℂ) (r : ℕ) :
    seriesPow f (r + 1) = seriesMul (seriesPow f r) f := rfl

lemma seriesMul_smul_right (c : ℂ) (f g : (Fin 3 → ℕ) → ℂ) :
    seriesMul f (c • g) = c • seriesMul f g := by
  rw [seriesMul_comm, seriesMul_smul_left, seriesMul_comm]

lemma IsRealNonneg.seriesPow {f : (Fin 3 → ℕ) → ℂ} (hf : IsRealNonneg f) (r : ℕ) :
    IsRealNonneg (seriesPow f r) := by
  induction r with
  | zero =>
    simpa [seriesPow] using (IsRealNonneg.delta0Map : IsRealNonneg delta0)
  | succ r ih =>
    simpa [seriesPow] using (IsRealNonneg.mul ih hf)

def SeriesMinDeg (f : (Fin 3 → ℕ) → ℂ) (d : ℕ) : Prop :=
  ∀ k, totalDeg k < d → f k = 0

lemma SeriesMinDeg.add {f g : (Fin 3 → ℕ) → ℂ} {d : ℕ}
    (hf : SeriesMinDeg f d) (hg : SeriesMinDeg g d) : SeriesMinDeg (f + g) d := by
  intro k hk
  simp [hf k hk, hg k hk]

lemma SeriesMinDeg.smul (c : ℂ) {f : (Fin 3 → ℕ) → ℂ} {d : ℕ}
    (hf : SeriesMinDeg f d) : SeriesMinDeg (c • f) d := by
  intro k hk
  simp [hf k hk]

lemma SeriesMinDeg.zero (d : ℕ) : SeriesMinDeg (0 : (Fin 3 → ℕ) → ℂ) d := by
  intro k hk; rfl

lemma SeriesMinDeg.delta0 : SeriesMinDeg delta0 0 := by
  intro k hk; omega

lemma SeriesMinDeg.mul {f g : (Fin 3 → ℕ) → ℂ} {d1 d2 : ℕ}
    (hf : SeriesMinDeg f d1) (hg : SeriesMinDeg g d2) :
    SeriesMinDeg (seriesMul f g) (d1 + d2) := by
  intro k hk
  unfold seriesMul
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hfa : f a = 0
  · simp [hfa]
  · have hda : d1 ≤ totalDeg a := by
      by_contra hlt
      exact hfa (hf a (Nat.lt_of_not_ge hlt))
    have hsum := totalDeg_sub_add ha
    have hkb : totalDeg (fun i => k i - a i) < d2 := by omega
    rw [hg _ hkb, mul_zero]

lemma SeriesMinDeg.seriesPow {f : (Fin 3 → ℕ) → ℂ} {d : ℕ}
    (hf : SeriesMinDeg f d) (r : ℕ) : SeriesMinDeg (seriesPow f r) (d * r) := by
  induction r with
  | zero =>
    simpa [seriesPow] using SeriesMinDeg.delta0
  | succ r ih =>
    rw [seriesPow_succ]
    rw [show d * (r + 1) = d * r + d by ring]
    exact ih.mul hf

lemma SeriesMinDeg.eulerMap {f : (Fin 3 → ℕ) → ℂ} {d : ℕ} (hf : SeriesMinDeg f d) :
    SeriesMinDeg (euler f) d := by
  intro k hk
  simp [euler, hf k hk]

lemma euler_delta0 : euler delta0 = 0 := by
  funext k
  unfold euler delta0
  by_cases hk : k = (fun _ : Fin 3 => (0 : ℕ))
  · subst hk
    simp [totalDeg]
  · simp [hk]

lemma seriesMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℕ) → ℂ)
    (g : (Fin 3 → ℕ) → ℂ) :
    seriesMul (∑ i ∈ s, f i) g = ∑ i ∈ s, seriesMul (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seriesMul_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [seriesMul_add_left, ih]

lemma seriesMul_sum_right {ι : Type*} (s : Finset ι) (f : (Fin 3 → ℕ) → ℂ)
    (g : ι → (Fin 3 → ℕ) → ℂ) :
    seriesMul f (∑ i ∈ s, g i) = ∑ i ∈ s, seriesMul f (g i) := by
  rw [seriesMul_comm, seriesMul_sum_left, Finset.sum_congr rfl]
  intro i _
  rw [seriesMul_comm]

lemma euler_seriesPow (f : (Fin 3 → ℕ) → ℂ) (r : ℕ) :
    euler (seriesPow f (r + 1)) =
      ((r + 1 : ℕ) : ℂ) • seriesMul (seriesPow f r) (euler f) := by
  induction r with
  | zero =>
    simp only [seriesPow_zero, zero_add, Nat.cast_one, one_smul]
    rw [seriesMul_delta0_left]
    simp only [seriesPow_succ, seriesPow_zero, seriesMul_delta0_left]
  | succ r ih =>
    have hS : seriesMul (seriesMul (seriesPow f r) (euler f)) f =
        seriesMul (seriesPow f (r + 1)) (euler f) := by
      rw [seriesMul_assoc, seriesMul_comm (euler f) f, ← seriesMul_assoc]
      rfl
    rw [show r + 1 + 1 = (r + 1) + 1 by omega, seriesPow_succ, euler_seriesMul, ih,
      seriesMul_smul_left, hS]
    have hc : ((r + 1 : ℕ) : ℂ) + 1 = ((r + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [← hc, add_smul, one_smul]

end SeriesAux

namespace MvDet

lemma negEulerDet_eq_of_sameData (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    SeriesAux.negEulerDet B = SeriesAux.negEulerDet D +
      (((3 : ℂ) * ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)) • SeriesAux.e111) := by
  funext k
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  have hk : SeriesAux.detCoeff B k - SeriesAux.detCoeff D k = -(sC * SeriesAux.e111 k) := by
    have := congrFun (detCoeff_sub_sameData B D hB hD h) k
    simpa [sC, Pi.smul_apply, smul_eq_mul] using this
  have hdeg : (totalDeg k : ℂ) * SeriesAux.e111 k = 3 * SeriesAux.e111 k := by
    unfold SeriesAux.e111
    by_cases hk0 : k = (fun _ : Fin 3 => (1 : ℕ))
    · subst hk0
      simp [totalDeg]
    · simp [hk0]
  have hdB : SeriesAux.detCoeff B k = SeriesAux.detCoeff D k - sC * SeriesAux.e111 k := by
    have h' := hk
    rw [sub_eq_iff_eq_add] at h'
    rw [h']
    ring
  unfold SeriesAux.negEulerDet
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdB]
  have h2 : (totalDeg k : ℂ) * sC * SeriesAux.e111 k = 3 * sC * SeriesAux.e111 k := by
    rw [show (totalDeg k : ℂ) * sC * SeriesAux.e111 k =
        sC * ((totalDeg k : ℂ) * SeriesAux.e111 k) by ring, hdeg]
    ring
  rw [show -((totalDeg k : ℂ)) * (SeriesAux.detCoeff D k - sC * SeriesAux.e111 k) =
      -((totalDeg k : ℂ)) * SeriesAux.detCoeff D k +
        (totalDeg k : ℂ) * sC * SeriesAux.e111 k by ring, h2]

end MvDet

namespace SeriesAux

lemma negEulerDet_eq_neg_euler (B : Three) :
    negEulerDet B = - euler (detCoeff B) := by
  funext k
  simp only [negEulerDet, euler, Pi.neg_apply]
  ring

lemma seriesMul_neg_left (f g : (Fin 3 → ℕ) → ℂ) :
    seriesMul (-f) g = - seriesMul f g := by
  apply toSeries_injective
  rw [toSeries_seriesMul, toSeries_neg, toSeries_neg, toSeries_seriesMul, neg_mul]

lemma seriesMul_neg_right (f g : (Fin 3 → ℕ) → ℂ) :
    seriesMul f (-g) = - seriesMul f g := by
  rw [seriesMul_comm, seriesMul_neg_left, seriesMul_comm]

end SeriesAux

namespace MvDet

lemma wordCoeff_recursion (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    wordCoeff B = wordCoeff D +
      (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
        SeriesAux.seriesMul (SeriesAux.seriesMul SeriesAux.e111 (wordCoeff B)) (wordCoeff D)) := by
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  set wB := wordCoeff B
  set w0 := wordCoeff D
  set dD := SeriesAux.detCoeff D
  have hd : SeriesAux.detCoeff B = dD - sC • SeriesAux.e111 := by
    have hh := detCoeff_sub_sameData B D hB hD h
    rw [sub_eq_iff_eq_add] at hh
    rw [hh]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sC]
    ring
  have hBinv := SeriesAux.seriesMul_detCoeff_wordCoeff_fun B
  have hDinv := SeriesAux.seriesMul_detCoeff_wordCoeff_fun D
  have h1 : SeriesAux.seriesMul dD wB -
      sC • SeriesAux.seriesMul SeriesAux.e111 wB = SeriesAux.delta0 := by
    have h' := hBinv
    rw [hd, SeriesAux.seriesMul_sub_left, SeriesAux.seriesMul_smul_left] at h'
    exact h'
  have h2 := congrArg (fun f => SeriesAux.seriesMul f w0) h1
  rw [SeriesAux.seriesMul_sub_left, SeriesAux.seriesMul_smul_left,
    SeriesAux.seriesMul_delta0_left] at h2
  have hfirst : SeriesAux.seriesMul (SeriesAux.seriesMul dD wB) w0 = wB := by
    rw [SeriesAux.seriesMul_assoc, SeriesAux.seriesMul_comm wB w0,
      ← SeriesAux.seriesMul_assoc, hDinv, SeriesAux.seriesMul_delta0_left]
  rw [hfirst, sub_eq_iff_eq_add] at h2
  exact h2

lemma euler_wordCoeff_eq (D : Three) :
    SeriesAux.euler (wordCoeff D) =
      SeriesAux.seriesMul (Qpath D) (wordCoeff D) := by
  set w0 := wordCoeff D
  set dD := SeriesAux.detCoeff D
  have hDinv := SeriesAux.seriesMul_detCoeff_wordCoeff_fun D
  have h := congrArg SeriesAux.euler hDinv
  rw [SeriesAux.euler_seriesMul, SeriesAux.euler_delta0] at h
  have hBneg : SeriesAux.seriesMul dD (SeriesAux.euler w0) =
      - SeriesAux.seriesMul (SeriesAux.euler dD) w0 := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  have hdE : SeriesAux.euler dD = - SeriesAux.negEulerDet D := by
    rw [SeriesAux.negEulerDet_eq_neg_euler, neg_neg]
  have h3 : SeriesAux.seriesMul dD (SeriesAux.euler w0) = Qpath D := by
    rw [hBneg, hdE]
    simp only [SeriesAux.seriesMul_neg_left]
    rw [neg_neg]
    exact seriesMul_negEulerDet_wordCoeff D
  have h4 := congrArg (fun f => SeriesAux.seriesMul f w0) h3
  have heq : SeriesAux.seriesMul (SeriesAux.seriesMul dD (SeriesAux.euler w0)) w0 =
      SeriesAux.seriesMul (SeriesAux.seriesMul dD w0) (SeriesAux.euler w0) := by
    rw [SeriesAux.seriesMul_assoc,
      SeriesAux.seriesMul_comm (SeriesAux.euler w0) w0, ← SeriesAux.seriesMul_assoc]
  rw [heq, hDinv, SeriesAux.seriesMul_delta0_left] at h4
  exact h4

end MvDet

namespace SeriesAux

lemma SeriesMinDeg.seriesMul_left {f g : (Fin 3 → ℕ) → ℂ} {d : ℕ}
    (hf : SeriesMinDeg f d) : SeriesMinDeg (seriesMul f g) d := by
  intro k hk
  unfold seriesMul
  apply Finset.sum_eq_zero
  intro a ha
  have hda : totalDeg a < d := by
    have hsum := totalDeg_sub_add ha
    omega
  rw [hf a hda, zero_mul]

lemma SeriesMinDeg.seriesMul_right {f g : (Fin 3 → ℕ) → ℂ} {d : ℕ}
    (hg : SeriesMinDeg g d) : SeriesMinDeg (seriesMul f g) d := by
  rw [seriesMul_comm]
  exact hg.seriesMul_left

lemma SeriesMinDeg.e111Map : SeriesMinDeg e111 3 := by
  intro k hk
  unfold e111
  have hne : k ≠ (fun _ : Fin 3 => 1) := by
    intro h
    subst h
    unfold totalDeg at hk
    simp at hk
  simp [hne]

lemma IsRealNonneg.sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℕ) → ℂ)
    (hf : ∀ i ∈ s, IsRealNonneg (f i)) : IsRealNonneg (∑ i ∈ s, f i) := by
  intro k
  simpa using real_nonneg_sum s (fun i => f i k) (fun i hi => hf i hi k)

lemma seriesPow_smul (c : ℂ) (f : (Fin 3 → ℕ) → ℂ) (m : ℕ) :
    seriesPow (c • f) m = (c ^ m) • seriesPow f m := by
  induction m with
  | zero => simp [seriesPow]
  | succ m ih =>
    rw [seriesPow_succ, ih, seriesPow_succ, seriesMul_smul_left, seriesMul_smul_right,
      ← mul_smul, pow_succ]

lemma IsRealNonneg.seriesPow_smul {f : (Fin 3 → ℕ) → ℂ} {c : ℂ}
    (hc : 0 ≤ c.re ∧ c.im = 0) (hf : IsRealNonneg f) (m : ℕ) :
    IsRealNonneg (SeriesAux.seriesPow (c • f) m) := by
  rw [SeriesAux.seriesPow_smul]
  refine SeriesAux.IsRealNonneg.smul ?_ (hf.seriesPow m)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    exact real_nonneg_mul ih hc

end SeriesAux

namespace SeriesAux

lemma seriesMul_zero_right (f : (Fin 3 → ℕ) → ℂ) : seriesMul f 0 = 0 := by
  rw [seriesMul_comm, seriesMul_zero_left]

lemma real_nonneg_pow {c : ℂ} (hc : 0 ≤ c.re ∧ c.im = 0) (m : ℕ) :
    0 ≤ (c ^ m).re ∧ (c ^ m).im = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact real_nonneg_mul ih hc

lemma real_nonneg_inv_nat (m : ℕ) :
    0 ≤ (((m : ℂ)⁻¹).re) ∧ (((m : ℂ)⁻¹).im) = 0 := by
  have h : ((m : ℂ)⁻¹) = ((m : ℝ)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_inv]
  rw [h]
  simp

end SeriesAux

namespace MvDet

lemma detCoeff_eq_mul_delta0_sub (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    SeriesAux.detCoeff B =
      SeriesAux.seriesMul (SeriesAux.detCoeff D)
        (SeriesAux.delta0 -
          (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
            SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D))) := by
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  set h0 := SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)
  have hDinv := SeriesAux.seriesMul_detCoeff_wordCoeff_fun D
  have hsub := detCoeff_sub_sameData B D hB hD h
  have hdB : SeriesAux.detCoeff B = SeriesAux.detCoeff D - sC • SeriesAux.e111 := by
    have h' := hsub
    rw [sub_eq_iff_eq_add] at h'
    rw [sub_eq_add_neg]
    simpa [sC, add_comm] using h'
  have hcalc : SeriesAux.seriesMul (SeriesAux.detCoeff D) (SeriesAux.delta0 - sC • h0)
      = SeriesAux.detCoeff D - sC • SeriesAux.e111 := by
    rw [SeriesAux.seriesMul_sub_right, SeriesAux.seriesMul_smul_right,
      SeriesAux.seriesMul_delta0_right]
    congr 1
    congr 1
    unfold h0
    rw [← SeriesAux.seriesMul_assoc,
      SeriesAux.seriesMul_comm (SeriesAux.detCoeff D) SeriesAux.e111,
      SeriesAux.seriesMul_assoc, hDinv, SeriesAux.seriesMul_delta0_right]
  rw [hdB, hcalc]

lemma wordCoeff_eq_add_h (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    wordCoeff B = wordCoeff D +
      SeriesAux.seriesMul
        (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
          SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D))
        (wordCoeff B) := by
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  have hr := wordCoeff_recursion B D hB hD h
  conv_lhs => rw [hr]
  congr 1
  have hcomm : SeriesAux.seriesMul (SeriesAux.seriesMul SeriesAux.e111 (wordCoeff B)) (wordCoeff D)
      = SeriesAux.seriesMul (SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)) (wordCoeff B) := by
    rw [SeriesAux.seriesMul_assoc, SeriesAux.seriesMul_assoc,
      SeriesAux.seriesMul_comm (wordCoeff B) (wordCoeff D)]
  calc sC • SeriesAux.seriesMul (SeriesAux.seriesMul SeriesAux.e111 (wordCoeff B)) (wordCoeff D)
      = sC • SeriesAux.seriesMul (SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)) (wordCoeff B) := by
          rw [hcomm]
    _ = SeriesAux.seriesMul (sC • SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)) (wordCoeff B) := by
          rw [← SeriesAux.seriesMul_smul_left]

lemma seriesMul_wordCoeff_eq_wordCoeff (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    SeriesAux.seriesMul (wordCoeff B)
      (SeriesAux.delta0 -
        (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
          SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D))) = wordCoeff D := by
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  set h0 := SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)
  set X := SeriesAux.seriesMul (SeriesAux.delta0 - sC • h0) (wordCoeff B)
  have h1 : SeriesAux.seriesMul (SeriesAux.detCoeff D) X = SeriesAux.delta0 := by
    rw [← SeriesAux.seriesMul_assoc,
      ← detCoeff_eq_mul_delta0_sub B D hB hD h]
    exact SeriesAux.seriesMul_detCoeff_wordCoeff_fun B
  have h2 := congrArg (fun f => SeriesAux.seriesMul (wordCoeff D) f) h1
  rw [← SeriesAux.seriesMul_assoc,
    SeriesAux.seriesMul_comm (wordCoeff D) (SeriesAux.detCoeff D),
    SeriesAux.seriesMul_detCoeff_wordCoeff_fun D,
    SeriesAux.seriesMul_delta0_left,
    SeriesAux.seriesMul_delta0_right] at h2
  rw [SeriesAux.seriesMul_comm]
  change X = wordCoeff D
  exact h2

lemma euler_detCoeff_sub (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    SeriesAux.euler (SeriesAux.detCoeff B) =
      SeriesAux.seriesMul (SeriesAux.euler (SeriesAux.detCoeff D))
        (SeriesAux.delta0 -
          (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
            SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D))) -
        SeriesAux.seriesMul (SeriesAux.detCoeff D)
          (SeriesAux.euler (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
            SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D))) := by
  rw [detCoeff_eq_mul_delta0_sub B D hB hD h, SeriesAux.euler_seriesMul,
    SeriesAux.euler_sub, SeriesAux.euler_delta0, zero_sub, SeriesAux.seriesMul_neg_right]
  exact sub_eq_add_neg _ _

lemma seriesMul_Qpath_sub_delta0_sub (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) :
    SeriesAux.seriesMul (Qpath B - Qpath D)
      (SeriesAux.delta0 -
        (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
          SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D))) =
      SeriesAux.euler (((2 * (reTriple B - reTriple D) : ℝ) : ℂ) •
        SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)) := by
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  set h0 := SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)
  set hh := sC • h0
  set dD := SeriesAux.detCoeff D
  set w0 := wordCoeff D
  set wB := wordCoeff B
  have hQB : Qpath B = SeriesAux.seriesMul (SeriesAux.negEulerDet B) wB :=
    (seriesMul_negEulerDet_wordCoeff B).symm
  have hQD : Qpath D = SeriesAux.seriesMul (SeriesAux.negEulerDet D) w0 :=
    (seriesMul_negEulerDet_wordCoeff D).symm
  have hwB : SeriesAux.seriesMul wB (SeriesAux.delta0 - hh) = w0 :=
    seriesMul_wordCoeff_eq_wordCoeff B D hB hD h
  have hnegD : SeriesAux.negEulerDet D = -SeriesAux.euler dD :=
    SeriesAux.negEulerDet_eq_neg_euler D
  have hnegB' : SeriesAux.negEulerDet B = -SeriesAux.euler (SeriesAux.detCoeff B) :=
    SeriesAux.negEulerDet_eq_neg_euler B
  have heulB : SeriesAux.euler (SeriesAux.detCoeff B) =
      SeriesAux.seriesMul (SeriesAux.euler dD) (SeriesAux.delta0 - hh) -
        SeriesAux.seriesMul dD (SeriesAux.euler hh) :=
    euler_detCoeff_sub B D hB hD h
  have hQB' : Qpath B =
      SeriesAux.seriesMul (SeriesAux.seriesMul (-SeriesAux.euler dD) (SeriesAux.delta0 - hh)) wB +
      SeriesAux.seriesMul (SeriesAux.seriesMul dD (SeriesAux.euler hh)) wB := by
    rw [hQB, hnegB', heulB, neg_sub, ← SeriesAux.seriesMul_add_left]
    congr 1
    rw [SeriesAux.seriesMul_neg_left]
    abel
  have hQdiff : SeriesAux.seriesMul (Qpath B - Qpath D) (SeriesAux.delta0 - hh) =
      SeriesAux.seriesMul (SeriesAux.negEulerDet B) w0 -
        SeriesAux.seriesMul (SeriesAux.negEulerDet D) (SeriesAux.seriesMul w0 (SeriesAux.delta0 - hh)) := by
    rw [hQB, hQD, SeriesAux.seriesMul_sub_left]
    rw [SeriesAux.seriesMul_assoc (SeriesAux.negEulerDet B) wB (SeriesAux.delta0 - hh), hwB,
      SeriesAux.seriesMul_assoc (SeriesAux.negEulerDet D) w0 (SeriesAux.delta0 - hh)]
  rw [hQdiff, hnegB', hnegD, heulB, neg_sub]
  have hdDw0 : SeriesAux.seriesMul dD w0 = SeriesAux.delta0 :=
    SeriesAux.seriesMul_detCoeff_wordCoeff_fun D
  have hw0h : SeriesAux.seriesMul w0 (SeriesAux.delta0 - hh) =
      SeriesAux.seriesMul (SeriesAux.delta0 - hh) w0 := SeriesAux.seriesMul_comm _ _
  calc
    SeriesAux.seriesMul (SeriesAux.seriesMul dD (SeriesAux.euler hh) -
        SeriesAux.seriesMul (SeriesAux.euler dD) (SeriesAux.delta0 - hh)) w0 -
      SeriesAux.seriesMul (-SeriesAux.euler dD) (SeriesAux.seriesMul w0 (SeriesAux.delta0 - hh))
      = SeriesAux.seriesMul (SeriesAux.seriesMul dD (SeriesAux.euler hh)) w0 -
          SeriesAux.seriesMul (SeriesAux.seriesMul (SeriesAux.euler dD) (SeriesAux.delta0 - hh)) w0 -
          SeriesAux.seriesMul (-SeriesAux.euler dD) (SeriesAux.seriesMul w0 (SeriesAux.delta0 - hh)) := by
          rw [SeriesAux.seriesMul_sub_left]
    _ = SeriesAux.seriesMul (SeriesAux.seriesMul dD (SeriesAux.euler hh)) w0 := by
          have hneg : SeriesAux.seriesMul (-SeriesAux.euler dD)
              (SeriesAux.seriesMul w0 (SeriesAux.delta0 - hh)) =
              - SeriesAux.seriesMul (SeriesAux.seriesMul (SeriesAux.euler dD) (SeriesAux.delta0 - hh)) w0 := by
            rw [SeriesAux.seriesMul_neg_left]
            have hinner : SeriesAux.seriesMul (SeriesAux.euler dD)
                (SeriesAux.seriesMul w0 (SeriesAux.delta0 - hh)) =
                SeriesAux.seriesMul (SeriesAux.seriesMul (SeriesAux.euler dD) (SeriesAux.delta0 - hh)) w0 := by
              rw [SeriesAux.seriesMul_comm w0 (SeriesAux.delta0 - hh), ← SeriesAux.seriesMul_assoc]
            rw [hinner]
          rw [hneg, sub_neg_eq_add, sub_add_cancel]
    _ = SeriesAux.euler hh := by
          calc SeriesAux.seriesMul (SeriesAux.seriesMul dD (SeriesAux.euler hh)) w0
              = SeriesAux.seriesMul dD (SeriesAux.seriesMul (SeriesAux.euler hh) w0) :=
                SeriesAux.seriesMul_assoc _ _ _
            _ = SeriesAux.seriesMul dD (SeriesAux.seriesMul w0 (SeriesAux.euler hh)) := by
                rw [SeriesAux.seriesMul_comm (SeriesAux.euler hh) w0]
            _ = SeriesAux.seriesMul (SeriesAux.seriesMul dD w0) (SeriesAux.euler hh) := by
                rw [← SeriesAux.seriesMul_assoc]
            _ = SeriesAux.euler hh := by
                rw [hdDw0, SeriesAux.seriesMul_delta0_left]

end MvDet

namespace SeriesAux

lemma h_mul_euler_seriesPow (h : (Fin 3 → ℕ) → ℂ) (r : ℕ) :
    seriesMul h (euler (seriesPow h (r + 1))) =
      (((r + 1 : ℕ) : ℂ) / ((r + 2 : ℕ) : ℂ)) • euler (seriesPow h (r + 2)) := by
  rw [euler_seriesPow h r, euler_seriesPow h (r + 1), seriesMul_smul_right]
  have hpow : seriesMul h (seriesPow h r) = seriesPow h (r + 1) := by
    rw [seriesMul_comm]
    rfl
  rw [← seriesMul_assoc, hpow]
  rw [smul_smul]
  congr 1
  have h2 : ((r + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r + 2 ≠ 0)
  have hcast : ((r + 1 + 1 : ℕ) : ℂ) = ((r + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast]
  field_simp

lemma inv_mul_div_nat (n : ℕ) :
    (((n + 1 : ℕ) : ℂ)⁻¹) * (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) =
      (((n + 2 : ℕ) : ℂ)⁻¹) := by
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have h2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  field_simp

lemma telescoping (h : (Fin 3 → ℕ) → ℂ) (N : ℕ) :
    seriesMul (delta0 - h)
      (∑ m ∈ Finset.range N,
        (((m + 1 : ℕ) : ℂ)⁻¹) • euler (seriesPow h (m + 1))) =
      euler h - (((N + 1 : ℕ) : ℂ)⁻¹) • euler (seriesPow h (N + 1)) := by
  induction N with
  | zero =>
    simp [seriesPow_succ, seriesMul_delta0_left, seriesMul_zero_right]
  | succ N ih =>
    rw [Finset.sum_range_succ, seriesMul_add_right, ih]
    rw [SeriesAux.seriesMul_sub_left, SeriesAux.seriesMul_delta0_left]
    rw [SeriesAux.seriesMul_smul_right, h_mul_euler_seriesPow h N]
    rw [smul_smul, inv_mul_div_nat N]
    have hcancel :
        euler h - (((N + 1 : ℕ) : ℂ)⁻¹) • euler (seriesPow h (N + 1)) +
          ((((N + 1 : ℕ) : ℂ)⁻¹) • euler (seriesPow h (N + 1)) -
            (((N + 2 : ℕ) : ℂ)⁻¹) • euler (seriesPow h (N + 2))) =
        euler h - (((N + 2 : ℕ) : ℂ)⁻¹) • euler (seriesPow h (N + 2)) := by
      abel
    exact hcancel

end SeriesAux

namespace MvDet

lemma Qpath_sub_isRealNonneg (B D : Three) (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) (ht : reTriple D ≤ reTriple B) :
    SeriesAux.IsRealNonneg (Qpath B - Qpath D) := by
  set sC : ℂ := ((2 * (reTriple B - reTriple D) : ℝ) : ℂ)
  set h0 := SeriesAux.seriesMul SeriesAux.e111 (wordCoeff D)
  set hh := sC • h0
  set dD := SeriesAux.detCoeff D
  set w0 := wordCoeff D
  set wB := wordCoeff B
  have hQdiff : SeriesAux.seriesMul (Qpath B - Qpath D) (SeriesAux.delta0 - hh) =
      SeriesAux.euler hh :=
    seriesMul_Qpath_sub_delta0_sub B D hB hD h
  have hwB : SeriesAux.seriesMul wB (SeriesAux.delta0 - hh) = w0 :=
    seriesMul_wordCoeff_eq_wordCoeff B D hB hD h
  have hdDw0 : SeriesAux.seriesMul dD w0 = SeriesAux.delta0 :=
    SeriesAux.seriesMul_detCoeff_wordCoeff_fun D
  set inv := SeriesAux.seriesMul wB dD
  have hinv : SeriesAux.seriesMul (SeriesAux.delta0 - hh) inv = SeriesAux.delta0 := by
    change SeriesAux.seriesMul (SeriesAux.delta0 - hh) (SeriesAux.seriesMul wB dD) = SeriesAux.delta0
    rw [← SeriesAux.seriesMul_assoc, SeriesAux.seriesMul_comm (SeriesAux.delta0 - hh) wB, hwB,
      SeriesAux.seriesMul_comm w0 dD, hdDw0]
  have hQeq : Qpath B - Qpath D = SeriesAux.seriesMul (SeriesAux.euler hh) inv := by
    have h1 := congrArg (fun f => SeriesAux.seriesMul f inv) hQdiff
    rw [SeriesAux.seriesMul_assoc, hinv, SeriesAux.seriesMul_delta0_right] at h1
    exact h1
  have hw0nonneg : SeriesAux.IsRealNonneg w0 := by
    intro k
    exact Rec.wordCoeff_psd_nonneg D hD k
  have hh0nonneg : SeriesAux.IsRealNonneg h0 :=
    SeriesAux.IsRealNonneg.mul SeriesAux.IsRealNonneg.e111Map hw0nonneg
  have hsCnonneg : 0 ≤ sC.re ∧ sC.im = 0 := by
    have h2 : 0 ≤ 2 * (reTriple B - reTriple D) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr ht)
    constructor
    · change 0 ≤ ((2 * (reTriple B - reTriple D) : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      exact h2
    · change ((2 * (reTriple B - reTriple D) : ℝ) : ℂ).im = 0
      rw [Complex.ofReal_im]
  have hhnonneg : SeriesAux.IsRealNonneg hh :=
    SeriesAux.IsRealNonneg.smul hsCnonneg hh0nonneg
  have hhmin : SeriesAux.SeriesMinDeg hh 3 := by
    have h0min : SeriesAux.SeriesMinDeg h0 3 :=
      SeriesAux.SeriesMinDeg.seriesMul_left SeriesAux.SeriesMinDeg.e111Map
    exact SeriesAux.SeriesMinDeg.smul sC h0min
  intro k
  let N := totalDeg k
  let S : (Fin 3 → ℕ) → ℂ :=
    ∑ m ∈ Finset.range N,
      (((m + 1 : ℕ) : ℂ)⁻¹) • SeriesAux.euler (SeriesAux.seriesPow hh (m + 1))
  have htele := SeriesAux.telescoping hh N
  have hzero : (Qpath B - Qpath D - S) k = 0 := by
    have hsub : Qpath B - Qpath D - S =
        (((N + 1 : ℕ) : ℂ)⁻¹) •
          SeriesAux.seriesMul inv (SeriesAux.euler (SeriesAux.seriesPow hh (N + 1))) := by
      have hL : SeriesAux.seriesMul (Qpath B - Qpath D - S) (SeriesAux.delta0 - hh) =
          (((N + 1 : ℕ) : ℂ)⁻¹) •
            SeriesAux.euler (SeriesAux.seriesPow hh (N + 1)) := by
        rw [SeriesAux.seriesMul_sub_left, hQdiff,
          SeriesAux.seriesMul_comm S (SeriesAux.delta0 - hh), htele]
        abel
      have h2 := congrArg (fun f => SeriesAux.seriesMul f inv) hL
      rw [SeriesAux.seriesMul_assoc, hinv, SeriesAux.seriesMul_delta0_right,
        SeriesAux.seriesMul_smul_left,
        SeriesAux.seriesMul_comm (SeriesAux.euler (SeriesAux.seriesPow hh (N + 1))) inv] at h2
      exact h2
    have hmin : SeriesAux.SeriesMinDeg
        ((((N + 1 : ℕ) : ℂ)⁻¹) •
          SeriesAux.seriesMul inv (SeriesAux.euler (SeriesAux.seriesPow hh (N + 1))))
        (3 * (N + 1)) := by
      have h1 : SeriesAux.SeriesMinDeg (SeriesAux.seriesPow hh (N + 1)) (3 * (N + 1)) :=
        hhmin.seriesPow (N + 1)
      have h2 : SeriesAux.SeriesMinDeg
          (SeriesAux.euler (SeriesAux.seriesPow hh (N + 1))) (3 * (N + 1)) :=
        h1.eulerMap
      have h3 : SeriesAux.SeriesMinDeg
          (SeriesAux.seriesMul inv (SeriesAux.euler (SeriesAux.seriesPow hh (N + 1))))
          (3 * (N + 1)) :=
        SeriesAux.SeriesMinDeg.seriesMul_right (f := inv) h2
      exact SeriesAux.SeriesMinDeg.smul (((N + 1 : ℕ) : ℂ)⁻¹) h3
    rw [hsub]
    exact hmin k (by dsimp [N]; omega)
  have hval : (Qpath B - Qpath D) k = S k := by
    have hh0 := hzero
    rw [Pi.sub_apply] at hh0
    exact sub_eq_zero.mp hh0
  rw [hval]
  have hSnonneg : SeriesAux.IsRealNonneg S := by
    apply SeriesAux.IsRealNonneg.sum
    intro m hm
    exact SeriesAux.IsRealNonneg.smul (SeriesAux.real_nonneg_inv_nat (m + 1))
      (SeriesAux.IsRealNonneg.eulerMap (hhnonneg.seriesPow (m + 1)))
  exact hSnonneg k

end MvDet

namespace MvDet

lemma exists_perm_of_wordContent_eq {m : ℕ} {p q : Fin m → Fin 3}
    (h : wordContent p = wordContent q) :
    ∃ e : Equiv.Perm (Fin m), ∀ j, q (e j) = p j := by
  classical
  have hfib_card : ∀ (r : Fin m → Fin 3) (i : Fin 3),
      (Finset.univ.filter (fun j => r j = i)).card = wordContent r i := by
    intro r i
    rw [Finset.card_filter]
    rfl
  have hcard : ∀ i : Fin 3,
      Fintype.card {x : Fin m // p x = i} = Fintype.card {x : Fin m // q x = i} := by
    intro i
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun j : Fin m => p j = i)).card = wordContent p i from
      hfib_card p i,
      show (Finset.univ.filter (fun j : Fin m => q j = i)).card = wordContent q i from
      hfib_card q i, h]
  let ef : ∀ i : Fin 3, {x : Fin m // p x = i} ≃ {x : Fin m // q x = i} :=
    fun i => Fintype.equivOfCardEq (hcard i)
  let E : (Σ i : Fin 3, {x : Fin m // p x = i}) ≃
      (Σ i : Fin 3, {x : Fin m // q x = i}) := Equiv.sigmaCongrRight ef
  let e : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv p).symm.trans (E.trans (Equiv.sigmaFiberEquiv q))
  refine ⟨e, ?_⟩
  intro j
  change q ((ef (p j) ⟨j, rfl⟩).val) = p j
  exact (ef (p j) ⟨j, rfl⟩).2

lemma deltaKernel_comp_eq_of_wordContent_eq {m : ℕ} {p q : Fin m → Fin 3}
    (h : wordContent p = wordContent q) (n : ℕ) (a : Fin 3 → ℝ) :
    deltaKernel n m (a ∘ p) = deltaKernel n m (a ∘ q) := by
  obtain ⟨e, he⟩ := exists_perm_of_wordContent_eq h
  have hp : (a ∘ q) ∘ e = a ∘ p := by
    funext j
    simp [Function.comp_def, he j]
  rw [← deltaKernel_perm n m (a ∘ q) e, hp]

end MvDet

namespace MvDet

lemma totalDeg_wordContent {m : ℕ} (p : Fin m → Fin 3) :
    totalDeg (wordContent p) = m := by
  unfold totalDeg wordContent
  rw [Finset.sum_comm]
  have h : ∀ j : Fin m, (∑ i : Fin 3, if p j = i then (1 : ℕ) else 0) = 1 := by
    intro j
    rw [Finset.sum_eq_single (p j)]
    · simp
    · intro i _ hne
      rw [if_neg (fun h => hne h.symm)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp [h]

noncomputable def contentDelta (n m : ℕ) (a : Fin 3 → ℝ) (k : Fin 3 → ℕ) : ℝ :=
  if h : ∃ p : Fin m → Fin 3, wordContent p = k then
    deltaKernel n m (a ∘ Classical.choose h)
  else 0

lemma contentDelta_eq_of_content {n m : ℕ} {a : Fin 3 → ℝ} {p : Fin m → Fin 3}
    {k : Fin 3 → ℕ} (hp : wordContent p = k) :
    contentDelta n m a k = deltaKernel n m (a ∘ p) := by
  unfold contentDelta
  have h : ∃ q : Fin m → Fin 3, wordContent q = k := ⟨p, hp⟩
  rw [dif_pos h]
  have hc : wordContent (Classical.choose h) = k := Classical.choose_spec h
  exact deltaKernel_comp_eq_of_wordContent_eq (hc.trans hp.symm) n a

lemma defect_eq_sum_contentDelta {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (n m : ℕ) (hm : 1 ≤ m) (B : Three) :
    defect n m (diagonal (Complex.ofReal ∘ a)) B =
      ∑ k ∈ (Finset.univ : Finset (Fin m → Fin 3)).image wordContent,
        (Qpath B k).re * contentDelta n m a k := by
  have hpath := path_expansion_re n m hm a ha B
  change (wordAvg n m (diagonal (Complex.ofReal ∘ a)) B).re -
    (((diagonal (Complex.ofReal ∘ a) ^ ((n : ℝ) / m) * B) ^ m).trace).re = _
  rw [hpath]
  have hstep : ∀ p : Fin m → Fin 3,
      (pathWeight B p).re * deltaKernel n m (a ∘ p) =
      (pathWeight B p).re * contentDelta n m a (wordContent p) := by
    intro p
    rw [contentDelta_eq_of_content (p := p) rfl]
  simp_rw [hstep]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image wordContent) (g := wordContent)
    (f := fun p : Fin m → Fin 3 =>
      (pathWeight B p).re * contentDelta n m a (wordContent p))]
  · apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨p0, _, hp0⟩ := Finset.mem_image.mp hk
    have htot : totalDeg k = m := by rw [← hp0, totalDeg_wordContent p0]
    subst m
    have hQ : Qpath B k = pathSum B k := by
      rw [Qpath_eq_coeff B k (by omega)]
      exact coeff_trPoly_eq_pathSum B k (by omega)
    have hfiber : ∑ p ∈ Finset.univ.filter (fun p : Fin (totalDeg k) → Fin 3 => wordContent p = k),
        (pathWeight B p).re * contentDelta n (totalDeg k) a (wordContent p) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin (totalDeg k) → Fin 3 => wordContent p = k),
          (pathWeight B p).re) * contentDelta n (totalDeg k) a k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfiber]
    have hre : (∑ p ∈ Finset.univ.filter (fun p : Fin (totalDeg k) → Fin 3 => wordContent p = k),
          (pathWeight B p).re) = (Qpath B k).re := by
      rw [hQ]
      unfold pathSum
      rw [Complex.re_sum]
      have hre' : (∑ p : Fin (totalDeg k) → Fin 3,
          (if wordContent p = k then pathWeight B p else 0).re) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (totalDeg k) → Fin 3 => wordContent p = k),
            (pathWeight B p).re := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hc : wordContent p = k <;> simp [hc]
      exact hre'.symm
    rw [hre]
  · intro p _
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩

end MvDet

namespace MvDet

lemma sameData_trans {A B C : Three} (h1 : sameData A B) (h2 : sameData B C) :
    sameData A C :=
  ⟨fun i => (h2.1 i).trans (h1.1 i), fun i j => (h2.2 i j).trans (h1.2 i j)⟩

lemma contentDelta_nonneg {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    (n m : ℕ) (hm : 1 ≤ m) (k : Fin 3 → ℕ) :
    0 ≤ contentDelta n m a k := by
  unfold contentDelta
  by_cases h : ∃ p : Fin m → Fin 3, wordContent p = k
  · rw [dif_pos h]
    exact deltaKernel_nonneg n m hm (a ∘ Classical.choose h) (fun j => ha _)
  · rw [dif_neg h]

lemma Qpath_re_le_of_sameData {B D : Three} (hB : B.PosSemidef) (hD : D.PosSemidef)
    (h : sameData B D) (ht : reTriple D ≤ reTriple B) (k : Fin 3 → ℕ) :
    (Qpath D k).re ≤ (Qpath B k).re := by
  have hq := Qpath_sub_isRealNonneg B D hB hD h ht k
  simp only [Pi.sub_apply, Complex.sub_re] at hq
  linarith

theorem defect_monotone_reTriple {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B D : Three} (hB : B.PosSemidef) (hD : D.PosSemidef) (h : sameData B D)
    (ht : reTriple D ≤ reTriple B) (n m : ℕ) (hm : 1 ≤ m) :
    defect n m (diagonal (Complex.ofReal ∘ a)) D ≤
    defect n m (diagonal (Complex.ofReal ∘ a)) B := by
  rw [defect_eq_sum_contentDelta ha n m hm D, defect_eq_sum_contentDelta ha n m hm B]
  apply Finset.sum_le_sum
  intro k hk
  have hle := Qpath_re_le_of_sameData hB hD h ht k
  have hcd := contentDelta_nonneg ha n m hm k
  exact mul_le_mul_of_nonneg_right hle hcd

theorem defect_min_at_boundary {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B : Three} (hB : B.PosSemidef) (n m : ℕ) (hm : 1 ≤ m) :
    ∃ D : Three, D.PosSemidef ∧ sameData B D ∧ boundary D ∧
      ∀ C : Three, C.PosSemidef → sameData B C →
        defect n m (diagonal (Complex.ofReal ∘ a)) D ≤
        defect n m (diagonal (Complex.ofReal ∘ a)) C := by
  obtain ⟨D, hD, hd, hl, hb⟩ := exists_lower_representative hB
  refine ⟨D, hD, hd, hb, fun C hC hCdata => ?_⟩
  have ht : reTriple D ≤ reTriple C := by
    rw [hl, ← hCdata.lower_eq]
    exact lower_le_triple hC
  have hCD : sameData C D := sameData_trans (sameData_symm hCdata) hd
  exact defect_monotone_reTriple ha hC hD hCD ht n m hm

end MvDet

namespace MvDet

theorem defect_monotone_inBasis {A : Three} (hA : A.PosSemidef)
    {B C : Three} (hB : B.PosSemidef) (hC : C.PosSemidef)
    (h : sameData (inBasis hA B) (inBasis hA C))
    (ht : reTriple (inBasis hA C) ≤ reTriple (inBasis hA B))
    (n m : ℕ) (hm : 1 ≤ m) :
    defect n m A C ≤ defect n m A B := by
  rw [basis_defect hA C, basis_defect hA B]
  exact defect_monotone_reTriple hA.eigenvalues_nonneg (basis_psd hA hB) (basis_psd hA hC)
    h ht n m hm

theorem defect_min_at_boundary_inBasis {A : Three} (hA : A.PosSemidef)
    {B : Three} (hB : B.PosSemidef) (n m : ℕ) (hm : 1 ≤ m) :
    ∃ D : Three, D.PosSemidef ∧ sameData (inBasis hA B) (inBasis hA D) ∧
      boundary (inBasis hA D) ∧
      ∀ C : Three, C.PosSemidef → sameData (inBasis hA B) (inBasis hA C) →
        defect n m A D ≤ defect n m A C := by
  obtain ⟨D0, hD0, hd0, hb0, hmin⟩ :=
    defect_min_at_boundary hA.eigenvalues_nonneg (basis_psd hA hB) n m hm
  refine ⟨(inBasis hA).symm D0, ?_, ?_, ?_, fun C hC hCdata => ?_⟩
  · rw [inBasis, Unitary.conjStarAlgAut_symm]
    exact hD0.mul_mul_conjTranspose_same _
  · rw [StarAlgEquiv.apply_symm_apply]
    exact hd0
  · rw [StarAlgEquiv.apply_symm_apply]
    exact hb0
  · rw [basis_defect hA ((inBasis hA).symm D0), basis_defect hA C,
      StarAlgEquiv.apply_symm_apply]
    exact hmin (inBasis hA C) (basis_psd hA hC) hCdata

theorem defect_monotone_phase {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B : Three} (hB : B.PosSemidef) {z1 z2 : ℂ}
    (hz1 : ‖z1‖ = ‖B 0 2‖) (hz2 : ‖z2‖ = ‖B 0 2‖)
    (h1 : (representative B z1).PosSemidef) (h2 : (representative B z2).PosSemidef)
    (hcos : z1.re ≤ z2.re) (n m : ℕ) (hm : 1 ≤ m) :
    defect n m (diagonal (Complex.ofReal ∘ a)) (representative B z1) ≤
    defect n m (diagonal (Complex.ofReal ∘ a)) (representative B z2) := by
  have hd1 := representative_data hB.1 hz1
  have hd2 := representative_data hB.1 hz2
  have hsame : sameData (representative B z2) (representative B z1) :=
    sameData_trans (sameData_symm hd2) hd1
  have ht : reTriple (representative B z1) ≤ reTriple (representative B z2) := by
    rw [representative_triple, representative_triple]
    exact mul_le_mul_of_nonneg_left hcos (by positivity)
  exact defect_monotone_reTriple ha h2 h1 hsame ht n m hm

end MvDet

theorem defect_monotone_reTriple {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B D : Three} (hB : B.PosSemidef) (hD : D.PosSemidef) (h : sameData B D)
    (ht : reTriple D ≤ reTriple B) (n m : ℕ) (hm : 1 ≤ m) :
    defect n m (diagonal (Complex.ofReal ∘ a)) D ≤
    defect n m (diagonal (Complex.ofReal ∘ a)) B :=
  MvDet.defect_monotone_reTriple ha hB hD h ht n m hm

theorem defect_min_at_boundary {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B : Three} (hB : B.PosSemidef) (n m : ℕ) (hm : 1 ≤ m) :
    ∃ D : Three, D.PosSemidef ∧ sameData B D ∧ boundary D ∧
      ∀ C : Three, C.PosSemidef → sameData B C →
        defect n m (diagonal (Complex.ofReal ∘ a)) D ≤
        defect n m (diagonal (Complex.ofReal ∘ a)) C :=
  MvDet.defect_min_at_boundary ha hB n m hm

theorem defect_monotone_inBasis {A : Three} (hA : A.PosSemidef)
    {B C : Three} (hB : B.PosSemidef) (hC : C.PosSemidef)
    (h : sameData (inBasis hA B) (inBasis hA C))
    (ht : reTriple (inBasis hA C) ≤ reTriple (inBasis hA B))
    (n m : ℕ) (hm : 1 ≤ m) :
    defect n m A C ≤ defect n m A B :=
  MvDet.defect_monotone_inBasis hA hB hC h ht n m hm

theorem defect_min_at_boundary_inBasis {A : Three} (hA : A.PosSemidef)
    {B : Three} (hB : B.PosSemidef) (n m : ℕ) (hm : 1 ≤ m) :
    ∃ D : Three, D.PosSemidef ∧ sameData (inBasis hA B) (inBasis hA D) ∧
      boundary (inBasis hA D) ∧
      ∀ C : Three, C.PosSemidef → sameData (inBasis hA B) (inBasis hA C) →
        defect n m A D ≤ defect n m A C :=
  MvDet.defect_min_at_boundary_inBasis hA hB n m hm

theorem defect_monotone_phase {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {B : Three} (hB : B.PosSemidef) {z1 z2 : ℂ}
    (hz1 : ‖z1‖ = ‖B 0 2‖) (hz2 : ‖z2‖ = ‖B 0 2‖)
    (h1 : (representative B z1).PosSemidef) (h2 : (representative B z2).PosSemidef)
    (hcos : z1.re ≤ z2.re) (n m : ℕ) (hm : 1 ≤ m) :
    defect n m (diagonal (Complex.ofReal ∘ a)) (representative B z1) ≤
    defect n m (diagonal (Complex.ofReal ∘ a)) (representative B z2) :=
  MvDet.defect_monotone_phase ha hB hz1 hz2 h1 h2 hcos n m hm

end
end RefinedBMV.Phase7
