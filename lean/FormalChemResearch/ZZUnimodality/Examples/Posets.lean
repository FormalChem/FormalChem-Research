module

public import FormalChemResearch.ZZUnimodality.BlockGraph
public import Mathlib.Order.Antichain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
open Finset Polynomial
open scoped BigOperators

namespace FormalChemResearch.ZZ.Posets
noncomputable section
universe u
variable {P : Type u} [PartialOrder P] [Fintype P]

abbrev IdealSet (P : Type*) [PartialOrder P] := LowerSet P
abbrev IndependentFamily (P : Type*) [PartialOrder P] := {s : Finset P // IsAntichain (· ≤ ·) (s : Set P)}
instance : Fintype (IndependentFamily P) := by classical exact Fintype.ofFinite _
instance : Finite (IdealSet P) := Finite.of_injective _ (SetLike.coe_injective (A := LowerSet P))
instance : Fintype (IdealSet P) := Fintype.ofFinite _

def maxima (I : IdealSet P) : Finset P := by classical exact {x | Maximal (· ∈ I) x}.toFinset

@[simp] theorem mem_maxElems {I : IdealSet P} {x : P} :
    x ∈ maxima I ↔ Maximal (· ∈ I) x := by classical exact Set.mem_toFinset

def topFamily (I : IdealSet P) : IndependentFamily P :=
  ⟨maxima I, by simpa only [maxima, Set.coe_toFinset] using
    setOfPred_maximal_antichain (· ∈ I)⟩

def antichainEquivOrderIdeal : IndependentFamily P ≃ IdealSet P where
  toFun A := lowerClosure (A.val : Set P)
  invFun := topFamily
  left_inv A := by
    apply Subtype.ext
    ext x
    exact mem_maxElems.trans A.property.maximal_mem_lowerClosure_iff_mem
  right_inv I := by
    ext x
    change (∃ y ∈ maxima I, x ≤ y) ↔ x ∈ I
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact I.lower hxy (mem_maxElems.mp hy).prop
    · intro hx
      obtain ⟨y, hxy, hy⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ I) x hx
      exact ⟨y, mem_maxElems.mpr hy, hxy⟩

variable (P) in
def antichainPoly : ℕ[X] := ∑ A : IndependentFamily P, X ^ A.val.card

variable (P) in
def cubePoly : ℕ[X] := ∑ I : IdealSet P, (1 + X) ^ (maxima I).card

variable (P) in
def posetWidth : ℕ := univ.sup (fun A : IndependentFamily P => A.val.card)

theorem cubePoly_eq_antichainPoly_shift : cubePoly P = (antichainPoly P).comp (X + 1) := by
  classical
  rw [antichainPoly, Polynomial.sum_comp]
  simp only [pow_comp, X_comp]
  exact (antichainEquivOrderIdeal.symm.sum_comp (fun A : IndependentFamily P => (1 + X : ℕ[X]) ^ A.val.card)).trans
    (by simp [add_comm])

theorem antichainPoly_coeff (k : ℕ) : (antichainPoly P).coeff k =
    Fintype.card {A : IndependentFamily P // A.val.card = k} := by
  classical
  simp [antichainPoly, coeff_X_pow, Fintype.card_subtype, eq_comm]

theorem antichainPoly_coeff_zero : (antichainPoly P).coeff 0 = 1 := by
  classical
  rw [antichainPoly_coeff, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨∅, by simp⟩, rfl⟩, ?_⟩
  intro a
  exact Subtype.ext (Subtype.ext (card_eq_zero.mp a.property))

private theorem exists_antichain_card {k : ℕ} (hk : k ≤ posetWidth P) :
    ∃ A : IndependentFamily P, A.val.card = k := by
  classical
  have h : (univ : Finset (IndependentFamily P)).Nonempty := ⟨⟨∅, by simp⟩, mem_univ _⟩
  obtain ⟨A, _, ha⟩ := sup_mem_of_nonempty (f := fun A : IndependentFamily P => A.val.card) h
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (s := A.val) (by change A.val.card = posetWidth P at ha; rwa [ha])
  exact ⟨⟨S, A.property.subset hS⟩, hs⟩

theorem antichainPoly_coeff_pos_of_le_width {k : ℕ} (hk : k ≤ posetWidth P) :
    0 < (antichainPoly P).coeff k := by
  rw [antichainPoly_coeff, Fintype.card_pos_iff]
  obtain ⟨a, ha⟩ := exists_antichain_card hk
  exact ⟨⟨a, ha⟩⟩

theorem cubePoly_coeff (k : ℕ) : (cubePoly P).coeff k =
    ∑ A : IndependentFamily P, A.val.card.choose k := by
  rw [cubePoly_eq_antichainPoly_shift, antichainPoly, Polynomial.sum_comp, finsetSum_coeff]
  simp [coeff_X_add_one_pow]

theorem cubePoly_right_half_strict_anti {k : ℕ} (hk : k < posetWidth P) (hhalf : posetWidth P ≤ 2*k+1) :
    (cubePoly P).coeff (k+1) < (cubePoly P).coeff k := by
  classical
  rw [cubePoly_coeff, cubePoly_coeff]
  apply sum_lt_sum
  · intro A _
    have ha : A.val.card ≤ posetWidth P := le_sup (f := fun A : IndependentFamily P => A.val.card) (mem_univ A)
    have h := Nat.choose_succ_right_eq A.val.card k
    have hle : A.val.card - k ≤ k + 1 := by omega
    exact Nat.le_of_mul_le_mul_right (h.trans_le (Nat.mul_le_mul_left _ hle)) (by omega)
  · obtain ⟨A, hA⟩ := exists_antichain_card hk.le
    exact ⟨A, mem_univ _, by simp [hA]⟩

end
end FormalChemResearch.ZZ.Posets

open Finset Polynomial
namespace FormalChemResearch.ZZ.Posets
noncomputable section
variable {P : Type*} [PartialOrder P] [Fintype P]

def removeMax (I : IdealSet P) (S : Finset P) (hS : S ⊆ maxima I) : IdealSet P where
  carrier := (I : Set P) \ S
  lower' := by
    intro x y hxy hy
    refine ⟨I.lower hxy hy.1, fun hx => hy.2 ?_⟩
    have he := (mem_maxElems.mp (hS hx)).eq_of_le hy.1 hxy
    exact he ▸ hx

/-- An intermediate ideal is determined by the removed elements that it retains. -/
def booleanIntervalEquiv (I : IdealSet P) (S : Finset P) (hS : S ⊆ maxima I) :
    Set (↥S) ≃o Set.Icc (removeMax I S hS) I where
  toFun T := ⟨⟨{x | x ∈ I ∧ ∀ h : x ∈ S, (⟨x,h⟩ : S) ∈ T}, by
    intro x y hxy hy
    refine ⟨I.lower hxy hy.1, fun hx => ?_⟩
    have he := (mem_maxElems.mp (hS hx)).eq_of_le hy.1 hxy
    subst y
    exact hy.2 hx⟩, (fun _ hx => ⟨hx.1, fun h => (hx.2 h).elim⟩), (fun _ hx => hx.1)⟩
  invFun J := {s | s.val ∈ J.val}
  left_inv T := by
    ext x
    exact ⟨fun h => h.2 x.property, fun hx => ⟨(mem_maxElems.mp (hS x.property)).prop, fun _ => hx⟩⟩
  right_inv J := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨hx, h⟩
      by_cases hs : x ∈ S
      · exact h hs
      · exact J.property.1 ⟨hx, hs⟩
    · exact fun hx => ⟨J.property.2 hx, fun _ => hx⟩
  map_rel_iff' := by
    intro T U
    constructor
    · intro h x hx
      exact (h (show x.val ∈ I ∧ ∀ h : x.val ∈ S, (⟨x.val,h⟩ : S) ∈ T from
        ⟨(mem_maxElems.mp (hS x.property)).prop, fun _ => hx⟩)).2 x.property
    · exact fun h _ hx => ⟨hx.1, fun hs => h (hx.2 hs)⟩

omit [PartialOrder P] [Fintype P] in
theorem powerset_weight (s : Finset P) :
    ∑ t ∈ s.powerset, (X : ℕ[X]) ^ t.card = (1 + X)^s.card := by
  classical
  simpa using (prod_one_add (f := fun _ : P => (X : ℕ[X])) s).symm

theorem cubePoly_eq_booleanIntervals : cubePoly P =
    ∑ I : IdealSet P, ∑ S ∈ (maxima I).powerset, X ^ S.card := by
  simp [cubePoly, powerset_weight]

end
end FormalChemResearch.ZZ.Posets

open Finset Polynomial
namespace FormalChemResearch.ZZ.Posets
noncomputable section

/-- SpinedOrder vertices are linearly ordered. Leaf j lies above exactly the first cut j vertices. -/
def SpinedOrder (n w : ℕ) (_cut : Fin w → ℕ) := Fin n ⊕ Fin w
namespace SpinedOrder
variable {n w : ℕ} {cut : Fin w → ℕ}

def spineOrder : SpinedOrder n w cut → SpinedOrder n w cut → Prop
  | .inl i, .inl j => i ≤ j
  | .inl i, .inr j => i.val < cut j
  | .inr _, .inl _ => False
  | .inr i, .inr j => i = j

instance : PartialOrder (SpinedOrder n w cut) where
  le := spineOrder
  le_refl x := by cases x <;> simp [spineOrder]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [spineOrder] <;> intros <;> first | omega | grind
  le_antisymm a b := by cases a <;> cases b <;> simp [spineOrder] <;> first | omega | grind

instance : Fintype (SpinedOrder n w cut) := inferInstanceAs (Fintype (Fin n ⊕ Fin w))

def incomparableLeaves (cut : Fin w → ℕ) (i : Fin n) : Finset (Fin w) := univ.filter (fun j => cut j ≤ i.val)

private abbrev Code (n w : ℕ) (cut : Fin w → ℕ) :=
  Finset (Fin w) ⊕ (Σ i : Fin n, ↥((incomparableLeaves cut i).powerset))

private def leaves (s : Code n w cut) : Finset (Fin w) := match s with
  | .inl t => t
  | .inr ⟨_,t⟩ => t.val

private def stems (s : Code n w cut) : Finset (Fin n) := match s with
  | .inl _ => ∅
  | .inr ⟨i,_⟩ => {i}

private def decode (s : Code n w cut) : IndependentFamily (SpinedOrder n w cut) :=
  ⟨(stems s).disjSum (leaves s), by
    intro x hx y hy hne h
    change x ∈ (stems s).disjSum (leaves s) at hx
    change y ∈ (stems s).disjSum (leaves s) at hy
    change spineOrder x y at h
    cases s with
    | inl t =>
      cases x with
      | inl _ => exact notMem_empty _ (inl_mem_disjSum.mp hx)
      | inr a =>
        cases y with
        | inl _ => exact h
        | inr b => exact hne (congrArg Sum.inr h)
    | inr z =>
      obtain ⟨i,t,ht⟩ := z
      have hf := mem_powerset.mp ht
      cases x with
      | inl a =>
        cases y with
        | inl b => exact hne (congrArg Sum.inl ((mem_singleton.mp (inl_mem_disjSum.mp hx)).trans (mem_singleton.mp (inl_mem_disjSum.mp hy)).symm))
        | inr b =>
          have ha : a = i := mem_singleton.mp (inl_mem_disjSum.mp hx)
          have hb : b ∈ t := inr_mem_disjSum.mp hy
          have := (mem_filter.mp (hf hb)).2
          change a.val < cut b at h
          omega
      | inr a =>
        cases y <;> simp_all [spineOrder]; grind⟩

private theorem decode_injective : Function.Injective (decode (n:=n) (w:=w) (cut:=cut)) := by
  intro s t h
  have he := congrArg Subtype.val h
  have hl := congrArg Finset.toLeft he
  have hr := congrArg Finset.toRight he
  simp only [decode,toLeft_disjSum,toRight_disjSum] at hl hr
  cases s with
  | inl u => cases t <;> simp_all [stems,leaves]
  | inr z =>
    obtain ⟨i,s⟩ := z
    cases t with
    | inl _ => simp [stems] at hl
    | inr z =>
      obtain ⟨j,t⟩ := z
      have hij : i = j := by simpa [stems] using hl
      subst j
      have hst : s = t := Subtype.ext hr
      cases hst; rfl

private theorem decode_surjective : Function.Surjective (decode (n:=n) (w:=w) (cut:=cut)) := by
  classical
  intro a
  let u : Finset (Fin n ⊕ Fin w) := a.val
  by_cases h : u.toLeft.Nonempty
  · obtain ⟨i,hi⟩ := h
    have heq : u.toLeft = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hi, fun j hj => ?_⟩
      have d (x y : Fin n) (hx : x ∈ u.toLeft) (hy : y ∈ u.toLeft) (hxy : x ≤ y) : x = y :=
        Sum.inl.inj (a.property.eq (mem_toLeft.mp hx) (mem_toLeft.mp hy) (show spineOrder (.inl x) (.inl y) from hxy))
      exact (le_total j i).elim (d j i hj hi) (fun z => (d i j hi hj z).symm)
    have hf : u.toRight ⊆ incomparableLeaves cut i := by
      intro b hb; apply mem_filter.mpr; refine ⟨mem_univ _,le_of_not_gt ?_⟩
      intro hlt
      exact Sum.inl_ne_inr (a.property.eq (mem_toLeft.mp hi) (mem_toRight.mp hb)
        (show spineOrder (cut:=cut) (.inl i) (.inr b) from hlt))
    refine ⟨.inr ⟨i,_,mem_powerset.mpr hf⟩,Subtype.ext ?_⟩
    change ({i} : Finset _).disjSum u.toRight = u
    rw [← heq,toLeft_disjSum_toRight]
  · refine ⟨.inl u.toRight,Subtype.ext ?_⟩
    change (∅ : Finset (Fin n)).disjSum u.toRight = u
    rw [← not_nonempty_iff_eq_empty.mp h,toLeft_disjSum_toRight]

theorem antichainPoly_spine (n w : ℕ) (cut : Fin w → ℕ) :
    antichainPoly (SpinedOrder n w cut) = (1 + X)^w +
      ∑ i : Fin n, X * (1 + X)^(incomparableLeaves cut i).card := by
  classical
  let e := Equiv.ofBijective (decode (n:=n) (cut:=cut)) ⟨decode_injective,decode_surjective⟩
  rw [antichainPoly, ← e.sum_comp (fun a : IndependentFamily (SpinedOrder n w cut) => (X : ℕ[X]) ^ a.val.card),
      Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1
  · change ∑ t : Finset (Fin w), (X : ℕ[X]) ^ ((∅ : Finset (Fin n)).disjSum t).card = _
    simpa using powerset_weight (univ : Finset (Fin w))
  · apply sum_congr rfl
    intro i _
    change ∑ t : ↥((incomparableLeaves cut i).powerset), (X : ℕ[X]) ^ (({i} : Finset _).disjSum t.val).card = _
    simp only [card_disjSum, card_singleton, pow_add, pow_one, ← mul_sum]
    congr 1
    exact (sum_coe_sort _ (fun t : Finset (Fin w) => (X : ℕ[X]) ^ t.card)).trans (powerset_weight _)

end SpinedOrder
end
end FormalChemResearch.ZZ.Posets

open Finset Polynomial
namespace FormalChemResearch.ZZ.Posets
noncomputable section

abbrev posetC2305A9 := SpinedOrder 2305 9 (fun _ => 2305)

def leafHeight (j : Fin 9) : ℕ := 3074 + min j.val 7
abbrev posetCombTree3073 := SpinedOrder (3073 + 8) 9 leafHeight

private theorem valley {p : ℕ[X]} (hl : p.coeff 2 < p.coeff 1) (hr : p.coeff 2 < p.coeff 3) :
    ¬ Unimodal p := by
  rintro ⟨m,hm,hn⟩
  by_cases h : 1 < m
  · exact hl.not_ge (hm 1 h)
  · exact hr.not_ge (hn 2 (by omega))

theorem antichainPoly_C2305A9 : antichainPoly posetC2305A9 = (1+X)^9 + 2305*X := by
  rw [SpinedOrder.antichainPoly_spine]
  have he (i : Fin 2305) : SpinedOrder.incomparableLeaves (w:=9) (fun _ => 2305) i = ∅ := by
    ext j; simp [SpinedOrder.incomparableLeaves, i.isLt.not_ge]
  simp [he, nsmul_eq_mul]

theorem antichainPoly_combTree3073 : antichainPoly posetCombTree3073 = (1+X)^9 + 3073*X +
    ∑ j : Fin 8, X * (1+X)^j.val := by
  rw [SpinedOrder.antichainPoly_spine, Fin.sum_univ_add]
  have h0 (i : Fin 3073) : SpinedOrder.incomparableLeaves leafHeight (i.castAdd 8) = ∅ := by
    ext j
    simp only [SpinedOrder.incomparableLeaves, mem_filter, mem_univ, true_and, notMem_empty, iff_false, Fin.val_castAdd]
    unfold leafHeight; omega
  have h8 : ∀ i : Fin 8, (SpinedOrder.incomparableLeaves leafHeight (Fin.natAdd 3073 i)).card = i.val := by decide +kernel
  simp [h0,h8,nsmul_eq_mul,add_assoc]

theorem cubePoly_C2305A9_coeffs : (cubePoly posetC2305A9).coeff 1 = 4609 ∧
    (cubePoly posetC2305A9).coeff 2 = 4608 ∧ (cubePoly posetC2305A9).coeff 3 = 5376 := by
  rw [cubePoly_eq_antichainPoly_shift, antichainPoly_C2305A9]
  simp only [add_comp,pow_comp,mul_comp,X_comp,one_comp,ofNat_comp]
  have he : (1+(X+1) : ℕ[X]) = X + C 2 := by rw [C_ofNat]; ring
  rw [he]
  rw [← C_eq_natCast (R := ℕ) 2305]
  simp only [coeff_add, coeff_X_add_C_pow, coeff_C_mul, coeff_X, coeff_one]
  decide

theorem not_weaklyUnimodal_cubePoly_C2305A9 : ¬ Unimodal (cubePoly posetC2305A9) := by
  obtain ⟨h1,h2,h3⟩ := cubePoly_C2305A9_coeffs
  apply valley <;> omega

theorem cubePoly_combTree3073_coeffs : (cubePoly posetCombTree3073).coeff 1 = 6401 ∧
    (cubePoly posetCombTree3073).coeff 2 = 6400 ∧ (cubePoly posetCombTree3073).coeff 3 = 7168 := by
  have he : cubePoly posetCombTree3073 + 1 =
      (X + C 2)^9 + (X+C 2)^8 + C 3073*(X+1) := by
    rw [cubePoly_eq_antichainPoly_shift, antichainPoly_combTree3073]
    simp only [add_comp,pow_comp,mul_comp,X_comp,one_comp,ofNat_comp, zero_comp,
      Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,Finset.sum_empty]
    rw [C_ofNat, C_ofNat]
    ring
  have coeff (k : ℕ) := congrArg (fun p : ℕ[X] => p.coeff k) he
  constructor
  · have h := coeff 1
    simp only [coeff_add,coeff_X_add_C_pow,coeff_C_mul,coeff_X,coeff_one] at h
    norm_num [Nat.choose] at h
    exact h
  constructor
  · have h := coeff 2
    simp only [coeff_add,coeff_X_add_C_pow,coeff_C_mul,coeff_X,coeff_one] at h
    norm_num [Nat.choose] at h
    exact h
  · have h := coeff 3
    simp only [coeff_add,coeff_X_add_C_pow,coeff_C_mul,coeff_X,coeff_one] at h
    norm_num [Nat.choose] at h
    exact h

theorem not_weaklyUnimodal_cubePoly_combTree3073 : ¬ Unimodal (cubePoly posetCombTree3073) := by
  obtain ⟨h1,h2,h3⟩ := cubePoly_combTree3073_coeffs
  apply valley <;> omega

end
end FormalChemResearch.ZZ.Posets

namespace FormalChemResearch.ZZ.Posets
noncomputable section

private def arrival : posetCombTree3073 → ℕ
  | .inl i => i.val
  | .inr j => leafHeight j

private theorem cover_parent {x y : posetCombTree3073} (h : x ⋖ y) :
    ∃ i : Fin (3073+8), x = Sum.inl i ∧ i.val+1 = arrival y := by
  cases x with
  | inr j =>
    cases y with
    | inl u => exact False.elim h.le
    | inr v => exact (h.lt.ne (congrArg Sum.inr (show j = v from h.le))).elim
  | inl i =>
    refine ⟨i,rfl,?_⟩
    have hlt : i.val < arrival y := by
      cases y with
      | inl j =>
        have hl : i ≤ j := h.le
        have hn : i ≠ j := fun he => h.lt.ne (congrArg Sum.inl he)
        exact Fin.lt_def.mp (lt_of_le_of_ne hl hn)
      | inr j => exact h.le
    have hy : arrival y ≤ 3081 := by cases y <;> simp [arrival,leafHeight] ; omega
    by_contra hn
    have hgap : i.val + 1 < arrival y := by omega
    let j : Fin (3073+8) := ⟨i.val+1,by omega⟩
    let z : posetCombTree3073 := Sum.inl j
    have hxz : @LT.lt posetCombTree3073 _ (Sum.inl i) z := lt_of_le_not_ge
      (show i ≤ j from by change i.val ≤ i.val+1; omega)
      (show ¬ j ≤ i from by change ¬ i.val+1 ≤ i.val; omega)
    apply h.2 hxz
    cases y with
    | inl u => exact lt_of_le_not_ge (show j ≤ u from hgap.le) (show ¬ u ≤ j from hgap.not_ge)
    | inr u => exact lt_of_le_not_ge (show j.val < leafHeight u from hgap) (fun he => False.elim he)

theorem combTree_lower_cover_degree (y : posetCombTree3073) :
    Nat.card {x : posetCombTree3073 // x ⋖ y} ≤ 1 := by
  classical
  let : Subsingleton {x : posetCombTree3073 // x ⋖ y} := ⟨by
    intro a b
    obtain ⟨i,hi,ei⟩ := cover_parent a.property
    obtain ⟨j,hj,ej⟩ := cover_parent b.property
    exact Subtype.ext (hi.trans ((congrArg Sum.inl (Fin.ext (by omega : i.val = j.val))).trans hj.symm))⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

private def childLabel : posetCombTree3073 → Fin 2
  | .inl _ => 0
  | .inr j => if j.val = 8 then 0 else 1

theorem combTree_upper_cover_degree (x : posetCombTree3073) :
    Nat.card {y : posetCombTree3073 // x ⋖ y} ≤ 2 := by
  classical
  let f (a : {y : posetCombTree3073 // x ⋖ y}) := childLabel a.val
  have inj : Function.Injective f := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ he
    obtain ⟨i,hi,ei⟩ := cover_parent ha
    obtain ⟨j,hj,ej⟩ := cover_parent hb
    have hij : i = j := Sum.inl.inj (hi.symm.trans hj)
    subst j
    change childLabel a = childLabel b at he
    apply Subtype.ext
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.ext (ei.symm.trans ej))
      | inr b =>
        simp [childLabel] at he
        simp only [arrival,leafHeight] at ei ej
        omega
    | inr a =>
      cases b with
      | inl b =>
        simp [childLabel] at he
        simp only [arrival,leafHeight] at ei ej
        omega
      | inr b =>
        apply congrArg Sum.inr
        apply Fin.ext
        simp only [arrival,leafHeight] at ei ej
        simp only [childLabel] at he
        split_ifs at he <;> omega
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Fintype.card_le_of_injective f inj

end
end FormalChemResearch.ZZ.Posets
