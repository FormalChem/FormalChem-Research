module

public import FormalChemResearch.CoupledCluster.Boundary.Half

@[expose] public section
noncomputable section
namespace FormalChemResearch.CoupledCluster.Fibre
open CCSD

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def occupied : Fin 6 → Occ 5 2 := #v[⟨{0,1},by decide⟩, ⟨{0,2},by decide⟩, ⟨{0,3},by decide⟩, ⟨{1,2},by decide⟩, ⟨{1,3},by decide⟩, ⟨{2,3},by decide⟩].get
def particles : Fin 15 → Occ 6 2 := #v[⟨{0,1},by decide⟩, ⟨{0,2},by decide⟩, ⟨{0,3},by decide⟩, ⟨{0,4},by decide⟩, ⟨{0,5},by decide⟩, ⟨{1,2},by decide⟩, ⟨{1,3},by decide⟩, ⟨{1,4},by decide⟩, ⟨{1,5},by decide⟩, ⟨{2,3},by decide⟩, ⟨{2,4},by decide⟩, ⟨{2,5},by decide⟩, ⟨{3,4},by decide⟩, ⟨{3,5},by decide⟩, ⟨{4,5},by decide⟩].get

def missing (i : Fin 5) (w : Fin 15) : Quad :=
  (⟨Finset.univ.erase i, by simp⟩,
    ⟨Finset.univ \ (particles w).val, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), (particles w).property]
      decide⟩)

def pivot (i : Fin 5) : Fin 5 := if i = 4 then 0 else 4

def selected (i : Fin 5) (b : Fin 4) : Occ 5 2 :=
  ⟨{pivot i, (pivot i).succAbove b}, by simp [(Fin.succAbove_ne _ _).symm]⟩

def code {n : ℕ} (e : Occ n 2) := ∑ j ∈ e.val, 2^j.val

def col (i : Fin 5) (j : Fin 60) : Double :=
  (selected i ⟨j.val / 15, by omega⟩, particles ⟨j.val % 15, by omega⟩)

def numV (p : Occ 6 2) := [3,5,9,17,33,6,10,18,34,12,20,36,24,40,48].idxOf (code p)
def numH (p : Occ 5 2) := [3,5,9,6,10,12].idxOf (code p)

def number (i : Fin 5) (a : Double) : Fin 60 :=
  Fin.ofNat 60 ((if i = 4 then [3,5,9,17] else [17,18,20,24]).idxOf (code a.1) * 15 + numV a.2)

theorem half_columns {K : Type*} [CommRing K] (t : Double → K) (i : Fin 5) (w : Fin 15) :
    CCSD.wedge rfl t t (missing i w) = 2 * ∑ j, summand t (missing i w) (col i j) := by
  rw [half t _ (pivot i) ((show ∀ i w, pivot i ∈ (missing i w).1.val by decide +kernel) i w),
      ← Finset.sum_filter]
  congr 1
  symm
  have left : ∀ i j, number i (col i j) = j := by decide +kernel
  have right : ∀ i (a : Double), pivot i ∈ a.1.val → col i (number i a) = a := by decide +kernel
  apply Finset.sum_bij (fun j _ => col i j)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
  · intro j _ k _ h
    exact (left i j).symm.trans ((congrArg (number i) h).trans (left i k))
  · exact fun a h => ⟨number i a, Finset.mem_univ _, right i a (Finset.mem_filter.mp h).2⟩
  · exact fun _ _ => rfl


theorem missing_surjective : Function.Surjective (Function.uncurry missing) := by
  refine ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩).2
  · have hi : ∀ i j : Fin 5, Finset.univ.erase i = Finset.univ.erase j → i = j := by decide +kernel
    have hw : ∀ w u, (Finset.univ \ (particles w).val) =
        (Finset.univ \ (particles u).val) → w = u := by decide +kernel
    exact fun a b h => Prod.ext (hi _ _ (congrArg (fun z => z.1.val) h))
      (hw _ _ (congrArg (fun z => z.2.val) h))
  · rw [CCSD.card_exc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    decide

def splitD {K : Type*} [CommRing K] (x : Base) (y : Fin 60 → K) (a : Double) :=
  if 4 ∈ a.1.val then y (number 0 a) else (atPair x (numH a.1) (numV a.2) : K)

def state {K : Type*} [CommRing K] (x : Base) (y : Fin 60 → K) : CCSD.Var 5 6 → K :=
  Sum.elim (fun _ => 0) (splitD x y)

def old (x : Base) (a : Double) := atPair x (numH a.1) (numV a.2)

theorem old_row {K : Type*} [CommRing K] (x : Base) (y : Fin 60 → K) (w : Fin 15) :
    CCSD.wedge rfl (splitD x y) (splitD x y) (missing 4 w) =
      (CCSD.wedge rfl (old x) (old x) (missing 4 w) : ℤ) := by
  change _ = (Int.castRingHom K) _
  rw [map_wedge]
  unfold CCSD.wedge
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  · next h =>
      have ha : 4 ∉ a.1.val := fun e => (Finset.notMem_erase _ _) (h.1 e)
      have hb : 4 ∉ (rest (q:=2) a (missing 4 w) h rfl).1.val :=
        fun e => (Finset.notMem_erase _ _) (Finset.sdiff_subset (t := a.1.val) e)
      simp only [splitD, ha, hb, ite_false, Function.comp_apply, Int.coe_castRingHom, old]
  · rfl

end FormalChemResearch.CoupledCluster.Fibre
