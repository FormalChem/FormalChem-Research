import BoxPointDomain
import BoxLowRows
import BoxTileShared41To108Proof
import BoxTileShared109To148Proof
import BoxTileShared149To198Proof
import BoxTile149To198HighProof
import BoxTile199To279Proof
import BoxFactors
import BoxFiniteData

namespace RefinedBMV.AllNCubic.Interior

def phase4aBoxLcut : ℕ → ℕ := boxDataLcut
def phase4aBoxKcut : ℕ → ℕ := boxDataKcut

private theorem boxCutoffBounds :
    (∀ k : Fin 392, phase4aBoxLcut k ≤ 133) ∧
    (∀ l : Fin 53, phase4aBoxKcut l ≤ 392) := by decide +kernel

theorem phase4a_box_membership (k l : ℕ) :
    (k,l) ∈ phase4aBoxPairs ↔ finiteBox 18 5 31 392 53 phase4aBoxLcut phase4aBoxKcut k l := by
  have hbounded (h : finiteBox 18 5 31 392 53 phase4aBoxLcut phase4aBoxKcut k l) :
      k < 392 ∧ l < 133 := by
    obtain ⟨_,_,_,hs,hb,hq⟩ := h
    have hk : k < 392 := hs.elim id fun hl =>
      (hq hl).trans_le (boxCutoffBounds.2 ⟨l,hl⟩)
    exact ⟨hk,(hb hk).trans_le (boxCutoffBounds.1 ⟨k,hk⟩)⟩
  simp only [phase4aBoxPairs,boxDataRow,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_range,Prod.mk.injEq,boxMember,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,j,⟨_,hj⟩,rfl,rfl⟩
    exact hj
  · intro h
    obtain ⟨hk,hl⟩ := hbounded h
    exact ⟨k,hk,l,⟨hl,h⟩,rfl,rfl⟩

theorem phase4a_box_pair_count : phase4aBoxPairs.length = 10818 := box_list_count

open Finset in
theorem phase4a_box_nonneg
    {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ) * uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (e : ℝ) (he : InRange 22 e) (K L : ℕ)
    (hbox : finiteBox 18 5 31 392 53 phase4aBoxLcut phase4aBoxKcut K L) :
    0 ≤ coeff univ term 20 4 K L e := by
  have h := box_point_domain_of_mem ((phase4a_box_membership K L).2 hbox)
  rcases or_assoc.mpr h with h | h | h | h | h | h
  · exact box_low_rows_nonneg term hrep K L h e he
  · exact BoxTileShared41To108_nonneg term hrep K L h e he
  · exact BoxTileShared109To148_nonneg term hrep K L h e he
  · exact BoxTileShared149To198_nonneg term hrep K L h e he
  · exact BoxTile149To198High_nonneg term hrep K L h e he
  · exact BoxTile199To279_nonneg term hrep K L h e he

end RefinedBMV.AllNCubic.Interior
