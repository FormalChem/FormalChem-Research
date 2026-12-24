import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Census

/-! In five vertices a branch set has at most two members. It has three
distinct neighbours outside the branch, and a pair uses one internal edge at each
end. Thus each branch contributes a distinct vertex of degree at least three. -/

open Relation Finset
namespace FancherHorowitz.FixedWDAndSI1.N5

def nbr (G : Graph) [DecidableRel G] (i : V) : Finset V :=
  univ.filter fun j => G i j ∨ G j i

def large (G : Graph) [DecidableRel G] : Finset V :=
  univ.filter fun i => 3 ≤ (nbr G i).card

theorem large_reindex (G : Graph) [DecidableRel G] (p : Equiv.Perm V) :
    (large (reindex p G)).card = (large G).card := by
  apply card_equiv p.symm
  intro i
  have h : (nbr (reindex p G) i).card = (nbr G (p.symm i)).card := by
    apply card_equiv p.symm
    intro j
    unfold nbr
    rw [mem_filter, mem_filter]
    simp [reindex]
  unfold large
  rw [mem_filter, mem_filter, h]
  simp

theorem four_large (G : Graph) [DecidableRel G] (h : HasK4Minor (underlyingUndir G)) :
    4 ≤ (large G).card := by
  obtain ⟨B, _, hd, hc, he⟩ := h
  have same {i j} {a : V} (h₁ : a ∈ B i) (h₂ : a ∈ B j) : i = j :=
    by_contra fun hn => disjoint_left.mp (hd hn) h₁ h₂
  have hit (i : Fin 4) : ∃ a ∈ B i, a ∈ large G := by
    let S := B i
    let P (a : V) := nbr G a \ S
    have many : 3 ≤ (S.biUnion P).card := by
      let J := univ.erase i
      have hp (j : ↥J) : ∃ b ∈ B j, b ∈ S.biUnion P := by
        have hji := (mem_erase.mp j.property).1
        obtain ⟨a, ha, b, hb, hab⟩ := he i j (Ne.symm hji)
        exact ⟨b, hb, mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,hab.2⟩,fun h' => hji (same hb h')⟩⟩⟩
      choose f hf hf' using hp
      have hi : Function.Injective f := fun a b hab =>
        Subtype.ext (same (hf a) (hab.symm ▸ hf b : f a ∈ B b))
      have hle := card_le_card (show univ.image f ⊆ S.biUnion P from
        image_subset_iff.mpr fun j _ => hf' j)
      rw [card_image_of_injective _ hi] at hle
      simpa [J] using hle
    have small : S.card ≤ 2 := by
      have hsub : S.biUnion P ⊆ univ \ S := by
        intro a ha
        obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hb).2⟩
      have hle := many.trans (card_le_card hsub)
      have ht := card_sdiff_add_card_eq_card (subset_univ S)
      simp at ht
      omega
    by_contra! hn
    have hdeg (a) (ha : a ∈ S) : (nbr G a).card ≤ 2 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun hl => hn a ha (mem_filter.mpr ⟨mem_univ _, hl⟩))
    have le := many.trans card_biUnion_le
    by_cases two : 1 < S.card
    · have hone (a : V) (ha : a ∈ S) : (P a).card ≤ 1 := by
        obtain ⟨b,hb,hba⟩ := exists_mem_ne two a
        obtain ⟨c,⟨_,hc',he'⟩,_⟩ := (hc i a ha b hb).cases_head.resolve_left (Ne.symm hba)
        have hlt := card_lt_card (show P a ⊂ nbr G a from
          ⟨sdiff_subset, fun hh => (mem_sdiff.mp
            (hh (mem_filter.mpr ⟨mem_univ c,he'.2⟩))).2 hc'⟩)
        exact Nat.le_of_lt_succ (hlt.trans_le (hdeg a ha))
      have hle := le.trans (sum_le_sum hone)
      simp at hle
      omega
    · have hle := le.trans (sum_le_sum fun a ha =>
        (card_le_card (show P a ⊆ nbr G a from sdiff_subset)).trans (hdeg a ha))
      simp at hle
      omega
  choose f hf hf' using hit
  have hi : Function.Injective f := fun i j hij => same (hf i) (hij.symm ▸ hf j : f i ∈ B j)
  have hle := card_le_card (show univ.image f ⊆ large G from image_subset_iff.mpr fun j _ => hf' j)
  simpa [card_image_of_injective _ hi] using hle

end FancherHorowitz.FixedWDAndSI1.N5
