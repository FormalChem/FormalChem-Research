module

public import FormalChemResearch.Morse8GlobalMin.Full.Assembly

@[expose] public section


/-! Exact physical classification of the witness and deletion bounds
transported back through the census permutation. -/

namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition

noncomputable def maskCheck (p : Grid) (mask : ℕ) : Bool :=
  decide (∀ e ∈ unorderedPairs 8,
    let a := (pointBox p e).1
    let b := (pointBox p e).2
    |3*(1-a)| ≤ 8 ∧ |3*(1-b)| ≤ 8 ∧
      if e ∈ graph mask then -(3/10) ≤ (pairRange 10 a b).1
      else (pairRange 10 a b).2 < -(3/10))

theorem mask_sound (p : Grid) (mask : ℕ) (h : maskCheck p mask = true) :
    weak (point p) = graph mask := by
  ext e
  by_cases he : e ∈ unorderedPairs 8
  · obtain ⟨ha,hb,hm⟩ := of_decide_eq_true h e he
    obtain ⟨hl,hu⟩ := pairRange_sound 10 _ _ ha hb _ (distance_enclosure p e.1 e.2)
    unfold weak weakPairs
    rw [Finset.mem_filter, and_iff_right he]
    change -(3/10:ℝ) ≤ morsePair 3 (morseDistance (point p) e.1 e.2) ↔ _
    split at hm
    · rename_i hy
      have hv := (Rat.cast_le (K := ℝ)).mpr hm
      push_cast at hv
      exact iff_of_true (hv.trans hl) hy
    · rename_i hn
      have hv := (Rat.cast_lt (K := ℝ)).mpr hm
      push_cast at hv
      exact iff_of_false (not_le_of_gt (hu.trans_lt hv)) hn
  · simp [weak,weakPairs,graph,he]

structure Deletion where
  mask : ℕ
  vertices : Finset (Fin 8)
  incident : ℕ
  lower : ℚ

def retainedFloor : ℕ → ℚ
  | 1 => -4388240251 / 250000000
  | 2 => -541769151 / 40000000
  | 3 => -4649750253 / 500000000
  | _ => -28

def SmallerClusters : Prop :=
  ∀ (X : Shape) (S : Finset (Fin 8)), CollisionFree X → 1 ≤ S.card → S.card ≤ 3 →
    (retainedFloor S.card : ℝ) ≤ retainedEnergy (morsePair 3) X S

def Deletion.valid (d : Deletion) : Bool :=
  let s := d.vertices
  decide (1 ≤ s.card ∧ s.card ≤ 3 ∧
    d.incident = ((graph d.mask).filter fun e => e.1 ∈ s ∨ e.2 ∈ s).card ∧
    target < d.lower ∧ d.lower = retainedFloor s.card -
      (((incidentPairs s).card - d.incident : ℕ):ℚ) - (3/10)*d.incident)

theorem incident_count (X : Shape) (p : Equiv.Perm (Fin 8))
    (s : Finset (Fin 8)) :
    (((weak X).image (rename p)).filter fun e => e.1 ∈ s ∨ e.2 ∈ s).card ≤
    (weakIncidentPairs (morsePair 3) X (s.image p.symm) (3/10)).card := by
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := rename p) (s := weakIncidentPairs (morsePair 3) X
      (s.image p.symm) (3/10)))
  intro e h
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp h
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hm
  refine Finset.mem_image.mpr ⟨f,?_,rfl⟩
  obtain ⟨ho,hw⟩ := Finset.mem_filter.mp hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ho,?_⟩,hw⟩
  have hsel : p f.1 ∈ s ∨ p f.2 ∈ s := by
    rcases le_total (p f.1) (p f.2) with h|h
    · simpa [rename,min_eq_left h,max_eq_right h] using hs
    · simpa [rename,min_eq_right h,max_eq_left h,or_comm] using hs
  rintro ⟨h₁,h₂⟩
  exact hsel.elim (fun ha => h₁ (Finset.mem_image.mpr ⟨_,ha,p.symm_apply_apply _⟩))
    (fun hb => h₂ (Finset.mem_image.mpr ⟨_,hb,p.symm_apply_apply _⟩))

theorem deletion_sound (d : Deletion) (hd : d.valid = true) (prior : SmallerClusters)
    (X : Shape) (hf : CollisionFree X) (p : Equiv.Perm (Fin 8))
    (he : (weak X).image (rename p) = graph d.mask) : (target:ℝ) < E X := by
  obtain ⟨h₁,h₂,hi,hlo,heq⟩ := of_decide_eq_true hd
  let s := d.vertices.image p.symm
  have hc : s.card = d.vertices.card := Finset.card_image_of_injective _ p.symm.injective
  have hm := incident_count X p d.vertices
  rw [he, ← hi] at hm
  have h := vertex_deletion_energy_lower_bound _ X s (3/10) _ (fun r _ => morsePair_ge_neg_one 3 r)
    hf (by norm_num) (prior X s hf (by rwa [hc]) (by rwa [hc])) d.incident hm
  rw [incident_pairs_card,hc] at h
  rw [heq,incident_pairs_card] at hlo
  have hv := (Rat.cast_lt (K := ℝ)).mpr hlo
  push_cast at hv
  exact hv.trans_le h

end Morse8
