module

public import FormalChemResearch.Morse8GlobalMin.Full.Seven
public import FormalChemResearch.Morse8GlobalMin.Full.FineRoots

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 2100000

def quadBox8 (m : ℕ) (e : Pair) : Fixed :=
  if m.testBit (edgeIndex e) then ⟨1603970000000,2700000000000⟩
  else ⟨797400000000,1604000000000⟩

def quadBox7 (m count : ℕ) (e : EdgePair 7) : Fixed :=
  if m.testBit (edgeIndex e) then ⟨1496620000000,2500000000000⟩
  else ⟨if 5 ≤ count then 820000000000 else if 4 ≤ count then 760000000000 else
    if 3 ≤ count then 724000000000 else if 2 ≤ count then 694000000000 else 677000000000,1496630000000⟩

private theorem field_coarse {d c : ℚ} (hd : |3*(2-d)| ≤ 8)
    (hc : (expRange 10 (3*(2-d))).2 ≤ c) {a b : ℝ} (h : (d:ℝ) ≤ a+b) :
    -1-2*(c:ℝ) ≤ morsePair 3 a + morsePair 3 b := by
  have hu := (expRange_sound 10 (3*(2-d)) hd).2.trans ((Rat.cast_le (K := ℝ)).mpr hc)
  push_cast at hu
  have ht : morseU 3 a * morseU 3 b ≤ (c:ℝ) := by
    rw [morseU,morseU,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [h])).trans hu
  unfold morsePair
  linarith only [ht,sq_nonneg (morseU 3 a+morseU 3 b-1)]

theorem diameter_eight_coarse {X : Shape} (hu : E X ≤ target) {i j : Fin 8} (hne : i ≠ j) :
    morseDistance X i j ≤ 27/10 := by
  by_contra! h
  have hh : ((27/10:ℚ):ℝ) ≤ morseDistance X i j := by simpa using h.le
  have hc := field_sum hne (X := X) (fun _ _ ht =>
    field_coarse (c := 123/1000) (by decide +kernel) (by decide +kernel) (hh.trans ht))
  have hp := large_pair (27/10) (-13/1000) hh (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  change _ ≤ pairAt X i j at hp
  have hb : ((-71/5:ℚ):ℝ) ≤ kept (pairAt X) {i,j} :=
    six_rank_floor.restrict X {i,j} (by rw [Finset.card_pair hne])
  have he : E X = _ := split_all (pairAt X) (pairAt_symm X) hne
  norm_num [target] at hu hc hb hp
  linarith only [hu,he,hb,hp,hc]

theorem diameter_seven_coarse {X : Septet} (hu : E7 X ≤ retainedFloor 1)
    {i j : Fin 7} (hne : i ≠ j) : morseDistance X i j ≤ 5/2 := by
  by_contra! h
  have hh : ((5/2:ℚ):ℝ) ≤ morseDistance X i j := by simpa using h.le
  have hc := field_sum hne (X := X) (fun _ _ ht =>
    field_coarse (c := 224/1000) (by decide +kernel) (by decide +kernel) (hh.trans ht))
  have hp := large_pair (5/2) (-23/1000) hh (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  change _ ≤ pairAt X i j at hp
  have hb : ((-48/5:ℚ):ℝ) ≤ kept (pairAt X) {i,j} :=
    five_rank_floor.restrict X {i,j} (by rw [Finset.card_pair hne])
  have he : E7 X = _ := split_all (pairAt X) (pairAt_symm X) hne
  norm_num [retainedFloor] at hu hc hb hp
  linarith only [hu,he,hb,hp,hc]

theorem physical_box8 {m : ℕ} {X : Shape} (h : Physical m X)
    (e : Pair) (he : e ∈ unorderedPairs 8) : (quadBox8 m e).has (morseDistance X e.1 e.2) := by
  have hn := ne_of_lt (Finset.mem_filter.mp he).2
  have hw : m.testBit (edgeIndex e) = true ↔ -(3/10) ≤ morsePair 3 (morseDistance X e.1 e.2) := by
    have hm : e ∈ graph m ↔ m.testBit (edgeIndex e) = true := by
      rw [graph,Finset.mem_filter,and_iff_right he]
    rw [← hm,← h.graph_eq,weak,weakPairs,Finset.mem_filter,and_iff_right he]
    rfl
  have hl := h.separated _ _ hn
  unfold quadBox8
  split
  · rename_i hh
    have hs := long_weak _ hl (hw.mp hh)
    norm_num [Fixed.has,fp,unitZ,weakRadius] at hs ⊢
    exact ⟨hs,diameter_eight_coarse h.cap hn⟩
  · rename_i hh
    have hs := short_strong (mt hw.mpr hh |> lt_of_not_ge)
    norm_num [Fixed.has,fp,unitZ,strongMax] at hs ⊢
    exact ⟨hl,hs.le⟩

open scoped Classical

private theorem short_energy7 {X : Septet} (hu : E7 X ≤ retainedFloor 1)
    (e : EdgePair 7) (he : e ∈ unorderedPairs 7) (hs : e ∉ sevenGraph X) :
    morsePair 3 (morseDistance X e.1 e.2) ≤ (retainedFloor 1:ℝ) + 20 -
      (3/5)*(sevenGraph X).card := by
  let F := GeneralSoundnessKernel.pairEnergy (morsePair 3) X
  let other := (unorderedPairs 7).erase e
  have hc : other.card = 20 := by
    rw [Finset.card_erase_of_mem he,unordered_pairs_card]
    decide
  have hm : sevenGraph X ⊆ other := by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun h => hs (h ▸ hf),(Finset.mem_filter.mp hf).1⟩
  have ha := Finset.sum_le_sum (s := sevenGraph X) (f := fun _ => -(2/5:ℝ)) (g := F)
    (fun _ h => (Finset.mem_filter.mp h).2.2)
  have hb := Finset.sum_le_sum (s := other \ sevenGraph X) (f := fun _ => (-1:ℝ)) (g := F)
    (fun _ _ => morsePair_ge_neg_one 3 _)
  have hx := Finset.card_le_card hm
  rw [Finset.sum_const,nsmul_eq_mul] at ha
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hm,Nat.cast_sub hx,hc] at hb
  have hh : (∑ p ∈ other, F p) + F e = E7 X := Finset.sum_erase_add _ F he
  have hz := Finset.sum_sdiff hm (f := F)
  change F e ≤ _
  norm_num at hb
  linarith only [ha,hb,hu,hh,hz]

private theorem repulsive_bound {r : ℝ} (hp : 0 < r) (a : ℚ)
    (ha : 0 < a ∧ a ≤ 1 ∧ |3*(1-a)| ≤ 8)
    (h : morsePair 3 r ≤ ((pairRange 10 a a).1:ℝ)) : (a:ℝ) ≤ r := by
  by_contra! hn
  have hlo : (0:ℝ) < a := by exact_mod_cast ha.1
  have hhi : (a:ℝ) ≤ 1 := by exact_mod_cast ha.2.1
  exact (not_lt_of_ge (h.trans (pairRange_sound 10 a a ha.2.2 ha.2.2 _ ⟨le_rfl,le_rfl⟩).1))
    (morsePair_strictAntiOn (by norm_num : (0:ℝ) < 3) ⟨hp,hn.le.trans hhi⟩ ⟨hlo,hhi⟩ hn)

theorem physical_box7_all {m k : ℕ} {X : Septet} (h : SevenCase m X)
    (hk : (indexedGraph 7 m).card = k)
    (e : EdgePair 7) (he : e ∈ unorderedPairs 7) : (quadBox7 m k e).has (morseDistance X e.1 e.2) := by
  have hn := ne_of_lt (Finset.mem_filter.mp he).2
  have hw : m.testBit (edgeIndex e) = true ↔ e ∈ sevenGraph X := by
    rw [h.graph_eq,indexedGraph,Finset.mem_filter,and_iff_right he]
  unfold quadBox7
  split
  · rename_i hh
    have hl := seven_long_radius (Finset.mem_filter.mp (hw.mp hh)).2
    norm_num [Fixed.has,fp,unitZ] at hl ⊢
    exact ⟨hl,diameter_seven_coarse h.cap hn⟩
  · rename_i hh
    have ht := mt hw.mpr hh
    have hb := short_energy7 h.cap e he ht
    rw [h.graph_eq,hk] at hb
    have hu := seven_short_bound (r := morseDistance X e.1 e.2)
      (fun hl => ht (Finset.mem_filter.mpr ⟨he,hl⟩))
    refine ⟨?_,hu⟩
    have hp : 0 < morseDistance X e.1 e.2 := Real.sqrt_pos_of_pos (h.minimum.1 _ _ hn)
    split
    · rename_i h5
      have hv : retainedFloor 1 + 20 - (3/5:ℚ)*5 ≤ (pairRange 10 (41/50) (41/50)).1 :=
        by decide +kernel
      have hkk : (5:ℝ) ≤ k := by exact_mod_cast h5
      have hh := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at hh
      norm_num [fp,unitZ]
      simpa using repulsive_bound hp (41/50) (by decide +kernel)
        (by linarith only [hh,hb,hkk])
    · split
      · rename_i h4
        have hv : retainedFloor 1 + 20 - (3/5:ℚ)*4 ≤ (pairRange 10 (19/25) (19/25)).1 :=
          by decide +kernel
        have hkk : (4:ℝ) ≤ k := by exact_mod_cast h4
        have hh := (Rat.cast_le (K := ℝ)).mpr hv
        push_cast at hh
        norm_num [fp,unitZ]
        simpa using repulsive_bound hp (19/25) (by decide +kernel)
          (by linarith only [hh,hb,hkk])
      · split
        · rename_i h3
          have hv : retainedFloor 1 + 20 - (3/5:ℚ)*3 ≤ (pairRange 10 (181/250) (181/250)).1 :=
            by decide +kernel
          have hkk : (3:ℝ) ≤ k := by exact_mod_cast h3
          have hh := (Rat.cast_le (K := ℝ)).mpr hv
          push_cast at hh
          norm_num [fp,unitZ]
          simpa using repulsive_bound hp (181/250) (by decide +kernel)
            (by linarith only [hh,hb,hkk])
        · split
          · rename_i h2
            have hv : retainedFloor 1 + 20 - (3/5:ℚ)*2 ≤ (pairRange 10 (347/500) (347/500)).1 :=
              by decide +kernel
            have hkk : (2:ℝ) ≤ k := by exact_mod_cast h2
            have hh := (Rat.cast_le (K := ℝ)).mpr hv
            push_cast at hh
            norm_num [fp,unitZ]
            simpa using repulsive_bound hp (347/500) (by decide +kernel)
              (by linarith only [hh,hb,hkk])
          · have hv : retainedFloor 1 + 5 + (71/5:ℚ) ≤ (pairRange 10 (677/1000) (677/1000)).1 :=
              by decide +kernel
            have hh := (Rat.cast_le (K := ℝ)).mpr hv
            have hvtx := morse_sublevel_star_budget_rmin 3 X _ _ h.cap e.1 e.2 hn
              (six_rank_floor.restrict X {e.1} (by simp))
            norm_num at hh hvtx
            norm_num [fp,unitZ]
            simpa using repulsive_bound hp (677/1000) (by decide +kernel)
              (by linarith only [hh,hvtx])

theorem physical_box7 {m k : ℕ} {X : Septet} (h : SevenCase m X)
    (hk : (indexedGraph 7 m).card = k) (_h3 : 3 ≤ k)
    (e : EdgePair 7) (he : e ∈ unorderedPairs 7) : (quadBox7 m k e).has (morseDistance X e.1 e.2) :=
  physical_box7_all h hk e he

end Morse8
