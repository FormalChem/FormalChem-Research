module

public import FormalChemResearch.Morse8GlobalMin.Full.OrbitCells
public import FormalChemResearch.Morse8GlobalMin.Full.StarBox

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel MorseSeparationAndTransition
set_option maxHeartbeats 1200000

def retainedBox8 (m : ℕ) (e : Pair) : Fixed :=
  if m.testBit (edgeIndex e) then ⟨1603970000000,2471000000000⟩
  else if contracts m e then ⟨835000000000,1347000000000⟩
  else ⟨797400000000,1604000000000⟩

theorem retained_box8 (prior : SevenFloor) {m : ℕ} {X : Shape} (h : Physical m X) :
    InCell X (retainedBox8 m) := by
  intro e he
  have hb := physical_box8 h e he
  unfold quadBox8 at hb
  unfold retainedBox8
  split
  · rename_i hw
    rw [ite_eq_left hw] at hb
    refine ⟨hb.1,?_⟩
    have hu := diameter_eight prior h.free h.cap (ne_of_lt (Finset.mem_filter.mp he).2)
    norm_num [fp,unitZ]
    linarith only [hu]
  · rename_i hw
    rw [ite_eq_right hw] at hb
    split
    · rename_i hc
      have hs := star_window prior h e he hc
      norm_num [Fixed.has,fp,unitZ] at hs ⊢
      exact hs
    · exact hb

theorem degree_excluded (prior : SevenFloor) {m : ℕ} {i : Fin 8}
    (hd : highDegree (m,i) = true) (X : Shape) (h : Physical m X) : False :=
  (not_lt_of_ge h.cap) (high_degree_excluded prior (m,i) hd X h.free (Equiv.refl _)
    ((relabel_weak (Equiv.refl _) X).symm.trans h.graph_eq))

end Morse8
