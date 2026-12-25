module

public import FormalChemResearch.Morse8GlobalMin.Full.Envelope

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def octWindow (m : ℕ) (e : Pair) : EdgeWindow :=
  if m.testBit (edgeIndex e) then ⟨-23430,257270,0⟩
  else ⟨0,0,broadLimit⟩

theorem oct_window {m : ℕ} {X : Shape} (h : Physical m X)
    (e : Pair) (he : e ∈ unorderedPairs 8) :
    (octWindow m e).contains (morseDistance X e.1 e.2) := by
  have hn := ne_of_lt (Finset.mem_filter.mp he).2
  have hw : m.testBit (edgeIndex e) = true ↔ -(3/10) ≤ morsePair 3 (morseDistance X e.1 e.2) := by
    have hm : e ∈ graph m ↔ m.testBit (edgeIndex e) = true := by
      rw [graph,Finset.mem_filter,and_iff_right he]
    rw [← hm,← h.graph_eq,weak,weakPairs,Finset.mem_filter,and_iff_right he]
    rfl
  unfold octWindow
  split
  · rename_i hw'
    have hd := long_weak _ (h.separated _ _ hn) (hw.mp hw')
    simp only [EdgeWindow.contains,ite_true,Int.cast_neg,Int.cast_ofNat]
    refine ⟨by simpa only [neg_div] using weak_tilt_floor hd,?_⟩
    norm_num [weakRadius] at hd
    linarith only [pow_le_pow_left₀ (by norm_num) hd 2]
  · rename_i hn'
    have hl := short_strong (lt_of_not_ge (mt hw.mpr hn'))
    norm_num [EdgeWindow.contains,broadLimit,fp,unitZ,strongMax] at hl ⊢
    linarith only [hl]

noncomputable def octCheck (g : Envelope 8) :=
  g.check (octWindow g.mask) target

def fineRoots : List (Envelope 8) := [
  ⟨9114,[![200,-624,655,845,-1692,736,-60,-60],
    ![-9019820,3518304,-773195,4430024,-2990805,-5040743,4938117,4938118],
    ![1279723,-8021705,-5448896,-6831152,-1311886,3860169,8236874,8236873]]⟩,
  ⟨263331,[![1919233,1919233,2664657,1155143,1155143,-1756421,-1756421,-5300567],
    ![-5134999,5134999,0,0,0,8396568,-8396568,0],
    ![-4762959,-4762959,-4843504,10690205,10690205,-4326982,-4326982,1642976]]⟩,
  ⟨296967,[![55078,18158,18158,18158,-12538,-12538,-12538,-71938],
    ![0,6169473,3586320,-9755793,-9755775,3586314,6169461,0],
    ![0,-7703073,9194456,-1491384,-1491381,9194440,-7703059,1]]⟩]

theorem fineRoots_checked : fineRoots.all octCheck = true := by decide +kernel

theorem envelope_excluded (hc : fineBox.covered fineCheck) (X : Shape) (hf : CollisionFree X)
    (hs : Stationary E X) (hu : E X ≤ target) (hx : Separated X)
    (p : Perm) (m : ℕ) (he : (weak X).image (rename p) = graph m)
    (hm : m ∈ fineRoots.map Envelope.mask) : False := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
  have h := physical_of_rename hf hs hu hx p he
  exact (not_lt_of_ge h.cap) (g.sound _ (List.all_eq_true.mp fineRoots_checked g hg)
    hc _ h.free h.stationary (oct_window h))

end Morse8
