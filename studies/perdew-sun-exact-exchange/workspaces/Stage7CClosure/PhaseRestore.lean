import Stage7CClosure.PhaseCombine
import Stage7CClosure.PhaseCompact
import Stage7CClosure.PhaseNodes

noncomputable section
namespace Stage7C.Phase.Vector
open PerdewSunSchurPSD6
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

theorem correct_of_valid {n : ℕ} {bs : List Block} {w : Bank}
    (h : each (validBlock n bs w) bs.length = true) : Correct n bs w := by
  intro i hi im
  have e := each_lt h hi
  simp only [validBlock,Bool.and_eq_true,beq_iff_eq] at e
  cases im
  · exact e.1
  · exact e.2

theorem fits_of_check {bs : List Block} (h : bs.length ≤ 128)
    (hc : each (fun k => decide ((block bs k).rows.length ≤ 1024)) bs.length = true) : Fits bs :=
  ⟨h,fun _ hi => of_decide_eq_true (each_lt hc hi)⟩

theorem fitsE : Fits blocksE := fits_of_check (by decide +kernel) (by decide +kernel)
theorem fitsY : Fits blocksY := fits_of_check (by decide +kernel) (by decide +kernel)

theorem cos_small {z : Box} {x : ℝ} (h : Has (cosBox z) x) : (cosBox z).radius ≤ unit := by
  have he := h.1.trans h.2
  rw [val,val,div_le_div_iff_of_pos_right upos,Int.cast_le] at he
  have hl : -(unit:ℤ) ≤ (cosBox z).lo := by
    rw [cosBox]; split
    · exact le_max_left _ _
    · exact le_rfl
  have hu : (cosBox z).hi ≤ unit := by
    rw [cosBox]; split
    · exact min_le_left _ _
    · exact le_rfl
  rw [Signed.Range.radius]
  omega

theorem light_of_time (bs : List Block) {a : Box} {t : ℝ} (ht : Time a t) : Light bs a := by
  intro k _
  have h := phase_has ht.1 ht.2.1 ht.2.2 (block bs k).freq
  simp only [waves,tab_eq]
  exact ⟨cos_small h.1,cos_small h.2⟩

theorem matrix_eq {n : ℕ} {bs : List Block} {w : Bank} {a : Box} {t : ℝ}
    (hw : Correct n bs w) (hs : Fits bs) (ht : Time a t) :
    matrix bs n a (combine n bs w a) = amplitude bs (waves bs a) := by
  funext i j
  unfold matrix
  split
  · rename_i h
    exact entry_eq hw hs (light_of_time bs ht) h.1 h.2
  · rfl

theorem restore_eq {a : Box} {t : ℝ} {p : Matrices}
    (ht : Time a t) (hp : agrees a p = true) : restore a p = frame a := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at hp
  have he : p.e = (matrices a).e := Prod.ext hp.1.1.1 hp.1.1.2
  have hy : p.y = (matrices a).y := Prod.ext hp.1.2 hp.2
  simp only [restore,he,hy,matrices,matrix_eq (correct_of_valid validE) fitsE ht,
    matrix_eq (correct_of_valid validY) fitsY ht,frame,bankE,bankY,cached_eq]

theorem restored_nodes {a b n : ℕ} {p : Panel} {s : Sample}
    (hv : Represents p.prices s) (hn : s.net = net p)
    (hu : (radius p.c:ℝ) < radius p.d) (i j : Fin 17)
    (hj : j.val < n) {v : Matrices} (hm : agrees (argT a b i.val) v = true)
    (hc : prefixCheck (restore (argT a b i.val) v) p i.val n = true) :
    |complexScaledSmoothResidual certificate spec.alpha (physNode (scale a) (scale b) i)
      (physNode (radius p.c) (radius p.d) j) - s.hat (physNode (scale a) (scale b) i)
      (physNode (radius p.c) (radius p.d) j) - grid s.net i j| ≤ eps := by
  have ht : admissible (argT a b i.val) = true := (Bool.and_eq_true_iff.mp hc).1
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw [restore_eq ⟨time_has a b i,ht⟩ hm] at hc
  exact nodes hv hn hu i j hj hc

end Stage7C.Phase.Vector
