module

public import FormalChemResearch.Morse8GlobalMin.Full.SevenTree
public import FormalChemResearch.Morse8GlobalMin.Full.CellBound

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness
set_option maxHeartbeats 1600000

def septetMove (m : ℕ) (e f : Edge7) (a b : ℕ) :=
  let p := vertex (N := 7) a
  let q := vertex (N := 7) b
  decide ((∀ i, p (q i) = i ∧ q (p i) = i) ∧
    (indexedGraph 7 m).image (rename q) = indexedGraph 7 m ∧ rename p e = f)

theorem septet_move {m : ℕ} {X : Septet} (h : SevenCase m X)
    (e f : Edge7) (a b : ℕ) (ok : septetMove m e f a b = true) :
    ∃ Y, SevenCase m Y ∧ q7 Y e = q7 X f := by
  obtain ⟨hi,hg,he⟩ := of_decide_eq_true ok
  let p : Equiv.Perm (Fin 7) := ⟨vertex a,vertex b,fun i => (hi i).2,fun i => (hi i).1⟩
  exact ⟨relabel p X,(seven_perm p X h hg).1,(q7_move p X e).trans (congrArg _ he)⟩

theorem QuadProof.seven_cell (d : QuadProof 7) {m k : ℕ} {trees : Edge7 → Cut}
    {box : Edge7 → Fixed} {fs : List (Face 7)}
    (hm : d.matrix.ok = true) (hc : d.covers box trees = true)
    (hv : d.valid (retainedFloor 1) = true) (X : Septet) (h : SevenCase m X)
    (hk : (indexedGraph 7 m).card = k) (h3 : 3 ≤ k)
    (hb : enclosed (quadBox7 m k) box fs = true) (hf : faces X fs) : False :=
  (not_lt_of_ge h.cap) (d.sound hm hc hv X h.minimum.1 h.stationary
    (enclosed_sound hb (physical_box7 h hk h3) hf))

end Morse8
