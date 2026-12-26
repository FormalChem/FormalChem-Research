module

public import FormalChemResearch.Morse8GlobalMin.Full.OrbitCells

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1200000

/-- A cell already refuted in a different vertex order may recur below
another split. Check both the permutation and all transported intervals. -/
def cellMove (mask a b : ℕ) (source dest : Intervals 8) : Bool :=
  let p := vertex (N := 8) a
  let q := vertex (N := 8) b
  decide ((∀ i, p (q i) = i ∧ q (p i) = i) ∧
    (indexedGraph 8 mask).image (rename q) = indexedGraph 8 mask) &&
    tightens (fun e => source (rename p e)) dest

theorem refutes_move {mask : ℕ} (a b : ℕ) {source dest : Intervals 8}
    (ok : cellMove mask a b source dest = true)
    (h : Refutes (Physical mask) dest) : Refutes (Physical mask) source := by
  obtain ⟨hm,ht⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi,hg⟩ := of_decide_eq_true hm
  let p : Equiv.Perm (Fin 8) :=
    ⟨vertex a,vertex b,fun i => (hi i).2,fun i => (hi i).1⟩
  intro X hx hc
  apply h (relabel p X) (stable8 mask p hg X hx)
  apply InCell.weaken (b := fun e => source (rename p e)) _ ht
  intro e he
  have hd : morseDistance (relabel p X) e.1 e.2 =
      morseDistance X (rename p e).1 (rename p e).2 := by
    change morseDistance X (p e.1) (p e.2) = _
    rcases le_total (p e.1) (p e.2) with h|h
    · simp [rename,min_eq_left h,max_eq_right h]
    · simp only [rename,min_eq_right h,max_eq_left h]
      exact dist_eq _ _ _
  rw [hd]
  exact hc _ (rename_mem p he)

end Morse8
