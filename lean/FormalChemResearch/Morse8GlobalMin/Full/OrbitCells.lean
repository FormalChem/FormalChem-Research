module

public import FormalChemResearch.Morse8GlobalMin.Full.SevenCells

@[expose] public section


namespace Morse8
open GeneralSoundnessKernel GeneralRigidityUniqueness MorseSeparationAndTransition
set_option maxHeartbeats 1500000

variable {N : ℕ}
abbrev Intervals (N : ℕ) := EdgePair N → Fixed

def InCell (X : Config 3 N) (b : Intervals N) :=
  ∀ e ∈ unorderedPairs N, (b e).has (morseDistance X e.1 e.2)

def Refutes (P : Config 3 N → Prop) (b : Intervals N) :=
  ∀ X, P X → InCell X b → False

def Stable (m : ℕ) (P : Config 3 N → Prop) :=
  ∀ (p : Equiv.Perm (Fin N)), (indexedGraph N m).image (rename p.symm) = indexedGraph N m →
    ∀ X, P X → P (relabel p X)

theorem stable7 (m : ℕ) : Stable m (SevenCase m) :=
  fun p hp X h => (seven_perm p X h hp).1

theorem stable8 (m : ℕ) : Stable m (Physical m) :=
  fun p hp _ h => (physical_relabel (fixed := ∅) (p := p) ⟨hp,by simp⟩ h).1

def tightens (b c : Intervals N) := decide
  (∀ e ∈ unorderedPairs N, (c e).lo ≤ (b e).lo ∧ (b e).hi ≤ (c e).hi)

theorem InCell.weaken {X : Config 3 N} {b c : Intervals N} (h : InCell X b)
    (ok : tightens b c = true) : InCell X c := by
  intro e he
  obtain ⟨hl,hu⟩ := of_decide_eq_true ok e he
  exact ⟨(fp_mono hl).trans (h e he).1,(h e he).2.trans (fp_mono hu)⟩

private theorem dist_move (X : Config 3 N) (p : Equiv.Perm (Fin N)) (e : EdgePair N) :
    morseDistance (relabel p X) e.1 e.2 = morseDistance X (rename p e).1 (rename p e).2 := by
  change morseDistance X (p e.1) (p e.2) = _
  rcases le_total (p e.1) (p e.2) with h|h
  · simp [rename,min_eq_left h,max_eq_right h]
  · simp only [rename,min_eq_right h,max_eq_left h]
    exact dist_eq _ _ _

abbrev MoveTable (N : ℕ) := List (EdgePair N × ℕ × ℕ)
structure OrbitCut (N : ℕ) where
  edge : EdgePair N
  lower : Bool
  value : ℚ
  moves : MoveTable N

def OrbitCut.kept (c : OrbitCut N) :=
  c.moves.map fun row => Face.mk row.1 (!c.lower) c.value

def OrbitCut.other (c : OrbitCut N) := Face.mk c.edge c.lower c.value

variable [NeZero N]

def OrbitCut.valid (c : OrbitCut N) (m : ℕ) (b left right : Intervals N) :=
  enclosed b left c.kept && enclosed b right [c.other] &&
    c.moves.all fun row =>
      let p := vertex (N := N) row.2.1
      let q := vertex (N := N) row.2.2
      decide ((∀ i, p (q i) = i ∧ q (p i) = i) ∧
        (indexedGraph N m).image (rename q) = indexedGraph N m ∧ rename p c.edge = row.1) &&
        tightens (fun e => b (rename p e)) b

omit [NeZero N] in
private theorem all_faces (X : Config 3 N) (fs : List (Face N))
    (h : ∀ f ∈ fs, f.holds X) : faces X fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨h f List.mem_cons_self,ih fun g hg => h _ (List.mem_cons_of_mem _ hg)⟩

variable {m : ℕ} {P : Config 3 N → Prop} {b l r : Intervals N}

theorem OrbitCut.reduce (c : OrbitCut N) (hs : Stable m P) (ok : c.valid m b l r = true)
    (hr : Refutes P r) (X : Config 3 N) (h : P X) (hb : InCell X b) : InCell X l := by
  obtain ⟨ha,hm⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp ha
  refine enclosed_sound hl hb (all_faces _ _ ?_)
  intro f hf
  obtain ⟨row,hw,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hm row hw)
  obtain ⟨hi,hg,he⟩ := of_decide_eq_true hi
  let p : Equiv.Perm (Fin N) :=
    ⟨vertex row.2.1,vertex row.2.2,fun i => (hi i).2,fun i => (hi i).1⟩
  have hz : InCell (relabel p X) (fun e => b (rename p e)) := by
    intro e he
    rw [dist_move]
    exact hb _ (rename_mem p he)
  have hh : ¬ c.other.holds (relabel p X) := fun ho =>
    hr _ (hs p hg X h) (enclosed_sound hu (hz.weaken ht) ⟨ho,trivial⟩)
  have hd : sqDist (relabel p X) c.edge.1 c.edge.2 = sqDist X row.1.1 row.1.2 := by
    exact (dist_sq (relabel p X) c.edge.1 c.edge.2).symm.trans (by
      rw [dist_move X p c.edge, show rename p c.edge = row.1 from he,dist_sq])
  cases hx : c.lower <;> simp only [other,Face.holds,hx,hd,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,not_le] at hh ⊢ <;> exact hh.le

theorem OrbitCut.split (c : OrbitCut N) (hs : Stable m P) (ok : c.valid m b l r = true)
    (hl : Refutes P l) (hr : Refutes P r) : Refutes P b :=
  fun X h hb => hl X h (c.reduce hs ok hr X h hb)

theorem QuadProof.refutes7 (d : QuadProof 7) {m : ℕ} {box : Intervals 7} {trees : Edge7 → Cut}
    (hm : d.matrix.ok = true) (hc : d.covers box trees = true)
    (hv : d.valid (retainedFloor 1) = true) : Refutes (SevenCase m) box :=
  fun X h hb => (not_lt_of_ge h.cap) (d.sound hm hc hv X h.minimum.1 h.stationary hb)

theorem QuadProof.refutes8 (d : QuadProof 8) {m : ℕ} {box : Intervals 8} {trees : Pair → Cut}
    (hm : d.matrix.ok = true) (hc : d.covers box trees = true)
    (hv : d.valid target = true) : Refutes (Physical m) box :=
  fun X h hb => (not_lt_of_ge ((leaf_physical h (d.leaf_on hm hc hv X h hb)).trans h.cap))
    (Rat.cast_lt.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2))

end Morse8
