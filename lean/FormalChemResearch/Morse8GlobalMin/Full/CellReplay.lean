module

public import FormalChemResearch.Morse8GlobalMin.Full.CellBound

@[expose] public section


namespace Morse8
open GeneralRigidityUniqueness
set_option maxHeartbeats 1000000

/-- Branch data are asserted on the final orbit representative. -/
def CellReplay (m : ℕ) (t : Projected) (f : Finset Pair) (i : ℕ) (P : Shape → Prop) :=
  ∀ X j Y v, Route m t f i X j Y v → Physical m Y → P Y →
    ∃ q, v = some q ∧ LeafProof Y q

variable {m : ℕ} {f : Finset Pair} {i : ℕ} {P : Shape → Prop}

theorem replay_branch {l r : Projected} {w : Pivot}
    (hl : CellReplay m l f (2*i+1) (fun Y => P Y ∧ OrbitUpper m f w Y))
    (hr : CellReplay m r (insert (axisEdge w) f) (2*i+2)
      (fun Y => P Y ∧ (cut w.word:ℝ) ≤ edgeValue Y (axisEdge w))) :
    CellReplay m (.branch w l r) f i P := by
  intro X j Y v h hy hp
  cases h with
  | left small tail =>
    exact hl _ _ _ _ tail hy ⟨hp,OrbitUpper.transport (w := w) small tail⟩
  | right _ _ large _ tail =>
    exact hr _ _ _ _ tail hy ⟨hp,large.trans_eq
      (tail.fixed_value _ (Finset.mem_insert_self _ _)).symm⟩

theorem replay_lower {n : ℤ} {d : ℕ}
    (ok : ∀ Y, Physical m Y → P Y → LeafProof Y ((n:ℚ)/d)) :
    CellReplay m (.lower n d) f i P := by
  intro X j Y v h hy hp
  cases h
  exact ⟨_,rfl,ok _ hy hp⟩

theorem replay_root {t : Projected} (h : CellReplay m t ∅ 0 (fun _ => True)) :
    PhysicalLeaves m t :=
  fun X _ j Y v hr hy => h X j Y v hr hy trivial

end Morse8
