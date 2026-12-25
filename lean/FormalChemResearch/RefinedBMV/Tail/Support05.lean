module

public import FormalChemResearch.RefinedBMV.Tail.Panel05
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel05Y : Axis := (rates3 ++ [(7, 417), (7, 422), (8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel05_covered : supported rates5 panel05Y panel05 = true :=
  enough_sound (by decide +kernel)

theorem panel05_sound
    (h : ∀ k < rates5.length, ∀ l < panel05Y.length,
      Interior rates5 panel05Y panel05 (tailMoves (moves 0 5)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 0 5 := by
  apply panel_sound panel05_matches panel05_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
