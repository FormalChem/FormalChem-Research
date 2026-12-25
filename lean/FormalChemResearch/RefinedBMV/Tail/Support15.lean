module

public import FormalChemResearch.RefinedBMV.Tail.Panel15
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel15Y : Axis := (rates3 ++ [(7, 417), (7, 422), (8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel15_covered : supported rates5 panel15Y panel15 = true :=
  enough_sound (by decide +kernel)

theorem panel15_sound
    (h : ∀ k < rates5.length, ∀ l < panel15Y.length,
      Interior rates5 panel15Y panel15 (tailMoves (moves 1 5)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 1 5 := by
  apply panel_sound panel15_matches panel15_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
