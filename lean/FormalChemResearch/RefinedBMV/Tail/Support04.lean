module

public import FormalChemResearch.RefinedBMV.Tail.Panel04
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel04Y : Axis := (rates3 ++ [(7, 417), (7, 422), (8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel04_covered : supported rates4 panel04Y panel04 = true :=
  enough_sound (by decide +kernel)

theorem panel04_sound
    (h : ∀ k < rates4.length, ∀ l < panel04Y.length,
      Interior rates4 panel04Y panel04 (tailMoves (moves 0 4)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 0 4 := by
  apply panel_sound panel04_matches panel04_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
