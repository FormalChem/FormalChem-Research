module

public import FormalChemResearch.RefinedBMV.Tail.Panel13
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel13Y : Axis := (rates2 ++ [(8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel13_covered : supported rates4 panel13Y panel13 = true :=
  enough_sound (by decide +kernel)

theorem panel13_sound
    (h : ∀ k < rates4.length, ∀ l < panel13Y.length,
      Interior rates4 panel13Y panel13 (tailMoves (moves 1 3)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 1 3 := by
  apply panel_sound panel13_matches panel13_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
