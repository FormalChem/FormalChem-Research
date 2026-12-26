module

public import FormalChemResearch.RefinedBMV.Tail.Panel03
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel03Y : Axis := (rates2 ++ [(8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel03_covered : supported rates4 panel03Y panel03 = true :=
  enough_sound (by decide +kernel)

theorem panel03_sound
    (h : ∀ k < rates4.length, ∀ l < panel03Y.length,
      Interior rates4 panel03Y panel03 (tailMoves (moves 0 3)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 0 3 := by
  apply panel_sound panel03_matches panel03_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
