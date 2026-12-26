module

public import FormalChemResearch.RefinedBMV.Tail.Panel25
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel25Y : Axis := rates9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel25_covered : supported rates11 panel25Y panel25 = true :=
  enough_sound (by decide +kernel)

theorem panel25_sound
    (h : ∀ k < rates11.length, ∀ l < panel25Y.length,
      Interior rates11 panel25Y panel25 (tailMoves (moves 2 5)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 2 5 := by
  apply panel_sound panel25_matches panel25_covered _ h hn
  exact all_fits 2 5

end FormalChemResearch.RefinedBMV.Sweep
