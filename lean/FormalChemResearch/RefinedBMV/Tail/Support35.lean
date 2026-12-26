module

public import FormalChemResearch.RefinedBMV.Tail.Panel35
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel35Y : Axis := rates17

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel35_covered : supported rates11 panel35Y panel35 = true :=
  enough_sound (by decide +kernel)

theorem panel35_sound
    (h : ∀ k < rates11.length, ∀ l < panel35Y.length,
      Interior rates11 panel35Y panel35 (tailMoves (moves 3 5)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 5 := by
  apply panel_sound panel35_matches panel35_covered _ h hn
  exact all_fits 3 5

end FormalChemResearch.RefinedBMV.Sweep
