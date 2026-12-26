module

public import FormalChemResearch.RefinedBMV.Tail.Panel31
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel31Y : Axis := rates13

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel31_covered : supported rates6 panel31Y panel31 = true :=
  enough_sound (by decide +kernel)

theorem panel31_sound
    (h : ∀ k < rates6.length, ∀ l < panel31Y.length,
      Interior rates6 panel31Y panel31 (tailMoves (moves 3 1)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 1 := by
  apply panel_sound panel31_matches panel31_covered _ h hn
  exact all_fits 3 1

end FormalChemResearch.RefinedBMV.Sweep
