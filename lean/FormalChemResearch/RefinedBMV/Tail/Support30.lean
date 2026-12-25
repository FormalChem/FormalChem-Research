module

public import FormalChemResearch.RefinedBMV.Tail.Panel30
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel30Y : Axis := rates12

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel30_covered : supported rates6 panel30Y panel30 = true :=
  enough_sound (by decide +kernel)

theorem panel30_sound
    (h : ∀ k < rates6.length, ∀ l < panel30Y.length,
      Interior rates6 panel30Y panel30 (tailMoves (moves 3 0)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 0 := by
  apply panel_sound panel30_matches panel30_covered _ h hn
  exact all_fits 3 0

end FormalChemResearch.RefinedBMV.Sweep
