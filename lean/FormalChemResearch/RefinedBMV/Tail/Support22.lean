module

public import FormalChemResearch.RefinedBMV.Tail.Panel22
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel22Y : Axis := rates9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel22_covered : supported rates6 panel22Y panel22 = true :=
  enough_sound (by decide +kernel)

theorem panel22_sound
    (h : ∀ k < rates6.length, ∀ l < panel22Y.length,
      Interior rates6 panel22Y panel22 (tailMoves (moves 2 2)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 2 2 := by
  apply panel_sound panel22_matches panel22_covered _ h hn
  exact all_fits 2 2

end FormalChemResearch.RefinedBMV.Sweep
