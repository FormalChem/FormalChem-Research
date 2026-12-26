module

public import FormalChemResearch.RefinedBMV.Tail.Panel24
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel24Y : Axis := rates9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel24_covered : supported rates10 panel24Y panel24 = true :=
  enough_sound (by decide +kernel)

theorem panel24_sound
    (h : ∀ k < rates10.length, ∀ l < panel24Y.length,
      Interior rates10 panel24Y panel24 (tailMoves (moves 2 4)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 2 4 := by
  apply panel_sound panel24_matches panel24_covered _ h hn
  exact all_fits 2 4

end FormalChemResearch.RefinedBMV.Sweep
