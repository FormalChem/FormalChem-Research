module

public import FormalChemResearch.RefinedBMV.Tail.Panel34
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel34Y : Axis := rates16

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel34_covered : supported rates10 panel34Y panel34 = true :=
  enough_sound (by decide +kernel)

theorem panel34_sound
    (h : ∀ k < rates10.length, ∀ l < panel34Y.length,
      Interior rates10 panel34Y panel34 (tailMoves (moves 3 4)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 4 := by
  apply panel_sound panel34_matches panel34_covered _ h hn
  exact all_fits 3 4

end FormalChemResearch.RefinedBMV.Sweep
