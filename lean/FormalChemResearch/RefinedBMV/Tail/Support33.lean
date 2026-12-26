module

public import FormalChemResearch.RefinedBMV.Tail.Panel33
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel33Y : Axis := rates15

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel33_covered : supported rates10 panel33Y panel33 = true :=
  enough_sound (by decide +kernel)

theorem panel33_sound
    (h : ∀ k < rates10.length, ∀ l < panel33Y.length,
      Interior rates10 panel33Y panel33 (tailMoves (moves 3 3)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 3 := by
  apply panel_sound panel33_matches panel33_covered _ h hn
  exact all_fits 3 3

end FormalChemResearch.RefinedBMV.Sweep
