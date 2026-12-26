module

public import FormalChemResearch.RefinedBMV.Tail.Panel20
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel20Y : Axis := rates7

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel20_covered : supported rates6 panel20Y panel20 = true :=
  enough_sound (by decide +kernel)

theorem panel20_sound
    (h : ∀ k < rates6.length, ∀ l < panel20Y.length,
      Interior rates6 panel20Y panel20 (tailMoves (moves 2 0)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 2 0 := by
  apply panel_sound panel20_matches panel20_covered _ h hn
  exact all_fits 2 0

end FormalChemResearch.RefinedBMV.Sweep
