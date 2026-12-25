module

public import FormalChemResearch.RefinedBMV.Tail.Panel21
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel21Y : Axis := rates8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel21_covered : supported rates6 panel21Y panel21 = true :=
  enough_sound (by decide +kernel)

theorem panel21_sound
    (h : ∀ k < rates6.length, ∀ l < panel21Y.length,
      Interior rates6 panel21Y panel21 (tailMoves (moves 2 1)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 2 1 := by
  apply panel_sound panel21_matches panel21_covered _ h hn
  exact all_fits 2 1

end FormalChemResearch.RefinedBMV.Sweep
