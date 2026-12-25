module

public import FormalChemResearch.RefinedBMV.Tail.Panel23
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel23Y : Axis := rates8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel23_covered : supported rates10 panel23Y panel23 = true :=
  enough_sound (by decide +kernel)

theorem panel23_sound
    (h : ∀ k < rates10.length, ∀ l < panel23Y.length,
      Interior rates10 panel23Y panel23 (tailMoves (moves 2 3)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 2 3 := by
  apply panel_sound panel23_matches panel23_covered _ h hn
  exact all_fits 2 3

end FormalChemResearch.RefinedBMV.Sweep
