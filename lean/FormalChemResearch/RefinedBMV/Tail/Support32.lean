module

public import FormalChemResearch.RefinedBMV.Tail.Panel32
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel32Y : Axis := rates14

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel32_covered : supported rates6 panel32Y panel32 = true :=
  enough_sound (by decide +kernel)

theorem panel32_sound
    (h : ∀ k < rates6.length, ∀ l < panel32Y.length,
      Interior rates6 panel32Y panel32 (tailMoves (moves 3 2)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 3 2 := by
  apply panel_sound panel32_matches panel32_covered _ h hn
  exact all_fits 3 2

end FormalChemResearch.RefinedBMV.Sweep
