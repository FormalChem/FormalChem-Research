module

public import FormalChemResearch.RefinedBMV.Tail.Panel01
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel01Y : Axis := (rates2 ++ [(8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel01_covered : supported rates0 panel01Y panel01 = true :=
  enough_sound (by decide +kernel)

theorem panel01_sound
    (h : ∀ k < rates0.length, ∀ l < panel01Y.length,
      Interior rates0 panel01Y panel01 (tailMoves (moves 0 1)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 0 1 := by
  apply panel_sound panel01_matches panel01_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
