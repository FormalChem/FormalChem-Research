module

public import FormalChemResearch.RefinedBMV.Tail.Panel02
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel02Y : Axis := (rates3 ++ [(7, 417), (7, 422), (8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel02_covered : supported rates0 panel02Y panel02 = true :=
  enough_sound (by decide +kernel)

theorem panel02_sound
    (h : ∀ k < rates0.length, ∀ l < panel02Y.length,
      Interior rates0 panel02Y panel02 (tailMoves (moves 0 2)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 0 2 := by
  apply panel_sound panel02_matches panel02_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
