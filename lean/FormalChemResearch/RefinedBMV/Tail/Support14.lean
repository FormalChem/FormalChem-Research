module

public import FormalChemResearch.RefinedBMV.Tail.Panel14
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel14Y : Axis := (rates3 ++ [(7, 417), (7, 422), (8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel14_covered : supported rates4 panel14Y panel14 = true :=
  enough_sound (by decide +kernel)

theorem panel14_sound
    (h : ∀ k < rates4.length, ∀ l < panel14Y.length,
      Interior rates4 panel14Y panel14 (tailMoves (moves 1 4)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 1 4 := by
  apply panel_sound panel14_matches panel14_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
