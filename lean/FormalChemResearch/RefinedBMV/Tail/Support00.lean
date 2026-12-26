module

public import FormalChemResearch.RefinedBMV.Tail.Panel00
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel00Y : Axis := (rates1 ++ [(9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel00_covered : supported rates0 panel00Y panel00 = true :=
  enough_sound (by decide +kernel)

theorem panel00_sound
    (h : ∀ k < rates0.length, ∀ l < panel00Y.length,
      Interior rates0 panel00Y panel00 (tailMoves (moves 0 0)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 0 0 := by
  apply panel_sound panel00_matches panel00_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
