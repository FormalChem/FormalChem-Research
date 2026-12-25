module

public import FormalChemResearch.RefinedBMV.Tail.Panel10
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel10Y : Axis := (rates1 ++ [(9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel10_covered : supported rates0 panel10Y panel10 = true :=
  enough_sound (by decide +kernel)

theorem panel10_sound
    (h : ∀ k < rates0.length, ∀ l < panel10Y.length,
      Interior rates0 panel10Y panel10 (tailMoves (moves 1 0)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 1 0 := by
  apply panel_sound panel10_matches panel10_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
