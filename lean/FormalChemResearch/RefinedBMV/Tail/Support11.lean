module

public import FormalChemResearch.RefinedBMV.Tail.Panel11
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel11Y : Axis := (rates2 ++ [(8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel11_covered : supported rates0 panel11Y panel11 = true :=
  enough_sound (by decide +kernel)

theorem panel11_sound
    (h : ∀ k < rates0.length, ∀ l < panel11Y.length,
      Interior rates0 panel11Y panel11 (tailMoves (moves 1 1)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 1 1 := by
  apply panel_sound panel11_matches panel11_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
