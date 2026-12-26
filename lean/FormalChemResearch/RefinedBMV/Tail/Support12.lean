module

public import FormalChemResearch.RefinedBMV.Tail.Panel12
public import FormalChemResearch.RefinedBMV.Tail.Coverage

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Sweep
open Newton Clearing

def panel12Y : Axis := (rates3 ++ [(7, 417), (7, 422), (8, 468), (8, 473), (9, 519), (9, 524)])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem panel12_covered : supported rates0 panel12Y panel12 = true :=
  enough_sound (by decide +kernel)

theorem panel12_sound
    (h : ∀ k < rates0.length, ∀ l < panel12Y.length,
      Interior rates0 panel12Y panel12 (tailMoves (moves 1 2)) k l)
    {n : ℕ} (hn : 51 ≤ n) : ClearedBound n 1 2 := by
  apply panel_sound panel12_matches panel12_covered _ h hn
  simp [moves,tailMoves]

end FormalChemResearch.RefinedBMV.Sweep
