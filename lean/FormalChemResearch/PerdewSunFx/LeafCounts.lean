module

public import FormalChemResearch.PerdewSunFx.Packets

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Partition
set_option maxHeartbeats 0
set_option maxRecDepth 65536

@[expose] def tags : Tree → List ℕ
  | .terminal k => [k]
  | .split _ l r => tags l ++ tags r

@[expose] def unsolved := openIds.filter (fun n => codeAt (n/50) (n%25) (polarity n) != 2)

@[expose] def leavesLeft := unsolved.flatMap fun n =>
  match parse (codeAt (n/50) (n%25) (polarity n)) with
  | some t => tags t
  | none => []

theorem residual_census :
    unsolved.length = 510 ∧ leavesLeft.length = 3626 ∧
    leavesLeft.count 1 = 25 ∧ leavesLeft.count 2 = 226 ∧
    leavesLeft.count 3 = 3322 ∧ leavesLeft.count 4 = 53 := by decide +kernel

end Blocks

end FormalChemResearch.PerdewSunFx.D128
