module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L020
public import FormalChemResearch.PerdewSunFx.Replay.L021
public import FormalChemResearch.PerdewSunFx.Replay.L022
public import FormalChemResearch.PerdewSunFx.Replay.L023

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids05 : List ℕ := [55, 56, 57, 58]

theorem done05 : Complete ids05 := by
  refine insert (resolve good1_5 plan1_5 leaf1_5 55 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_5_ok
  refine insert (resolve good1_6 plan1_6 leaf1_6 56 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_6_ok
  refine insert (resolve good1_7 plan1_7 leaf1_7 57 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_7_ok
  refine insert (resolve good1_8 plan1_8 leaf1_8 58 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word1_8_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
