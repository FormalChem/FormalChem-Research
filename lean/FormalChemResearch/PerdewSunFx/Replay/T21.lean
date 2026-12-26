module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L084
public import FormalChemResearch.PerdewSunFx.Replay.L085
public import FormalChemResearch.PerdewSunFx.Replay.L086
public import FormalChemResearch.PerdewSunFx.Replay.L087

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids21 : List ℕ := [299, 300, 301, 302]

theorem done21 : Complete ids21 := by
  refine insert (resolve good5_49 plan5_49 leaf5_49 299 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word5_49_ok
  refine insert (resolve good6_0 plan6_0 leaf6_0 300 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_0_ok
  refine insert (resolve good6_1 plan6_1 leaf6_1 301 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_1_ok
  refine insert (resolve good6_2 plan6_2 leaf6_2 302 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word6_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
