module

public import FormalChemResearch.PerdewSunFx.Resolved
public import FormalChemResearch.PerdewSunFx.Replay.L144
public import FormalChemResearch.PerdewSunFx.Replay.L145
public import FormalChemResearch.PerdewSunFx.Replay.L146
public import FormalChemResearch.PerdewSunFx.Replay.L147

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
open Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

@[expose] def ids36 : List ℕ := [598, 599, 600, 601, 602]

theorem done36 : Complete ids36 := by
  refine insert (resolve good11_48 plan11_48 leaf11_48 598 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_48_ok
  refine insert (resolve good11_49 plan11_49 leaf11_49 599 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word11_49_ok
  refine insert (resolve good12_0 plan12_0 leaf12_0 600 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word12_0_ok
  refine insert (resolve good12_1 plan12_1 leaf12_1 601 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word12_1_ok
  refine insert (resolve good12_2 plan12_2 leaf12_2 602 ?_ rfl rfl rfl rfl (by decide +kernel)) ?_
  · exact word12_2_ok
  exact fun _ h => by cases h

end FormalChemResearch.PerdewSunFx.D128.Replay
