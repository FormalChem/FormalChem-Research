module

public import FormalChemResearch.PerdewSunFx.PlanCheck
public import FormalChemResearch.PerdewSunFx.Replay.F002
public import FormalChemResearch.PerdewSunFx.Replay.F003

public section
namespace FormalChemResearch.PerdewSunFx.D128.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

@[expose] def plan0_10 : Plan := (.branch true (.curve 373) (.curve 406))
theorem leaf0_10 : check false plan0_10 ⟨0,71538049024,370776473600,411041792000⟩ base0_10 = true := by
  decide +kernel

@[expose] def plan0_11 : Plan := (.branch true (.curve 374) (.curve 407))
theorem leaf0_11 : check false plan0_11 ⟨0,71538049024,411041792000,452313743360⟩ base0_11 = true := by
  decide +kernel

@[expose] def plan0_12 : Plan := (.branch true (.curve 375) (.curve 408))
theorem leaf0_12 : check false plan0_12 ⟨0,71538049024,452313743360,494726545408⟩ base0_12 = true := by
  decide +kernel

@[expose] def plan0_13 : Plan := (.curve 0)
theorem leaf0_13 : check false plan0_13 ⟨0,71538049024,494726545408,538414415872⟩ base0_13 = true := by
  decide +kernel

@[expose] def plan0_14 : Plan := (.curve 1)
theorem leaf0_14 : check false plan0_14 ⟨0,71538049024,538414415872,583511572480⟩ base0_14 = true := by
  decide +kernel

@[expose] def plan0_15 : Plan := (.curve 2)
theorem leaf0_15 : check false plan0_15 ⟨0,71538049024,583511572480,630152232960⟩ base0_15 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Replay
