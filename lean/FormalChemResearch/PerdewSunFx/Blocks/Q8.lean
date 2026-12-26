module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.M018

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve8 : Cap := ⟨24814146041763,75815731875,29883260681,26881520⟩

theorem curve8_valid : curved curve8 false dataR15 dataM018 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
