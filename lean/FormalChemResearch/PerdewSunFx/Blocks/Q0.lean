module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.M115

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve0 : Cap := ⟨20463640479353,0,25243574961,24471137⟩

theorem curve0_valid : curved curve0 true dataR00 dataM115 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
