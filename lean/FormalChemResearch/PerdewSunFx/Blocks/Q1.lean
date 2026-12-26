module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R01
public import FormalChemResearch.PerdewSunFx.Blocks.M115

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve1 : Cap := ⟨20550636584617,2898538789,25350891775,24448672⟩

theorem curve1_valid : curved curve1 true dataR01 dataM115 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
