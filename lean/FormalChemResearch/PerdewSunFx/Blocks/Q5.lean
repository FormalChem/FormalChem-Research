module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.M120

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve5 : Cap := ⟨22770783064840,36686527555,24589372038,25898126⟩

theorem curve5_valid : curved curve5 true dataR10 dataM120 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
