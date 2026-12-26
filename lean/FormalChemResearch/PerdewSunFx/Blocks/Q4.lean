module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.M119

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve4 : Cap := ⟨22192751072327,31247406433,24379816349,25402209⟩

theorem curve4_valid : curved curve4 true dataR09 dataM119 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
