module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.M118

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve3 : Cap := ⟨21922526213612,26750486001,24621831741,25222770⟩

theorem curve3_valid : curved curve3 true dataR08 dataM118 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
