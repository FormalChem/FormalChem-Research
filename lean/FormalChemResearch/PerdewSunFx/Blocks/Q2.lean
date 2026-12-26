module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R05
public import FormalChemResearch.PerdewSunFx.Blocks.M116

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve2 : Cap := ⟨21166803884420,15323285622,25188608261,24762071⟩

theorem curve2_valid : curved curve2 true dataR05 dataM116 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
