module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.M124

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve7 : Cap := ⟨23258965989526,48434000935,3549036558,26080569⟩

theorem curve7_valid : curved curve7 true dataR12 dataM124 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
