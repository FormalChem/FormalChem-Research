module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.M123

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve6 : Cap := ⟨23473875740569,48881524660,24677886696,26321550⟩

theorem curve6_valid : curved curve6 true dataR12 dataM123 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
