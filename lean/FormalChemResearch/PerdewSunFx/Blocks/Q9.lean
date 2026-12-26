module

public import FormalChemResearch.PerdewSunFx.CurvedScan
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.M010

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def curve9 : Cap := ⟨26261881923082,125234902916,47532817960,26919389⟩

theorem curve9_valid : curved curve9 false dataR18 dataM010 = true := by
  decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
