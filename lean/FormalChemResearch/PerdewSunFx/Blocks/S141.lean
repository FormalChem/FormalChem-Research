module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M014
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_23_14 : under 2417851640451192274326160 dataR23 dataM014 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
