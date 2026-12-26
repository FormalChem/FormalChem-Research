module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M001
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_22_1 : under 2417851639232324788357612 dataR22 dataM001 = true := by decide +kernel
theorem s_23_1 : under 2417851639294012843804067 dataR23 dataM001 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
