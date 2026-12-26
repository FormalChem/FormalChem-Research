module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M004
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_21_4 : under 2417851639249678422508133 dataR21 dataM004 = true := by decide +kernel
theorem s_22_4 : under 2417851639294727013936847 dataR22 dataM004 = true := by decide +kernel
theorem s_23_4 : under 2417851639542752347561153 dataR23 dataM004 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
