module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M018
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_22_18 : under 2417851639632745529015427 dataR22 dataM018 = true := by decide +kernel
theorem s_23_18 : under 2417851640890117075676395 dataR23 dataM018 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
