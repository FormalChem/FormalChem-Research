module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_22_17 : under 2417851639603598650980902 dataR22 dataM017 = true := by decide +kernel
theorem s_23_17 : under 2417851640773935642865633 dataR23 dataM017 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
