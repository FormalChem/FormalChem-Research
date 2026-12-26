module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M003
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_21_3 : under 2417851639240099971768131 dataR21 dataM003 = true := by decide +kernel
theorem s_22_3 : under 2417851639273797074922694 dataR22 dataM003 = true := by decide +kernel
theorem s_23_3 : under 2417851639459324191021509 dataR23 dataM003 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
