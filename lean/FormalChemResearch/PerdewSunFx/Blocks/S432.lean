module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M118
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_21_43 : under 2417851639620411436712773 dataR21 dataM118 = true := by decide +kernel
theorem s_22_43 : under 2417851640104818289494661 dataR22 dataM118 = true := by decide +kernel
theorem s_23_43 : under 2417851642771831118547240 dataR23 dataM118 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
