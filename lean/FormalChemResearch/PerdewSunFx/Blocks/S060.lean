module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M006
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_20_6 : under 2417851639244769553108273 dataR20 dataM006 = true := by decide +kernel
theorem s_21_6 : under 2417851639269101392064250 dataR21 dataM006 = true := by decide +kernel
theorem s_22_6 : under 2417851639337168279159992 dataR22 dataM006 = true := by decide +kernel
theorem s_23_6 : under 2417851639711926109433208 dataR23 dataM006 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
