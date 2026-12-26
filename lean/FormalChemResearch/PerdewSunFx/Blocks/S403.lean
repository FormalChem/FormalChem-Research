module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M115
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_20_40 : under 2417851639503926519461000 dataR20 dataM115 = true := by decide +kernel
theorem s_21_40 : under 2417851639718745363495146 dataR21 dataM115 = true := by decide +kernel
theorem s_22_40 : under 2417851640319688433575680 dataR22 dataM115 = true := by decide +kernel
theorem s_23_40 : under 2417851643628318086997777 dataR23 dataM115 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
