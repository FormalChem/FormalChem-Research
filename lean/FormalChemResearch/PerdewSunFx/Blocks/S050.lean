module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M005
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_20_5 : under 2417851639239146679619296 dataR20 dataM005 = true := by decide +kernel
theorem s_21_5 : under 2417851639259345562606840 dataR21 dataM005 = true := by decide +kernel
theorem s_22_5 : under 2417851639315850748682613 dataR22 dataM005 = true := by decide +kernel
theorem s_23_5 : under 2417851639626952987031719 dataR23 dataM005 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
