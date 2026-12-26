module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M124
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_19_49 : under 2417851639321314603414512 dataR19 dataM124 = true := by decide +kernel
theorem s_20_49 : under 2417851639379166452901159 dataR20 dataM124 = true := by decide +kernel
theorem s_21_49 : under 2417851639502283453968092 dataR21 dataM124 = true := by decide +kernel
theorem s_22_49 : under 2417851639846696016715664 dataR22 dataM124 = true := by decide +kernel
theorem s_23_49 : under 2417851641742938231414974 dataR23 dataM124 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
