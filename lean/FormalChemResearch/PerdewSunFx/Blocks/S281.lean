module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M103
public import FormalChemResearch.PerdewSunFx.Blocks.R06
public import FormalChemResearch.PerdewSunFx.Blocks.R07
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.R11

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_6_28 : under 2417851639316533524827740 dataR06 dataM103 = true := by decide +kernel
theorem s_7_28 : under 2417851639322866444734053 dataR07 dataM103 = true := by decide +kernel
theorem s_8_28 : under 2417851639330833455883996 dataR08 dataM103 = true := by decide +kernel
theorem s_9_28 : under 2417851639340814926140932 dataR09 dataM103 = true := by decide +kernel
theorem s_10_28 : under 2417851639353359300171107 dataR10 dataM103 = true := by decide +kernel
theorem s_11_28 : under 2417851639369224398445947 dataR11 dataM103 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
