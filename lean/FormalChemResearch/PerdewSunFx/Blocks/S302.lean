module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M105
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_12_30 : under 2417851639329354519999101 dataR12 dataM105 = true := by decide +kernel
theorem s_13_30 : under 2417851639346771213919040 dataR13 dataM105 = true := by decide +kernel
theorem s_14_30 : under 2417851639369805511828162 dataR14 dataM105 = true := by decide +kernel
theorem s_15_30 : under 2417851639401019346889891 dataR15 dataM105 = true := by decide +kernel
theorem s_16_30 : under 2417851639444617470808175 dataR16 dataM105 = true := by decide +kernel
theorem s_17_30 : under 2417851639508173005517799 dataR17 dataM105 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
