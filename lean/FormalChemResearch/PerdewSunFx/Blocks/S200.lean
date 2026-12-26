module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M020
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_15_20 : under 2417851639240150811313853 dataR15 dataM020 = true := by decide +kernel
theorem s_16_20 : under 2417851639246709334322678 dataR16 dataM020 = true := by decide +kernel
theorem s_17_20 : under 2417851639256270076833353 dataR17 dataM020 = true := by decide +kernel
theorem s_18_20 : under 2417851639270944340646046 dataR18 dataM020 = true := by decide +kernel
theorem s_19_20 : under 2417851639295127204372574 dataR19 dataM020 = true := by decide +kernel
theorem s_20_20 : under 2417851639339162263878676 dataR20 dataM020 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
