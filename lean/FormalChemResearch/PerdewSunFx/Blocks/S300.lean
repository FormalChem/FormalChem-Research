module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M105
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.R01
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_0_30 : under 2417851639271009456789933 dataR00 dataM105 = true := by decide +kernel
theorem s_1_30 : under 2417851639271261740121752 dataR01 dataM105 = true := by decide +kernel
theorem s_2_30 : under 2417851639272026755735677 dataR02 dataM105 = true := by decide +kernel
theorem s_3_30 : under 2417851639273331011059701 dataR03 dataM105 = true := by decide +kernel
theorem s_4_30 : under 2417851639275221837359994 dataR04 dataM105 = true := by decide +kernel
theorem s_5_30 : under 2417851639277768300760942 dataR05 dataM105 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
