module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M100
public import FormalChemResearch.PerdewSunFx.Blocks.R18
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

theorem s_18_25 : under 2417851641605567413676668 dataR18 dataM100 = true := by decide +kernel
theorem s_19_25 : under 2417851642582172808258348 dataR19 dataM100 = true := by decide +kernel
theorem s_20_25 : under 2417851644360493074654652 dataR20 dataM100 = true := by decide +kernel
theorem s_21_25 : under 2417851648145012672179302 dataR21 dataM100 = true := by decide +kernel
theorem s_22_25 : under 2417851658731983456524918 dataR22 dataM100 = true := by decide +kernel
theorem s_23_25 : under 2417851717020974911747222 dataR23 dataM100 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
