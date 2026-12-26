module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M110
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

theorem s_18_35 : under 2417851639419984427272152 dataR18 dataM110 = true := by decide +kernel
theorem s_19_35 : under 2417851639504969027323096 dataR19 dataM110 = true := by decide +kernel
theorem s_20_35 : under 2417851639659719182749909 dataR20 dataM110 = true := by decide +kernel
theorem s_21_35 : under 2417851639989049622828381 dataR21 dataM110 = true := by decide +kernel
theorem s_22_35 : under 2417851640910332141694701 dataR22 dataM110 = true := by decide +kernel
theorem s_23_35 : under 2417851645982663969553230 dataR23 dataM110 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
