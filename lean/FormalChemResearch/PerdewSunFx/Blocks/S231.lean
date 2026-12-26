module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M023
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

theorem s_19_23 : under 2417851639313457714460963 dataR19 dataM023 = true := by decide +kernel
theorem s_20_23 : under 2417851639367164173853780 dataR20 dataM023 = true := by decide +kernel
theorem s_21_23 : under 2417851639481459192544457 dataR21 dataM023 = true := by decide +kernel
theorem s_22_23 : under 2417851639801192778933041 dataR22 dataM023 = true := by decide +kernel
theorem s_23_23 : under 2417851641561559239234341 dataR23 dataM023 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
