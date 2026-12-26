module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M012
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

theorem s_18_12 : under 2417851639243703282672979 dataR18 dataM012 = true := by decide +kernel
theorem s_19_12 : under 2417851639256773004549076 dataR19 dataM012 = true := by decide +kernel
theorem s_20_12 : under 2417851639280571922123539 dataR20 dataM012 = true := by decide +kernel
theorem s_21_12 : under 2417851639331219418900341 dataR21 dataM012 = true := by decide +kernel
theorem s_22_12 : under 2417851639472902809581410 dataR22 dataM012 = true := by decide +kernel
theorem s_23_12 : under 2417851640252973154251414 dataR23 dataM012 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
