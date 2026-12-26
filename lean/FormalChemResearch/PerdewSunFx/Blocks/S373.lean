module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M112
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

theorem s_18_37 : under 2417851639384746652572093 dataR18 dataM112 = true := by decide +kernel
theorem s_19_37 : under 2417851639455355805490166 dataR19 dataM112 = true := by decide +kernel
theorem s_20_37 : under 2417851639583929422146329 dataR20 dataM112 = true := by decide +kernel
theorem s_21_37 : under 2417851639857552447849074 dataR21 dataM112 = true := by decide +kernel
theorem s_22_37 : under 2417851640622996754422082 dataR22 dataM112 = true := by decide +kernel
theorem s_23_37 : under 2417851644837325626591573 dataR23 dataM112 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
