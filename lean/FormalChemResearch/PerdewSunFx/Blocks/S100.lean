module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M010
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

theorem s_19_10 : under 2417851639248641726799023 dataR19 dataM010 = true := by decide +kernel
theorem s_20_10 : under 2417851639268150483416072 dataR20 dataM010 = true := by decide +kernel
theorem s_21_10 : under 2417851639309667904735335 dataR21 dataM010 = true := by decide +kernel
theorem s_22_10 : under 2417851639425810446799565 dataR22 dataM010 = true := by decide +kernel
theorem s_23_10 : under 2417851640065259802037216 dataR23 dataM010 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
