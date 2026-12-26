module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M007
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_20_7 : under 2417851639250474213847998 dataR20 dataM007 = true := by decide +kernel
theorem s_21_7 : under 2417851639278999124495586 dataR21 dataM007 = true := by decide +kernel
theorem s_22_7 : under 2417851639358795882807951 dataR22 dataM007 = true := by decide +kernel
theorem s_23_7 : under 2417851639798135204524173 dataR23 dataM007 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
