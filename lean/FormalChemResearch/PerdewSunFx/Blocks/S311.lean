module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M106
public import FormalChemResearch.PerdewSunFx.Blocks.R06
public import FormalChemResearch.PerdewSunFx.Blocks.R07
public import FormalChemResearch.PerdewSunFx.Blocks.R08
public import FormalChemResearch.PerdewSunFx.Blocks.R09
public import FormalChemResearch.PerdewSunFx.Blocks.R10
public import FormalChemResearch.PerdewSunFx.Blocks.R11

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_6_31 : under 2417851639270868153781001 dataR06 dataM106 = true := by decide +kernel
theorem s_7_31 : under 2417851639274443350661725 dataR07 dataM106 = true := by decide +kernel
theorem s_8_31 : under 2417851639278941060064868 dataR08 dataM106 = true := by decide +kernel
theorem s_9_31 : under 2417851639284576015481257 dataR09 dataM106 = true := by decide +kernel
theorem s_10_31 : under 2417851639291657836752770 dataR10 dataM106 = true := by decide +kernel
theorem s_11_31 : under 2417851639300614345078108 dataR11 dataM106 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
