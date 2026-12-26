module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M107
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

theorem s_0_32 : under 2417851639255717879117633 dataR00 dataM107 = true := by decide +kernel
theorem s_1_32 : under 2417851639255905154089763 dataR01 dataM107 = true := by decide +kernel
theorem s_2_32 : under 2417851639256473040508353 dataR02 dataM107 = true := by decide +kernel
theorem s_3_32 : under 2417851639257441215368323 dataR03 dataM107 = true := by decide +kernel
theorem s_4_32 : under 2417851639258844813616913 dataR04 dataM107 = true := by decide +kernel
theorem s_5_32 : under 2417851639260735104422109 dataR05 dataM107 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
