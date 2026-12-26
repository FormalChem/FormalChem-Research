module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M111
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

theorem s_0_36 : under 2417851639240175597210615 dataR00 dataM111 = true := by decide +kernel
theorem s_1_36 : under 2417851639240296798016020 dataR01 dataM111 = true := by decide +kernel
theorem s_2_36 : under 2417851639240664323321345 dataR02 dataM111 = true := by decide +kernel
theorem s_3_36 : under 2417851639241290907704014 dataR03 dataM111 = true := by decide +kernel
theorem s_4_36 : under 2417851639242199289834629 dataR04 dataM111 = true := by decide +kernel
theorem s_5_36 : under 2417851639243422650145055 dataR05 dataM111 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
