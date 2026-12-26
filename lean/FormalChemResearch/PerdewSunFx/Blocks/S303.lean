module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M105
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

theorem s_18_30 : under 2417851639605720939900968 dataR18 dataM105 = true := by decide +kernel
theorem s_19_30 : under 2417851639766477788360522 dataR19 dataM105 = true := by decide +kernel
theorem s_20_30 : under 2417851640059203144132366 dataR20 dataM105 = true := by decide +kernel
theorem s_21_30 : under 2417851640682164523218418 dataR21 dataM105 = true := by decide +kernel
theorem s_22_30 : under 2417851642424862308288280 dataR22 dataM105 = true := by decide +kernel
theorem s_23_30 : under 2417851652019683940664280 dataR23 dataM105 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
