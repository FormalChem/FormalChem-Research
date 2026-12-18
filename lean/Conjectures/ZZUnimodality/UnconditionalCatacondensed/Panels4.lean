import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Conversion

namespace ZZCatacondensedUnimod.Decode

set_option maxRecDepth 2000000
set_option maxHeartbeats 300000000

theorem panel4_eq : slab piece4 = some panel4 := by by_conversion

theorem panel10_eq : slab piece10 = some panel10 := by by_conversion

theorem panel16_eq : slab piece16 = some panel16 := by by_conversion

end ZZCatacondensedUnimod.Decode
