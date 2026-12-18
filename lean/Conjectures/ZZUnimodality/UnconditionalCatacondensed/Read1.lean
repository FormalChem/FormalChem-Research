import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Conversion

namespace ZZCatacondensedUnimod.Decode

set_option maxRecDepth 2000000
set_option maxHeartbeats 300000000

theorem filter_eq : original.filter (!·.isWhitespace) = cleaned := by by_conversion

end ZZCatacondensedUnimod.Decode
