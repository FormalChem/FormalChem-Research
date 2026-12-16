import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Conversion

namespace ZZCatacondensedUnimod.Decode

set_option maxRecDepth 2000000
set_option maxHeartbeats 300000000

theorem begin_eq : split cleaned ['[','{'] = [[],remainder] := by by_conversion

end ZZCatacondensedUnimod.Decode
