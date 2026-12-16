import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Conversion

namespace ZZCatacondensedUnimod.Decode

set_option maxRecDepth 2000000
set_option maxHeartbeats 300000000

theorem original_eq : enclosureData = String.ofList original := by by_conversion

end ZZCatacondensedUnimod.Decode
