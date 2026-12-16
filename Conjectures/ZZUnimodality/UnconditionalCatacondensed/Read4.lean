import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Conversion

namespace ZZCatacondensedUnimod.Decode

set_option maxRecDepth 2000000
set_option maxHeartbeats 300000000

theorem pieces_eq : split interior ['}',',','{'] =
    [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,piece16,piece17] := by by_conversion

end ZZCatacondensedUnimod.Decode
