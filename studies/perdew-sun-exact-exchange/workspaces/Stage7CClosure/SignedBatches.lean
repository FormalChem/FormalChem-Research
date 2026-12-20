import Stage7CClosure.SignedBatch000
import Stage7CClosure.SignedBatch001
import Stage7CClosure.SignedBatch002
import Stage7CClosure.SignedBatch003
import Stage7CClosure.SignedBatch004
import Stage7CClosure.SignedBatch005
import Stage7CClosure.SignedBatch006
import Stage7CClosure.SignedBatch007
import Stage7CClosure.SignedBatch008
import Stage7CClosure.SignedBatch009
import Stage7CClosure.SignedBatch010
import Stage7CClosure.SignedBatch011
import Stage7CClosure.SignedBatch012
import Stage7CClosure.SignedBatch013
import Stage7CClosure.SignedBatch014
import Stage7CClosure.SignedBatch015
import Stage7CClosure.SignedBatch016
import Stage7CClosure.SignedBatch017
import Stage7CClosure.SignedBatch018
import Stage7CClosure.SignedBatch019
import Stage7CClosure.SignedBatch020
import Stage7CClosure.SignedBatch021
import Stage7CClosure.SignedBatch022
import Stage7CClosure.SignedBatch023
import Stage7CClosure.SignedBatch024
import Stage7CClosure.SignedBatch025
import Stage7CClosure.SignedBatch026
import Stage7CClosure.SignedBatch027
import Stage7CClosure.SignedBatch028
import Stage7CClosure.SignedBatch029
import Stage7CClosure.SignedBatch030
import Stage7CClosure.SignedBatch031
import Stage7CClosure.SignedBatch032
import Stage7CClosure.SignedBatch033
import Stage7CClosure.SignedBatch034
import Stage7CClosure.SignedBatch035
import Stage7CClosure.SignedBatch036
import Stage7CClosure.SignedBatch037
import Stage7CClosure.SignedBatch038
import Stage7CClosure.SignedBatch039
import Stage7CClosure.SignedBatch040
import Stage7CClosure.SignedBatch041
import Stage7CClosure.SignedBatch042
import Stage7CClosure.SignedBatch043
import Stage7CClosure.SignedBatch044
import Stage7CClosure.SignedBatch045
import Stage7CClosure.SignedBatch046
import Stage7CClosure.SignedBatch047
import Stage7CClosure.SignedBatch048
import Stage7CClosure.SignedBatch049
import Stage7CClosure.SignedBatch050
import Stage7CClosure.SignedBatch051
import Stage7CClosure.SignedBatch052
import Stage7CClosure.SignedBatch053
import Stage7CClosure.SignedBatch054
import Stage7CClosure.SignedBatch055
import Stage7CClosure.SignedBatch056
import Stage7CClosure.SignedBatch057
import Stage7CClosure.SignedBatch058
import Stage7CClosure.SignedBatch059
import Stage7CClosure.SignedBatch060
import Stage7CClosure.SignedBatch061
import Stage7CClosure.SignedBatch062
import Stage7CClosure.SignedBatch063
import Stage7CClosure.SignedBatch064
import Stage7CClosure.SignedBatch065
import Stage7CClosure.SignedBatch066
import Stage7CClosure.SignedBatch067
import Stage7CClosure.SignedBatch068
import Stage7CClosure.SignedBatch069
import Stage7CClosure.SignedBatch070
import Stage7CClosure.SignedBatch071
import Stage7CClosure.SignedBatch072
import Stage7CClosure.SignedBatch073
import Stage7CClosure.SignedBatch074
import Stage7CClosure.SignedBatch075
import Stage7CClosure.SignedBatch076
import Stage7CClosure.SignedBatch077
import Stage7CClosure.SignedBatch078
import Stage7CClosure.SignedBatch079
import Stage7CClosure.SignedBatch080
import Stage7CClosure.SignedBatch081
import Stage7CClosure.SignedBatch082
import Stage7CClosure.SignedBatch083
import Stage7CClosure.SignedBatch084
import Stage7CClosure.SignedBatch085
import Stage7CClosure.SignedBatch086
import Stage7CClosure.SignedBatch087
import Stage7CClosure.SignedBatch088
import Stage7CClosure.SignedBatch089
import Stage7CClosure.SignedBatch090
import Stage7CClosure.SignedBatch091
import Stage7CClosure.SignedBatch092
import Stage7CClosure.SignedBatch093
import Stage7CClosure.SignedBatch094
import Stage7CClosure.SignedBatch095
import Stage7CClosure.SignedBatch096
import Stage7CClosure.SignedBatch097
import Stage7CClosure.SignedBatch098
import Stage7CClosure.SignedBatch099
import Stage7CClosure.SignedBatch100
import Stage7CClosure.SignedBatch101
import Stage7CClosure.SignedBatch102
import Stage7CClosure.SignedBatch103
import Stage7CClosure.SignedBatch104
import Stage7CClosure.SignedBatch105
import Stage7CClosure.SignedBatch106
import Stage7CClosure.SignedBatch107
import Stage7CClosure.SignedBatch108
import Stage7CClosure.SignedBatch109
import Stage7CClosure.SignedBatch110
import Stage7CClosure.SignedBatch111
import Stage7CClosure.SignedBatch112
import Stage7CClosure.SignedBatch113
import Stage7CClosure.SignedBatch114
import Stage7CClosure.SignedBatch115
import Stage7CClosure.SignedBatch116
import Stage7CClosure.SignedBatch117
import Stage7CClosure.SignedBatch118
import Stage7CClosure.SignedBatch119
import Stage7CClosure.SignedBatch120
import Stage7CClosure.SignedBatch121
import Stage7CClosure.SignedBatch122
import Stage7CClosure.SignedBatch123
import Stage7CClosure.SignedBatch124
import Stage7CClosure.SignedBatch125
import Stage7CClosure.SignedBatch126
import Stage7CClosure.SignedBatch127
import Stage7CClosure.SignedBatch128
import Stage7CClosure.SignedBatch129
import Stage7CClosure.SignedBatch130
import Stage7CClosure.SignedBatch131
import Stage7CClosure.SignedBatch132
import Stage7CClosure.SignedBridge

namespace Stage7C.Signed
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def plans : List RowPlan := [
  signed000,
  signed001,
  signed002,
  signed003,
  signed004,
  signed005,
  signed006,
  signed007,
  signed008,
  signed009,
  signed010,
  signed011,
  signed012,
  signed013,
  signed014,
  signed015,
  signed016,
  signed017,
  signed018,
  signed019,
  signed020,
  signed021,
  signed022,
  signed023,
  signed024,
  signed025,
  signed026,
  signed027,
  signed028,
  signed029,
  signed030,
  signed031,
  signed032,
  signed033,
  signed034,
  signed035,
  signed036,
  signed037,
  signed038,
  signed039,
  signed040,
  signed041,
  signed042,
  signed043,
  signed044,
  signed045,
  signed046,
  signed047,
  signed048,
  signed049,
  signed050,
  signed051,
  signed052,
  signed053,
  signed054,
  signed055,
  signed056,
  signed057,
  signed058,
  signed059,
  signed060,
  signed061,
  signed062,
  signed063,
  signed064,
  signed065,
  signed066,
  signed067,
  signed068,
  signed069,
  signed070,
  signed071,
  signed072,
  signed073,
  signed074,
  signed075,
  signed076,
  signed077,
  signed078,
  signed079,
  signed080,
  signed081,
  signed082,
  signed083,
  signed084,
  signed085,
  signed086,
  signed087,
  signed088,
  signed089,
  signed090,
  signed091,
  signed092,
  signed093,
  signed094,
  signed095,
  signed096,
  signed097,
  signed098,
  signed099,
  signed100,
  signed101,
  signed102,
  signed103,
  signed104,
  signed105,
  signed106,
  signed107,
  signed108,
  signed109,
  signed110,
  signed111,
  signed112,
  signed113,
  signed114,
  signed115,
  signed116,
  signed117,
  signed118,
  signed119,
  signed120,
  signed121,
  signed122,
  signed123,
  signed124,
  signed125,
  signed126,
  signed127,
  signed128,
  signed129,
  signed130,
  signed131,
  signed132]

theorem plans_eq : plans.map Prod.fst = Dyad.refinedRows := by rfl

theorem checked : plans.all verified = true :=
  cons signed000_ok (
  cons signed001_ok (
  cons signed002_ok (
  cons signed003_ok (
  cons signed004_ok (
  cons signed005_ok (
  cons signed006_ok (
  cons signed007_ok (
  cons signed008_ok (
  cons signed009_ok (
  cons signed010_ok (
  cons signed011_ok (
  cons signed012_ok (
  cons signed013_ok (
  cons signed014_ok (
  cons signed015_ok (
  cons signed016_ok (
  cons signed017_ok (
  cons signed018_ok (
  cons signed019_ok (
  cons signed020_ok (
  cons signed021_ok (
  cons signed022_ok (
  cons signed023_ok (
  cons signed024_ok (
  cons signed025_ok (
  cons signed026_ok (
  cons signed027_ok (
  cons signed028_ok (
  cons signed029_ok (
  cons signed030_ok (
  cons signed031_ok (
  cons signed032_ok (
  cons signed033_ok (
  cons signed034_ok (
  cons signed035_ok (
  cons signed036_ok (
  cons signed037_ok (
  cons signed038_ok (
  cons signed039_ok (
  cons signed040_ok (
  cons signed041_ok (
  cons signed042_ok (
  cons signed043_ok (
  cons signed044_ok (
  cons signed045_ok (
  cons signed046_ok (
  cons signed047_ok (
  cons signed048_ok (
  cons signed049_ok (
  cons signed050_ok (
  cons signed051_ok (
  cons signed052_ok (
  cons signed053_ok (
  cons signed054_ok (
  cons signed055_ok (
  cons signed056_ok (
  cons signed057_ok (
  cons signed058_ok (
  cons signed059_ok (
  cons signed060_ok (
  cons signed061_ok (
  cons signed062_ok (
  cons signed063_ok (
  cons signed064_ok (
  cons signed065_ok (
  cons signed066_ok (
  cons signed067_ok (
  cons signed068_ok (
  cons signed069_ok (
  cons signed070_ok (
  cons signed071_ok (
  cons signed072_ok (
  cons signed073_ok (
  cons signed074_ok (
  cons signed075_ok (
  cons signed076_ok (
  cons signed077_ok (
  cons signed078_ok (
  cons signed079_ok (
  cons signed080_ok (
  cons signed081_ok (
  cons signed082_ok (
  cons signed083_ok (
  cons signed084_ok (
  cons signed085_ok (
  cons signed086_ok (
  cons signed087_ok (
  cons signed088_ok (
  cons signed089_ok (
  cons signed090_ok (
  cons signed091_ok (
  cons signed092_ok (
  cons signed093_ok (
  cons signed094_ok (
  cons signed095_ok (
  cons signed096_ok (
  cons signed097_ok (
  cons signed098_ok (
  cons signed099_ok (
  cons signed100_ok (
  cons signed101_ok (
  cons signed102_ok (
  cons signed103_ok (
  cons signed104_ok (
  cons signed105_ok (
  cons signed106_ok (
  cons signed107_ok (
  cons signed108_ok (
  cons signed109_ok (
  cons signed110_ok (
  cons signed111_ok (
  cons signed112_ok (
  cons signed113_ok (
  cons signed114_ok (
  cons signed115_ok (
  cons signed116_ok (
  cons signed117_ok (
  cons signed118_ok (
  cons signed119_ok (
  cons signed120_ok (
  cons signed121_ok (
  cons signed122_ok (
  cons signed123_ok (
  cons signed124_ok (
  cons signed125_ok (
  cons signed126_ok (
  cons signed127_ok (
  cons signed128_ok (
  cons signed129_ok (
  cons signed130_ok (
  cons signed131_ok (
  cons signed132_ok (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Stage7C.Signed
