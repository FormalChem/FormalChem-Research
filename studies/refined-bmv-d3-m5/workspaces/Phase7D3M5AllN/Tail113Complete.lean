import Tail113Direct
import TailCompletion
import Tail113E4_15
import Tail113E4_16
import Tail113E4_17
import Tail113E4_18
import Tail113E5_14
import Tail113E5_15
import Tail113E5_16
import Tail113E5_17
import Tail113E6_13
import Tail113E6_14
import Tail113E6_15
import Tail113E6_16
import Tail113E7_12
import Tail113E10_9
import Tail113E11_8
import Tail113E12_7
import Tail113E12_8
import Tail113E13_7
import Tail113E13_8
import Tail113E14_6
import Tail113E14_7
import Tail113E14_8
import Tail113E15_6
import Tail113E15_7
import Tail113E15_8
import Tail113E16_6
import Tail113E16_7
import Tail113E16_8
import Tail113E17_6
import Tail113E17_7
import Tail113E17_8
import Tail113E18_6
import Tail113E18_7
import Tail113E18_8
import Tail113E19_6
import Tail113E19_7
import Tail113E19_8
import Tail113E20_6
import Tail113E20_7
import Tail113E20_8
import Tail113E21_6
import Tail113E21_7
import Tail113E21_8
import Tail113E22_6
import Tail113E22_7
import Tail113E22_8
import Tail113E23_6
import Tail113E23_7
import Tail113E23_8
import Tail113E24_6
import Tail113E24_7
import Tail113E25_6
import Tail113E25_7
import Tail113E26_6
import Tail113E26_7
import Tail113E27_6
import Tail113E27_7
import Tail113E28_6
import Tail113E28_7
import Tail113E29_6
import Tail113E29_7
import Tail113E30_6
import Tail113E30_7
import Tail113E31_6
import Tail113E31_7
import Tail113E32_6
import Tail113E32_7
import Tail113E33_6
import Tail113E33_7
import Tail113E34_6
import Tail113E34_7
import Tail113E35_6
import Tail113E35_7
import Tail113E36_6
import Tail113E36_7
import Tail113E37_6
import Tail113E37_7
import Tail113E38_6
import Tail113E38_7
import Tail113E39_6
import Tail113E39_7
import Tail113E40_6
import Tail113E40_7
import Tail113E41_6
import Tail113E41_7
import Tail113E42_6
import Tail113E42_7
import Tail113E43_6
import Tail113E43_7
import Tail113E44_6
import Tail113E44_7
import Tail113E45_6
import Tail113E45_7
import Tail113E46_6
import Tail113E46_7
import Tail113E47_6
import Tail113E47_7
import Tail113E48_6
import Tail113E48_7
import Tail113E49_6
import Tail113E49_7
import Tail113E50_6
import Tail113E50_7
import Tail113E51_6
import Tail113E51_7
import Tail113E52_6
import Tail113E52_7
import Tail113E53_6
import Tail113E53_7
import Tail113E54_6
import Tail113E54_7
import Tail113E55_6
import Tail113E55_7
import Tail113E56_6
import Tail113E56_7
import Tail113E57_6
import Tail113E57_7
import Tail113E58_6
import Tail113E58_7
import Tail113E59_6
import Tail113E59_7
import Tail113E60_6
import Tail113E60_7
import Tail113E61_6
import Tail113E61_7
import Tail113E62_6
import Tail113E62_7
import Tail113E63_6
import Tail113E63_7
import Tail113E64_6
import Tail113E64_7
import Tail113E65_6
import Tail113E65_7
import Tail113E66_6
import Tail113E66_7
import Tail113E67_6
import Tail113E67_7
import Tail113E68_6
import Tail113E68_7
import Tail113E69_6
import Tail113E69_7
import Tail113E70_6
import Tail113E70_7
import Tail113E71_6
import Tail113E71_7
import Tail113E72_6
import Tail113E72_7
import Tail113E73_6
import Tail113E73_7
import Tail113E74_6
import Tail113E74_7
import Tail113E75_6
import Tail113E75_7
import Tail113E76_6
import Tail113E76_7
import Tail113E77_6
import Tail113E77_7
import Tail113E78_6
import Tail113E78_7
import Tail113E79_6
import Tail113E79_7
import Tail113E80_6
import Tail113E80_7
import Tail113E81_6
import Tail113E81_7
import Tail113E82_6
import Tail113E82_7

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem done4 : Range (Done .c102 .r113 fmt recd lines exceptY) 4 5 :=
  finishRow [15, 16, 17, 18] (by decide +kernel)
    (consDone ⟨spec4_15,proof4_15⟩ <|
    (consDone ⟨spec4_16,proof4_16⟩ <|
    (consDone ⟨spec4_17,proof4_17⟩ <|
    (consDone ⟨spec4_18,proof4_18⟩ <|
    nilDone))))

private theorem done5 : Range (Done .c102 .r113 fmt recd lines exceptY) 5 6 :=
  finishRow [14, 15, 16, 17] (by decide +kernel)
    (consDone ⟨spec5_14,proof5_14⟩ <|
    (consDone ⟨spec5_15,proof5_15⟩ <|
    (consDone ⟨spec5_16,proof5_16⟩ <|
    (consDone ⟨spec5_17,proof5_17⟩ <|
    nilDone))))

private theorem done6 : Range (Done .c102 .r113 fmt recd lines exceptY) 6 7 :=
  finishRow [13, 14, 15, 16] (by decide +kernel)
    (consDone ⟨spec6_13,proof6_13⟩ <|
    (consDone ⟨spec6_14,proof6_14⟩ <|
    (consDone ⟨spec6_15,proof6_15⟩ <|
    (consDone ⟨spec6_16,proof6_16⟩ <|
    nilDone))))

private theorem done7 : Range (Done .c102 .r113 fmt recd lines exceptY) 7 8 :=
  finishRow [12] (by decide +kernel)
    (consDone ⟨spec7_12,proof7_12⟩ <|
    nilDone)

private theorem done8 : Range (Done .c102 .r113 fmt recd lines exceptY) 8 9 :=
  finishRow [] (by decide +kernel)
    nilDone

private theorem done9 : Range (Done .c102 .r113 fmt recd lines exceptY) 9 10 :=
  finishRow [] (by decide +kernel)
    nilDone

private theorem done10 : Range (Done .c102 .r113 fmt recd lines exceptY) 10 11 :=
  finishRow [9] (by decide +kernel)
    (consDone ⟨spec10_9,proof10_9⟩ <|
    nilDone)

private theorem done11 : Range (Done .c102 .r113 fmt recd lines exceptY) 11 12 :=
  finishRow [8] (by decide +kernel)
    (consDone ⟨spec11_8,proof11_8⟩ <|
    nilDone)

private theorem done12 : Range (Done .c102 .r113 fmt recd lines exceptY) 12 13 :=
  finishRow [7, 8] (by decide +kernel)
    (consDone ⟨spec12_7,proof12_7⟩ <|
    (consDone ⟨spec12_8,proof12_8⟩ <|
    nilDone))

private theorem done13 : Range (Done .c102 .r113 fmt recd lines exceptY) 13 14 :=
  finishRow [7, 8] (by decide +kernel)
    (consDone ⟨spec13_7,proof13_7⟩ <|
    (consDone ⟨spec13_8,proof13_8⟩ <|
    nilDone))

private theorem done14 : Range (Done .c102 .r113 fmt recd lines exceptY) 14 15 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec14_6,proof14_6⟩ <|
    (consDone ⟨spec14_7,proof14_7⟩ <|
    (consDone ⟨spec14_8,proof14_8⟩ <|
    nilDone)))

private theorem done15 : Range (Done .c102 .r113 fmt recd lines exceptY) 15 16 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec15_6,proof15_6⟩ <|
    (consDone ⟨spec15_7,proof15_7⟩ <|
    (consDone ⟨spec15_8,proof15_8⟩ <|
    nilDone)))

private theorem done16 : Range (Done .c102 .r113 fmt recd lines exceptY) 16 17 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec16_6,proof16_6⟩ <|
    (consDone ⟨spec16_7,proof16_7⟩ <|
    (consDone ⟨spec16_8,proof16_8⟩ <|
    nilDone)))

private theorem done17 : Range (Done .c102 .r113 fmt recd lines exceptY) 17 18 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec17_6,proof17_6⟩ <|
    (consDone ⟨spec17_7,proof17_7⟩ <|
    (consDone ⟨spec17_8,proof17_8⟩ <|
    nilDone)))

private theorem done18 : Range (Done .c102 .r113 fmt recd lines exceptY) 18 19 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec18_6,proof18_6⟩ <|
    (consDone ⟨spec18_7,proof18_7⟩ <|
    (consDone ⟨spec18_8,proof18_8⟩ <|
    nilDone)))

private theorem done19 : Range (Done .c102 .r113 fmt recd lines exceptY) 19 20 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec19_6,proof19_6⟩ <|
    (consDone ⟨spec19_7,proof19_7⟩ <|
    (consDone ⟨spec19_8,proof19_8⟩ <|
    nilDone)))

private theorem done20 : Range (Done .c102 .r113 fmt recd lines exceptY) 20 21 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec20_6,proof20_6⟩ <|
    (consDone ⟨spec20_7,proof20_7⟩ <|
    (consDone ⟨spec20_8,proof20_8⟩ <|
    nilDone)))

private theorem done21 : Range (Done .c102 .r113 fmt recd lines exceptY) 21 22 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec21_6,proof21_6⟩ <|
    (consDone ⟨spec21_7,proof21_7⟩ <|
    (consDone ⟨spec21_8,proof21_8⟩ <|
    nilDone)))

private theorem done22 : Range (Done .c102 .r113 fmt recd lines exceptY) 22 23 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec22_6,proof22_6⟩ <|
    (consDone ⟨spec22_7,proof22_7⟩ <|
    (consDone ⟨spec22_8,proof22_8⟩ <|
    nilDone)))

private theorem done23 : Range (Done .c102 .r113 fmt recd lines exceptY) 23 24 :=
  finishRow [6, 7, 8] (by decide +kernel)
    (consDone ⟨spec23_6,proof23_6⟩ <|
    (consDone ⟨spec23_7,proof23_7⟩ <|
    (consDone ⟨spec23_8,proof23_8⟩ <|
    nilDone)))

private theorem done24 : Range (Done .c102 .r113 fmt recd lines exceptY) 24 25 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec24_6,proof24_6⟩ <|
    (consDone ⟨spec24_7,proof24_7⟩ <|
    nilDone))

private theorem done25 : Range (Done .c102 .r113 fmt recd lines exceptY) 25 26 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec25_6,proof25_6⟩ <|
    (consDone ⟨spec25_7,proof25_7⟩ <|
    nilDone))

private theorem done26 : Range (Done .c102 .r113 fmt recd lines exceptY) 26 27 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec26_6,proof26_6⟩ <|
    (consDone ⟨spec26_7,proof26_7⟩ <|
    nilDone))

private theorem done27 : Range (Done .c102 .r113 fmt recd lines exceptY) 27 28 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec27_6,proof27_6⟩ <|
    (consDone ⟨spec27_7,proof27_7⟩ <|
    nilDone))

private theorem done28 : Range (Done .c102 .r113 fmt recd lines exceptY) 28 29 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec28_6,proof28_6⟩ <|
    (consDone ⟨spec28_7,proof28_7⟩ <|
    nilDone))

private theorem done29 : Range (Done .c102 .r113 fmt recd lines exceptY) 29 30 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec29_6,proof29_6⟩ <|
    (consDone ⟨spec29_7,proof29_7⟩ <|
    nilDone))

private theorem done30 : Range (Done .c102 .r113 fmt recd lines exceptY) 30 31 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec30_6,proof30_6⟩ <|
    (consDone ⟨spec30_7,proof30_7⟩ <|
    nilDone))

private theorem done31 : Range (Done .c102 .r113 fmt recd lines exceptY) 31 32 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec31_6,proof31_6⟩ <|
    (consDone ⟨spec31_7,proof31_7⟩ <|
    nilDone))

private theorem done32 : Range (Done .c102 .r113 fmt recd lines exceptY) 32 33 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec32_6,proof32_6⟩ <|
    (consDone ⟨spec32_7,proof32_7⟩ <|
    nilDone))

private theorem done33 : Range (Done .c102 .r113 fmt recd lines exceptY) 33 34 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec33_6,proof33_6⟩ <|
    (consDone ⟨spec33_7,proof33_7⟩ <|
    nilDone))

private theorem done34 : Range (Done .c102 .r113 fmt recd lines exceptY) 34 35 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec34_6,proof34_6⟩ <|
    (consDone ⟨spec34_7,proof34_7⟩ <|
    nilDone))

private theorem done35 : Range (Done .c102 .r113 fmt recd lines exceptY) 35 36 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec35_6,proof35_6⟩ <|
    (consDone ⟨spec35_7,proof35_7⟩ <|
    nilDone))

private theorem done36 : Range (Done .c102 .r113 fmt recd lines exceptY) 36 37 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec36_6,proof36_6⟩ <|
    (consDone ⟨spec36_7,proof36_7⟩ <|
    nilDone))

private theorem done37 : Range (Done .c102 .r113 fmt recd lines exceptY) 37 38 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec37_6,proof37_6⟩ <|
    (consDone ⟨spec37_7,proof37_7⟩ <|
    nilDone))

private theorem done38 : Range (Done .c102 .r113 fmt recd lines exceptY) 38 39 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec38_6,proof38_6⟩ <|
    (consDone ⟨spec38_7,proof38_7⟩ <|
    nilDone))

private theorem done39 : Range (Done .c102 .r113 fmt recd lines exceptY) 39 40 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec39_6,proof39_6⟩ <|
    (consDone ⟨spec39_7,proof39_7⟩ <|
    nilDone))

private theorem done40 : Range (Done .c102 .r113 fmt recd lines exceptY) 40 41 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec40_6,proof40_6⟩ <|
    (consDone ⟨spec40_7,proof40_7⟩ <|
    nilDone))

private theorem done41 : Range (Done .c102 .r113 fmt recd lines exceptY) 41 42 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec41_6,proof41_6⟩ <|
    (consDone ⟨spec41_7,proof41_7⟩ <|
    nilDone))

private theorem done42 : Range (Done .c102 .r113 fmt recd lines exceptY) 42 43 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec42_6,proof42_6⟩ <|
    (consDone ⟨spec42_7,proof42_7⟩ <|
    nilDone))

private theorem done43 : Range (Done .c102 .r113 fmt recd lines exceptY) 43 44 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec43_6,proof43_6⟩ <|
    (consDone ⟨spec43_7,proof43_7⟩ <|
    nilDone))

private theorem done44 : Range (Done .c102 .r113 fmt recd lines exceptY) 44 45 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec44_6,proof44_6⟩ <|
    (consDone ⟨spec44_7,proof44_7⟩ <|
    nilDone))

private theorem done45 : Range (Done .c102 .r113 fmt recd lines exceptY) 45 46 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec45_6,proof45_6⟩ <|
    (consDone ⟨spec45_7,proof45_7⟩ <|
    nilDone))

private theorem done46 : Range (Done .c102 .r113 fmt recd lines exceptY) 46 47 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec46_6,proof46_6⟩ <|
    (consDone ⟨spec46_7,proof46_7⟩ <|
    nilDone))

private theorem done47 : Range (Done .c102 .r113 fmt recd lines exceptY) 47 48 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec47_6,proof47_6⟩ <|
    (consDone ⟨spec47_7,proof47_7⟩ <|
    nilDone))

private theorem done48 : Range (Done .c102 .r113 fmt recd lines exceptY) 48 49 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec48_6,proof48_6⟩ <|
    (consDone ⟨spec48_7,proof48_7⟩ <|
    nilDone))

private theorem done49 : Range (Done .c102 .r113 fmt recd lines exceptY) 49 50 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec49_6,proof49_6⟩ <|
    (consDone ⟨spec49_7,proof49_7⟩ <|
    nilDone))

private theorem done50 : Range (Done .c102 .r113 fmt recd lines exceptY) 50 51 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec50_6,proof50_6⟩ <|
    (consDone ⟨spec50_7,proof50_7⟩ <|
    nilDone))

private theorem done51 : Range (Done .c102 .r113 fmt recd lines exceptY) 51 52 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec51_6,proof51_6⟩ <|
    (consDone ⟨spec51_7,proof51_7⟩ <|
    nilDone))

private theorem done52 : Range (Done .c102 .r113 fmt recd lines exceptY) 52 53 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec52_6,proof52_6⟩ <|
    (consDone ⟨spec52_7,proof52_7⟩ <|
    nilDone))

private theorem done53 : Range (Done .c102 .r113 fmt recd lines exceptY) 53 54 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec53_6,proof53_6⟩ <|
    (consDone ⟨spec53_7,proof53_7⟩ <|
    nilDone))

private theorem done54 : Range (Done .c102 .r113 fmt recd lines exceptY) 54 55 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec54_6,proof54_6⟩ <|
    (consDone ⟨spec54_7,proof54_7⟩ <|
    nilDone))

private theorem done55 : Range (Done .c102 .r113 fmt recd lines exceptY) 55 56 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec55_6,proof55_6⟩ <|
    (consDone ⟨spec55_7,proof55_7⟩ <|
    nilDone))

private theorem done56 : Range (Done .c102 .r113 fmt recd lines exceptY) 56 57 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec56_6,proof56_6⟩ <|
    (consDone ⟨spec56_7,proof56_7⟩ <|
    nilDone))

private theorem done57 : Range (Done .c102 .r113 fmt recd lines exceptY) 57 58 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec57_6,proof57_6⟩ <|
    (consDone ⟨spec57_7,proof57_7⟩ <|
    nilDone))

private theorem done58 : Range (Done .c102 .r113 fmt recd lines exceptY) 58 59 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec58_6,proof58_6⟩ <|
    (consDone ⟨spec58_7,proof58_7⟩ <|
    nilDone))

private theorem done59 : Range (Done .c102 .r113 fmt recd lines exceptY) 59 60 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec59_6,proof59_6⟩ <|
    (consDone ⟨spec59_7,proof59_7⟩ <|
    nilDone))

private theorem done60 : Range (Done .c102 .r113 fmt recd lines exceptY) 60 61 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec60_6,proof60_6⟩ <|
    (consDone ⟨spec60_7,proof60_7⟩ <|
    nilDone))

private theorem done61 : Range (Done .c102 .r113 fmt recd lines exceptY) 61 62 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec61_6,proof61_6⟩ <|
    (consDone ⟨spec61_7,proof61_7⟩ <|
    nilDone))

private theorem done62 : Range (Done .c102 .r113 fmt recd lines exceptY) 62 63 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec62_6,proof62_6⟩ <|
    (consDone ⟨spec62_7,proof62_7⟩ <|
    nilDone))

private theorem done63 : Range (Done .c102 .r113 fmt recd lines exceptY) 63 64 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec63_6,proof63_6⟩ <|
    (consDone ⟨spec63_7,proof63_7⟩ <|
    nilDone))

private theorem done64 : Range (Done .c102 .r113 fmt recd lines exceptY) 64 65 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec64_6,proof64_6⟩ <|
    (consDone ⟨spec64_7,proof64_7⟩ <|
    nilDone))

private theorem done65 : Range (Done .c102 .r113 fmt recd lines exceptY) 65 66 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec65_6,proof65_6⟩ <|
    (consDone ⟨spec65_7,proof65_7⟩ <|
    nilDone))

private theorem done66 : Range (Done .c102 .r113 fmt recd lines exceptY) 66 67 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec66_6,proof66_6⟩ <|
    (consDone ⟨spec66_7,proof66_7⟩ <|
    nilDone))

private theorem done67 : Range (Done .c102 .r113 fmt recd lines exceptY) 67 68 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec67_6,proof67_6⟩ <|
    (consDone ⟨spec67_7,proof67_7⟩ <|
    nilDone))

private theorem done68 : Range (Done .c102 .r113 fmt recd lines exceptY) 68 69 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec68_6,proof68_6⟩ <|
    (consDone ⟨spec68_7,proof68_7⟩ <|
    nilDone))

private theorem done69 : Range (Done .c102 .r113 fmt recd lines exceptY) 69 70 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec69_6,proof69_6⟩ <|
    (consDone ⟨spec69_7,proof69_7⟩ <|
    nilDone))

private theorem done70 : Range (Done .c102 .r113 fmt recd lines exceptY) 70 71 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec70_6,proof70_6⟩ <|
    (consDone ⟨spec70_7,proof70_7⟩ <|
    nilDone))

private theorem done71 : Range (Done .c102 .r113 fmt recd lines exceptY) 71 72 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec71_6,proof71_6⟩ <|
    (consDone ⟨spec71_7,proof71_7⟩ <|
    nilDone))

private theorem done72 : Range (Done .c102 .r113 fmt recd lines exceptY) 72 73 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec72_6,proof72_6⟩ <|
    (consDone ⟨spec72_7,proof72_7⟩ <|
    nilDone))

private theorem done73 : Range (Done .c102 .r113 fmt recd lines exceptY) 73 74 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec73_6,proof73_6⟩ <|
    (consDone ⟨spec73_7,proof73_7⟩ <|
    nilDone))

private theorem done74 : Range (Done .c102 .r113 fmt recd lines exceptY) 74 75 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec74_6,proof74_6⟩ <|
    (consDone ⟨spec74_7,proof74_7⟩ <|
    nilDone))

private theorem done75 : Range (Done .c102 .r113 fmt recd lines exceptY) 75 76 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec75_6,proof75_6⟩ <|
    (consDone ⟨spec75_7,proof75_7⟩ <|
    nilDone))

private theorem done76 : Range (Done .c102 .r113 fmt recd lines exceptY) 76 77 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec76_6,proof76_6⟩ <|
    (consDone ⟨spec76_7,proof76_7⟩ <|
    nilDone))

private theorem done77 : Range (Done .c102 .r113 fmt recd lines exceptY) 77 78 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec77_6,proof77_6⟩ <|
    (consDone ⟨spec77_7,proof77_7⟩ <|
    nilDone))

private theorem done78 : Range (Done .c102 .r113 fmt recd lines exceptY) 78 79 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec78_6,proof78_6⟩ <|
    (consDone ⟨spec78_7,proof78_7⟩ <|
    nilDone))

private theorem done79 : Range (Done .c102 .r113 fmt recd lines exceptY) 79 80 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec79_6,proof79_6⟩ <|
    (consDone ⟨spec79_7,proof79_7⟩ <|
    nilDone))

private theorem done80 : Range (Done .c102 .r113 fmt recd lines exceptY) 80 81 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec80_6,proof80_6⟩ <|
    (consDone ⟨spec80_7,proof80_7⟩ <|
    nilDone))

private theorem done81 : Range (Done .c102 .r113 fmt recd lines exceptY) 81 82 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec81_6,proof81_6⟩ <|
    (consDone ⟨spec81_7,proof81_7⟩ <|
    nilDone))

private theorem done82 : Range (Done .c102 .r113 fmt recd lines exceptY) 82 83 :=
  finishRow [6, 7] (by decide +kernel)
    (consDone ⟨spec82_6,proof82_6⟩ <|
    (consDone ⟨spec82_7,proof82_7⟩ <|
    nilDone))

theorem complete : Closed .c102 .r113 := by
  have hw := size_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact close_chart rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join (Range.join done4 done5) (Range.join done6 done7)) (Range.join (Range.join done8 done9) (Range.join done10 (Range.join done11 done12)))) (Range.join (Range.join (Range.join done13 done14) (Range.join done15 (Range.join done16 done17))) (Range.join (Range.join done18 done19) (Range.join done20 (Range.join done21 done22))))) (Range.join (Range.join (Range.join (Range.join done23 done24) (Range.join done25 (Range.join done26 done27))) (Range.join (Range.join done28 done29) (Range.join done30 (Range.join done31 done32)))) (Range.join (Range.join (Range.join done33 done34) (Range.join done35 (Range.join done36 done37))) (Range.join (Range.join done38 done39) (Range.join done40 (Range.join done41 done42)))))) (Range.join (Range.join (Range.join (Range.join (Range.join done43 done44) (Range.join done45 (Range.join done46 done47))) (Range.join (Range.join done48 done49) (Range.join done50 (Range.join done51 done52)))) (Range.join (Range.join (Range.join done53 done54) (Range.join done55 (Range.join done56 done57))) (Range.join (Range.join done58 done59) (Range.join done60 (Range.join done61 done62))))) (Range.join (Range.join (Range.join (Range.join done63 done64) (Range.join done65 (Range.join done66 done67))) (Range.join (Range.join done68 done69) (Range.join done70 (Range.join done71 done72)))) (Range.join (Range.join (Range.join done73 done74) (Range.join done75 (Range.join done76 done77))) (Range.join (Range.join done78 done79) (Range.join done80 (Range.join done81 done82)))))))
    residual_nonneg

#print axioms complete

end RefinedBMV.Phase7H.Newton.Sweep.R113
