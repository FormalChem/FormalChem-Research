import BoxLeading18Physical
import BoxLeading18Jets0
import BoxLeading18Jets1
import BoxLeading18Jets10
import BoxLeading18Jets11
import BoxLeading18Jets12
import BoxLeading18Jets13
import BoxLeading18Jets14
import BoxLeading18Jets15
import BoxLeading18Jets16
import BoxLeading18Jets17
import BoxLeading18Jets18
import BoxLeading18Jets19
import BoxLeading18Jets2
import BoxLeading18Jets20
import BoxLeading18Jets21
import BoxLeading18Jets3
import BoxLeading18Jets4
import BoxLeading18Jets5
import BoxLeading18Jets6
import BoxLeading18Jets7
import BoxLeading18Jets8
import BoxLeading18Jets9

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

theorem box_leading18_nonneg {count : ℕ} (term : Fin count → Term)
    (hrep : ∀ e (he : InRange 22 e), ∀ β q, 0 < β → 0 < q →
      (5184 : ℝ)*uniformInteriorSquare e he.1 β q = ∑ i, (term i).value e β q)
    (l : ℕ) (hlo : 13≤l) (hhi : l≤98) (e : ℝ) (he : InRange 22 e) :
    0 ≤ coeff univ term 20 4 18 l e := by
  interval_cases l
  · exact box_leading18_payload term hrep 13 (by decide +kernel) _ _ boxLeading18Jet13_block boxLeading18Jet13_digits boxLeading18Jet13_sign e he
  · exact box_leading18_payload term hrep 14 (by decide +kernel) _ _ boxLeading18Jet14_block boxLeading18Jet14_digits boxLeading18Jet14_sign e he
  · exact box_leading18_payload term hrep 15 (by decide +kernel) _ _ boxLeading18Jet15_block boxLeading18Jet15_digits boxLeading18Jet15_sign e he
  · exact box_leading18_payload term hrep 16 (by decide +kernel) _ _ boxLeading18Jet16_block boxLeading18Jet16_digits boxLeading18Jet16_sign e he
  · exact box_leading18_payload term hrep 17 (by decide +kernel) _ _ boxLeading18Jet17_block boxLeading18Jet17_digits boxLeading18Jet17_sign e he
  · exact box_leading18_payload term hrep 18 (by decide +kernel) _ _ boxLeading18Jet18_block boxLeading18Jet18_digits boxLeading18Jet18_sign e he
  · exact box_leading18_payload term hrep 19 (by decide +kernel) _ _ boxLeading18Jet19_block boxLeading18Jet19_digits boxLeading18Jet19_sign e he
  · exact box_leading18_payload term hrep 20 (by decide +kernel) _ _ boxLeading18Jet20_block boxLeading18Jet20_digits boxLeading18Jet20_sign e he
  · exact box_leading18_payload term hrep 21 (by decide +kernel) _ _ boxLeading18Jet21_block boxLeading18Jet21_digits boxLeading18Jet21_sign e he
  · exact box_leading18_payload term hrep 22 (by decide +kernel) _ _ boxLeading18Jet22_block boxLeading18Jet22_digits boxLeading18Jet22_sign e he
  · exact box_leading18_payload term hrep 23 (by decide +kernel) _ _ boxLeading18Jet23_block boxLeading18Jet23_digits boxLeading18Jet23_sign e he
  · exact box_leading18_payload term hrep 24 (by decide +kernel) _ _ boxLeading18Jet24_block boxLeading18Jet24_digits boxLeading18Jet24_sign e he
  · exact box_leading18_payload term hrep 25 (by decide +kernel) _ _ boxLeading18Jet25_block boxLeading18Jet25_digits boxLeading18Jet25_sign e he
  · exact box_leading18_payload term hrep 26 (by decide +kernel) _ _ boxLeading18Jet26_block boxLeading18Jet26_digits boxLeading18Jet26_sign e he
  · exact box_leading18_payload term hrep 27 (by decide +kernel) _ _ boxLeading18Jet27_block boxLeading18Jet27_digits boxLeading18Jet27_sign e he
  · exact box_leading18_payload term hrep 28 (by decide +kernel) _ _ boxLeading18Jet28_block boxLeading18Jet28_digits boxLeading18Jet28_sign e he
  · exact box_leading18_payload term hrep 29 (by decide +kernel) _ _ boxLeading18Jet29_block boxLeading18Jet29_digits boxLeading18Jet29_sign e he
  · exact box_leading18_payload term hrep 30 (by decide +kernel) _ _ boxLeading18Jet30_block boxLeading18Jet30_digits boxLeading18Jet30_sign e he
  · exact box_leading18_payload term hrep 31 (by decide +kernel) _ _ boxLeading18Jet31_block boxLeading18Jet31_digits boxLeading18Jet31_sign e he
  · exact box_leading18_payload term hrep 32 (by decide +kernel) _ _ boxLeading18Jet32_block boxLeading18Jet32_digits boxLeading18Jet32_sign e he
  · exact box_leading18_payload term hrep 33 (by decide +kernel) _ _ boxLeading18Jet33_block boxLeading18Jet33_digits boxLeading18Jet33_sign e he
  · exact box_leading18_payload term hrep 34 (by decide +kernel) _ _ boxLeading18Jet34_block boxLeading18Jet34_digits boxLeading18Jet34_sign e he
  · exact box_leading18_payload term hrep 35 (by decide +kernel) _ _ boxLeading18Jet35_block boxLeading18Jet35_digits boxLeading18Jet35_sign e he
  · exact box_leading18_payload term hrep 36 (by decide +kernel) _ _ boxLeading18Jet36_block boxLeading18Jet36_digits boxLeading18Jet36_sign e he
  · exact box_leading18_payload term hrep 37 (by decide +kernel) _ _ boxLeading18Jet37_block boxLeading18Jet37_digits boxLeading18Jet37_sign e he
  · exact box_leading18_payload term hrep 38 (by decide +kernel) _ _ boxLeading18Jet38_block boxLeading18Jet38_digits boxLeading18Jet38_sign e he
  · exact box_leading18_payload term hrep 39 (by decide +kernel) _ _ boxLeading18Jet39_block boxLeading18Jet39_digits boxLeading18Jet39_sign e he
  · exact box_leading18_payload term hrep 40 (by decide +kernel) _ _ boxLeading18Jet40_block boxLeading18Jet40_digits boxLeading18Jet40_sign e he
  · exact box_leading18_payload term hrep 41 (by decide +kernel) _ _ boxLeading18Jet41_block boxLeading18Jet41_digits boxLeading18Jet41_sign e he
  · exact box_leading18_payload term hrep 42 (by decide +kernel) _ _ boxLeading18Jet42_block boxLeading18Jet42_digits boxLeading18Jet42_sign e he
  · exact box_leading18_payload term hrep 43 (by decide +kernel) _ _ boxLeading18Jet43_block boxLeading18Jet43_digits boxLeading18Jet43_sign e he
  · exact box_leading18_payload term hrep 44 (by decide +kernel) _ _ boxLeading18Jet44_block boxLeading18Jet44_digits boxLeading18Jet44_sign e he
  · exact box_leading18_payload term hrep 45 (by decide +kernel) _ _ boxLeading18Jet45_block boxLeading18Jet45_digits boxLeading18Jet45_sign e he
  · exact box_leading18_payload term hrep 46 (by decide +kernel) _ _ boxLeading18Jet46_block boxLeading18Jet46_digits boxLeading18Jet46_sign e he
  · exact box_leading18_payload term hrep 47 (by decide +kernel) _ _ boxLeading18Jet47_block boxLeading18Jet47_digits boxLeading18Jet47_sign e he
  · exact box_leading18_payload term hrep 48 (by decide +kernel) _ _ boxLeading18Jet48_block boxLeading18Jet48_digits boxLeading18Jet48_sign e he
  · exact box_leading18_payload term hrep 49 (by decide +kernel) _ _ boxLeading18Jet49_block boxLeading18Jet49_digits boxLeading18Jet49_sign e he
  · exact box_leading18_payload term hrep 50 (by decide +kernel) _ _ boxLeading18Jet50_block boxLeading18Jet50_digits boxLeading18Jet50_sign e he
  · exact box_leading18_payload term hrep 51 (by decide +kernel) _ _ boxLeading18Jet51_block boxLeading18Jet51_digits boxLeading18Jet51_sign e he
  · exact box_leading18_payload term hrep 52 (by decide +kernel) _ _ boxLeading18Jet52_block boxLeading18Jet52_digits boxLeading18Jet52_sign e he
  · exact box_leading18_payload term hrep 53 (by decide +kernel) _ _ boxLeading18Jet53_block boxLeading18Jet53_digits boxLeading18Jet53_sign e he
  · exact box_leading18_payload term hrep 54 (by decide +kernel) _ _ boxLeading18Jet54_block boxLeading18Jet54_digits boxLeading18Jet54_sign e he
  · exact box_leading18_payload term hrep 55 (by decide +kernel) _ _ boxLeading18Jet55_block boxLeading18Jet55_digits boxLeading18Jet55_sign e he
  · exact box_leading18_payload term hrep 56 (by decide +kernel) _ _ boxLeading18Jet56_block boxLeading18Jet56_digits boxLeading18Jet56_sign e he
  · exact box_leading18_payload term hrep 57 (by decide +kernel) _ _ boxLeading18Jet57_block boxLeading18Jet57_digits boxLeading18Jet57_sign e he
  · exact box_leading18_payload term hrep 58 (by decide +kernel) _ _ boxLeading18Jet58_block boxLeading18Jet58_digits boxLeading18Jet58_sign e he
  · exact box_leading18_payload term hrep 59 (by decide +kernel) _ _ boxLeading18Jet59_block boxLeading18Jet59_digits boxLeading18Jet59_sign e he
  · exact box_leading18_payload term hrep 60 (by decide +kernel) _ _ boxLeading18Jet60_block boxLeading18Jet60_digits boxLeading18Jet60_sign e he
  · exact box_leading18_payload term hrep 61 (by decide +kernel) _ _ boxLeading18Jet61_block boxLeading18Jet61_digits boxLeading18Jet61_sign e he
  · exact box_leading18_payload term hrep 62 (by decide +kernel) _ _ boxLeading18Jet62_block boxLeading18Jet62_digits boxLeading18Jet62_sign e he
  · exact box_leading18_payload term hrep 63 (by decide +kernel) _ _ boxLeading18Jet63_block boxLeading18Jet63_digits boxLeading18Jet63_sign e he
  · exact box_leading18_payload term hrep 64 (by decide +kernel) _ _ boxLeading18Jet64_block boxLeading18Jet64_digits boxLeading18Jet64_sign e he
  · exact box_leading18_payload term hrep 65 (by decide +kernel) _ _ boxLeading18Jet65_block boxLeading18Jet65_digits boxLeading18Jet65_sign e he
  · exact box_leading18_payload term hrep 66 (by decide +kernel) _ _ boxLeading18Jet66_block boxLeading18Jet66_digits boxLeading18Jet66_sign e he
  · exact box_leading18_payload term hrep 67 (by decide +kernel) _ _ boxLeading18Jet67_block boxLeading18Jet67_digits boxLeading18Jet67_sign e he
  · exact box_leading18_payload term hrep 68 (by decide +kernel) _ _ boxLeading18Jet68_block boxLeading18Jet68_digits boxLeading18Jet68_sign e he
  · exact box_leading18_payload term hrep 69 (by decide +kernel) _ _ boxLeading18Jet69_block boxLeading18Jet69_digits boxLeading18Jet69_sign e he
  · exact box_leading18_payload term hrep 70 (by decide +kernel) _ _ boxLeading18Jet70_block boxLeading18Jet70_digits boxLeading18Jet70_sign e he
  · exact box_leading18_payload term hrep 71 (by decide +kernel) _ _ boxLeading18Jet71_block boxLeading18Jet71_digits boxLeading18Jet71_sign e he
  · exact box_leading18_payload term hrep 72 (by decide +kernel) _ _ boxLeading18Jet72_block boxLeading18Jet72_digits boxLeading18Jet72_sign e he
  · exact box_leading18_payload term hrep 73 (by decide +kernel) _ _ boxLeading18Jet73_block boxLeading18Jet73_digits boxLeading18Jet73_sign e he
  · exact box_leading18_payload term hrep 74 (by decide +kernel) _ _ boxLeading18Jet74_block boxLeading18Jet74_digits boxLeading18Jet74_sign e he
  · exact box_leading18_payload term hrep 75 (by decide +kernel) _ _ boxLeading18Jet75_block boxLeading18Jet75_digits boxLeading18Jet75_sign e he
  · exact box_leading18_payload term hrep 76 (by decide +kernel) _ _ boxLeading18Jet76_block boxLeading18Jet76_digits boxLeading18Jet76_sign e he
  · exact box_leading18_payload term hrep 77 (by decide +kernel) _ _ boxLeading18Jet77_block boxLeading18Jet77_digits boxLeading18Jet77_sign e he
  · exact box_leading18_payload term hrep 78 (by decide +kernel) _ _ boxLeading18Jet78_block boxLeading18Jet78_digits boxLeading18Jet78_sign e he
  · exact box_leading18_payload term hrep 79 (by decide +kernel) _ _ boxLeading18Jet79_block boxLeading18Jet79_digits boxLeading18Jet79_sign e he
  · exact box_leading18_payload term hrep 80 (by decide +kernel) _ _ boxLeading18Jet80_block boxLeading18Jet80_digits boxLeading18Jet80_sign e he
  · exact box_leading18_payload term hrep 81 (by decide +kernel) _ _ boxLeading18Jet81_block boxLeading18Jet81_digits boxLeading18Jet81_sign e he
  · exact box_leading18_payload term hrep 82 (by decide +kernel) _ _ boxLeading18Jet82_block boxLeading18Jet82_digits boxLeading18Jet82_sign e he
  · exact box_leading18_payload term hrep 83 (by decide +kernel) _ _ boxLeading18Jet83_block boxLeading18Jet83_digits boxLeading18Jet83_sign e he
  · exact box_leading18_payload term hrep 84 (by decide +kernel) _ _ boxLeading18Jet84_block boxLeading18Jet84_digits boxLeading18Jet84_sign e he
  · exact box_leading18_payload term hrep 85 (by decide +kernel) _ _ boxLeading18Jet85_block boxLeading18Jet85_digits boxLeading18Jet85_sign e he
  · exact box_leading18_payload term hrep 86 (by decide +kernel) _ _ boxLeading18Jet86_block boxLeading18Jet86_digits boxLeading18Jet86_sign e he
  · exact box_leading18_payload term hrep 87 (by decide +kernel) _ _ boxLeading18Jet87_block boxLeading18Jet87_digits boxLeading18Jet87_sign e he
  · exact box_leading18_payload term hrep 88 (by decide +kernel) _ _ boxLeading18Jet88_block boxLeading18Jet88_digits boxLeading18Jet88_sign e he
  · exact box_leading18_payload term hrep 89 (by decide +kernel) _ _ boxLeading18Jet89_block boxLeading18Jet89_digits boxLeading18Jet89_sign e he
  · exact box_leading18_payload term hrep 90 (by decide +kernel) _ _ boxLeading18Jet90_block boxLeading18Jet90_digits boxLeading18Jet90_sign e he
  · exact box_leading18_payload term hrep 91 (by decide +kernel) _ _ boxLeading18Jet91_block boxLeading18Jet91_digits boxLeading18Jet91_sign e he
  · exact box_leading18_payload term hrep 92 (by decide +kernel) _ _ boxLeading18Jet92_block boxLeading18Jet92_digits boxLeading18Jet92_sign e he
  · exact box_leading18_payload term hrep 93 (by decide +kernel) _ _ boxLeading18Jet93_block boxLeading18Jet93_digits boxLeading18Jet93_sign e he
  · exact box_leading18_payload term hrep 94 (by decide +kernel) _ _ boxLeading18Jet94_block boxLeading18Jet94_digits boxLeading18Jet94_sign e he
  · exact box_leading18_payload term hrep 95 (by decide +kernel) _ _ boxLeading18Jet95_block boxLeading18Jet95_digits boxLeading18Jet95_sign e he
  · exact box_leading18_payload term hrep 96 (by decide +kernel) _ _ boxLeading18Jet96_block boxLeading18Jet96_digits boxLeading18Jet96_sign e he
  · exact box_leading18_payload term hrep 97 (by decide +kernel) _ _ boxLeading18Jet97_block boxLeading18Jet97_digits boxLeading18Jet97_sign e he
  · exact box_leading18_payload term hrep 98 (by decide +kernel) _ _ boxLeading18Jet98_block boxLeading18Jet98_digits boxLeading18Jet98_sign e he

end
end RefinedBMV.AllNCubic.Interior
