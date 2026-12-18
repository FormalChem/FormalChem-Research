import Conjectures.EnzymeCRNT.VassenaBandFastFactorChecks
import Conjectures.EnzymeCRNT.VassenaBandShard00
import Conjectures.EnzymeCRNT.VassenaBandShard01
import Conjectures.EnzymeCRNT.VassenaBandShard02
import Conjectures.EnzymeCRNT.VassenaBandShard03
import Conjectures.EnzymeCRNT.VassenaBandShard04
import Conjectures.EnzymeCRNT.VassenaBandShard05
import Conjectures.EnzymeCRNT.VassenaBandShard06
import Conjectures.EnzymeCRNT.VassenaBandShard07
import Conjectures.EnzymeCRNT.VassenaBandShard08
import Conjectures.EnzymeCRNT.VassenaBandShard09
import Conjectures.EnzymeCRNT.VassenaBandShard10
import Conjectures.EnzymeCRNT.VassenaBandShard11
import Conjectures.EnzymeCRNT.VassenaBandShard12
import Conjectures.EnzymeCRNT.VassenaBandShard13
import Conjectures.EnzymeCRNT.VassenaBandShard14
import Conjectures.EnzymeCRNT.VassenaBandShard15
import Conjectures.EnzymeCRNT.VassenaBandShard16
import Conjectures.EnzymeCRNT.VassenaBandShard17
import Conjectures.EnzymeCRNT.VassenaBandShard18
import Conjectures.EnzymeCRNT.VassenaBandShard19
import Conjectures.EnzymeCRNT.VassenaBandShard20
import Conjectures.EnzymeCRNT.VassenaBandShard21
import Conjectures.EnzymeCRNT.VassenaBandShard22
import Conjectures.EnzymeCRNT.VassenaBandShard23
import Conjectures.EnzymeCRNT.VassenaBandShard24
import Conjectures.EnzymeCRNT.VassenaBandShard25
import Conjectures.EnzymeCRNT.VassenaBandShard26
import Conjectures.EnzymeCRNT.VassenaBandShard27
import Conjectures.EnzymeCRNT.VassenaBandShard28
import Conjectures.EnzymeCRNT.VassenaBandShard29
import Conjectures.EnzymeCRNT.VassenaBandShard30
import Conjectures.EnzymeCRNT.VassenaBandShard31
import Conjectures.EnzymeCRNT.VassenaBandShard32
import Conjectures.EnzymeCRNT.VassenaBandShard33
import Conjectures.EnzymeCRNT.VassenaBandShard34
import Conjectures.EnzymeCRNT.VassenaBandShard35
import Conjectures.EnzymeCRNT.VassenaBandShard36
import Conjectures.EnzymeCRNT.VassenaBandShard37
import Conjectures.EnzymeCRNT.VassenaBandShard38
import Conjectures.EnzymeCRNT.VassenaBandShard39
import Conjectures.EnzymeCRNT.VassenaBandShard40
import Conjectures.EnzymeCRNT.VassenaBandShard41
import Conjectures.EnzymeCRNT.VassenaBandShard42
import Conjectures.EnzymeCRNT.VassenaBandShard43
import Conjectures.EnzymeCRNT.VassenaBandShard44
import Conjectures.EnzymeCRNT.VassenaBandShard45
import Conjectures.EnzymeCRNT.VassenaBandShard46
import Conjectures.EnzymeCRNT.VassenaBandShard47
import Conjectures.EnzymeCRNT.VassenaBandShard48
import Conjectures.EnzymeCRNT.VassenaBandShard49
import Conjectures.EnzymeCRNT.VassenaBandShard50
import Conjectures.EnzymeCRNT.VassenaBandShard51
import Conjectures.EnzymeCRNT.VassenaBandShard52
import Conjectures.EnzymeCRNT.VassenaBandShard53
import Conjectures.EnzymeCRNT.VassenaBandShard54
import Conjectures.EnzymeCRNT.VassenaBandShard55
import Conjectures.EnzymeCRNT.VassenaBandShard56
import Conjectures.EnzymeCRNT.VassenaBandShard57
import Conjectures.EnzymeCRNT.VassenaBandShard58
import Conjectures.EnzymeCRNT.VassenaBandShard59
import Conjectures.EnzymeCRNT.VassenaBandShard60
import Conjectures.EnzymeCRNT.VassenaBandShard61
import Conjectures.EnzymeCRNT.VassenaBandShard62
import Conjectures.EnzymeCRNT.VassenaBandShard63
import Conjectures.EnzymeCRNT.VassenaBandFastSemantics

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Conjectures.EnzymeCRNT.VassenaBandCert16D

open VassenaBandFastCore VassenaBandFastData VassenaBandFastFactorChecks VassenaBandFastSemantics
open VassenaReduction16D VassenaGPlus16D VassenaFaceCore16D

private def factors : BandFactors8 :=
  ⟨c2Blocks, c3Blocks, c4Blocks, P5Blocks, l5Blocks, P6m6N6Blocks,
    d2Map, negD2Map, d2c3Map, negD2c2Map, negL5Map, W0Map⟩

private def checkedFactors : BandFactorsChecked8 factors :=
  ⟨c2_eq, c3_eq, c4_eq, P5_eq, l5_eq, remainder_eq, d2_eq, negD2_eq, negL5_eq, W0_eq,
    ⟨d2c3KeysTree, 4, by decide, d2c3_ordered, d2c3KeysTree_sound, d2c3_inputs, d2c3_slices⟩,
    ⟨negD2c2KeysTree, 4, by decide, negD2c2_ordered, negD2c2KeysTree_sound,
      negD2c2_inputs, negD2c2_slices⟩⟩

private theorem allCoefficientsChecked :
    (allBandKeys.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := by
  simp only [allBandKeys, List.all_append, VassenaBandShard00.shard00_all, VassenaBandShard01.shard01_all,
    VassenaBandShard02.shard02_all, VassenaBandShard03.shard03_all,
    VassenaBandShard04.shard04_all, VassenaBandShard05.shard05_all,
    VassenaBandShard06.shard06_all, VassenaBandShard07.shard07_all,
    VassenaBandShard08.shard08_all, VassenaBandShard09.shard09_all,
    VassenaBandShard10.shard10_all, VassenaBandShard11.shard11_all,
    VassenaBandShard12.shard12_all, VassenaBandShard13.shard13_all,
    VassenaBandShard14.shard14_all, VassenaBandShard15.shard15_all,
    VassenaBandShard16.shard16_all, VassenaBandShard17.shard17_all,
    VassenaBandShard18.shard18_all, VassenaBandShard19.shard19_all,
    VassenaBandShard20.shard20_all, VassenaBandShard21.shard21_all,
    VassenaBandShard22.shard22_all, VassenaBandShard23.shard23_all,
    VassenaBandShard24.shard24_all, VassenaBandShard25.shard25_all,
    VassenaBandShard26.shard26_all, VassenaBandShard27.shard27_all,
    VassenaBandShard28.shard28_all, VassenaBandShard29.shard29_all,
    VassenaBandShard30.shard30_all, VassenaBandShard31.shard31_all,
    VassenaBandShard32.shard32_all, VassenaBandShard33.shard33_all,
    VassenaBandShard34.shard34_all, VassenaBandShard35.shard35_all,
    VassenaBandShard36.shard36_all, VassenaBandShard37.shard37_all,
    VassenaBandShard38.shard38_all, VassenaBandShard39.shard39_all,
    VassenaBandShard40.shard40_all, VassenaBandShard41.shard41_all,
    VassenaBandShard42.shard42_all, VassenaBandShard43.shard43_all,
    VassenaBandShard44.shard44_all, VassenaBandShard45.shard45_all,
    VassenaBandShard46.shard46_all, VassenaBandShard47.shard47_all,
    VassenaBandShard48.shard48_all, VassenaBandShard49.shard49_all,
    VassenaBandShard50.shard50_all, VassenaBandShard51.shard51_all,
    VassenaBandShard52.shard52_all, VassenaBandShard53.shard53_all,
    VassenaBandShard54.shard54_all, VassenaBandShard55.shard55_all,
    VassenaBandShard56.shard56_all, VassenaBandShard57.shard57_all,
    VassenaBandShard58.shard58_all, VassenaBandShard59.shard59_all,
    VassenaBandShard60.shard60_all, VassenaBandShard61.shard61_all,
    VassenaBandShard62.shard62_all, VassenaBandShard63.shard63_all, Bool.and_self]

/-- The band polynomial is nonnegative on the full core-positive parameter domain. -/
theorem band_poly_nonneg (p : Params) (hp : CorePositive p) :
    0 ≤ D0Plus p + VassenaPolyEngine.W0 p * (P6 p - 6 * N6 p) :=
  band_poly_nonneg_of_certificate p hp checkedFactors allBandKeys_increasing allKeysTree_sound
    bandPairChecks allCoefficientsChecked

/-- On the boundary `P6 = 6 * N6`, the correction term vanishes and `D0Plus` is nonnegative. -/
theorem band_boundary_D0Plus_nonneg (p : Params) (hboundary : P6 p = 6 * N6 p)
    (hp : CorePositive p) : 0 ≤ D0Plus p :=
  band_boundary_D0Plus_nonneg_of_poly p hboundary (band_poly_nonneg p hp)

/-- Below or on the boundary `P6 = 6 * N6`, the band certificate bounds `D0Plus` from below by zero. -/
theorem nonband_D0Plus_nonneg (p : Params) (hp : CorePositive p)
    (hnonband : P6 p ≤ 6 * N6 p) : 0 ≤ D0Plus p :=
  nonband_D0Plus_nonneg_of_poly p hp hnonband (band_poly_nonneg p hp)

/-- On `N6 ≤ P6 ≤ 6 * N6`, the value of `R` at the upper root is at least `N6`. -/
theorem nonband_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p) (hN : N6 p ≤ P6 p)
    (hnonband : P6 p ≤ 6 * N6 p) : N6 p ≤ R p (uPlus p) :=
  nonband_R_uPlus_ge_N6_of_poly p hp hN hnonband (band_poly_nonneg p hp)

end Conjectures.EnzymeCRNT.VassenaBandCert16D
