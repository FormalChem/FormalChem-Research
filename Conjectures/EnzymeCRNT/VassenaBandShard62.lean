import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandShard62

open Conjectures.EnzymeCRNT.VassenaBandFastCore

open Conjectures.EnzymeCRNT.VassenaBandFastData

private def wordPoly : Nat → Nat → Poly8
  | 0, _ => []
  | n+1, w =>
    let c := (w >>> 32) % 4294967296
    let z : Int := if c % 2 == 0 then .ofNat (c/2) else .negSucc (c/2)
    (w % 4294967296, z) :: wordPoly n (w >>> 64)

private def checkKey (k : Nat) := coefficientCheck8 (cauchySumMapAt8 k bandPairs)

private theorem checkSlices {k : Nat} {a b c d p : Poly8}
    (h₁ : cauchyMapAt8 k c4Blocks d2c3Map = a)
    (h₂ : cauchyMapAt8 k P5Blocks negD2c2Map = b)
    (h₃ : cauchyMapAt8 k l5Blocks negL5Map = c)
    (h₄ : cauchyMapAt8 k P6m6N6Blocks W0Map = d)
    (hs : mergeRows8 32 [a,b,c,d] = p) (hp : coefficientCheck8 p = true) :
    checkKey k = true := by
  unfold checkKey cauchySumMapAt8 bandPairs
  simp only [List.map_cons, List.map_nil, h₁, h₂, h₃, h₄, hs, hp]

private theorem checkMid {p u : Poly8} (hu : expandPair8 0 p = u)
    (h : allNonneg8 (expandPair8 4 u) = true) : coefficientCheck8 p = true := by
  simp only [coefficientCheck8, hu, h, Bool.true_or, Bool.or_true]

private theorem checkFull {p u x v : Poly8} (hu : expandPair8 0 p = u)
    (hx : expandPair8 4 u = x) (hv : expandPair8 2 x = v)
    (h : allNonneg8 (expandPair8 6 v) = true) : coefficientCheck8 p = true := by
  simp only [coefficientCheck8, hu, hx, hv, h, Bool.or_true]

/-- Keep the index visible while combining proofs. Unification only compares lists. -/
private structure Checked (ks : List Nat) : Prop where
  valid : ks.all checkKey = true

private theorem single {k : Nat} (h : checkKey k = true) : Checked [k] :=
  ⟨by simp only [List.all_cons, List.all_nil, h, Bool.and_true]⟩

private theorem both {xs ys : List Nat} (h : Checked xs) (g : Checked ys) :
    Checked (xs ++ ys) :=
  ⟨by rw [List.all_append, h.valid, g.valid]; rfl⟩


private theorem checkedRun {ks : List Nat}
    (h : (ks.all fun k => coefficientCheck8 (CompiledRows.bandRun k)) = true) : Checked ks := by
  constructor
  have eq : checkKey = fun k => coefficientCheck8 (CompiledRows.bandRun k) :=
    funext fun k => congrArg coefficientCheck8 (CompiledRows.bandRun_eq k)
  rw [eq]
  exact h

private def poly0 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x8110000000000000810100000000000141000010000000004100000100000000c10000001000000100110000000000018010001000000000c0100001000000008002000000000002800100100000000080010001000000018001000010000001800000200000000140000011000000018000001010000000800000011)

private theorem key823136513_slice0 : cauchyMapAt8 823136513 c4Blocks d2c3Map = poly0 := (CompiledRows.c4Check 823136513).trans (by decide +kernel)

private def poly1 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7100001000000000f0010010000000007001000100000000700000110)

private theorem key823136513_slice1 : cauchyMapAt8 823136513 P5Blocks negD2c2Map = poly1 := (CompiledRows.P5Check 823136513).trans (by decide +kernel)

private def poly2 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7101000000000000710000100000000031000001000000007002000000000000f00100100000000070010001000000007000002000000000700000110)

private theorem key823136513_slice2 : cauchyMapAt8 823136513 l5Blocks negL5Map = poly2 := (CompiledRows.l5Check 823136513).trans (by decide +kernel)

private def poly3 : Poly8 := wordPoly (nat_lit 0) (nat_lit 0x0)

private theorem key823136513_slice3 : cauchyMapAt8 823136513 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823136513).trans (by decide +kernel)

private def poly4 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x81100000000000004100001000000000c10000001000000100110000000000018010001000000000c010000100000000800100100000000070010001000000018001000010000001000000200000000040000011000000018000001010000000800000011)

private theorem key823136513_sum : mergeRows8 32 [poly0, poly1, poly2, poly3] = poly4 := by decide +kernel

private theorem key823136513_sign : coefficientCheck8 poly4 = true := by decide +kernel

private theorem key823136513 : checkKey 823136513 = true :=
  checkSlices key823136513_slice0 key823136513_slice1 key823136513_slice2 key823136513_slice3 key823136513_sum key823136513_sign

private theorem batch1 : Checked [823136514] := checkedRun (by decide +kernel)

private def poly5 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x811000000000000061010000000000004100010000000000e10000100000000021000001000000010100000010000001001100000000000040100100000000010010001000000001001000001000000060020000000000008001010000000001c0010010000000004001000100000001c001000010000000800001100000000080000100100000008000002000000000400000110000000200000010100000004000000110000000600000002)

private theorem key823136528_slice0 : cauchyMapAt8 823136528 c4Blocks d2c3Map = poly5 := (CompiledRows.c4Check 823136528).trans (by decide +kernel)

private def poly6 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3100001000000000301100000000000030100100000000007010000100000000b00100100000000070010000100000003000001100000000300000011)

private theorem key823136528_slice1 : cauchyMapAt8 823136528 P5Blocks negD2c2Map = poly6 := (CompiledRows.P5Check 823136528).trans (by decide +kernel)

private def poly7 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x310100000000000031000010000000007100000010000000300200000000000070010010000000007001000010000000700000101)

private theorem key823136528_slice2 : cauchyMapAt8 823136528 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 823136528).trans (by decide +kernel)

private theorem key823136528_slice3 : cauchyMapAt8 823136528 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823136528).trans (by decide +kernel)

private def poly8 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x811000000000000021010000000000004100010000000000610000100000000021000001000000008100000010000000c0110000000000010010001000000000701000010000000100100000100000002002000000000000800101000000000080010010000000004001000100000000c0010000100000008000011000000000800001001000000080000020000000018000001010000000600000002)

private theorem key823136528_sum : mergeRows8 32 [poly5, poly6, poly7, poly3] = poly8 := by decide +kernel

private theorem key823136528_sign : coefficientCheck8 poly8 = true := by decide +kernel

private theorem key823136528 : checkKey 823136528 = true :=
  checkSlices key823136528_slice0 key823136528_slice1 key823136528_slice2 key823136528_slice3 key823136528_sum key823136528_sign

private def poly9 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x101000000000000010010000000000001c001000000000000800001000000000200000010000000014000000100000000c00000001)

private theorem key823136529_slice0 : cauchyMapAt8 823136529 c4Blocks d2c3Map = poly9 := (CompiledRows.c4Check 823136529).trans (by decide +kernel)

private def poly10 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000010)

private theorem key823136529_slice1 : cauchyMapAt8 823136529 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 823136529).trans (by decide +kernel)

private def poly11 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000000000000070010000000000007000001000000000300000010)

private theorem key823136529_slice2 : cauchyMapAt8 823136529 l5Blocks negL5Map = poly11 := (CompiledRows.l5Check 823136529).trans (by decide +kernel)

private theorem key823136529_slice3 : cauchyMapAt8 823136529 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823136529).trans (by decide +kernel)

private def poly12 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x81000000000000010010000000000000c001000000000000800001000000000180000010000000008000000100000000c00000001)

private theorem key823136529_sum : mergeRows8 32 [poly9, poly10, poly11, poly3] = poly12 := by decide +kernel

private theorem key823136529_sign : coefficientCheck8 poly12 = true := by decide +kernel

private theorem key823136529 : checkKey 823136529 = true :=
  checkSlices key823136529_slice0 key823136529_slice1 key823136529_slice2 key823136529_slice3 key823136529_sum key823136529_sign

private theorem batch4 : Checked [823136530] := checkedRun (by decide +kernel)

private def poly13 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x410000000000000040100000000000008001000000000000400001000000000040000010000000002000000100000000800000001)

private theorem key823136544_slice0 : cauchyMapAt8 823136544 c4Blocks d2c3Map = poly13 := (CompiledRows.c4Check 823136544).trans (by decide +kernel)

private def poly14 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3001000000000000300000010)

private theorem key823136544_slice1 : cauchyMapAt8 823136544 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 823136544).trans (by decide +kernel)

private theorem key823136544_slice2 : cauchyMapAt8 823136544 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 823136544).trans (by decide +kernel)

private theorem key823136544_slice3 : cauchyMapAt8 823136544 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823136544).trans (by decide +kernel)

private def poly15 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x410000000000000040100000000000004001000000000000400001000000000040000010000000001000000100000000800000001)

private theorem key823136544_sum : mergeRows8 32 [poly13, poly14, poly3, poly3] = poly15 := by decide +kernel

private theorem key823136544_sign : coefficientCheck8 poly15 = true := by decide +kernel

private theorem key823136544 : checkKey 823136544 = true :=
  checkSlices key823136544_slice0 key823136544_slice1 key823136544_slice2 key823136544_slice3 key823136544_sum key823136544_sign

private theorem batch6 : Checked [823136545, 823136768, 823136769] := checkedRun (by decide +kernel)

private def poly16 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x410000000000000060010000000000004000001000000000400000001)

private theorem key823136784_slice0 : cauchyMapAt8 823136784 c4Blocks d2c3Map = poly16 := (CompiledRows.c4Check 823136784).trans (by decide +kernel)

private def poly17 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1001000000000000100000010)

private theorem key823136784_slice1 : cauchyMapAt8 823136784 P5Blocks negD2c2Map = poly17 := (CompiledRows.P5Check 823136784).trans (by decide +kernel)

private theorem key823136784_slice2 : cauchyMapAt8 823136784 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 823136784).trans (by decide +kernel)

private theorem key823136784_slice3 : cauchyMapAt8 823136784 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823136784).trans (by decide +kernel)

private def poly18 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x4100000000000000400100000000000040000010000000001000000100000000400000001)

private theorem key823136784_sum : mergeRows8 32 [poly16, poly17, poly3, poly3] = poly18 := by decide +kernel

private theorem key823136784_sign : coefficientCheck8 poly18 = true := by decide +kernel

private theorem key823136784 : checkKey 823136784 = true :=
  checkSlices key823136784_slice0 key823136784_slice1 key823136784_slice2 key823136784_slice3 key823136784_sum key823136784_sign

private theorem batch8 : Checked [823136785] := checkedRun (by decide +kernel)

private def poly19 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2030001000000000203000001000000060201010000000006020100010000000802000200000000200200010100000008020000020000000801010200000000200101010100000008010100020000001801000201000000180100010200000008000102010000000800010102)

private theorem key823197696_slice0 : cauchyMapAt8 823197696 c4Blocks d2c3Map = poly19 := (CompiledRows.c4Check 823197696).trans (by decide +kernel)

private theorem key823197696_slice1 : cauchyMapAt8 823197696 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 823197696).trans (by decide +kernel)

private def poly20 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7020001010000000701010101)

private theorem key823197696_slice2 : cauchyMapAt8 823197696 l5Blocks negL5Map = poly20 := (CompiledRows.l5Check 823197696).trans (by decide +kernel)

private theorem key823197696_slice3 : cauchyMapAt8 823197696 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197696).trans (by decide +kernel)

private def poly21 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2030001000000000203000001000000060201010000000006020100010000000802000200000000180200010100000008020000020000000801010200000000180101010100000008010100020000001801000201000000180100010200000008000102010000000800010102)

private theorem key823197696_sum : mergeRows8 32 [poly19, poly3, poly20, poly3] = poly21 := by decide +kernel

private theorem key823197696_sign : coefficientCheck8 poly21 = true := by decide +kernel

private theorem key823197696 : checkKey 823197696 = true :=
  checkSlices key823197696_slice0 key823197696_slice1 key823197696_slice2 key823197696_slice3 key823197696_sum key823197696_sign

private def poly22 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x203000000000000060201000000000020020001000000000c02000010000000100200000100000020010101000000000c01010010000000100101000100000018010002000000002a010001100000003001000101000000180100001100000008000102000000000e000101100000001000010101000000080001001100000010000002100000001800000111)

private theorem key823197697_slice0 : cauchyMapAt8 823197697 c4Blocks d2c3Map = poly22 := (CompiledRows.c4Check 823197697).trans (by decide +kernel)

private def poly23 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x702000010000000070101001000000017010001100000000b0100001100000007000101100000000300010011)

private theorem key823197697_slice1 : cauchyMapAt8 823197697 P5Blocks negD2c2Map = poly23 := (CompiledRows.P5Check 823197697).trans (by decide +kernel)

private def poly24 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70200010000000007010101000000000b010001100000000300010110)

private theorem key823197697_slice2 : cauchyMapAt8 823197697 l5Blocks negL5Map = poly24 := (CompiledRows.l5Check 823197697).trans (by decide +kernel)

private theorem key823197697_slice3 : cauchyMapAt8 823197697 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197697).trans (by decide +kernel)

private def poly25 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x20300000000000006020100000000001802000100000000040200001000000010020000010000001801010100000000040101001000000010010100010000001801000200000000060100011000000030010001010000000c01000011000000080001020000000002000101100000001000010101000000040001001100000010000002100000001800000111)

private theorem key823197697_sum : mergeRows8 32 [poly22, poly23, poly24, poly3] = poly25 := by decide +kernel

private theorem key823197697_sign : coefficientCheck8 poly25 = true := by decide +kernel

private theorem key823197697 : checkKey 823197697 = true :=
  checkSlices key823197697_slice0 key823197697_slice1 key823197697_slice2 key823197697_slice3 key823197697_sum key823197697_sign

private theorem batch11 : Checked [823197698] := checkedRun (by decide +kernel)

private def poly26 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x20300000000000006020100000000000c020010000000001002000100000000040200001000000020020000010000000c0101100000000010010101000000000401010010000000200101000100000018010011000000002a010010010000000c0100011000000030010001010000001201000011000000180100000200000008000111000000000e0001100100000004000101100000001000010101000000060001001100000008000100020000001800001101000000100000100200000010000001110000000800000012)

private theorem key823197712_slice0 : cauchyMapAt8 823197712 c4Blocks d2c3Map = poly26 := (CompiledRows.c4Check 823197712).trans (by decide +kernel)

private def poly27 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x7020010000000000702000010000000070101100000000007010100100000000b0100110000000017010010010000000b010001100000000b010000110000000300011100000000070001100100000003000101100000000300010011)

private theorem key823197712_slice1 : cauchyMapAt8 823197712 P5Blocks negD2c2Map = poly27 := (CompiledRows.P5Check 823197712).trans (by decide +kernel)

private def poly28 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70200000100000007010100010000000b010010010000000b0100001100000003000110010000000300010011)

private theorem key823197712_slice2 : cauchyMapAt8 823197712 l5Blocks negL5Map = poly28 := (CompiledRows.l5Check 823197712).trans (by decide +kernel)

private theorem key823197712_slice3 : cauchyMapAt8 823197712 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197712).trans (by decide +kernel)

private def poly29 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x2030000000000000602010000000000040200100000000010020001000000000302000010000000180200000100000004010110000000001001010100000000030101001000000018010100010000000c010011000000000601001001000000300100010100000005010000110000001801000002000000040001110000000002000110010000001000010101000000010001001100000008000100020000001800001101000000100000100200000010000001110000000800000012)

private theorem key823197712_sum : mergeRows8 32 [poly26, poly27, poly28, poly3] = poly29 := by decide +kernel

private theorem key823197712_sign : coefficientCheck8 poly29 = true := by decide +kernel

private theorem key823197712 : checkKey 823197712 = true :=
  checkSlices key823197712_slice0 key823197712_slice1 key823197712_slice2 key823197712_slice3 key823197712_sum key823197712_sign

private def poly30 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x200200000000000020010100000000002a0100100000000030010001000000003c0100001000000030010000010000000e00011000000000100001010000000014000100100000001000010001000000180000110000000010000010100000002000001001000000300000011000000008000000200000002800000011)

private theorem key823197713_slice0 : cauchyMapAt8 823197713 c4Blocks d2c3Map = poly30 := (CompiledRows.c4Check 823197713).trans (by decide +kernel)

private def poly31 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x1701001000000000230100001000000007000110000000000b000100100000000f00001010)

private theorem key823197713_slice1 : cauchyMapAt8 823197713 P5Blocks negD2c2Map = poly31 := (CompiledRows.P5Check 823197713).trans (by decide +kernel)

private def poly32 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x70200000000000007010100000000000b010010000000001701000010000000030001100000000007000100100000000f000010100000000f00000020)

private theorem key823197713_slice2 : cauchyMapAt8 823197713 l5Blocks negL5Map = poly32 := (CompiledRows.l5Check 823197713).trans (by decide +kernel)

private theorem key823197713_slice3 : cauchyMapAt8 823197713 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197713).trans (by decide +kernel)

private def poly33 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1802000000000000180101000000000006010010000000003001000100000000300100000100000002000110000000001000010100000000100001000100000018000011000000000f000010100000002000001001000000300000011000000007000000200000002800000011)

private theorem key823197713_sum : mergeRows8 32 [poly30, poly31, poly32, poly3] = poly33 := by decide +kernel

private theorem key823197713_sign : coefficientCheck8 poly33 = true := by decide +kernel

private theorem key823197713 : checkKey 823197713 = true :=
  checkSlices key823197713_slice0 key823197713_slice1 key823197713_slice2 key823197713_slice3 key823197713_sum key823197713_sign

private theorem batch14 : Checked [823197714] := checkedRun (by decide +kernel)

private def poly34 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x802000000000000080101000000000018010010000000000c0100001000000018010000010000000800011000000000040001001000000008000100010000000800002000000000080000101000000018000010010000001000000011)

private theorem key823197728_slice0 : cauchyMapAt8 823197728 c4Blocks d2c3Map = poly34 := (CompiledRows.c4Check 823197728).trans (by decide +kernel)

private def poly35 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb010010000000000b0100001000000003000110000000000300010010)

private theorem key823197728_slice1 : cauchyMapAt8 823197728 P5Blocks negD2c2Map = poly35 := (CompiledRows.P5Check 823197728).trans (by decide +kernel)

private theorem key823197728_slice2 : cauchyMapAt8 823197728 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 823197728).trans (by decide +kernel)

private theorem key823197728_slice3 : cauchyMapAt8 823197728 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197728).trans (by decide +kernel)

private def poly36 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x80200000000000008010100000000000c010010000000001801000001000000040001100000000008000100010000000800002000000000080000101000000018000010010000001000000011)

private theorem key823197728_sum : mergeRows8 32 [poly34, poly35, poly3, poly3] = poly36 := by decide +kernel

private theorem key823197728_sign : coefficientCheck8 poly36 = true := by decide +kernel

private theorem key823197728 : checkKey 823197728 = true :=
  checkSlices key823197728_slice0 key823197728_slice1 key823197728_slice2 key823197728_slice3 key823197728_sum key823197728_sign

private theorem batch16 : Checked [823197729] := checkedRun (by decide +kernel)

private def poly37 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x412000000000000081101000000000020110001000000002011000001000000101001010000000010100100010000000c1000020000000024100001010000000c100000020000000402100000000000060200010000000006020000010000000801110000000000200110010000000020011000010000000c010101000000000c01010001000000100100020000000040010001010000001001000002000000100011010000000010001100010000000c0010020000000024001001010000000c0010000200000008000102000000002000010101000000080001000200000018000002010000001800000102)

private theorem key823197952_slice0 : cauchyMapAt8 823197952 c4Blocks d2c3Map = poly37 := (CompiledRows.c4Check 823197952).trans (by decide +kernel)

private def poly38 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x7110001000000000711000001000000031001010000000003100100010000000b1000020000000023100001010000000b1000000200000007011001000000000701100001000000030011010000000003001100010000000b0010020000000023001001010000000b00100002)

private theorem key823197952_slice1 : cauchyMapAt8 823197952 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 823197952).trans (by decide +kernel)

private def poly39 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x711000100000000071100000100000003100101000000000310010001000000070110010000000007011000010000000f01000101000000030011010000000003001100010000000700010101)

private theorem key823197952_slice2 : cauchyMapAt8 823197952 l5Blocks negL5Map = poly39 := (CompiledRows.l5Check 823197952).trans (by decide +kernel)

private theorem key823197952_slice3 : cauchyMapAt8 823197952 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197952).trans (by decide +kernel)

private def poly40 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x412000000000000081101000000000010110001000000001011000001000000081001010000000008100100010000000402100000000000060200010000000006020000010000000801110000000000100110010000000010011000010000000c010101000000000c010100010000001001000200000000300100010100000010010000020000000800110100000000080011000100000008000102000000001800010101000000080001000200000018000002010000001800000102)

private theorem key823197952_sum : mergeRows8 32 [poly37, poly38, poly39, poly3] = poly40 := by decide +kernel

private theorem key823197952_sign : coefficientCheck8 poly40 = true := by decide +kernel

private theorem key823197952 : checkKey 823197952 = true :=
  checkSlices key823197952_slice0 key823197952_slice1 key823197952_slice2 key823197952_slice3 key823197952_sum key823197952_sign

private def poly41 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x20110000000000001010010000000000241000010000000012100000100000001810000001000000060200000000000020011000000000000c01010000000000400100010000000018010000100000002001000001000000100011000000000024001001000000001200100010000000180010000100000020000101000000000c00010010000000100001000100000018000002000000002a0000011000000030000001010000001800000011)

private theorem key823197953_slice0 : cauchyMapAt8 823197953 c4Blocks d2c3Map = poly41 := (CompiledRows.c4Check 823197953).trans (by decide +kernel)

private def poly42 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x17100001000000000b1000000100000007011000000000000f01000010000000030011000000000023001001000000000b001000100000001700100001000000070001001000000017000001100000000b00000011)

private theorem key823197953_slice1 : cauchyMapAt8 823197953 P5Blocks negD2c2Map = poly42 := (CompiledRows.P5Check 823197953).trans (by decide +kernel)

private def poly43 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x71100000000000003100100000000000b1000001000000007011000000000000f0100010000000003001100000000000b0010001000000007000101000000000b00000110)

private theorem key823197953_slice2 : cauchyMapAt8 823197953 l5Blocks negL5Map = poly43 := (CompiledRows.l5Check 823197953).trans (by decide +kernel)

private theorem key823197953_slice3 : cauchyMapAt8 823197953 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197953).trans (by decide +kernel)

private def poly44 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18110000000000000c100100000000000c1000010000000006100000100000000c10000001000000060200000000000010011000000000000c01010000000000300100010000000008010000100000002001000001000000080011000000000005001000100000001800010100000000040001001000000010000100010000001800000200000000060000011000000030000001010000000c00000011)

private theorem key823197953_sum : mergeRows8 32 [poly41, poly42, poly43, poly3] = poly44 := by decide +kernel

private theorem key823197953_sign : coefficientCheck8 poly44 = true := by decide +kernel

private theorem key823197953 : checkKey 823197953 = true :=
  checkSlices key823197953_slice0 key823197953_slice1 key823197953_slice2 key823197953_slice3 key823197953_sum key823197953_sign

private theorem batch19 : Checked [823197954] := checkedRun (by decide +kernel)

private def poly45 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x18110000000000000c100100000000001210001000000000121000010000000006100000100000001e1000000100000004020000000000001801100000000000080101000000000010010010000000001401000100000000080100001000000028010000010000000c001100000000001200101000000000120010010000000006001000100000001e0010000100000008000110000000000a0001010000000004000100100000001400010001000000120000110000000024000010010000000c000001100000001e0000010100000012000000110000000c00000002)

private theorem key823197968_slice0 : cauchyMapAt8 823197968 c4Blocks d2c3Map = poly45 := (CompiledRows.c4Check 823197968).trans (by decide +kernel)

private def poly46 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xb100001000000000b10000001000000070100100000000007010000100000000b001001000000000b0010000100000003000110000000000300010010)

private theorem key823197968_slice1 : cauchyMapAt8 823197968 P5Blocks negD2c2Map = poly46 := (CompiledRows.P5Check 823197968).trans (by decide +kernel)

private def poly47 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x71100000000000003100100000000000b100010000000000b100000100000000701100000000000070100000100000003001100000000000b001010000000000b0010001000000003000100010000000b000010010000000b00000011)

private theorem key823197968_slice2 : cauchyMapAt8 823197968 l5Blocks negL5Map = poly47 := (CompiledRows.l5Check 823197968).trans (by decide +kernel)

private theorem key823197968_slice3 : cauchyMapAt8 823197968 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197968).trans (by decide +kernel)

private def poly48 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x1011000000000000081001000000000006100010000000000610000100000000051000001000000012100000010000000402000000000000100110000000000008010100000000000801001000000000140100010000000020010000010000000800110000000000060010100000000006001001000000000500100010000000120010000100000004000110000000000a000101000000001000010001000000120000110000000018000010010000000c000001100000001e0000010100000006000000110000000c00000002)

private theorem key823197968_sum : mergeRows8 32 [poly45, poly46, poly47, poly3] = poly48 := by decide +kernel

private theorem key823197968_sign : coefficientCheck8 poly48 = true := by decide +kernel

private theorem key823197968 : checkKey 823197968 = true :=
  checkSlices key823197968_slice0 key823197968_slice1 key823197968_slice2 key823197968_slice3 key823197968_sum key823197968_sign

private def poly49 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1e1000000000000028010000000000001e00100000000000140001000000000024000010000000001e0000010000000030000000100000001800000001)

private theorem key823197969_slice0 : cauchyMapAt8 823197969 c4Blocks d2c3Map = poly49 := (CompiledRows.c4Check 823197969).trans (by decide +kernel)

private def poly50 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb001000000000000b00000010)

private theorem key823197969_slice1 : cauchyMapAt8 823197969 P5Blocks negD2c2Map = poly50 := (CompiledRows.P5Check 823197969).trans (by decide +kernel)

private def poly51 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70100000000000003000100000000000b000010000000000b00000010)

private theorem key823197969_slice2 : cauchyMapAt8 823197969 l5Blocks negL5Map = poly51 := (CompiledRows.l5Check 823197969).trans (by decide +kernel)

private theorem key823197969_slice3 : cauchyMapAt8 823197969 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823197969).trans (by decide +kernel)

private def poly52 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1e1000000000000020010000000000001200100000000000100001000000000018000010000000001e0000010000000018000000100000001800000001)

private theorem key823197969_sum : mergeRows8 32 [poly49, poly50, poly51, poly3] = poly52 := by decide +kernel

private theorem key823197969_sign : coefficientCheck8 poly52 = true := by decide +kernel

private theorem key823197969 : checkKey 823197969 = true :=
  checkSlices key823197969_slice0 key823197969_slice1 key823197969_slice2 key823197969_slice3 key823197969_sum key823197969_sign

private theorem batch22 : Checked [823197970, 823197984, 823197985] := checkedRun (by decide +kernel)

private def poly53 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x82000000000000008110000000000001010100000000000081001000000000020100001000000002010000001000000080110000000000006010001000000000601000001000000080020000000000008001100000000002000100100000000200010000100000006000101000000000600010001000000080000020000000020000001010000000800000002)

private theorem key823198208_slice0 : cauchyMapAt8 823198208 c4Blocks d2c3Map = poly53 := (CompiledRows.c4Check 823198208).trans (by decide +kernel)

private def poly54 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000100000000071000000100000007001001000000000700100001)

private theorem key823198208_slice1 : cauchyMapAt8 823198208 P5Blocks negD2c2Map = poly54 := (CompiledRows.P5Check 823198208).trans (by decide +kernel)

private def poly55 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7200000000000000f10100000000000071000010000000007100000010000000700200000000000070010010000000007001000010000000700000101)

private theorem key823198208_slice2 : cauchyMapAt8 823198208 l5Blocks negL5Map = poly55 := (CompiledRows.l5Check 823198208).trans (by decide +kernel)

private theorem key823198208_slice3 : cauchyMapAt8 823198208 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823198208).trans (by decide +kernel)

private def poly56 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x81100000000000008100100000000001010000100000000101000000100000008011000000000000601000100000000060100000100000008001100000000001000100100000000100010000100000006000101000000000600010001000000080000020000000018000001010000000800000002)

private theorem key823198208_sum : mergeRows8 32 [poly53, poly54, poly55, poly3] = poly56 := by decide +kernel

private theorem key823198208_sign : coefficientCheck8 poly56 = true := by decide +kernel

private theorem key823198208 : checkKey 823198208 = true :=
  checkSlices key823198208_slice0 key823198208_slice1 key823198208_slice2 key823198208_slice3 key823198208_sum key823198208_sign

private def poly57 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x201000000000000006010000000000002000100000000000060001000000000020000001000000000c000000100000001000000001)

private theorem key823198209_slice0 : cauchyMapAt8 823198209 c4Blocks d2c3Map = poly57 := (CompiledRows.c4Check 823198209).trans (by decide +kernel)

private theorem key823198209_slice1 : cauchyMapAt8 823198209 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 823198209).trans (by decide +kernel)

private def poly58 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x71000000000000007001000000000000700000100)

private theorem key823198209_slice2 : cauchyMapAt8 823198209 l5Blocks negL5Map = poly58 := (CompiledRows.l5Check 823198209).trans (by decide +kernel)

private theorem key823198209_slice3 : cauchyMapAt8 823198209 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823198209).trans (by decide +kernel)

private def poly59 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1810000000000000060100000000000010001000000000000600010000000000180000010000000004000000100000001000000001)

private theorem key823198209_sum : mergeRows8 32 [poly57, poly10, poly58, poly3] = poly59 := by decide +kernel

private theorem key823198209_sign : coefficientCheck8 poly59 = true := by decide +kernel

private theorem key823198209 : checkKey 823198209 = true :=
  checkSlices key823198209_slice0 key823198209_slice1 key823198209_slice2 key823198209_slice3 key823198209_sum key823198209_sign

private theorem batch25 : Checked [823198210, 823198224, 823198225, 823198464, 823198465] := checkedRun (by decide +kernel)

private def poly60 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x402100000000000060200010000000006020000010000001001100100000000100110000100000008010002000000002001000101000000080100000200000004001002000000000c00100101000000040010000200000008000002010000000800000102)

private theorem key823201792_slice0 : cauchyMapAt8 823201792 c4Blocks d2c3Map = poly60 := (CompiledRows.c4Check 823201792).trans (by decide +kernel)

private def poly61 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x301100100000000030110000100000003001002000000000b001001010000000300100002)

private theorem key823201792_slice1 : cauchyMapAt8 823201792 P5Blocks negD2c2Map = poly61 := (CompiledRows.P5Check 823201792).trans (by decide +kernel)

private def poly62 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30110010000000003011000010000000701000101)

private theorem key823201792_slice2 : cauchyMapAt8 823201792 l5Blocks negL5Map = poly62 := (CompiledRows.l5Check 823201792).trans (by decide +kernel)

private theorem key823201792_slice3 : cauchyMapAt8 823201792 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823201792).trans (by decide +kernel)

private def poly63 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x402100000000000060200010000000006020000010000000801100100000000080110000100000008010002000000001801000101000000080100000200000008000002010000000800000102)

private theorem key823201792_sum : mergeRows8 32 [poly60, poly61, poly62, poly3] = poly63 := by decide +kernel

private theorem key823201792_sign : coefficientCheck8 poly63 = true := by decide +kernel

private theorem key823201792 : checkKey 823201792 = true :=
  checkSlices key823201792_slice0 key823201792_slice1 key823201792_slice2 key823201792_slice3 key823201792_sum key823201792_sign

private def poly64 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x602000000000000100110000000000020010001000000000c0100001000000010010000010000000c001001000000000600100010000000080010000100000008000002000000000e0000011000000010000001010000000800000011)

private theorem key823201793_slice0 : cauchyMapAt8 823201793 c4Blocks d2c3Map = poly64 := (CompiledRows.c4Check 823201793).trans (by decide +kernel)

private def poly65 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x30110000000000007010000100000000b001001000000000300100010000000070010000100000007000001100000000300000011)

private theorem key823201793_slice1 : cauchyMapAt8 823201793 P5Blocks negD2c2Map = poly65 := (CompiledRows.P5Check 823201793).trans (by decide +kernel)

private def poly66 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100000000000070100010000000003001000100000000300000110)

private theorem key823201793_slice2 : cauchyMapAt8 823201793 l5Blocks negL5Map = poly66 := (CompiledRows.l5Check 823201793).trans (by decide +kernel)

private def poly67 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb100010000000000200100010)

private theorem key823201793_slice3 : cauchyMapAt8 823201793 P6m6N6Blocks W0Map = poly67 := (CompiledRows.P6m6N6Check 823201793).trans (by decide +kernel)

private def poly68 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb10001000000000060200000000000008011000000000001801000100000000040100001000000010010000010000000800000200000000020000011000000010000001010000000400000011)

private theorem key823201793_sum : mergeRows8 32 [poly64, poly65, poly66, poly67] = poly68 := by decide +kernel

private theorem key823201793_sign : coefficientCheck8 poly68 = true := by decide +kernel

private theorem key823201793 : checkKey 823201793 = true :=
  checkSlices key823201793_slice0 key823201793_slice1 key823201793_slice2 key823201793_slice3 key823201793_sum key823201793_sign

private theorem batch28 : Checked [823201794] := checkedRun (by decide +kernel)

private def poly69 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x602000000000000100110000000000008010010000000001001000100000000040100001000000020010000010000000600101000000000080010010000000002001000100000000c0010000100000006000011000000000c000010010000000400000110000000100000010100000006000000110000000800000002)

private theorem key823201808_slice0 : cauchyMapAt8 823201808 c4Blocks d2c3Map = poly69 := (CompiledRows.c4Check 823201808).trans (by decide +kernel)

private def poly70 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3011000000000000301001000000000070100001000000007001001000000000b0010000100000003000001100000000300000011)

private theorem key823201808_slice1 : cauchyMapAt8 823201808 P5Blocks negD2c2Map = poly70 := (CompiledRows.P5Check 823201808).trans (by decide +kernel)

private def poly71 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30110000000000007010000010000000300101000000000030010001000000003000010010000000300000011)

private theorem key823201808_slice2 : cauchyMapAt8 823201808 l5Blocks negL5Map = poly71 := (CompiledRows.l5Check 823201808).trans (by decide +kernel)

private theorem key823201808_slice3 : cauchyMapAt8 823201808 P6m6N6Blocks W0Map = poly67 := (CompiledRows.P6m6N6Check 823201808).trans (by decide +kernel)

private def poly72 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xb10001000000000060200000000000008011000000000000401001000000000100100010000000003010000100000001801000001000000020010100000000006000011000000000800001001000000100000010100000001000000110000000800000002)

private theorem key823201808_sum : mergeRows8 32 [poly69, poly70, poly71, poly67] = poly72 := by decide +kernel

private theorem key823201808_sign : coefficientCheck8 poly72 = true := by decide +kernel

private theorem key823201808 : checkKey 823201808 = true :=
  checkSlices key823201808_slice0 key823201808_slice1 key823201808_slice2 key823201808_slice3 key823201808_sum key823201808_sign

private def poly73 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x20010000000000000c001000000000000c00001000000000100000010000000014000000100000001000000001)

private theorem key823201809_slice0 : cauchyMapAt8 823201809 c4Blocks d2c3Map = poly73 := (CompiledRows.c4Check 823201809).trans (by decide +kernel)

private theorem key823201809_slice1 : cauchyMapAt8 823201809 P5Blocks negD2c2Map = poly50 := (CompiledRows.P5Check 823201809).trans (by decide +kernel)

private def poly74 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70100000000000003000010000000000700000010)

private theorem key823201809_slice2 : cauchyMapAt8 823201809 l5Blocks negL5Map = poly74 := (CompiledRows.l5Check 823201809).trans (by decide +kernel)

private theorem key823201809_slice3 : cauchyMapAt8 823201809 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823201809).trans (by decide +kernel)

private def poly75 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x1801000000000000080000100000000010000001000000001000000001)

private theorem key823201809_sum : mergeRows8 32 [poly73, poly50, poly74, poly3] = poly75 := by decide +kernel

private theorem key823201809_sign : coefficientCheck8 poly75 = true := by decide +kernel

private theorem key823201809 : checkKey 823201809 = true :=
  checkSlices key823201809_slice0 key823201809_slice1 key823201809_slice2 key823201809_slice3 key823201809_sum key823201809_sign

private theorem batch31 : Checked [823201810, 823201824, 823201825] := checkedRun (by decide +kernel)

private def poly76 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x81100000000000008101000000000001010000100000000101000000100000010011000000000000c010001000000000c01000001000000080020000000000020001001000000002000100001000000080000020000000020000001010000000800000002)

private theorem key823202048_slice0 : cauchyMapAt8 823202048 c4Blocks d2c3Map = poly76 := (CompiledRows.c4Check 823202048).trans (by decide +kernel)

private def poly77 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000031000000100000007001001000000000700100001)

private theorem key823202048_slice1 : cauchyMapAt8 823202048 P5Blocks negD2c2Map = poly77 := (CompiledRows.P5Check 823202048).trans (by decide +kernel)

private def poly78 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x710100000000000031000010000000003100000010000000700200000000000070010010000000007001000010000000700000101)

private theorem key823202048_slice2 : cauchyMapAt8 823202048 l5Blocks negL5Map = poly78 := (CompiledRows.l5Check 823202048).trans (by decide +kernel)

private theorem key823202048_slice3 : cauchyMapAt8 823202048 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823202048).trans (by decide +kernel)

private def poly79 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x8110000000000000810000100000000081000000100000010011000000000000c010001000000000c0100000100000010001001000000001000100001000000080000020000000018000001010000000800000002)

private theorem key823202048_sum : mergeRows8 32 [poly76, poly77, poly78, poly3] = poly79 := by decide +kernel

private theorem key823202048_sign : coefficientCheck8 poly79 = true := by decide +kernel

private theorem key823202048 : checkKey 823202048 = true :=
  checkSlices key823202048_slice0 key823202048_slice1 key823202048_slice2 key823202048_slice3 key823202048_sum key823202048_sign

private def poly80 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10100000000000000c01000000000000200010000000000020000001000000000c000000100000001000000001)

private theorem key823202049_slice0 : cauchyMapAt8 823202049 c4Blocks d2c3Map = poly80 := (CompiledRows.c4Check 823202049).trans (by decide +kernel)

private theorem key823202049_slice1 : cauchyMapAt8 823202049 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 823202049).trans (by decide +kernel)

private def poly81 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31000000000000007001000000000000700000100)

private theorem key823202049_slice2 : cauchyMapAt8 823202049 l5Blocks negL5Map = poly81 := (CompiledRows.l5Check 823202049).trans (by decide +kernel)

private theorem key823202049_slice3 : cauchyMapAt8 823202049 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 823202049).trans (by decide +kernel)

private def poly82 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc100000000000000c010000000000001000100000000000180000010000000004000000100000001000000001)

private theorem key823202049_sum : mergeRows8 32 [poly80, poly10, poly81, poly3] = poly82 := by decide +kernel

private theorem key823202049_sign : coefficientCheck8 poly82 = true := by decide +kernel

private theorem key823202049 : checkKey 823202049 = true :=
  checkSlices key823202049_slice0 key823202049_slice1 key823202049_slice2 key823202049_slice3 key823202049_sum key823202049_sign

private theorem batch34 : Checked [823202050, 823202064, 823202065, 823202080, 823202304] := checkedRun (by decide +kernel)

private theorem batch35 : Checked [823202305, 823202320, 823263232, 823263233, 823263234] := checkedRun (by decide +kernel)

private theorem batch36 : Checked [823263248, 823263249, 823263488, 823263489, 823263490] := checkedRun (by decide +kernel)

private theorem batch37 : Checked [823263504, 823263505, 823263744, 823263745, 823267328] := checkedRun (by decide +kernel)

private theorem batch38 : Checked [823267329, 823267330, 823267344, 823267345, 823267584] := checkedRun (by decide +kernel)

private theorem batch39 : Checked [823267585, 823267600] := checkedRun (by decide +kernel)

private def poly83 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x20400010000000008030101000000000c030002000000000c03000101000000180201020000000018020101010000000c0200030000000024020002010000000c020001020000000801010300000000180101020100000002010004000000000c010003010000000c01000202)

private theorem key838860800_slice0 : cauchyMapAt8 838860800 c4Blocks d2c3Map = poly83 := (CompiledRows.c4Check 838860800).trans (by decide +kernel)

private theorem key838860800_slice1 : cauchyMapAt8 838860800 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 838860800).trans (by decide +kernel)

private def poly84 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x303000200000000070201020000000003020003000000000b02000201)

private theorem key838860800_slice2 : cauchyMapAt8 838860800 l5Blocks negL5Map = poly84 := (CompiledRows.l5Check 838860800).trans (by decide +kernel)

private theorem key838860800_slice3 : cauchyMapAt8 838860800 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838860800).trans (by decide +kernel)

private def poly85 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x204000100000000080301010000000008030002000000000c0300010100000010020102000000001802010101000000080200030000000018020002010000000c020001020000000801010300000000180101020100000002010004000000000c010003010000000c01000202)

private theorem key838860800_sum : mergeRows8 32 [poly83, poly3, poly84, poly3] = poly85 := by decide +kernel

private theorem key838860800_sign : coefficientCheck8 poly85 = true := by decide +kernel

private theorem key838860800 : checkKey 838860800 = true :=
  checkSlices key838860800_slice0 key838860800_slice1 key838860800_slice2 key838860800_slice3 key838860800_sum key838860800_sign

private def poly86 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc030001000000000403000010000000180201010000000008020100100000002402000200000000180200011000000018020001010000000602000011000000180101020000000018010101100000000c01000300000000180100021000000018010002010000001201000111000000080001021000000004000003100000000600000211)

private theorem key838860801_slice0 : cauchyMapAt8 838860801 c4Blocks d2c3Map = poly86 := (CompiledRows.c4Check 838860801).trans (by decide +kernel)

private def poly87 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x702000110000000070101011000000007010002100000000501000111)

private theorem key838860801_slice1 : cauchyMapAt8 838860801 P5Blocks negD2c2Map = poly87 := (CompiledRows.P5Check 838860801).trans (by decide +kernel)

private def poly88 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xb0200020000000007020001100000000701000210)

private theorem key838860801_slice2 : cauchyMapAt8 838860801 l5Blocks negL5Map = poly88 := (CompiledRows.l5Check 838860801).trans (by decide +kernel)

private theorem key838860801_slice3 : cauchyMapAt8 838860801 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838860801).trans (by decide +kernel)

private def poly89 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc030001000000000403000010000000180201010000000008020100100000001802000200000000080200011000000018020001010000000602000011000000180101020000000010010101100000000c01000300000000080100021000000018010002010000000c01000111000000080001021000000004000003100000000600000211)

private theorem key838860801_sum : mergeRows8 32 [poly86, poly87, poly88, poly3] = poly89 := by decide +kernel

private theorem key838860801_sign : coefficientCheck8 poly89 = true := by decide +kernel

private theorem key838860801 : checkKey 838860801 = true :=
  checkSlices key838860801_slice0 key838860801_slice1 key838860801_slice2 key838860801_slice3 key838860801_sum key838860801_sign

private theorem batch42 : Checked [838860802] := checkedRun (by decide +kernel)

private def poly90 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x260200110000000018020010010000002402000200000000140200011000000048020001010000000c020000110000000c0200000200000028010111000000001801011001000000180101020000000018010101100000003001010101000000100101001100000018010012000000003c010011010000000c01001002000000080100030000000010010002100000002401000201000000200100011100000018010001020000000601000012000000080001120000000018000111010000000800010210000000100001011100000002000013000000000c000012010000000c00001102000000020000031000000008000002110000000600000112) ++ wordPoly (nat_lit 10) (nat_lit 0x20400000000000008030100000000000803001000000000180300010000000004030000100000000c030000010000001002011000000000300201010000000008020100100000001802010001))

private theorem key838860816_slice0 : cauchyMapAt8 838860816 c4Blocks d2c3Map = poly90 := (CompiledRows.c4Check 838860816).trans (by decide +kernel)

private def poly91 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x70300100000000007030000100000000f020110000000000f020100100000001102001100000000170200100100000011020001100000000f020000110000000f0101110000000017010110010000000f010101100000000f01010011000000070100120000000017010011010000000b0100100200000007010002100000000f010001110000000501000012)

private theorem key838860816_slice1 : cauchyMapAt8 838860816 P5Blocks negD2c2Map = poly91 := (CompiledRows.P5Check 838860816).trans (by decide +kernel)

private def poly92 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x7030001000000000f020101000000000f020011000000000b02000200000000070200011000000017020001010000000f010111000000000f010101100000000701001200000000170100110100000007010002100000000f01000111)

private theorem key838860816_slice2 : cauchyMapAt8 838860816 l5Blocks negL5Map = poly92 := (CompiledRows.l5Check 838860816).trans (by decide +kernel)

private theorem key838860816_slice3 : cauchyMapAt8 838860816 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838860816).trans (by decide +kernel)

private def poly93 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x803010000000000100300010000000003030000100000000c03000001000000200201010000000007020100100000001802010001000000040200110000000018020002000000000502000110000000300200010100000003020000110000000c02000002000000080101110000000018010102000000000701010110000000300101010100000008010012000000000c01001101000000080100030000000024010002010000001801000102000000080001120000000018000111010000000800010210000000100001011100000002000013000000000c000012010000000c00001102000000020000031000000008000002110000000600000112) ++ wordPoly (nat_lit 1) (nat_lit 0x204000000))

private theorem key838860816_sum : mergeRows8 32 [poly90, poly91, poly92, poly3] = poly93 := by decide +kernel

private theorem key838860816_sign : coefficientCheck8 poly93 = true := by decide +kernel

private theorem key838860816 : checkKey 838860816 = true :=
  checkSlices key838860816_slice0 key838860816_slice1 key838860816_slice2 key838860816_slice3 key838860816_sum key838860816_sign

private def poly94 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0xc03000000000000180201000000000018020010000000004802000100000000240200001000000018020000010000001801011000000000300101010000000028010100100000003c01001100000000100100101000000018010010010000002401000200000000500100011000000030010001010000000a010000200000001e0100001100000018000111000000000800011010000000200001011000000008000100200000000c000012000000000c00001110000000180000110100000006000010110000001400000210000000080000012000000018000001110000000400000021)

private theorem key838860817_slice0 : cauchyMapAt8 838860817 c4Blocks d2c3Map = poly94 := (CompiledRows.c4Check 838860817).trans (by decide +kernel)

private def poly95 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x170200100000000017020000100000001701011000000000170101001000000017010011000000000b0100101000000017010010010000001f0100011000000001010000200000001101000011000000070001101000000007000011100000000500001011)

private theorem key838860817_slice1 : cauchyMapAt8 838860817 P5Blocks negD2c2Map = poly95 := (CompiledRows.P5Check 838860817).trans (by decide +kernel)

private def poly96 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x17020001000000000702000010000000170100110000000007010010100000001f01000110000000070100002000000007000011100000000700000120)

private theorem key838860817_slice2 : cauchyMapAt8 838860817 l5Blocks negL5Map = poly96 := (CompiledRows.l5Check 838860817).trans (by decide +kernel)

private def poly97 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x401001010)

private theorem key838860817_slice3 : cauchyMapAt8 838860817 P6m6N6Blocks W0Map = poly97 := (CompiledRows.P6m6N6Check 838860817).trans (by decide +kernel)

private def poly98 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xc030000000000001802010000000000300200010000000004020000100000001802000001000000300101010000000010010100100000000c010011000000002401000200000000100100011000000030010001010000000c010000110000001800011100000000200001011000000008000100200000000c0000120000000003000011100000001800001101000000140000021000000018000001110000000400000021)

private theorem key838860817_sum : mergeRows8 32 [poly94, poly95, poly96, poly97] = poly98 := by decide +kernel

private theorem key838860817_sign : coefficientCheck8 poly98 = true := by decide +kernel

private theorem key838860817 : checkKey 838860817 = true :=
  checkSlices key838860817_slice0 key838860817_slice1 key838860817_slice2 key838860817_slice3 key838860817_sum key838860817_sign

private theorem batch45 : Checked [838860818] := checkedRun (by decide +kernel)

private def poly99 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x28010110000000001801010100000000180101001000000018010100010000000e0100200000000030010011000000000e010010100000003c010010010000000c0100020000000020010001100000002401000101000000020100002000000020010000110000000c0100000200000008000120000000001000011100000000080001101000000018000110010000001000010110000000100001001100000006000021000000000c000020010000000600001200000000080000111000000018000011010000000c000010110000000c0000100200000006000002100000000200000120000000100000011100000002000000210000000600000012) ++ wordPoly (nat_lit 6) (nat_lit 0xc0300000000000018020100000000002602001000000000240200010000000014020000100000002402000001))

private theorem key838860832_slice0 : cauchyMapAt8 838860832 c4Blocks d2c3Map = poly99 := (CompiledRows.c4Check 838860832).trans (by decide +kernel)

private def poly100 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x110200100000000011020000100000000f010110000000000f0101001000000001010020000000000f01001100000000010100101000000017010010010000000f010001100000000f01000011)

private theorem key838860832_slice1 : cauchyMapAt8 838860832 P5Blocks negD2c2Map = poly100 := (CompiledRows.P5Check 838860832).trans (by decide +kernel)

private def poly101 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x30300000000000007020100000000000f020010000000000b0200010000000007020000100000000b020000010000000f010110000000000f010100100000000b010020000000000f010011000000000f0100101000000017010010010000000f0100011000000003010000200000000f0100001100000007000120000000000f00011010000000070001002000000003000021000000000b0000200100000007000011100000000f0000101100000003000001200000000300000021)

private theorem key838860832_slice2 : cauchyMapAt8 838860832 l5Blocks negL5Map = poly101 := (CompiledRows.l5Check 838860832).trans (by decide +kernel)

private theorem key838860832_slice3 : cauchyMapAt8 838860832 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838860832).trans (by decide +kernel)

private def poly102 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x100201000000000004020010000000001802000100000000050200001000000018020000010000000801011000000000180101010000000007010100100000001801010001000000100100110000000003010010100000000c010010010000000c01000200000000240100010100000001010000200000000c0100000200000010000111000000000700011010000000180001100100000010000101100000000700010020000000100001001100000002000021000000000600001200000000180000110100000003000010110000000c0000100200000006000002100000000100000120000000100000011100000001000000210000000600000012) ++ wordPoly (nat_lit 1) (nat_lit 0x803000000))

private theorem key838860832_sum : mergeRows8 32 [poly99, poly100, poly101, poly3] = poly102 := by decide +kernel

private theorem key838860832_sign : coefficientCheck8 poly102 = true := by decide +kernel

private theorem key838860832 : checkKey 838860832 = true :=
  checkSlices key838860832_slice0 key838860832_slice1 key838860832_slice2 key838860832_slice3 key838860832_sum key838860832_sign

private def poly103 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x240200000000000018010100000000003c01001000000000240100010000000038010000100000001801000001000000180001100000000018000100100000000c000020000000001800001100000000180000101000000018000010010000001c000001100000000a000000200000001200000011)

private theorem key838860833_slice0 : cauchyMapAt8 838860833 c4Blocks d2c3Map = poly103 := (CompiledRows.c4Check 838860833).trans (by decide +kernel)

private def poly104 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x170100100000000017010000100000000700001010)

private theorem key838860833_slice1 : cauchyMapAt8 838860833 P5Blocks negD2c2Map = poly104 := (CompiledRows.P5Check 838860833).trans (by decide +kernel)

private def poly105 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xb02000000000000170100100000000017010000100000000b0000200000000017000010100000000b00000020)

private theorem key838860833_slice2 : cauchyMapAt8 838860833 l5Blocks negL5Map = poly105 := (CompiledRows.l5Check 838860833).trans (by decide +kernel)

private theorem key838860833_slice3 : cauchyMapAt8 838860833 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838860833).trans (by decide +kernel)

private def poly106 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x180200000000000018010100000000000c01001000000000240100010000000008010000100000001801000001000000180001100000000018000100100000001800001100000000070000101000000018000010010000001c0000011000000001000000200000001200000011)

private theorem key838860833_sum : mergeRows8 32 [poly103, poly104, poly105, poly3] = poly106 := by decide +kernel

private theorem key838860833_sign : coefficientCheck8 poly106 = true := by decide +kernel

private theorem key838860833 : checkKey 838860833 = true :=
  checkSlices key838860833_slice0 key838860833_slice1 key838860833_slice2 key838860833_slice3 key838860833_sum key838860833_sign

private theorem batch48 : Checked [838860834] := checkedRun (by decide +kernel)

private def poly107 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0xc0200000000000008010100000000001801001000000000080100010000000010010000100000000c01000001000000080001100000000008000100100000000600002000000000060000110000000008000010100000000c00001001000000060000011000000002000000200000000800000011)

private theorem key838860848_slice0 : cauchyMapAt8 838860848 c4Blocks d2c3Map = poly107 := (CompiledRows.c4Check 838860848).trans (by decide +kernel)

private def poly108 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7010010000000000701000010)

private theorem key838860848_slice1 : cauchyMapAt8 838860848 P5Blocks negD2c2Map = poly108 := (CompiledRows.P5Check 838860848).trans (by decide +kernel)

private def poly109 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30200000000000007010010000000000701000010000000030000200000000007000010100000000300000020)

private theorem key838860848_slice2 : cauchyMapAt8 838860848 l5Blocks negL5Map = poly109 := (CompiledRows.l5Check 838860848).trans (by decide +kernel)

private theorem key838860848_slice3 : cauchyMapAt8 838860848 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838860848).trans (by decide +kernel)

private def poly110 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x8020000000000000801010000000000080100100000000008010001000000000c0100000100000008000110000000000800010010000000020000200000000006000011000000000c00001001000000060000011000000001000000200000000800000011)

private theorem key838860848_sum : mergeRows8 32 [poly107, poly108, poly109, poly3] = poly110 := by decide +kernel

private theorem key838860848_sign : coefficientCheck8 poly110 = true := by decide +kernel

private theorem key838860848 : checkKey 838860848 = true :=
  checkSlices key838860848_slice0 key838860848_slice1 key838860848_slice2 key838860848_slice3 key838860848_sum key838860848_sign

private theorem batch50 : Checked [838860849, 838860864] := checkedRun (by decide +kernel)

private def poly111 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1810010101000000081000030000000018100002010000000c1000010200000002031000000000000803000100000000060211000000000012021001000000000c021000010000001802010100000000240200020000000024020001010000001e0111010000000012011100010000001a0110020000000030011001010000000c01100002000000300101020000000030010101010000001801000300000000480100020100000018010001020000000c001102000000001200110101000000060010030000000012001002010000000c001001020000000800010300000000180001020100000002000004000000000c000003010000000c00000202) ++ wordPoly (nat_lit 10) (nat_lit 0x213000000000000081201000000000018120001000000000c120000010000002811010100000000181101000100000026110002000000003c110001010000000c110000020000001010010200))

private theorem key838861056_slice0 : cauchyMapAt8 838861056 c4Blocks d2c3Map = poly111 := (CompiledRows.c4Check 838861056).trans (by decide +kernel)

private def poly112 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x7120001000000000f11010100000000111100020000000017110001010000000f100102000000001710010101000000071000030000000017100002010000000b1000010200000007021001000000000b01110100000000110110020000000017011001010000000b001102000000001100110101000000070010030000000017001002010000000b00100102)

private theorem key838861056_slice1 : cauchyMapAt8 838861056 P5Blocks negD2c2Map = poly112 := (CompiledRows.P5Check 838861056).trans (by decide +kernel)

private def poly113 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x7120001000000000f110101000000000f11000200000000171100010100000007021001000000000b020002000000000b011101000000000b0110020000000017011001010000000f0101020000000007010003000000001701000201)

private theorem key838861056_slice2 : cauchyMapAt8 838861056 l5Blocks negL5Map = poly113 := (CompiledRows.l5Check 838861056).trans (by decide +kernel)

private theorem key838861056_slice3 : cauchyMapAt8 838861056 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861056).trans (by decide +kernel)

private def poly114 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x81201000000000008120001000000000c120000010000000811010100000000181101000100000004110002000000000c110001010000000c1100000200000002031000000000000803000100000000060211000000000002021001000000000c021000010000001802010100000000180200020000000024020001010000000601110100000000120111000100000003011002000000000c0110000200000020010102000000003001010101000000100100030000000030010002010000001801000102000000010010030000000005001002010000000800010300000000180001020100000002000004000000000c000003010000000c00000202) ++ wordPoly (nat_lit 1) (nat_lit 0x213000000))

private theorem key838861056_sum : mergeRows8 32 [poly111, poly112, poly113, poly3] = poly114 := by decide +kernel

private theorem key838861056_sign : coefficientCheck8 poly114 = true := by decide +kernel

private theorem key838861056 : checkKey 838861056 = true :=
  checkSlices key838861056_slice0 key838861056_slice1 key838861056_slice2 key838861056_slice3 key838861056_sum key838861056_sign

private def poly115 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18110000010000001810010100000000081001001000000018100002000000000e10000110000000181000010100000006100000110000000c0210000000000024020001000000000c020000100000001201110000000000300110010000000008011000100000001801100001000000300101010000000010010100100000004801000200000000300100011000000030010001010000000c010000110000001200110100000000060011001000000012001002000000000a0010011000000018001001010000000600100011000000180001020000000018000101100000000c00000300000000180000021000000018000002010000001200000111) ++ wordPoly (nat_lit 4) (nat_lit 0xc1200000000000018110100000000003c110001000000000a11000010))

private theorem key838861057_slice0 : cauchyMapAt8 838861057 c4Blocks d2c3Map = poly115 := (CompiledRows.c4Check 838861057).trans (by decide +kernel)

private def poly116 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x17110001000000001710010100000000171000020000000001100001100000001710000101000000170110010000000007011000100000000f01000110000000110011010000000005001100100000001700100200000000090010011000000017001001010000000500100011000000070001011000000007000002100000000500000111)

private theorem key838861057_slice1 : cauchyMapAt8 838861057 P5Blocks negD2c2Map = poly116 := (CompiledRows.P5Check 838861057).trans (by decide +kernel)

private def poly117 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x1711000100000000071100001000000007100001100000001701100100000000070110001000000017010002000000000f0100011000000007001001100000000700000210)

private theorem key838861057_slice2 : cauchyMapAt8 838861057 l5Blocks negL5Map = poly117 := (CompiledRows.l5Check 838861057).trans (by decide +kernel)

private def poly118 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x400100110)

private theorem key838861057_slice3 : cauchyMapAt8 838861057 P6m6N6Blocks W0Map = poly118 := (CompiledRows.P6m6N6Check 838861057).trans (by decide +kernel)

private def poly119 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0xc1200000000000018110100000000000c11000100000000021100001000000018110000010000000810010010000000041000011000000006100000110000000c0210000000000024020001000000000c02000010000000120111000000000007011000100000001801100001000000300101010000000010010100100000003001000200000000100100011000000030010001010000000c0100001100000005001002000000000300100110000000180001020000000010000101100000000c00000300000000080000021000000018000002010000000c00000111)

private theorem key838861057_sum : mergeRows8 32 [poly115, poly116, poly117, poly118] = poly119 := by decide +kernel

private theorem key838861057_sign : coefficientCheck8 poly119 = true := by decide +kernel

private theorem key838861057 : checkKey 838861057 = true :=
  checkSlices key838861057_slice0 key838861057_slice1 key838861057_slice2 key838861057_slice3 key838861057_sum key838861057_sign

private theorem batch53 : Checked [838861058] := checkedRun (by decide +kernel)

private def poly120 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240100100100000036010002000000002201000110000000600100010100000014010000110000000c010000020000000c001110000000001200110100000000060011001000000012001100010000000c0010110000000012001010010000000e0010020000000006001001100000001e0010010100000008001000110000000c00100002000000200001110000000018000110010000001000010200000000180001011000000018000101010000001000010011000000120000120000000030000011010000000c0000100200000006000003000000000e0000021000000018000002010000001c000001110000000c000001020000000600000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x141100100000000038110001000000000a11000010000000301100000100000010100110000000001810010100000000081001001000000018100100010000001410001100000000181000100100000012100002000000000c1000011000000024100001010000000c100000110000000c1000000200000006030000000000000e021000000000001002010000000000120200100000000036020001000000000a02000010000000180200000100000018011100000000000e01101000000000280110010000000006011000100000002a0110000100000018010110000000004001010100000000100101001000000018010100010000003801001100) ++ wordPoly (nat_lit 2) (nat_lit 0x12120000000000002011010000)))

private theorem key838861072_slice0 : cauchyMapAt8 838861072 c4Blocks d2c3Map = poly120 := (CompiledRows.c4Check 838861072).trans (by decide +kernel)

private def poly121 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x111001000000000111100010000000001110000100000000f1001010000000001100011000000000f1000020000000017100001010000000f020010000000000f020000100000000201101000000000110110010000000002011000100000000f010110000000000f010100100000001101001100000000170100100100000011010001100000000f010000110000000b0011010000000001001011000000000f001002000000001700100101)

private theorem key838861072_slice1 : cauchyMapAt8 838861072 P5Blocks negD2c2Map = poly121 := (CompiledRows.P5Check 838861072).trans (by decide +kernel)

private def poly122 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x71100001000000017110000010000000f100110000000000f100100100000000f1000110000000017100010010000000f100001100000000f1000001100000007021000000000000f020001000000000b011100000000000f011010000000001301100100000000070110001000000017011000010000000f0101010000000017010011000000000f010002000000000f0100011000000017010001010000000b001110000000000b001100100000000b0010110000000017001010010000000b001001100000000f001000110000000f000111000000000f000101100000000700001200000000170000110100000007000002100000000f00000111) ++ wordPoly (nat_lit 4) (nat_lit 0x7120000000000000f110100000000000f110010000000001711000100))

private theorem key838861072_slice2 : cauchyMapAt8 838861072 l5Blocks negL5Map = poly122 := (CompiledRows.l5Check 838861072).trans (by decide +kernel)

private theorem key838861072_slice3 : cauchyMapAt8 838861072 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861072).trans (by decide +kernel)

private def poly123 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18010100010000000e010011000000000c010010010000002601000200000000480100010100000004010000110000000c010000020000000600110100000000050011001000000012001100010000000100101100000000050010100100000001001002000000000500100110000000060010010100000007001000110000000c001000020000001000011100000000180001100100000010000102000000000800010110000000180001010100000010000100110000000a0000120000000018000011010000000c000010020000000600000300000000060000021000000018000002010000000c000001110000000c000001020000000600000012) ++ wordPoly (nat_lit 26) (nat_lit 0xa12000000000000101101000000000002110010000000000e1100010000000018110000010000000810010100000000071001001000000018100100010000000210001100000000021000020000000003100001100000000c1000010100000003100000110000000c1000000200000006030000000000000602100000000000100201000000000002020010000000002602000100000000050200001000000018020000010000000c011100000000000201100100000000120110000100000008010110000000003001010100))

private theorem key838861072_sum : mergeRows8 32 [poly120, poly121, poly122, poly3] = poly123 := by decide +kernel

private theorem key838861072_sign : coefficientCheck8 poly123 = true := by decide +kernel

private theorem key838861072 : checkKey 838861072 = true :=
  checkSlices key838861072_slice0 key838861072_slice1 key838861072_slice2 key838861072_slice3 key838861072_sum key838861072_sign

private def poly124 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x30110000000000001810010000000000181000100000000024100001000000001610000010000000181000000100000018020000000000002a0110000000000018010100000000002401001000000000600100010000000038010000100000001801000001000000120011000000000012001010000000001e001001000000001000100010000000180010000100000018000110000000001800010100000000200001001000000030000011000000000c00001010000000180000100100000018000002000000004000000110000000180000010100000008000000200000001800000011)

private theorem key838861073_slice0 : cauchyMapAt8 838861073 c4Blocks d2c3Map = poly124 := (CompiledRows.c4Check 838861073).trans (by decide +kernel)

private def poly125 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1710000100000000170100100000000017010000100000001700100100000000070010001000000007000010100000000700000110)

private theorem key838861073_slice1 : cauchyMapAt8 838861073 P5Blocks negD2c2Map = poly125 := (CompiledRows.P5Check 838861073).trans (by decide +kernel)

private def poly126 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x171100000000000017100010000000001710000010000000170110000000000017010001000000000701000010000000170010100000000017001000100000001700001100000000070000101000000017000001100000000700000020)

private theorem key838861073_slice2 : cauchyMapAt8 838861073 l5Blocks negL5Map = poly126 := (CompiledRows.l5Check 838861073).trans (by decide +kernel)

private theorem key838861073_slice3 : cauchyMapAt8 838861073 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861073).trans (by decide +kernel)

private def poly127 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x181100000000000018100100000000000c10000100000000011000001000000018100000010000001802000000000000120110000000000018010100000000000c010010000000004801000100000000180100001000000018010000010000001200110000000000050010100000000006001001000000000f0010001000000018001000010000001800011000000000180001010000000020000100100000001800001100000000030000101000000018000010010000001800000200000000200000011000000018000001010000001800000011)

private theorem key838861073_sum : mergeRows8 32 [poly124, poly125, poly126, poly3] = poly127 := by decide +kernel

private theorem key838861073_sign : coefficientCheck8 poly127 = true := by decide +kernel

private theorem key838861073 : checkKey 838861073 = true :=
  checkSlices key838861073_slice0 key838861073_slice1 key838861073_slice2 key838861073_slice3 key838861073_sum key838861073_sign

private theorem batch56 : Checked [838861074] := checkedRun (by decide +kernel)

private def poly128 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x121100000000000008100100000000000c100010000000000c1000010000000008100000100000000c1000000100000012020000000000000e0110000000000010010100000000002401001000000000240100010000000018010000100000001801000001000000060011000000000008001010000000000a0010010000000004001000100000000c001000010000001000011000000000080001010000000010000100100000000600002000000000180000110000000008000010100000001800001001000000060000020000000014000001100000000c0000010100000002000000200000001000000011)

private theorem key838861088_slice0 : cauchyMapAt8 838861088 c4Blocks d2c3Map = poly128 := (CompiledRows.c4Check 838861088).trans (by decide +kernel)

private def poly129 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7100001000000000f010010000000000f010000100000000700100100)

private theorem key838861088_slice1 : cauchyMapAt8 838861088 P5Blocks negD2c2Map = poly129 := (CompiledRows.P5Check 838861088).trans (by decide +kernel)

private def poly130 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x71100000000000007100010000000000710000010000000030200000000000007011000000000000701001000000000070100010000000007010000100000000700101000000000070010001000000003000020000000000700001100000000070000101000000007000001100000000300000020)

private theorem key838861088_slice2 : cauchyMapAt8 838861088 l5Blocks negL5Map = poly130 := (CompiledRows.l5Check 838861088).trans (by decide +kernel)

private theorem key838861088_slice3 : cauchyMapAt8 838861088 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861088).trans (by decide +kernel)

private def poly131 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0xa110000000000000810010000000000041000100000000004100001000000000c100000010000000e02000000000000060110000000000010010100000000000c010010000000001c0100010000000018010000010000000600110000000000020010010000000003001000100000000c0010000100000010000110000000000800010100000000100001001000000002000020000000001000001100000000180000100100000006000002000000000c000001100000000c0000010100000001000000200000001000000011)

private theorem key838861088_sum : mergeRows8 32 [poly128, poly129, poly130, poly3] = poly131 := by decide +kernel

private theorem key838861088_sign : coefficientCheck8 poly131 = true := by decide +kernel

private theorem key838861088 : checkKey 838861088 = true :=
  checkSlices key838861088_slice0 key838861088_slice1 key838861088_slice2 key838861088_slice3 key838861088_sum key838861088_sign

private theorem batch58 : Checked [838861089, 838861104] := checkedRun (by decide +kernel)

private def poly132 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x301100010000000018110000010000000c10110000000000121010010000000012101000010000002810010100000000181001000100000026100002000000003c100001010000000c1000000200000006021000000000000c0200010000000002012000000000000c01110000000000240110010000000018011000010000001801010100000000240100020000000024010001010000000400210000000000040020010000000006002000010000001e0011010000000012001100010000001a0010020000000030001001010000000c00100002000000180001020000000018000101010000000c0000030000000024000002010000000c00000102) ++ wordPoly (nat_lit 7) (nat_lit 0x62100000000000008200100000000000e200001000000000c20000001000000061200000000000008111000000000001011010000))

private theorem key838861312_slice0 : cauchyMapAt8 838861312 c4Blocks d2c3Map = poly132 := (CompiledRows.c4Check 838861312).trans (by decide +kernel)

private def poly133 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x1200001000000000f110001000000000f10010100000000111000020000000017100001010000000f0110010000000002002001000000000b0011010000000011001002000000001700100101)

private theorem key838861312_slice1 : cauchyMapAt8 838861312 P5Blocks negD2c2Map = poly133 := (CompiledRows.P5Check 838861312).trans (by decide +kernel)

private def poly134 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x32100000000000007200100000000000b200001000000000b2000000100000007111000000000000f110001000000000b10110000000000131010010000000017101000010000000f100101000000000f10000200000000171000010100000003012000000000000f011001000000000b01000200000000030021000000000007002001000000000b002000010000000b001101000000000b001002000000001700100101000000070001020000000003000003000000000b00000201)

private theorem key838861312_slice2 : cauchyMapAt8 838861312 l5Blocks negL5Map = poly134 := (CompiledRows.l5Check 838861312).trans (by decide +kernel)

private theorem key838861312_slice3 : cauchyMapAt8 838861312 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861312).trans (by decide +kernel)

private def poly135 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x2210000000000000612000000000000101101000000000010110001000000001811000001000000011010010000000005101000010000000810010100000000181001000100000004100002000000000c100001010000000c1000000200000006021000000000000c0200010000000001012000000000000c0111000000000004011001000000001801100001000000180101010000000018010002000000002401000101000000010020010000000005002000010000000600110100000000120011000100000003001002000000000c0010000200000010000102000000001800010101000000080000030000000018000002010000000c00000102)

private theorem key838861312_sum : mergeRows8 32 [poly132, poly133, poly134, poly3] = poly135 := by decide +kernel

private theorem key838861312_sign : coefficientCheck8 poly135 = true := by decide +kernel

private theorem key838861312 : checkKey 838861312 = true :=
  checkSlices key838861312_slice0 key838861312_slice1 key838861312_slice2 key838861312_slice3 key838861312_sum key838861312_sign

private def poly136 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xc200000000000001811000000000000121010000000000018100100000000003c100001000000000a100000100000001810000001000000180110000000000024010001000000000c0100001000000006002000000000001200110000000000300010010000000008001000100000001800100001000000180001010000000008000100100000002400000200000000180000011000000018000001010000000600000011)

private theorem key838861313_slice0 : cauchyMapAt8 838861313 c4Blocks d2c3Map = poly136 := (CompiledRows.c4Check 838861313).trans (by decide +kernel)

private def poly137 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x1710000100000000170010010000000007001000100000000700000110)

private theorem key838861313_slice1 : cauchyMapAt8 838861313 P5Blocks negD2c2Map = poly137 := (CompiledRows.P5Check 838861313).trans (by decide +kernel)

private def poly138 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xb200000000000001710100000000000171000010000000007100000100000000b00200000000000170010010000000007001000100000000b000002000000000700000110)

private theorem key838861313_slice2 : cauchyMapAt8 838861313 l5Blocks negL5Map = poly138 := (CompiledRows.l5Check 838861313).trans (by decide +kernel)

private theorem key838861313_slice3 : cauchyMapAt8 838861313 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861313).trans (by decide +kernel)

private def poly139 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x1811000000000000051010000000000018100100000000000c1000010000000002100000100000001810000001000000180110000000000024010001000000000c010000100000000500200000000000120011000000000007001000100000001800100001000000180001010000000008000100100000001800000200000000080000011000000018000001010000000600000011)

private theorem key838861313_sum : mergeRows8 32 [poly136, poly137, poly138, poly3] = poly139 := by decide +kernel

private theorem key838861313_sign : coefficientCheck8 poly139 = true := by decide +kernel

private theorem key838861313 : checkKey 838861313 = true :=
  checkSlices key838861313_slice0 key838861313_slice1 key838861313_slice2 key838861313_slice3 key838861313_sum key838861313_sign

private theorem batch61 : Checked [838861314] := checkedRun (by decide +kernel)

private def poly140 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x6200000000000001811000000000000081010000000000010100100000000000c100010000000002410000100000000081000001000000018100000010000000602000000000000140110000000000008010100000000000c01001000000000240100010000000008010000100000000c0100000100000002002000000000000c0011000000000008001010000000001c001001000000000400100010000000180010000100000008000110000000001000010100000000080001001000000012000011000000000c0000100100000012000002000000000e0000011000000018000001010000000800000011)

private theorem key838861328_slice0 : cauchyMapAt8 838861328 c4Blocks d2c3Map = poly140 := (CompiledRows.c4Check 838861328).trans (by decide +kernel)

private def poly141 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf10000100000000070100100000000007010000100000000f00100100)

private theorem key838861328_slice1 : cauchyMapAt8 838861328 P5Blocks negD2c2Map = poly141 := (CompiledRows.P5Check 838861328).trans (by decide +kernel)

private def poly142 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x32000000000000007110000000000000710100000000000071000100000000007100001000000000710000010000000070110000000000007010001000000000300200000000000070010100000000007001001000000000700100010000000070000110000000003000002000000000700000110)

private theorem key838861328_slice2 : cauchyMapAt8 838861328 l5Blocks negL5Map = poly142 := (CompiledRows.l5Check 838861328).trans (by decide +kernel)

private theorem key838861328_slice3 : cauchyMapAt8 838861328 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861328).trans (by decide +kernel)

private def poly143 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x2200000000000001011000000000000101001000000000004100010000000000c10000100000000181000000100000006020000000000000c01100000000000080101000000000004010010000000001c010001000000000c0100000100000001002000000000000c001100000000000400100100000000030010001000000018001000010000000800011000000000100001010000000008000100100000000a000011000000000c000010010000000e00000200000000060000011000000018000001010000000800000011)

private theorem key838861328_sum : mergeRows8 32 [poly140, poly141, poly142, poly3] = poly143 := by decide +kernel

private theorem key838861328_sign : coefficientCheck8 poly143 = true := by decide +kernel

private theorem key838861328 : checkKey 838861328 = true :=
  checkSlices key838861328_slice0 key838861328_slice1 key838861328_slice2 key838861328_slice3 key838861328_sum key838861328_sign

private theorem batch63 : Checked [838861329, 838861344] := checkedRun (by decide +kernel)

private def poly144 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x62000000000000006110000000000000810100000000000081001000000000018100001000000000c10000001000000060110000000000008010001000000000200200000000000060011000000000012001001000000000c0010000100000008000101000000000c000002000000000c00000101)

private theorem key838861568_slice0 : cauchyMapAt8 838861568 c4Blocks d2c3Map = poly144 := (CompiledRows.c4Check 838861568).trans (by decide +kernel)

private def poly145 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7100001000000000700100100)

private theorem key838861568_slice1 : cauchyMapAt8 838861568 P5Blocks negD2c2Map = poly145 := (CompiledRows.P5Check 838861568).trans (by decide +kernel)

private def poly146 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x32000000000000007101000000000000710000100000000030020000000000007001001000000000300000200)

private theorem key838861568_slice2 : cauchyMapAt8 838861568 l5Blocks negL5Map = poly146 := (CompiledRows.l5Check 838861568).trans (by decide +kernel)

private theorem key838861568_slice3 : cauchyMapAt8 838861568 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838861568).trans (by decide +kernel)

private def poly147 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2200000000000000611000000000000081001000000000008100001000000000c10000001000000060110000000000008010001000000000100200000000000060011000000000002001001000000000c00100001000000080001010000000008000002000000000c00000101)

private theorem key838861568_sum : mergeRows8 32 [poly144, poly145, poly146, poly3] = poly147 := by decide +kernel

private theorem key838861568_sign : coefficientCheck8 poly147 = true := by decide +kernel

private theorem key838861568 : checkKey 838861568 = true :=
  checkSlices key838861568_slice0 key838861568_slice1 key838861568_slice2 key838861568_slice3 key838861568_sum key838861568_sign

private theorem batch65 : Checked [838861569, 838861584, 838861824] := checkedRun (by decide +kernel)

private def poly148 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x20310000000000008030001000000001002100100000000060210000100000018020002000000001802000101000000100110020000000012011001010000000801000300000000180100020100000002001003000000000600100201)

private theorem key838864896_slice0 : cauchyMapAt8 838864896 c4Blocks d2c3Map = poly148 := (CompiledRows.c4Check 838864896).trans (by decide +kernel)

private def poly149 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30210010000000003011002000000000501100101)

private theorem key838864896_slice1 : cauchyMapAt8 838864896 P5Blocks negD2c2Map = poly149 := (CompiledRows.P5Check 838864896).trans (by decide +kernel)

private def poly150 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30210010000000007020002000000000301100200)

private theorem key838864896_slice2 : cauchyMapAt8 838864896 l5Blocks negL5Map = poly150 := (CompiledRows.l5Check 838864896).trans (by decide +kernel)

private theorem key838864896_slice3 : cauchyMapAt8 838864896 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838864896).trans (by decide +kernel)

private def poly151 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x2031000000000000803000100000000080210010000000006021000010000001002000200000000180200010100000008011002000000000c011001010000000801000300000000180100020100000002001003000000000600100201)

private theorem key838864896_sum : mergeRows8 32 [poly148, poly149, poly150, poly3] = poly151 := by decide +kernel

private theorem key838864896_sign : coefficientCheck8 poly151 = true := by decide +kernel

private theorem key838864896 : checkKey 838864896 = true :=
  checkSlices key838864896_slice0 key838864896_slice1 key838864896_slice2 key838864896_slice3 key838864896_sum key838864896_sign

private def poly152 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x602100000000000180200010000000008020000100000001201100100000000060110001000000018010002000000001801000110000000060010020000000006001001100000000800000210)

private theorem key838864897_slice0 : cauchyMapAt8 838864897 c4Blocks d2c3Map = poly152 := (CompiledRows.c4Check 838864897).trans (by decide +kernel)

private def poly153 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x501100100000000010110001000000007010001100000000100100110)

private theorem key838864897_slice1 : cauchyMapAt8 838864897 P5Blocks negD2c2Map = poly153 := (CompiledRows.P5Check 838864897).trans (by decide +kernel)

private theorem key838864897_slice2 : cauchyMapAt8 838864897 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 838864897).trans (by decide +kernel)

private theorem key838864897_slice3 : cauchyMapAt8 838864897 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838864897).trans (by decide +kernel)

private def poly154 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x602100000000000180200010000000008020000100000000c01100100000000040110001000000018010002000000001001000110000000060010020000000004001001100000000800000210)

private theorem key838864897_sum : mergeRows8 32 [poly152, poly153, poly3, poly3] = poly154 := by decide +kernel

private theorem key838864897_sign : coefficientCheck8 poly154 = true := by decide +kernel

private theorem key838864897 : checkKey 838864897 = true :=
  checkSlices key838864897_slice0 key838864897_slice1 key838864897_slice2 key838864897_slice3 key838864897_sum key838864897_sign

private def poly155 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x803000000000000100210000000000010020010000000003002000100000000080200001000000018020000010000000a0110100000000020011001000000000601100010000000120110000100000028010011000000001801001001000000180100020000000018010001100000003001000101000000100100001100000008001011000000000600101001000000060010020000000006001001100000000c0010010100000004001000110000000800001200000000180000110100000008000002100000001000000111)

private theorem key838864912_slice0 : cauchyMapAt8 838864912 c4Blocks d2c3Map = poly155 := (CompiledRows.c4Check 838864912).trans (by decide +kernel)

private def poly156 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x3021000000000000f020010000000000f0200001000000003011010000000000701100100000000070110001000000005011000010000000f0100110000000017010010010000000f010001100000000f0100001100000003001001100000000300100011)

private theorem key838864912_slice1 : cauchyMapAt8 838864912 P5Blocks negD2c2Map = poly156 := (CompiledRows.P5Check 838864912).trans (by decide +kernel)

private def poly157 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x3021000000000000f020001000000000301101000000000070110010000000003011000100000000f010011000000000f0100011000000003001011000000000300100110)

private theorem key838864912_slice2 : cauchyMapAt8 838864912 l5Blocks negL5Map = poly157 := (CompiledRows.l5Check 838864912).trans (by decide +kernel)

private def poly158 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x201100010)

private theorem key838864912_slice3 : cauchyMapAt8 838864912 P6m6N6Blocks W0Map = poly158 := (CompiledRows.P6m6N6Check 838864912).trans (by decide +kernel)

private def poly159 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x80300000000000008021000000000002002000100000000070200001000000018020000010000000201101000000000100110010000000003011000100000000c01100001000000080100110000000018010002000000000701000110000000300100010100000004001011000000000600101001000000060010020000000001001001100000000c001001010000000800001200000000180000110100000008000002100000001000000111)

private theorem key838864912_sum : mergeRows8 32 [poly155, poly156, poly157, poly158] = poly159 := by decide +kernel

private theorem key838864912_sign : coefficientCheck8 poly159 = true := by decide +kernel

private theorem key838864912 : checkKey 838864912 = true :=
  checkSlices key838864912_slice0 key838864912_slice1 key838864912_slice2 key838864912_slice3 key838864912_sum key838864912_sign

private def poly160 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x1802000000000000120110000000000018010010000000003001000100000000280100001000000006001010000000000c001001000000000a001000100000001800001100000000080000101000000020000001100000000800000020)

private theorem key838864913_slice0 : cauchyMapAt8 838864913 c4Blocks d2c3Map = poly160 := (CompiledRows.c4Check 838864913).trans (by decide +kernel)

private def poly161 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5011000000000001701001000000000170100001000000005001000100000000700001010)

private theorem key838864913_slice1 : cauchyMapAt8 838864913 P5Blocks negD2c2Map = poly161 := (CompiledRows.P5Check 838864913).trans (by decide +kernel)

private theorem key838864913_slice2 : cauchyMapAt8 838864913 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 838864913).trans (by decide +kernel)

private theorem key838864913_slice3 : cauchyMapAt8 838864913 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838864913).trans (by decide +kernel)

private def poly162 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x18020000000000000c011000000000003001000100000000100100001000000006001010000000000c001001000000000400100010000000180000110000000020000001100000000800000020)

private theorem key838864913_sum : mergeRows8 32 [poly160, poly161, poly3, poly3] = poly162 := by decide +kernel

private theorem key838864913_sign : coefficientCheck8 poly162 = true := by decide +kernel

private theorem key838864913 : checkKey 838864913 = true :=
  checkSlices key838864913_slice0 key838864913_slice1 key838864913_slice2 key838864913_slice3 key838864913_sum key838864913_sign

private def poly163 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x1802000000000000100110000000000028010010000000001801000100000000180100001000000018010000010000000800101000000000060010010000000006001000100000000600100001000000080000200000000010000011000000000800001010000000180000100100000010000001100000001000000011)

private theorem key838864928_slice0 : cauchyMapAt8 838864928 c4Blocks d2c3Map = poly163 := (CompiledRows.c4Check 838864928).trans (by decide +kernel)

private def poly164 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x3011000000000000f010010000000000f010000100000000300100010)

private theorem key838864928_slice1 : cauchyMapAt8 838864928 P5Blocks negD2c2Map = poly164 := (CompiledRows.P5Check 838864928).trans (by decide +kernel)

private def poly165 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x70200000000000003011000000000000f010010000000000f010000100000000300101000000000030010001000000007000020000000000f000010100000000700000020)

private theorem key838864928_slice2 : cauchyMapAt8 838864928 l5Blocks negL5Map = poly165 := (CompiledRows.l5Check 838864928).trans (by decide +kernel)

private theorem key838864928_slice3 : cauchyMapAt8 838864928 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838864928).trans (by decide +kernel)

private def poly166 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x1002000000000000080110000000000008010010000000001801000100000000070100001000000018010000010000000400101000000000060010010000000001001000100000000600100001000000100000110000000007000010100000001800001001000000100000011000000007000000200000001000000011)

private theorem key838864928_sum : mergeRows8 32 [poly163, poly164, poly165, poly3] = poly166 := by decide +kernel

private theorem key838864928_sign : coefficientCheck8 poly166 = true := by decide +kernel

private theorem key838864928 : checkKey 838864928 = true :=
  checkSlices key838864928_slice0 key838864928_slice1 key838864928_slice2 key838864928_slice3 key838864928_sum key838864928_sign

private theorem batch71 : Checked [838864929, 838864944] := checkedRun (by decide +kernel)

private def poly167 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x8120000000000000a11100000000000281100010000000018110000010000000c101001000000000610100001000000101000020000000018100001010000000c02100000000000180200010000000008012000000000003e011001000000001e01100001000000300100020000000030010001010000000a0020010000000006002000010000001c00100200000000240010010100000008000003000000001800000201)

private theorem key838865152_slice0 : cauchyMapAt8 838865152 c4Blocks d2c3Map = poly167 := (CompiledRows.c4Check 838865152).trans (by decide +kernel)

private def poly168 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3111000000000000f11000100000000091010010000000005101000010000000f100002000000001710000101000000130110010000000003002001000000000f001002000000001700100101)

private theorem key838865152_slice1 : cauchyMapAt8 838865152 P5Blocks negD2c2Map = poly168 := (CompiledRows.P5Check 838865152).trans (by decide +kernel)

private def poly169 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3111000000000000f110001000000000310100100000000030120000000000013011001000000000f0100020000000003002001000000000300100200)

private theorem key838865152_slice2 : cauchyMapAt8 838865152 l5Blocks negL5Map = poly169 := (CompiledRows.l5Check 838865152).trans (by decide +kernel)

private def poly170 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x210100100)

private theorem key838865152_slice3 : cauchyMapAt8 838865152 P6m6N6Blocks W0Map = poly170 := (CompiledRows.P6m6N6Check 838865152).trans (by decide +kernel)

private def poly171 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x8120000000000000211100000000000081100010000000018110000010000000c021000000000001802000100000000040120000000000016011001000000001e01100001000000200100020000000030010001010000000200200100000000060020000100000008001002000000000c0010010100000008000003000000001800000201)

private theorem key838865152_sum : mergeRows8 32 [poly167, poly168, poly169, poly170] = poly171 := by decide +kernel

private theorem key838865152_sign : coefficientCheck8 poly171 = true := by decide +kernel

private theorem key838865152 : checkKey 838865152 = true :=
  checkSlices key838865152_slice0 key838865152_slice1 key838865152_slice2 key838865152_slice3 key838865152_sum key838865152_sign

private def poly172 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x18110000000000000610100000000000181000010000000008100000100000001e0110000000000030010001000000001001000010000000060020000000000024001001000000000c0010001000000018000002000000001800000110)

private theorem key838865153_slice0 : cauchyMapAt8 838865153 c4Blocks d2c3Map = poly172 := (CompiledRows.c4Check 838865153).trans (by decide +kernel)

private def poly173 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5101000000000001710000100000000170010010000000007001000100000000700000110)

private theorem key838865153_slice1 : cauchyMapAt8 838865153 P5Blocks negD2c2Map = poly173 := (CompiledRows.P5Check 838865153).trans (by decide +kernel)

private theorem key838865153_slice2 : cauchyMapAt8 838865153 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 838865153).trans (by decide +kernel)

private theorem key838865153_slice3 : cauchyMapAt8 838865153 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838865153).trans (by decide +kernel)

private def poly174 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x181100000000000008100000100000001e011000000000003001000100000000100100001000000006002000000000000c00100100000000040010001000000018000002000000001000000110)

private theorem key838865153_sum : mergeRows8 32 [poly172, poly173, poly3, poly3] = poly174 := by decide +kernel

private theorem key838865153_sign : coefficientCheck8 poly174 = true := by decide +kernel

private theorem key838865153 : checkKey 838865153 = true :=
  checkSlices key838865153_slice0 key838865153_slice1 key838865153_slice2 key838865153_slice3 key838865153_sum key838865153_sign

private def poly175 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x20110000000000000a10100000000000101000100000000018100001000000000810000010000000181000000100000010020000000000002e0110000000000018010010000000004001000100000000100100001000000018010000010000000800200000000000140010100000000028001001000000000c001000100000001e00100001000000200000110000000018000010010000001000000200000000180000011000000018000001010000001000000011)

private theorem key838865168_slice0 : cauchyMapAt8 838865168 c4Blocks d2c3Map = poly175 := (CompiledRows.c4Check 838865168).trans (by decide +kernel)

private def poly176 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3101000000000000f1000010000000003011000000000000f010010000000000f010000100000000f001001000000000300100010)

private theorem key838865168_slice1 : cauchyMapAt8 838865168 P5Blocks negD2c2Map = poly176 := (CompiledRows.P5Check 838865168).trans (by decide +kernel)

private def poly177 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf1100000000000003101000000000000f100010000000000f100000100000000f011000000000000f0100010000000003002000000000000f0010100000000003001001000000000f001000100000000f000011000000000f00000110)

private theorem key838865168_slice2 : cauchyMapAt8 838865168 l5Blocks negL5Map = poly177 := (CompiledRows.l5Check 838865168).trans (by decide +kernel)

private theorem key838865168_slice3 : cauchyMapAt8 838865168 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838865168).trans (by decide +kernel)

private def poly178 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x1011000000000000021010000000000008100001000000000710000010000000181000000100000010020000000000001a0110000000000008010010000000003001000100000000180100000100000004002000000000000400101000000000140010010000000007001000100000001e00100001000000100000110000000018000010010000001000000200000000080000011000000018000001010000001000000011)

private theorem key838865168_sum : mergeRows8 32 [poly175, poly176, poly177, poly3] = poly178 := by decide +kernel

private theorem key838865168_sign : coefficientCheck8 poly178 = true := by decide +kernel

private theorem key838865168 : checkKey 838865168 = true :=
  checkSlices key838865168_slice0 key838865168_slice1 key838865168_slice2 key838865168_slice3 key838865168_sum key838865168_sign

private theorem batch75 : Checked [838865169, 838865184] := checkedRun (by decide +kernel)

private def poly179 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x8200000000000001011000000000000161010000000000028100001000000001810000001000000120110000000000018010001000000000c002000000000002e00100100000000180010000100000018000002000000001800000101)

private theorem key838865408_slice0 : cauchyMapAt8 838865408 c4Blocks d2c3Map = poly179 := (CompiledRows.c4Check 838865408).trans (by decide +kernel)

private def poly180 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x3101000000000000f100001000000000f00100100)

private theorem key838865408_slice1 : cauchyMapAt8 838865408 P5Blocks negD2c2Map = poly180 := (CompiledRows.P5Check 838865408).trans (by decide +kernel)

private def poly181 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7200000000000000f101000000000000f1000010000000007002000000000000f001001000000000700000200)

private theorem key838865408_slice2 : cauchyMapAt8 838865408 l5Blocks negL5Map = poly181 := (CompiledRows.l5Check 838865408).trans (by decide +kernel)

private theorem key838865408_slice3 : cauchyMapAt8 838865408 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838865408).trans (by decide +kernel)

private def poly182 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x10110000000000000210100000000000081000010000000018100000010000001201100000000000180100010000000004002000000000000e00100100000000180010000100000010000002000000001800000101)

private theorem key838865408_sum : mergeRows8 32 [poly179, poly180, poly181, poly3] = poly182 := by decide +kernel

private theorem key838865408_sign : coefficientCheck8 poly182 = true := by decide +kernel

private theorem key838865408 : checkKey 838865408 = true :=
  checkSlices key838865408_slice0 key838865408_slice1 key838865408_slice2 key838865408_slice3 key838865408_sum key838865408_sign

private theorem batch77 : Checked [838865409, 838865424, 838865664, 838926336] := checkedRun (by decide +kernel)

private def poly183 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x403000000000000080201000000000024020001000000000c020000100000000c020000010000001001010100000000080101001000000014010002000000001e0100011000000018010001010000000a01000011000000080001011000000008000002100000000800000111)

private theorem key838926337_slice0 : cauchyMapAt8 838926337 c4Blocks d2c3Map = poly183 := (CompiledRows.c4Check 838926337).trans (by decide +kernel)

private def poly184 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70200001000000007010100100000000d010001100000000501000011)

private theorem key838926337_slice1 : cauchyMapAt8 838926337 P5Blocks negD2c2Map = poly184 := (CompiledRows.P5Check 838926337).trans (by decide +kernel)

private def poly185 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7020001000000000701000110)

private theorem key838926337_slice2 : cauchyMapAt8 838926337 l5Blocks negL5Map = poly185 := (CompiledRows.l5Check 838926337).trans (by decide +kernel)

private theorem key838926337_slice3 : cauchyMapAt8 838926337 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926337).trans (by decide +kernel)

private def poly186 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x40300000000000008020100000000001c0200010000000004020000100000000c0200000100000010010101000000001401000200000000080100011000000018010001010000000401000011000000080001011000000008000002100000000800000111)

private theorem key838926337_sum : mergeRows8 32 [poly183, poly184, poly185, poly3] = poly186 := by decide +kernel

private theorem key838926337_sign : coefficientCheck8 poly186 = true := by decide +kernel

private theorem key838926337 : checkKey 838926337 = true :=
  checkSlices key838926337_slice0 key838926337_slice1 key838926337_slice2 key838926337_slice3 key838926337_sum key838926337_sign

private theorem batch79 : Checked [838926338] := checkedRun (by decide +kernel)

private def poly187 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x8030000000000001002010000000000120200100000000024020001000000000c02000010000000240200000100000010010110000000001001010100000000100101001000000010010100010000001e0100110000000020010010010000000c010002000000001601000110000000280100010100000016010000110000000c01000002000000080001110000000008000110010000000800010110000000080001001100000004000012000000001000001101000000060000100200000004000002100000000c000001110000000400000012)

private theorem key838926352_slice0 : cauchyMapAt8 838926352 c4Blocks d2c3Map = poly187 := (CompiledRows.c4Check 838926352).trans (by decide +kernel)

private def poly188 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xf020010000000000f020000100000000f010110000000000f010100100000000d0100110000000013010010010000000d010001100000000d01000011)

private theorem key838926352_slice1 : cauchyMapAt8 838926352 P5Blocks negD2c2Map = poly188 := (CompiledRows.P5Check 838926352).trans (by decide +kernel)

private def poly189 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70200010000000007020000010000000701001100000000070100100100000007010001100000000701000011)

private theorem key838926352_slice2 : cauchyMapAt8 838926352 l5Blocks negL5Map = poly189 := (CompiledRows.l5Check 838926352).trans (by decide +kernel)

private theorem key838926352_slice3 : cauchyMapAt8 838926352 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926352).trans (by decide +kernel)

private def poly190 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x803000000000000100201000000000002020010000000001c0200010000000003020000100000001c0200000100000010010101000000001001010001000000080100110000000004010010010000000c0100020000000028010001010000000c01000002000000080001110000000008000110010000000800010110000000080001001100000004000012000000001000001101000000060000100200000004000002100000000c000001110000000400000012)

private theorem key838926352_sum : mergeRows8 32 [poly187, poly188, poly189, poly3] = poly190 := by decide +kernel

private theorem key838926352_sign : coefficientCheck8 poly190 = true := by decide +kernel

private theorem key838926352 : checkKey 838926352 = true :=
  checkSlices key838926352_slice0 key838926352_slice1 key838926352_slice2 key838926352_slice3 key838926352_sum key838926352_sign

private def poly191 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2402000000000000100101000000000020010010000000002801000100000000340100001000000018010000010000000800011000000000100001001000000010000011000000000a000010100000000c000010010000001c0000011000000008000000200000001000000011)

private theorem key838926353_slice0 : cauchyMapAt8 838926353 c4Blocks d2c3Map = poly191 := (CompiledRows.c4Check 838926353).trans (by decide +kernel)

private def poly192 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x13010010000000001b010000100000000500001010)

private theorem key838926353_slice1 : cauchyMapAt8 838926353 P5Blocks negD2c2Map = poly192 := (CompiledRows.P5Check 838926353).trans (by decide +kernel)

private def poly193 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x70200000000000007010010000000000f0100001000000007000010100000000700000020)

private theorem key838926353_slice2 : cauchyMapAt8 838926353 l5Blocks negL5Map = poly193 := (CompiledRows.l5Check 838926353).trans (by decide +kernel)

private theorem key838926353_slice3 : cauchyMapAt8 838926353 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926353).trans (by decide +kernel)

private def poly194 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x1c020000000000001001010000000000040100100000000028010001000000000801000010000000180100000100000008000110000000001000010010000000100000110000000003000010100000000c000010010000001c000001100000001000000011)

private theorem key838926353_sum : mergeRows8 32 [poly191, poly192, poly193, poly3] = poly194 := by decide +kernel

private theorem key838926353_sign : coefficientCheck8 poly194 = true := by decide +kernel

private theorem key838926353 : checkKey 838926353 = true :=
  checkSlices key838926353_slice0 key838926353_slice1 key838926353_slice2 key838926353_slice3 key838926353_sum key838926353_sign

private theorem batch82 : Checked [838926354] := checkedRun (by decide +kernel)

private def poly195 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x120200000000000008010100000000001e010010000000000c0100010000000016010000100000001401000001000000080001100000000008000100100000000600002000000000080000110000000008000010100000001000001001000000080000011000000002000000200000000c00000011)

private theorem key838926368_slice0 : cauchyMapAt8 838926368 c4Blocks d2c3Map = poly195 := (CompiledRows.c4Check 838926368).trans (by decide +kernel)

private def poly196 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xd010010000000000d01000010)

private theorem key838926368_slice1 : cauchyMapAt8 838926368 P5Blocks negD2c2Map = poly196 := (CompiledRows.P5Check 838926368).trans (by decide +kernel)

private theorem key838926368_slice2 : cauchyMapAt8 838926368 l5Blocks negL5Map = poly109 := (CompiledRows.l5Check 838926368).trans (by decide +kernel)

private theorem key838926368_slice3 : cauchyMapAt8 838926368 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926368).trans (by decide +kernel)

private def poly197 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xe02000000000000080101000000000008010010000000000c01000100000000140100000100000008000110000000000800010010000000020000200000000008000011000000001000001001000000080000011000000001000000200000000c00000011)

private theorem key838926368_sum : mergeRows8 32 [poly195, poly196, poly109, poly3] = poly197 := by decide +kernel

private theorem key838926368_sign : coefficientCheck8 poly197 = true := by decide +kernel

private theorem key838926368 : checkKey 838926368 = true :=
  checkSlices key838926368_slice0 key838926368_slice1 key838926368_slice2 key838926368_slice3 key838926368_sum key838926368_sign

private theorem batch84 : Checked [838926369, 838926384] := checkedRun (by decide +kernel)

private def poly198 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0xc12000000000000181101000000000030110001000000002411000001000000101001010000000008100100010000000e100002000000001c1000010100000006100000020000000c0210000000000018020001000000000c0200000100000012011100000000002801100100000000200110000100000020010101000000001001010001000000240100020000000048010001010000000c010000020000000c0011010000000006001100010000000c001002000000001800100101000000060010000200000008000102000000001000010101000000040000030000000014000002010000000c00000102)

private theorem key838926592_slice0 : cauchyMapAt8 838926592 c4Blocks d2c3Map = poly198 := (CompiledRows.c4Check 838926592).trans (by decide +kernel)

private def poly199 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xf1100010000000007110000010000000f1001010000000007100100010000000d100002000000001b1000010100000005100000020000000f0110010000000007011000010000000b0011010000000005001100010000000d001002000000001b001001010000000500100002)

private theorem key838926592_slice1 : cauchyMapAt8 838926592 P5Blocks negD2c2Map = poly199 := (CompiledRows.P5Check 838926592).trans (by decide +kernel)

private def poly200 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xf1100010000000007110000010000000f01100100000000070110000100000007010002000000000f01000101)

private theorem key838926592_slice2 : cauchyMapAt8 838926592 l5Blocks negL5Map = poly200 := (CompiledRows.l5Check 838926592).trans (by decide +kernel)

private theorem key838926592_slice3 : cauchyMapAt8 838926592 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926592).trans (by decide +kernel)

private def poly201 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xc120000000000001811010000000000101100010000000014110000010000000c0210000000000018020001000000000c02000001000000120111000000000008011001000000001001100001000000200101010000000010010100010000001c0100020000000038010001010000000c010000020000000100100200000000030010010100000008000102000000001000010101000000040000030000000014000002010000000c00000102)

private theorem key838926592_sum : mergeRows8 32 [poly198, poly199, poly200, poly3] = poly201 := by decide +kernel

private theorem key838926592_sign : coefficientCheck8 poly201 = true := by decide +kernel

private theorem key838926592 : checkKey 838926592 = true :=
  checkSlices key838926592_slice0 key838926592_slice1 key838926592_slice2 key838926592_slice3 key838926592_sum key838926592_sign

private def poly202 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x221100000000000008100100000000001a100001000000000c100000100000000c100000010000000c0200000000000020011000000000001001010000000000480100010000000018010000100000001801000001000000060011000000000018001001000000000a001000100000000c001000010000001000010100000000080001001000000014000002000000001e0000011000000018000001010000000a00000011)

private theorem key838926593_slice0 : cauchyMapAt8 838926593 c4Blocks d2c3Map = poly202 := (CompiledRows.c4Check 838926593).trans (by decide +kernel)

private def poly203 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x1310000100000000051000000100000007011000000000000f0100001000000005001100000000001b0010010000000005001000100000000b0010000100000007000100100000000d000001100000000500000011)

private theorem key838926593_slice1 : cauchyMapAt8 838926593 P5Blocks negD2c2Map = poly203 := (CompiledRows.P5Check 838926593).trans (by decide +kernel)

private def poly204 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x711000000000000071000001000000007011000000000000f0100010000000007001000100000000700000110)

private theorem key838926593_slice2 : cauchyMapAt8 838926593 l5Blocks negL5Map = poly204 := (CompiledRows.l5Check 838926593).trans (by decide +kernel)

private def poly205 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x17100010000000000400100010)

private theorem key838926593_slice3 : cauchyMapAt8 838926593 P6m6N6Blocks W0Map = poly205 := (CompiledRows.P6m6N6Check 838926593).trans (by decide +kernel)

private def poly206 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x1a11000000000000081001000000000017100010000000000610000100000000041000001000000006100000010000000c0200000000000010011000000000001001010000000000380100010000000008010000100000001801000001000000030010010000000010000101000000001400000200000000080000011000000018000001010000000400000011)

private theorem key838926593_sum : mergeRows8 32 [poly202, poly203, poly204, poly205] = poly206 := by decide +kernel

private theorem key838926593_sign : coefficientCheck8 poly206 = true := by decide +kernel

private theorem key838926593 : checkKey 838926593 = true :=
  checkSlices key838926593_slice0 key838926593_slice1 key838926593_slice2 key838926593_slice3 key838926593_sum key838926593_sign

private theorem batch87 : Checked [838926594] := checkedRun (by decide +kernel)

private def poly207 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x26110000000000001010010000000000121000100000000016100001000000000c1000001000000018100000010000001002000000000000220110000000000010010100000000001a01001000000000300100010000000014010000100000002c010000010000000c001100000000000e00101000000000140010010000000008001000100000001600100001000000100001100000000008000101000000001000010010000000080001000100000018000011000000001c0000100100000008000002000000001400000110000000180000010100000014000000110000000600000002)

private theorem key838926608_slice0 : cauchyMapAt8 838926608 c4Blocks d2c3Map = poly207 := (CompiledRows.c4Check 838926608).trans (by decide +kernel)

private def poly208 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xd1000010000000007100000010000000f010010000000000f010000100000000d001001000000000700100001)

private theorem key838926608_slice1 : cauchyMapAt8 838926608 P5Blocks negD2c2Map = poly208 := (CompiledRows.P5Check 838926608).trans (by decide +kernel)

private def poly209 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf110000000000000f100010000000000f100000100000000f01100000000000070100010000000007010000010000000f001010000000000f001000100000000700001100000000070000100100000007000001100000000700000011)

private theorem key838926608_slice2 : cauchyMapAt8 838926608 l5Blocks negL5Map = poly209 := (CompiledRows.l5Check 838926608).trans (by decide +kernel)

private theorem key838926608_slice3 : cauchyMapAt8 838926608 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926608).trans (by decide +kernel)

private def poly210 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x1611000000000000101001000000000002100010000000000810000100000000031000001000000010100000010000001002000000000000120110000000000010010100000000000a010010000000002801000100000000040100001000000024010000010000000c001100000000000100101000000000060010010000000007001000100000000e0010000100000010000110000000000800010100000000100001001000000008000100010000001000001100000000140000100100000008000002000000000c0000011000000018000001010000000c000000110000000600000002)

private theorem key838926608_sum : mergeRows8 32 [poly207, poly208, poly209, poly3] = poly210 := by decide +kernel

private theorem key838926608_sign : coefficientCheck8 poly210 = true := by decide +kernel

private theorem key838926608 : checkKey 838926608 = true :=
  checkSlices key838926608_slice0 key838926608_slice1 key838926608_slice2 key838926608_slice3 key838926608_sum key838926608_sign

private def poly211 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x16100000000000002c01000000000000160010000000000008000100000000001c00001000000000180000010000000028000000100000000c00000001)

private theorem key838926609_slice0 : cauchyMapAt8 838926609 c4Blocks d2c3Map = poly211 := (CompiledRows.c4Check 838926609).trans (by decide +kernel)

private theorem key838926609_slice1 : cauchyMapAt8 838926609 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 838926609).trans (by decide +kernel)

private def poly212 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70100000000000007000010000000000700000010)

private theorem key838926609_slice2 : cauchyMapAt8 838926609 l5Blocks negL5Map = poly212 := (CompiledRows.l5Check 838926609).trans (by decide +kernel)

private theorem key838926609_slice3 : cauchyMapAt8 838926609 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926609).trans (by decide +kernel)

private def poly213 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x161000000000000024010000000000000e0010000000000008000100000000001400001000000000180000010000000018000000100000000c00000001)

private theorem key838926609_sum : mergeRows8 32 [poly211, poly10, poly212, poly3] = poly213 := by decide +kernel

private theorem key838926609_sign : coefficientCheck8 poly213 = true := by decide +kernel

private theorem key838926609 : checkKey 838926609 = true :=
  checkSlices key838926609_slice0 key838926609_slice1 key838926609_slice2 key838926609_slice3 key838926609_sum key838926609_sign

private theorem batch90 : Checked [838926610, 838926624, 838926625] := checkedRun (by decide +kernel)

private def poly214 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc2000000000000018110000000000001210100000000000181001000000000030100001000000002410000001000000180110000000000018010001000000000c01000001000000060020000000000012001100000000002800100100000000200010000100000010000101000000000800010001000000120000020000000024000001010000000600000002)

private theorem key838926848_slice0 : cauchyMapAt8 838926848 c4Blocks d2c3Map = poly214 := (CompiledRows.c4Check 838926848).trans (by decide +kernel)

private def poly215 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf1000010000000007100000010000000f001001000000000700100001)

private theorem key838926848_slice1 : cauchyMapAt8 838926848 P5Blocks negD2c2Map = poly215 := (CompiledRows.P5Check 838926848).trans (by decide +kernel)

private def poly216 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xb2000000000000017101000000000000f1000010000000007100000010000000b002000000000000f00100100000000070010000100000003000002000000000700000101)

private theorem key838926848_slice2 : cauchyMapAt8 838926848 l5Blocks negL5Map = poly216 := (CompiledRows.l5Check 838926848).trans (by decide +kernel)

private theorem key838926848_slice3 : cauchyMapAt8 838926848 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926848).trans (by decide +kernel)

private def poly217 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x18110000000000000510100000000000181001000000000010100001000000001410000001000000180110000000000018010001000000000c010000010000000500200000000000120011000000000008001001000000001000100001000000100001010000000008000100010000000e000002000000001c000001010000000600000002)

private theorem key838926848_sum : mergeRows8 32 [poly214, poly215, poly216, poly3] = poly217 := by decide +kernel

private theorem key838926848_sign : coefficientCheck8 poly217 = true := by decide +kernel

private theorem key838926848 : checkKey 838926848 = true :=
  checkSlices key838926848_slice0 key838926848_slice1 key838926848_slice2 key838926848_slice3 key838926848_sum key838926848_sign

private def poly218 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x22100000000000000c010000000000002000100000000000080001000000000024000001000000000c000000100000000c00000001)

private theorem key838926849_slice0 : cauchyMapAt8 838926849 c4Blocks d2c3Map = poly218 := (CompiledRows.c4Check 838926849).trans (by decide +kernel)

private theorem key838926849_slice1 : cauchyMapAt8 838926849 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 838926849).trans (by decide +kernel)

private theorem key838926849_slice2 : cauchyMapAt8 838926849 l5Blocks negL5Map = poly58 := (CompiledRows.l5Check 838926849).trans (by decide +kernel)

private theorem key838926849_slice3 : cauchyMapAt8 838926849 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838926849).trans (by decide +kernel)

private def poly219 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1a100000000000000c01000000000000100010000000000008000100000000001c0000010000000004000000100000000c00000001)

private theorem key838926849_sum : mergeRows8 32 [poly218, poly10, poly58, poly3] = poly219 := by decide +kernel

private theorem key838926849_sign : coefficientCheck8 poly219 = true := by decide +kernel

private theorem key838926849 : checkKey 838926849 = true :=
  checkSlices key838926849_slice0 key838926849_slice1 key838926849_slice2 key838926849_slice3 key838926849_sum key838926849_sign

private theorem batch93 : Checked [838926850, 838926864, 838926865, 838927104, 838927105] := checkedRun (by decide +kernel)

private theorem batch94 : Checked [838930432, 838930433] := checkedRun (by decide +kernel)

private def poly220 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x10020000000000000c01100000000000100100100000000010010001000000001001000010000000100100000100000004001010000000000400100100000000040010001000000004001000010000000800001100000000080000100100000008000001100000000800000011)

private theorem key838930448_slice0 : cauchyMapAt8 838930448 c4Blocks d2c3Map = poly220 := (CompiledRows.c4Check 838930448).trans (by decide +kernel)

private theorem key838930448_slice1 : cauchyMapAt8 838930448 P5Blocks negD2c2Map = poly164 := (CompiledRows.P5Check 838930448).trans (by decide +kernel)

private theorem key838930448_slice2 : cauchyMapAt8 838930448 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 838930448).trans (by decide +kernel)

private theorem key838930448_slice3 : cauchyMapAt8 838930448 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838930448).trans (by decide +kernel)

private def poly221 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x10020000000000000801100000000000100100010000000010010000010000000400101000000000040010010000000004001000010000000800001100000000080000100100000008000001100000000800000011)

private theorem key838930448_sum : mergeRows8 32 [poly220, poly164, poly3, poly3] = poly221 := by decide +kernel

private theorem key838930448_sign : coefficientCheck8 poly221 = true := by decide +kernel

private theorem key838930448 : checkKey 838930448 = true :=
  checkSlices key838930448_slice0 key838930448_slice1 key838930448_slice2 key838930448_slice3 key838930448_sum key838930448_sign

private theorem batch96 : Checked [838930449, 838930464] := checkedRun (by decide +kernel)

private def poly222 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x18110000000000000610100000000000101000010000000008100000010000001e0110000000000020010001000000001001000001000000060020000000000018001001000000000c0010000100000008000002000000001000000101)

private theorem key838930688_slice0 : cauchyMapAt8 838930688 c4Blocks d2c3Map = poly222 := (CompiledRows.c4Check 838930688).trans (by decide +kernel)

private def poly223 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5101000000000000f1000010000000007100000010000000f001001000000000700100001)

private theorem key838930688_slice1 : cauchyMapAt8 838930688 P5Blocks negD2c2Map = poly223 := (CompiledRows.P5Check 838930688).trans (by decide +kernel)

private theorem key838930688_slice2 : cauchyMapAt8 838930688 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 838930688).trans (by decide +kernel)

private theorem key838930688_slice3 : cauchyMapAt8 838930688 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 838930688).trans (by decide +kernel)

private def poly224 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x18110000000000001e011000000000002001000100000000100100000100000006002000000000000800100100000000040010000100000008000002000000001000000101)

private theorem key838930688_sum : mergeRows8 32 [poly222, poly223, poly3, poly3] = poly224 := by decide +kernel

private theorem key838930688_sign : coefficientCheck8 poly224 = true := by decide +kernel

private theorem key838930688 : checkKey 838930688 = true :=
  checkSlices key838930688_slice0 key838930688_slice1 key838930688_slice2 key838930688_slice3 key838930688_sum key838930688_sign

private theorem batch98 : Checked [838930689, 838930704, 838930705, 838930944, 838930945] := checkedRun (by decide +kernel)

private theorem batch99 : Checked [838991872, 838991873, 838991874, 838991888, 838991889] := checkedRun (by decide +kernel)

private theorem batch100 : Checked [838991904, 838992128, 838992129, 838992130, 838992144] := checkedRun (by decide +kernel)

private theorem batch101 : Checked [838992145, 838992384, 838992385, 839909376, 839909377] := checkedRun (by decide +kernel)

private def poly225 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x20300000000000006020100000000000802001000000000180200010000000004020000100000000c020000010000000801011000000000180101010000000004010100100000000c010100010000001e0100110000000012010010010000001201000200000000120100011000000024010001010000000c010000110000000a000111000000000600011001000000060001020000000006000101100000000c0001010100000004000100110000000800001200000000180000110100000008000002100000001000000111)

private theorem key839909392_slice0 : cauchyMapAt8 839909392 c4Blocks d2c3Map = poly225 := (CompiledRows.c4Check 839909392).trans (by decide +kernel)

private def poly226 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x7020010000000000702000010000000070101100000000007010100100000000b0100110000000011010010010000000b010001100000000b010000110000000300011100000000050001100100000003000101100000000300010011)

private theorem key839909392_slice1 : cauchyMapAt8 839909392 P5Blocks negD2c2Map = poly226 := (CompiledRows.P5Check 839909392).trans (by decide +kernel)

private def poly227 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70200010000000007010101000000000b010011000000000b0100011000000003000111000000000300010110)

private theorem key839909392_slice2 : cauchyMapAt8 839909392 l5Blocks negL5Map = poly227 := (CompiledRows.l5Check 839909392).trans (by decide +kernel)

private theorem key839909392_slice3 : cauchyMapAt8 839909392 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909392).trans (by decide +kernel)

private def poly228 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x2030000000000000602010000000000100200010000000003020000100000000c02000001000000100101010000000003010100100000000c0101000100000006010011000000001201000200000000050100011000000024010001010000000200011100000000060001020000000001000101100000000c000101010000000800001200000000180000110100000008000002100000001000000111)

private theorem key839909392_sum : mergeRows8 32 [poly225, poly226, poly227, poly3] = poly228 := by decide +kernel

private theorem key839909392_sign : coefficientCheck8 poly228 = true := by decide +kernel

private theorem key839909392 : checkKey 839909392 = true :=
  checkSlices key839909392_slice0 key839909392_slice1 key839909392_slice2 key839909392_slice3 key839909392_sum key839909392_sign

private def poly229 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xc020000000000000c01010000000000120100100000000024010001000000001e0100001000000006000110000000000c000101000000000a000100100000001800001100000000080000101000000020000001100000000800000020)

private theorem key839909393_slice0 : cauchyMapAt8 839909393 c4Blocks d2c3Map = poly229 := (CompiledRows.c4Check 839909393).trans (by decide +kernel)

private def poly230 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x11010010000000001101000010000000050001100000000005000100100000000700001010)

private theorem key839909393_slice1 : cauchyMapAt8 839909393 P5Blocks negD2c2Map = poly230 := (CompiledRows.P5Check 839909393).trans (by decide +kernel)

private theorem key839909393_slice2 : cauchyMapAt8 839909393 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 839909393).trans (by decide +kernel)

private theorem key839909393_slice3 : cauchyMapAt8 839909393 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909393).trans (by decide +kernel)

private def poly231 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xc020000000000000c0101000000000024010001000000000c010000100000000c000101000000000400010010000000180000110000000020000001100000000800000020)

private theorem key839909393_sum : mergeRows8 32 [poly229, poly230, poly3, poly3] = poly231 := by decide +kernel

private theorem key839909393_sign : coefficientCheck8 poly231 = true := by decide +kernel

private theorem key839909393 : checkKey 839909393 = true :=
  checkSlices key839909393_slice0 key839909393_slice1 key839909393_slice2 key839909393_slice3 key839909393_sum key839909393_sign

private def poly232 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc020000000000000c010100000000001e010010000000001201000100000000120100001000000012010000010000000a00011000000000060001010000000006000100100000000600010001000000080000200000000010000011000000000800001010000000180000100100000010000001100000001000000011)

private theorem key839909408_slice0 : cauchyMapAt8 839909408 c4Blocks d2c3Map = poly232 := (CompiledRows.c4Check 839909408).trans (by decide +kernel)

private theorem key839909408_slice1 : cauchyMapAt8 839909408 P5Blocks negD2c2Map = poly35 := (CompiledRows.P5Check 839909408).trans (by decide +kernel)

private def poly233 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30200000000000003010100000000000b010010000000000b010000100000000300011000000000030001001000000007000020000000000f000010100000000700000020)

private theorem key839909408_slice2 : cauchyMapAt8 839909408 l5Blocks negL5Map = poly233 := (CompiledRows.l5Check 839909408).trans (by decide +kernel)

private theorem key839909408_slice3 : cauchyMapAt8 839909408 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909408).trans (by decide +kernel)

private def poly234 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x802000000000000080101000000000006010010000000001201000100000000050100001000000012010000010000000200011000000000060001010000000001000100100000000600010001000000100000110000000007000010100000001800001001000000100000011000000007000000200000001000000011)

private theorem key839909408_sum : mergeRows8 32 [poly232, poly35, poly233, poly3] = poly234 := by decide +kernel

private theorem key839909408_sign : coefficientCheck8 poly234 = true := by decide +kernel

private theorem key839909408 : checkKey 839909408 = true :=
  checkSlices key839909408_slice0 key839909408_slice1 key839909408_slice2 key839909408_slice3 key839909408_sum key839909408_sign

private theorem batch105 : Checked [839909409, 839909424] := checkedRun (by decide +kernel)

private def poly235 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x212000000000000041101000000000014110001000000000c110000010000000a1001010000000006100100010000000c10000200000000121000010100000002021000000000000602000100000000040111000000000014011001000000000c011000010000000c01010100000000180100020000000018010001010000000a0011010000000006001100010000000c0010020000000012001001010000000c000102000000000c0001010100000006000003000000001200000201)

private theorem key839909632_slice0 : cauchyMapAt8 839909632 c4Blocks d2c3Map = poly235 := (CompiledRows.c4Check 839909632).trans (by decide +kernel)

private def poly236 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x71100010000000003100101000000000b100002000000001110000101000000070110010000000003001101000000000b001002000000001100100101)

private theorem key839909632_slice1 : cauchyMapAt8 839909632 P5Blocks negD2c2Map = poly236 := (CompiledRows.P5Check 839909632).trans (by decide +kernel)

private def poly237 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x71100010000000003100101000000000701100100000000070100020000000003001101000000000300010200)

private theorem key839909632_slice2 : cauchyMapAt8 839909632 l5Blocks negL5Map = poly237 := (CompiledRows.l5Check 839909632).trans (by decide +kernel)

private theorem key839909632_slice3 : cauchyMapAt8 839909632 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909632).trans (by decide +kernel)

private def poly238 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x212000000000000041101000000000004110001000000000c110000010000000210010100000000061001000100000002021000000000000602000100000000040111000000000004011001000000000c011000010000000c01010100000000100100020000000018010001010000000200110100000000060011000100000008000102000000000c0001010100000006000003000000001200000201)

private theorem key839909632_sum : mergeRows8 32 [poly235, poly236, poly237, poly3] = poly238 := by decide +kernel

private theorem key839909632_sign : coefficientCheck8 poly238 = true := by decide +kernel

private theorem key839909632 : checkKey 839909632 = true :=
  checkSlices key839909632_slice0 key839909632_slice1 key839909632_slice2 key839909632_slice3 key839909632_sum key839909632_sign

private def poly239 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xc110000000000000610010000000000121000010000000006100000100000000c01100000000000180100010000000008010000100000000600110000000000120010010000000006001000100000000c00010100000000040001001000000012000002000000001200000110)

private theorem key839909633_slice0 : cauchyMapAt8 839909633 c4Blocks d2c3Map = poly239 := (CompiledRows.c4Check 839909633).trans (by decide +kernel)

private def poly240 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x1110000100000000110010010000000005001000100000000500000110)

private theorem key839909633_slice1 : cauchyMapAt8 839909633 P5Blocks negD2c2Map = poly240 := (CompiledRows.P5Check 839909633).trans (by decide +kernel)

private theorem key839909633_slice2 : cauchyMapAt8 839909633 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 839909633).trans (by decide +kernel)

private theorem key839909633_slice3 : cauchyMapAt8 839909633 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909633).trans (by decide +kernel)

private def poly241 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc11000000000000061001000000000006100000100000000c011000000000001801000100000000080100001000000006001100000000000c00010100000000040001001000000012000002000000000c00000110)

private theorem key839909633_sum : mergeRows8 32 [poly239, poly240, poly3, poly3] = poly241 := by decide +kernel

private theorem key839909633_sign : coefficientCheck8 poly241 = true := by decide +kernel

private theorem key839909633 : checkKey 839909633 = true :=
  checkSlices key839909633_slice0 key839909633_slice1 key839909633_slice2 key839909633_slice3 key839909633_sum key839909633_sign

private def poly242 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x101100000000000008100100000000000c100010000000001210000100000000061000001000000012100000010000000402000000000000100110000000000008010100000000000c01001000000000200100010000000008010000100000000c0100000100000008001100000000000c001010000000001200100100000000060010001000000012001000010000000600011000000000100001010000000004000100100000000600010001000000180000110000000012000010010000000c00000200000000120000011000000012000001010000000c00000011)

private theorem key839909648_slice0 : cauchyMapAt8 839909648 c4Blocks d2c3Map = poly242 := (CompiledRows.c4Check 839909648).trans (by decide +kernel)

private def poly243 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xb10000100000000070100100000000007010000100000000b0010010000000003000110000000000300010010)

private theorem key839909648_slice1 : cauchyMapAt8 839909648 P5Blocks negD2c2Map = poly243 := (CompiledRows.P5Check 839909648).trans (by decide +kernel)

private def poly244 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x71100000000000003100100000000000b100010000000000b100000100000000701100000000000070100010000000003001100000000000b001010000000000b0010001000000003000101000000000b000011000000000b00000110)

private theorem key839909648_slice2 : cauchyMapAt8 839909648 l5Blocks negL5Map = poly244 := (CompiledRows.l5Check 839909648).trans (by decide +kernel)

private theorem key839909648_slice3 : cauchyMapAt8 839909648 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909648).trans (by decide +kernel)

private def poly245 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8110000000000000410010000000000061000010000000005100000100000001210000001000000040200000000000008011000000000000801010000000000040100100000000018010001000000000c01000001000000040011000000000006001001000000000500100010000000120010000100000002000110000000000c0001010000000006000100010000000c0000110000000012000010010000000c00000200000000060000011000000012000001010000000c00000011)

private theorem key839909648_sum : mergeRows8 32 [poly242, poly243, poly244, poly3] = poly245 := by decide +kernel

private theorem key839909648_sign : coefficientCheck8 poly245 = true := by decide +kernel

private theorem key839909648 : checkKey 839909648 = true :=
  checkSlices key839909648_slice0 key839909648_slice1 key839909648_slice2 key839909648_slice3 key839909648_sum key839909648_sign

private theorem batch109 : Checked [839909649, 839909664] := checkedRun (by decide +kernel)

private def poly246 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x42000000000000004110000000000000810100000000000041001000000000014100001000000000c10000001000000040110000000000006010001000000000400200000000000040011000000000014001001000000000c0010000100000006000101000000000c000002000000000c00000101)

private theorem key839909888_slice0 : cauchyMapAt8 839909888 c4Blocks d2c3Map = poly246 := (CompiledRows.c4Check 839909888).trans (by decide +kernel)

private theorem key839909888_slice1 : cauchyMapAt8 839909888 P5Blocks negD2c2Map = poly145 := (CompiledRows.P5Check 839909888).trans (by decide +kernel)

private theorem key839909888_slice2 : cauchyMapAt8 839909888 l5Blocks negL5Map = poly146 := (CompiledRows.l5Check 839909888).trans (by decide +kernel)

private theorem key839909888_slice3 : cauchyMapAt8 839909888 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839909888).trans (by decide +kernel)

private def poly247 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x411000000000000041001000000000004100001000000000c1000000100000004011000000000000601000100000000040011000000000004001001000000000c00100001000000060001010000000008000002000000000c00000101)

private theorem key839909888_sum : mergeRows8 32 [poly246, poly145, poly146, poly3] = poly247 := by decide +kernel

private theorem key839909888_sign : coefficientCheck8 poly247 = true := by decide +kernel

private theorem key839909888 : checkKey 839909888 = true :=
  checkSlices key839909888_slice0 key839909888_slice1 key839909888_slice2 key839909888_slice3 key839909888_sum key839909888_sign

private theorem batch111 : Checked [839909889, 839909904, 839910144, 839913472, 839913473] := checkedRun (by decide +kernel)

private def poly248 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x6020000000000000a011000000000000601001000000000180100010000000004010000100000000c01000001000000040010100000000008001001000000000200100010000000060010000100000008000011000000000600001001000000060000020000000006000001100000000c000001010000000400000011)

private theorem key839913488_slice0 : cauchyMapAt8 839913488 c4Blocks d2c3Map = poly248 := (CompiledRows.c4Check 839913488).trans (by decide +kernel)

private def poly249 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x301100000000000030100100000000007010000100000000700100100000000050010000100000003000001100000000300000011)

private theorem key839913488_slice1 : cauchyMapAt8 839913488 P5Blocks negD2c2Map = poly249 := (CompiledRows.P5Check 839913488).trans (by decide +kernel)

private def poly250 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30110000000000007010001000000000300101000000000030010001000000003000011000000000300000110)

private theorem key839913488_slice2 : cauchyMapAt8 839913488 l5Blocks negL5Map = poly250 := (CompiledRows.l5Check 839913488).trans (by decide +kernel)

private theorem key839913488_slice3 : cauchyMapAt8 839913488 P6m6N6Blocks W0Map = poly67 := (CompiledRows.P6m6N6Check 839913488).trans (by decide +kernel)

private def poly251 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xb10001000000000060200000000000002011000000000000201001000000000100100010000000003010000100000000c0100000100000004000011000000000600001001000000060000020000000001000001100000000c00000101)

private theorem key839913488_sum : mergeRows8 32 [poly248, poly249, poly250, poly67] = poly251 := by decide +kernel

private theorem key839913488_sign : coefficientCheck8 poly251 = true := by decide +kernel

private theorem key839913488 : checkKey 839913488 = true :=
  checkSlices key839913488_slice0 key839913488_slice1 key839913488_slice2 key839913488_slice3 key839913488_sum key839913488_sign

private theorem batch113 : Checked [839913489] := checkedRun (by decide +kernel)

private def poly252 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc0100000000000004001000000000000800001000000000060000010000000006000000100000000600000001)

private theorem key839913504_slice0 : cauchyMapAt8 839913504 c4Blocks d2c3Map = poly252 := (CompiledRows.c4Check 839913504).trans (by decide +kernel)

private theorem key839913504_slice1 : cauchyMapAt8 839913504 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 839913504).trans (by decide +kernel)

private def poly253 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30100000000000003000010000000000300000010)

private theorem key839913504_slice2 : cauchyMapAt8 839913504 l5Blocks negL5Map = poly253 := (CompiledRows.l5Check 839913504).trans (by decide +kernel)

private theorem key839913504_slice3 : cauchyMapAt8 839913504 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839913504).trans (by decide +kernel)

private def poly254 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x8010000000000000400001000000000060000010000000001000000100000000600000001)

private theorem key839913504_sum : mergeRows8 32 [poly252, poly14, poly253, poly3] = poly254 := by decide +kernel

private theorem key839913504_sign : coefficientCheck8 poly254 = true := by decide +kernel

private theorem key839913504 : checkKey 839913504 = true :=
  checkSlices key839913504_slice0 key839913504_slice1 key839913504_slice2 key839913504_slice3 key839913504_sum key839913504_sign

private theorem batch115 : Checked [839913505, 839913520] := checkedRun (by decide +kernel)

private def poly255 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x41100000000000004101000000000000a10000100000000061000000100000008011000000000000c01000100000000040020000000000014001001000000000c001000010000000c000002000000000c00000101)

private theorem key839913728_slice0 : cauchyMapAt8 839913728 c4Blocks d2c3Map = poly255 := (CompiledRows.c4Check 839913728).trans (by decide +kernel)

private def poly256 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3100001000000000700100100)

private theorem key839913728_slice1 : cauchyMapAt8 839913728 P5Blocks negD2c2Map = poly256 := (CompiledRows.P5Check 839913728).trans (by decide +kernel)

private def poly257 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3101000000000000310000100000000030020000000000007001001000000000300000200)

private theorem key839913728_slice2 : cauchyMapAt8 839913728 l5Blocks negL5Map = poly257 := (CompiledRows.l5Check 839913728).trans (by decide +kernel)

private theorem key839913728_slice3 : cauchyMapAt8 839913728 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 839913728).trans (by decide +kernel)

private def poly258 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x4110000000000000210000100000000061000000100000008011000000000000c0100010000000004001001000000000c0010000100000008000002000000000c00000101)

private theorem key839913728_sum : mergeRows8 32 [poly255, poly256, poly257, poly3] = poly258 := by decide +kernel

private theorem key839913728_sign : coefficientCheck8 poly258 = true := by decide +kernel

private theorem key839913728 : checkKey 839913728 = true :=
  checkSlices key839913728_slice0 key839913728_slice1 key839913728_slice2 key839913728_slice3 key839913728_sum key839913728_sign

private theorem batch117 : Checked [839913729, 839913744, 839913745, 839913760, 839913984] := checkedRun (by decide +kernel)

private theorem batch118 : Checked [839914000, 839974912, 839974913, 839974928, 839974929] := checkedRun (by decide +kernel)

private theorem batch119 : Checked [839974944, 839975168, 839975169, 839975184, 839975185] := checkedRun (by decide +kernel)

private theorem batch120 : Checked [839975424, 839975425, 839979008, 839979009, 839979024] := checkedRun (by decide +kernel)

private theorem batch121 : Checked [839979025, 839979040, 839979264, 839979265, 839979280] := checkedRun (by decide +kernel)

private theorem batch122 : Checked [855638016, 855638017] := checkedRun (by decide +kernel)

private def poly259 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x40300000000000008020100000000000802001000000000180200010000000006020000100000000802000001000000080101100000000010010101000000000801010010000000140100110000000008010010010000000c01000200000000100100011000000010010001010000000601000011000000080001110000000008000101100000000400001200000000080000110100000004000002100000000600000111)

private theorem key855638032_slice0 : cauchyMapAt8 855638032 c4Blocks d2c3Map = poly259 := (CompiledRows.c4Check 855638032).trans (by decide +kernel)

private def poly260 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7020010000000000702000010000000070101100000000007010100100000000701001100000000070100100100000007010001100000000501000011)

private theorem key855638032_slice1 : cauchyMapAt8 855638032 P5Blocks negD2c2Map = poly260 := (CompiledRows.P5Check 855638032).trans (by decide +kernel)

private def poly261 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70200010000000007010011000000000701000110)

private theorem key855638032_slice2 : cauchyMapAt8 855638032 l5Blocks negL5Map = poly261 := (CompiledRows.l5Check 855638032).trans (by decide +kernel)

private theorem key855638032_slice3 : cauchyMapAt8 855638032 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 855638032).trans (by decide +kernel)

private def poly262 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x4030000000000000802010000000000100200010000000001020000100000000802000001000000100101010000000004010011000000000c010002000000001001000101000000080001110000000008000101100000000400001200000000080000110100000004000002100000000600000111)

private theorem key855638032_sum : mergeRows8 32 [poly259, poly260, poly261, poly3] = poly262 := by decide +kernel

private theorem key855638032_sign : coefficientCheck8 poly262 = true := by decide +kernel

private theorem key855638032 : checkKey 855638032 = true :=
  checkSlices key855638032_slice0 key855638032_slice1 key855638032_slice2 key855638032_slice3 key855638032_sum key855638032_sign

private theorem batch124 : Checked [855638033] := checkedRun (by decide +kernel)

private def poly263 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0xc02000000000000080101000000000014010010000000000c0100010000000010010000100000000801000001000000080001100000000008000100100000000400002000000000080000110000000006000010100000000800001001000000080000011000000002000000200000000600000011)

private theorem key855638048_slice0 : cauchyMapAt8 855638048 c4Blocks d2c3Map = poly263 := (CompiledRows.c4Check 855638048).trans (by decide +kernel)

private theorem key855638048_slice1 : cauchyMapAt8 855638048 P5Blocks negD2c2Map = poly108 := (CompiledRows.P5Check 855638048).trans (by decide +kernel)

private theorem key855638048_slice2 : cauchyMapAt8 855638048 l5Blocks negL5Map = poly109 := (CompiledRows.l5Check 855638048).trans (by decide +kernel)

private theorem key855638048_slice3 : cauchyMapAt8 855638048 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 855638048).trans (by decide +kernel)

private def poly264 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x802000000000000080101000000000004010010000000000c01000100000000080100000100000008000110000000000800010010000000080000110000000001000010100000000800001001000000080000011000000001000000200000000600000011)

private theorem key855638048_sum : mergeRows8 32 [poly263, poly108, poly109, poly3] = poly264 := by decide +kernel

private theorem key855638048_sign : coefficientCheck8 poly264 = true := by decide +kernel

private theorem key855638048 : checkKey 855638048 = true :=
  checkSlices key855638048_slice0 key855638048_slice1 key855638048_slice2 key855638048_slice3 key855638048_sum key855638048_sign

private theorem batch126 : Checked [855638049, 855638064] := checkedRun (by decide +kernel)

private def poly265 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x41200000000000008110100000000001411000100000000081100000100000008100101000000000810000200000000081000010100000004021000000000000c02000100000000060111000000000010011001000000000801100001000000100101010000000018010002000000001001000101000000060011010000000006001002000000000800100101000000080001020000000004000003000000000800000201)

private theorem key855638272_slice0 : cauchyMapAt8 855638272 c4Blocks d2c3Map = poly265 := (CompiledRows.c4Check 855638272).trans (by decide +kernel)

private def poly266 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7110001000000000710010100000000071000020000000007100001010000000701100100000000050011010000000007001002000000000700100101)

private theorem key855638272_slice1 : cauchyMapAt8 855638272 P5Blocks negD2c2Map = poly266 := (CompiledRows.P5Check 855638272).trans (by decide +kernel)

private def poly267 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x71100010000000007011001000000000701000200)

private theorem key855638272_slice2 : cauchyMapAt8 855638272 l5Blocks negL5Map = poly267 := (CompiledRows.l5Check 855638272).trans (by decide +kernel)

private theorem key855638272_slice3 : cauchyMapAt8 855638272 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 855638272).trans (by decide +kernel)

private def poly268 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x41200000000000008110100000000000411000100000000081100000100000004021000000000000c02000100000000060111000000000008011000010000001001010100000000100100020000000010010001010000000100100200000000080001020000000004000003000000000800000201)

private theorem key855638272_sum : mergeRows8 32 [poly265, poly266, poly267, poly3] = poly268 := by decide +kernel

private theorem key855638272_sign : coefficientCheck8 poly268 = true := by decide +kernel

private theorem key855638272 : checkKey 855638272 = true :=
  checkSlices key855638272_slice0 key855638272_slice1 key855638272_slice2 key855638272_slice3 key855638272_sum key855638272_sign

private theorem batch128 : Checked [855638273] := checkedRun (by decide +kernel)

private def poly269 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x1011000000000000081001000000000008100010000000000c100001000000000610000010000000081000000100000008020000000000000e0110000000000008010100000000000c0100100000000020010001000000000a010000100000000801000001000000060011000000000006001010000000000a00100100000000040010001000000008001000010000000800011000000000080001010000000008000100100000001000001100000000080000100100000008000002000000000e0000011000000008000001010000000600000011)

private theorem key855638288_slice0 : cauchyMapAt8 855638288 c4Blocks d2c3Map = poly269 := (CompiledRows.c4Check 855638288).trans (by decide +kernel)

private def poly270 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000100000000070100100000000007010000100000000700100100)

private theorem key855638288_slice1 : cauchyMapAt8 855638288 P5Blocks negD2c2Map = poly270 := (CompiledRows.P5Check 855638288).trans (by decide +kernel)

private def poly271 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x71100000000000007100010000000000710000010000000070110000000000007010001000000000700101000000000070010001000000007000011000000000700000110)

private theorem key855638288_slice2 : cauchyMapAt8 855638288 l5Blocks negL5Map = poly271 := (CompiledRows.l5Check 855638288).trans (by decide +kernel)

private theorem key855638288_slice3 : cauchyMapAt8 855638288 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 855638288).trans (by decide +kernel)

private def poly272 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x8110000000000000810010000000000041000010000000001100000100000000810000001000000080200000000000006011000000000000801010000000000040100100000000018010001000000000201000010000000080100000100000006001100000000000100101000000000020010010000000003001000100000000800100001000000080001100000000008000101000000000800010010000000080000110000000008000010010000000800000200000000060000011000000008000001010000000600000011)

private theorem key855638288_sum : mergeRows8 32 [poly269, poly270, poly271, poly3] = poly272 := by decide +kernel

private theorem key855638288_sign : coefficientCheck8 poly272 = true := by decide +kernel

private theorem key855638288 : checkKey 855638288 = true :=
  checkSlices key855638288_slice0 key855638288_slice1 key855638288_slice2 key855638288_slice3 key855638288_sum key855638288_sign

private theorem batch130 : Checked [855638289, 855638304] := checkedRun (by decide +kernel)

private def poly273 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x4200000000000000811000000000000061010000000000008100100000000001410000100000000081000000100000008011000000000000c01000100000000020020000000000006001100000000001000100100000000080010000100000008000101000000000c000002000000000800000101)

private theorem key855638528_slice0 : cauchyMapAt8 855638528 c4Blocks d2c3Map = poly273 := (CompiledRows.c4Check 855638528).trans (by decide +kernel)

private theorem key855638528_slice1 : cauchyMapAt8 855638528 P5Blocks negD2c2Map = poly145 := (CompiledRows.P5Check 855638528).trans (by decide +kernel)

private theorem key855638528_slice2 : cauchyMapAt8 855638528 l5Blocks negL5Map = poly146 := (CompiledRows.l5Check 855638528).trans (by decide +kernel)

private theorem key855638528_slice3 : cauchyMapAt8 855638528 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 855638528).trans (by decide +kernel)

private def poly274 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x811000000000000011010000000000008100100000000000410000100000000081000000100000008011000000000000c01000100000000010020000000000006001100000000000800100001000000080001010000000008000002000000000800000101)

private theorem key855638528_sum : mergeRows8 32 [poly273, poly145, poly146, poly3] = poly274 := by decide +kernel

private theorem key855638528_sign : coefficientCheck8 poly274 = true := by decide +kernel

private theorem key855638528 : checkKey 855638528 = true :=
  checkSlices key855638528_slice0 key855638528_slice1 key855638528_slice2 key855638528_slice3 key855638528_sum key855638528_sign

private theorem certified : Checked shard62 :=
  (both
 (both
 (both
 (both
 (both
 (both
 (both
 (single key823136513)
 batch1)
 (both
 (single key823136528)
 (single key823136529)))
 (both
 (both
 batch4
 (single key823136544))
 (both
 batch6
 (single key823136784))))
 (both
 (both
 (both
 batch8
 (single key823197696))
 (both
 (single key823197697)
 batch11))
 (both
 (both
 (single key823197712)
 (single key823197713))
 (both
 batch14
 (single key823197728)))))
 (both
 (both
 (both
 (both
 batch16
 (single key823197952))
 (both
 (single key823197953)
 batch19))
 (both
 (both
 (single key823197968)
 (single key823197969))
 (both
 batch22
 (single key823198208))))
 (both
 (both
 (both
 (single key823198209)
 batch25)
 (both
 (single key823201792)
 (single key823201793)))
 (both
 (both
 batch28
 (single key823201808))
 (both
 (single key823201809)
 (both
 batch31
 (single key823202048)))))))
 (both
 (both
 (both
 (both
 (both
 (single key823202049)
 batch34)
 (both
 batch35
 batch36))
 (both
 (both
 batch37
 batch38)
 (both
 batch39
 (single key838860800))))
 (both
 (both
 (both
 (single key838860801)
 batch42)
 (both
 (single key838860816)
 (single key838860817)))
 (both
 (both
 batch45
 (single key838860832))
 (both
 (single key838860833)
 batch48))))
 (both
 (both
 (both
 (both
 (single key838860848)
 batch50)
 (both
 (single key838861056)
 (single key838861057)))
 (both
 (both
 batch53
 (single key838861072))
 (both
 (single key838861073)
 batch56)))
 (both
 (both
 (both
 (single key838861088)
 batch58)
 (both
 (single key838861312)
 (single key838861313)))
 (both
 (both
 batch61
 (single key838861328))
 (both
 batch63
 (both
 (single key838861568)
 batch65)))))))
 (both
 (both
 (both
 (both
 (both
 (both
 (single key838864896)
 (single key838864897))
 (both
 (single key838864912)
 (single key838864913)))
 (both
 (both
 (single key838864928)
 batch71)
 (both
 (single key838865152)
 (single key838865153))))
 (both
 (both
 (both
 (single key838865168)
 batch75)
 (both
 (single key838865408)
 batch77))
 (both
 (both
 (single key838926337)
 batch79)
 (both
 (single key838926352)
 (single key838926353)))))
 (both
 (both
 (both
 (both
 batch82
 (single key838926368))
 (both
 batch84
 (single key838926592)))
 (both
 (both
 (single key838926593)
 batch87)
 (both
 (single key838926608)
 (single key838926609))))
 (both
 (both
 (both
 batch90
 (single key838926848))
 (both
 (single key838926849)
 batch93))
 (both
 (both
 batch94
 (single key838930448))
 (both
 batch96
 (both
 (single key838930688)
 batch98))))))
 (both
 (both
 (both
 (both
 (both
 batch99
 batch100)
 (both
 batch101
 (single key839909392)))
 (both
 (both
 (single key839909393)
 (single key839909408))
 (both
 batch105
 (single key839909632))))
 (both
 (both
 (both
 (single key839909633)
 (single key839909648))
 (both
 batch109
 (single key839909888)))
 (both
 (both
 batch111
 (single key839913488))
 (both
 batch113
 (single key839913504)))))
 (both
 (both
 (both
 (both
 batch115
 (single key839913728))
 (both
 batch117
 batch118))
 (both
 (both
 batch119
 batch120)
 (both
 batch121
 batch122)))
 (both
 (both
 (both
 (single key855638032)
 batch124)
 (both
 (single key855638048)
 batch126))
 (both
 (both
 (single key855638272)
 batch128)
 (both
 (single key855638288)
 (both
 batch130
 (single key855638528)))))))))

theorem shard62_all : (shard62.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := certified.valid

theorem shard62_coeff : ∀ k ∈ shard62, coefficientCheck8 (cauchySumMapAt8 k bandPairs) = true :=
  List.all_eq_true.mp shard62_all

#print axioms shard62_all

#print axioms shard62_coeff

end Conjectures.EnzymeCRNT.VassenaBandShard62
