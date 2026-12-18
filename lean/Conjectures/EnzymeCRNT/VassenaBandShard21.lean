import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandShard21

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

private theorem batch0 : Checked [20123648, 20123649, 20123650, 20123664, 20123665] := checkedRun (by decide +kernel)

private theorem batch1 : Checked [20127744, 20127745, 20127760, 20971520] := checkedRun (by decide +kernel)

private def poly0 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x40003010000000002000300100000000c000202000000000a000201100000000c00020101000000040002001100000004000103000000000a000102100000000c000102010000000c0001011100000002000003100000000400000211)

private theorem key20971521_slice0 : cauchyMapAt8 20971521 c4Blocks d2c3Map = poly0 := (CompiledRows.c4Check 20971521).trans (by decide +kernel)

private def poly1 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30002011000000003000102100000000300010111)

private theorem key20971521_slice1 : cauchyMapAt8 20971521 P5Blocks negD2c2Map = poly1 := (CompiledRows.P5Check 20971521).trans (by decide +kernel)

private def poly2 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30002020000000003000201100000000300010210)

private theorem key20971521_slice2 : cauchyMapAt8 20971521 l5Blocks negL5Map = poly2 := (CompiledRows.l5Check 20971521).trans (by decide +kernel)

private def poly3 : Poly8 := wordPoly (nat_lit 0) (nat_lit 0x0)

private theorem key20971521_slice3 : cauchyMapAt8 20971521 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20971521).trans (by decide +kernel)

private def poly4 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x4000301000000000200030010000000080002020000000002000201100000000c000201010000000400020011000000040001030000000002000102100000000c00010201000000080001011100000002000003100000000400000211)

private theorem key20971521_sum : mergeRows8 32 [poly0, poly1, poly2, poly3] = poly4 := by decide +kernel

private theorem key20971521_sign : coefficientCheck8 poly4 = true := by decide +kernel

private theorem key20971521 : checkKey 20971521 = true :=
  checkSlices key20971521_slice0 key20971521_slice1 key20971521_slice2 key20971521_slice3 key20971521_sum key20971521_sign

private theorem batch3 : Checked [20971522] := checkedRun (by decide +kernel)

private def poly5 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x200031000000000040003010000000004000300010000000a0002110000000008000210010000000600020200000000020002011000000018000201010000000200020011000000060002000200000006000112000000001400011101000000060001100200000002000102100000000c0001020100000006000101110000000c0001010200000002000100120000000400001201000000060000110200000002000002110000000200000112)

private theorem key20971536_slice0 : cauchyMapAt8 20971536 c4Blocks d2c3Map = poly5 := (CompiledRows.c4Check 20971536).trans (by decide +kernel)

private def poly6 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x10003100000000001000300100000000300021100000000070002100100000003000201100000000300020011000000010001120000000007000111010000000500011002000000010001021000000003000101110000000100010012)

private theorem key20971536_slice1 : cauchyMapAt8 20971536 P5Blocks negD2c2Map = poly6 := (CompiledRows.P5Check 20971536).trans (by decide +kernel)

private def poly7 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x300021100000000070002010100000007000111010000000300010111)

private theorem key20971536_slice2 : cauchyMapAt8 20971536 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 20971536).trans (by decide +kernel)

private theorem key20971536_slice3 : cauchyMapAt8 20971536 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20971536).trans (by decide +kernel)

private def poly8 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x40003010000000001000300100000000400030001000000020002110000000006000202000000000100020110000000100002010100000001000200110000000600020002000000040001120000000004000111010000000c0001020100000001000101110000000c000101020000000400001201000000060000110200000002000002110000000200000112)

private theorem key20971536_sum : mergeRows8 32 [poly5, poly6, poly7, poly3] = poly8 := by decide +kernel

private theorem key20971536_sign : coefficientCheck8 poly8 = true := by decide +kernel

private theorem key20971536 : checkKey 20971536 = true :=
  checkSlices key20971536_slice0 key20971536_slice1 key20971536_slice2 key20971536_slice3 key20971536_sum key20971536_sign

private def poly9 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x400030000000000080002100000000018000201000000000c000200100000000c00020001000000140001110000000006000110100000000c000110010000000c000102000000001a00010110000000180001010100000002000100200000001000010011000000040000120000000004000011100000000c000011010000000400001011000000080000021000000002000001200000000c000001110000000200000021)

private theorem key20971537_slice0 : cauchyMapAt8 20971537 c4Blocks d2c3Map = poly9 := (CompiledRows.c4Check 20971537).trans (by decide +kernel)

private def poly10 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7000210000000000700020010000000070001110000000003000110100000000b000110010000000b00010110000000070001001100000003000011100000000300001011)

private theorem key20971537_slice1 : cauchyMapAt8 20971537 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 20971537).trans (by decide +kernel)

private def poly11 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7000201000000000300020010000000070001110000000003000110100000000b00010110000000030001002000000003000011100000000300000120)

private theorem key20971537_slice2 : cauchyMapAt8 20971537 l5Blocks negL5Map = poly11 := (CompiledRows.l5Check 20971537).trans (by decide +kernel)

private theorem key20971537_slice3 : cauchyMapAt8 20971537 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20971537).trans (by decide +kernel)

private def poly12 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x40003000000000010000201000000000c00020001000000040001110000000001000110100000000c000102000000000200010110000000180001010100000001000100200000000800010011000000040000120000000003000011100000000c00001101000000080000021000000001000001200000000c000001110000000200000021)

private theorem key20971537_sum : mergeRows8 32 [poly9, poly10, poly11, poly3] = poly12 := by decide +kernel

private theorem key20971537_sign : coefficientCheck8 poly12 = true := by decide +kernel

private theorem key20971537 : checkKey 20971537 = true :=
  checkSlices key20971537_slice0 key20971537_slice1 key20971537_slice2 key20971537_slice3 key20971537_sum key20971537_sign

private theorem batch6 : Checked [20971538] := checkedRun (by decide +kernel)

private def poly13 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x2000300000000000a00021000000000060002010000000002000200100000000c0002000100000004000120000000000c000111000000000200011010000000140001100100000004000101100000000c000101010000000600010011000000060001000200000002000021000000000400002001000000020000111000000008000011010000000200001011000000060000100200000004000001110000000200000012)

private theorem key20971552_slice0 : cauchyMapAt8 20971552 c4Blocks d2c3Map = poly13 := (CompiledRows.c4Check 20971552).trans (by decide +kernel)

private def poly14 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30002100000000003000200100000000300011100000000070001100100000003000101100000000300010011)

private theorem key20971552_slice1 : cauchyMapAt8 20971552 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 20971552).trans (by decide +kernel)

private def poly15 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3000210000000000300020001000000030001200000000003000110100000000700011001000000030001001100000003000020010000000300001011)

private theorem key20971552_slice2 : cauchyMapAt8 20971552 l5Blocks negL5Map = poly15 := (CompiledRows.l5Check 20971552).trans (by decide +kernel)

private theorem key20971552_slice3 : cauchyMapAt8 20971552 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20971552).trans (by decide +kernel)

private def poly16 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x20003000000000002000210000000000600020100000000010002001000000008000200010000000800011100000000010001101000000004000110010000000c00010101000000010001001100000006000100020000000200002100000000020000111000000008000011010000000100001011000000060000100200000004000001110000000200000012)

private theorem key20971552_sum : mergeRows8 32 [poly13, poly14, poly15, poly3] = poly16 := by decide +kernel

private theorem key20971552_sign : coefficientCheck8 poly16 = true := by decide +kernel

private theorem key20971552 : checkKey 20971552 = true :=
  checkSlices key20971552_slice0 key20971552_slice1 key20971552_slice2 key20971552_slice3 key20971552_sum key20971552_sign

private def poly17 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xc0002000000000014000110000000000c0001010000000010000100100000000c000100010000000400002000000000080000110000000006000010100000000c000010010000000a0000011000000002000000200000000800000011)

private theorem key20971553_slice0 : cauchyMapAt8 20971553 c4Blocks d2c3Map = poly17 := (CompiledRows.c4Check 20971553).trans (by decide +kernel)

private def poly18 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70001100000000007000100100000000300001010)

private theorem key20971553_slice1 : cauchyMapAt8 20971553 P5Blocks negD2c2Map = poly18 := (CompiledRows.P5Check 20971553).trans (by decide +kernel)

private def poly19 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30002000000000007000110000000000700010010000000030000200000000007000010100000000300000020)

private theorem key20971553_slice2 : cauchyMapAt8 20971553 l5Blocks negL5Map = poly19 := (CompiledRows.l5Check 20971553).trans (by decide +kernel)

private theorem key20971553_slice3 : cauchyMapAt8 20971553 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20971553).trans (by decide +kernel)

private def poly20 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x80002000000000004000110000000000c000101000000000c00010001000000080000110000000005000010100000000c000010010000000a0000011000000001000000200000000800000011)

private theorem key20971553_sum : mergeRows8 32 [poly17, poly18, poly19, poly3] = poly20 := by decide +kernel

private theorem key20971553_sign : coefficientCheck8 poly20 = true := by decide +kernel

private theorem key20971553 : checkKey 20971553 = true :=
  checkSlices key20971553_slice0 key20971553_slice1 key20971553_slice2 key20971553_slice3 key20971553_sum key20971553_sign

private theorem batch9 : Checked [20971554, 20971568, 20971569] := checkedRun (by decide +kernel)

private def poly21 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x60012010000000004001200010000000a001102000000001400110101000000060011000200000002001003000000000800100201000000060010010200000006000202000000000c00020101000000040001030000000018000102010000000c0001010200000004000003010000000600000202)

private theorem key20975616_slice0 : cauchyMapAt8 20975616 c4Blocks d2c3Map = poly21 := (CompiledRows.c4Check 20975616).trans (by decide +kernel)

private def poly22 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10012010000000003001102000000000700110101000000010010030000000007001002010000000500100102)

private theorem key20975616_slice1 : cauchyMapAt8 20975616 P5Blocks negD2c2Map = poly22 := (CompiledRows.P5Check 20975616).trans (by decide +kernel)

private def poly23 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30011020000000007001101010000000700010201)

private theorem key20975616_slice2 : cauchyMapAt8 20975616 l5Blocks negL5Map = poly23 := (CompiledRows.l5Check 20975616).trans (by decide +kernel)

private theorem key20975616_slice3 : cauchyMapAt8 20975616 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20975616).trans (by decide +kernel)

private def poly24 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x400120100000000040012000100000002001102000000000400110101000000060011000200000006000202000000000c00020101000000040001030000000010000102010000000c0001010200000004000003010000000600000202)

private theorem key20975616_sum : mergeRows8 32 [poly21, poly22, poly23, poly3] = poly24 := by decide +kernel

private theorem key20975616_sign : coefficientCheck8 poly24 = true := by decide +kernel

private theorem key20975616 : checkKey 20975616 = true :=
  checkSlices key20975616_slice0 key20975616_slice1 key20975616_slice2 key20975616_slice3 key20975616_sum key20975616_sign

private def poly25 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x400120000000000140011010000000004001100100000000c00110001000000080010020000000006001001100000000c0010010100000004001000110000000c000201000000000600020010000000180001020000000014000101100000001800010101000000080001001100000004000003000000000a000002100000000c000002010000000c00000111)

private theorem key20975617_slice0 : cauchyMapAt8 20975617 c4Blocks d2c3Map = poly25 := (CompiledRows.c4Check 20975617).trans (by decide +kernel)

private def poly26 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7001101000000000300110010000000070010020000000003001001100000000b001001010000000300100011000000070001011000000003000002100000000300000111)

private theorem key20975617_slice1 : cauchyMapAt8 20975617 P5Blocks negD2c2Map = poly26 := (CompiledRows.P5Check 20975617).trans (by decide +kernel)

private def poly27 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70011010000000003001100100000000300100110000000070001020000000007000101100000000300000210)

private theorem key20975617_slice2 : cauchyMapAt8 20975617 l5Blocks negL5Map = poly27 := (CompiledRows.l5Check 20975617).trans (by decide +kernel)

private theorem key20975617_slice3 : cauchyMapAt8 20975617 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20975617).trans (by decide +kernel)

private def poly28 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x400120000000000040011010000000003001100100000000c0011000100000001001001100000000c0002010000000006000200100000001000010200000000040001011000000018000101010000000800010011000000040000030000000002000002100000000c000002010000000800000111)

private theorem key20975617_sum : mergeRows8 32 [poly25, poly26, poly27, poly3] = poly28 := by decide +kernel

private theorem key20975617_sign : coefficientCheck8 poly28 = true := by decide +kernel

private theorem key20975617 : checkKey 20975617 = true :=
  checkSlices key20975617_slice0 key20975617_slice1 key20975617_slice2 key20975617_slice3 key20975617_sum key20975617_sign

private theorem batch12 : Checked [20975618] := checkedRun (by decide +kernel)

private def poly29 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x6001200000000000600111000000000140011010000000002001100100000001400110001000000060010110000000008001010010000000600100200000000020010011000000010001001010000000200100011000000060010000200000004000210000000000c000201000000000c000200010000000e000111000000000c000110010000000c000102000000000400010110000000300001010100000004000100110000000c0001000200000004000012000000001000001101000000060000100200000002000002100000000c0000020100000006000001110000000c000001020000000200000012)

private theorem key20975632_slice0 : cauchyMapAt8 20975632 c4Blocks d2c3Map = poly29 := (CompiledRows.c4Check 20975632).trans (by decide +kernel)

private def poly30 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x1001200000000000700110100000000070011000100000005001002000000000f001001010000000500100002000000030002100000000005000200100000000300011100000000070001100100000007000101100000000700010011000000010000021000000003000001110000000100000012)

private theorem key20975632_slice1 : cauchyMapAt8 20975632 P5Blocks negD2c2Map = poly30 := (CompiledRows.P5Check 20975632).trans (by decide +kernel)

private def poly31 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x30011100000000007001101000000000700110001000000030010110000000007001010010000000300100110000000030010001100000003000111000000000f0001010100000007000011010000000300000111)

private theorem key20975632_slice2 : cauchyMapAt8 20975632 l5Blocks negL5Map = poly31 := (CompiledRows.l5Check 20975632).trans (by decide +kernel)

private theorem key20975632_slice3 : cauchyMapAt8 20975632 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20975632).trans (by decide +kernel)

private def poly32 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x40012000000000002001110000000000400110100000000020011001000000004001100010000000200101100000000010010011000000001001000110000000c0002010000000005000200100000000c00020001000000060001110000000004000110010000000c000102000000000300010110000000200001010100000003000100110000000c000100020000000400001200000000080000110100000006000010020000000c0000020100000001000001110000000c00000102)

private theorem key20975632_sum : mergeRows8 32 [poly29, poly30, poly31, poly3] = poly32 := by decide +kernel

private theorem key20975632_sign : coefficientCheck8 poly32 = true := by decide +kernel

private theorem key20975632 : checkKey 20975632 = true :=
  checkSlices key20975632_slice0 key20975632_slice1 key20975632_slice2 key20975632_slice3 key20975632_sum key20975632_sign

private def poly33 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x14001100000000000800101000000000100010010000000008001000100000000c001000010000000c000200000000000c00011000000000300001010000000018000100100000001800010001000000100000110000000004000010100000000c000010010000000c000002000000001a00000110000000180000010100000002000000200000001000000011)

private theorem key20975633_slice0 : cauchyMapAt8 20975633 c4Blocks d2c3Map = poly33 := (CompiledRows.c4Check 20975633).trans (by decide +kernel)

private def poly34 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7001100000000000f0010010000000003001000100000000b0010000100000007000110000000000f0001001000000003000010100000000b000001100000000700000011)

private theorem key20975633_slice1 : cauchyMapAt8 20975633 P5Blocks negD2c2Map = poly34 := (CompiledRows.P5Check 20975633).trans (by decide +kernel)

private def poly35 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x700110000000000070010100000000007001000100000000f000101000000000700010010000000070000110000000003000010100000000b000001100000000300000020)

private theorem key20975633_slice2 : cauchyMapAt8 20975633 l5Blocks negL5Map = poly35 := (CompiledRows.l5Check 20975633).trans (by decide +kernel)

private theorem key20975633_slice3 : cauchyMapAt8 20975633 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20975633).trans (by decide +kernel)

private def poly36 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x40011000000000003001000100000000c00020000000000040001100000000020000101000000001800010001000000080000110000000003000010100000000c000010010000000c000002000000000200000110000000180000010100000001000000200000000800000011)

private theorem key20975633_sum : mergeRows8 32 [poly33, poly34, poly35, poly3] = poly36 := by decide +kernel

private theorem key20975633_sign : coefficientCheck8 poly36 = true := by decide +kernel

private theorem key20975633 : checkKey 20975633 = true :=
  checkSlices key20975633_slice0 key20975633_slice1 key20975633_slice2 key20975633_slice3 key20975633_sum key20975633_sign

private theorem batch15 : Checked [20975634] := checkedRun (by decide +kernel)

private def poly37 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xa00110000000000060010100000000006001001000000000200100010000000080010000100000006000200000000000e000110000000000c0001010000000004000100100000001800010001000000020000200000000008000011000000000200001010000000100000100100000004000001100000000c0000010100000006000000110000000600000002)

private theorem key20975648_slice0 : cauchyMapAt8 20975648 c4Blocks d2c3Map = poly37 := (CompiledRows.c4Check 20975648).trans (by decide +kernel)

private def poly38 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x300110000000000050010010000000007001000010000000300011000000000070001001000000003000001100000000300000011)

private theorem key20975648_slice1 : cauchyMapAt8 20975648 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 20975648).trans (by decide +kernel)

private def poly39 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x300110000000000030010100000000003001000100000000300011000000000070001000100000007000010010000000300000011)

private theorem key20975648_slice2 : cauchyMapAt8 20975648 l5Blocks negL5Map = poly39 := (CompiledRows.l5Check 20975648).trans (by decide +kernel)

private theorem key20975648_slice3 : cauchyMapAt8 20975648 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20975648).trans (by decide +kernel)

private def poly40 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x20011000000000002001010000000000100100010000000060002000000000006000110000000000c000101000000000300010010000000100001000100000002000020000000000800001100000000020000101000000008000010010000000c0000010100000001000000110000000600000002)

private theorem key20975648_sum : mergeRows8 32 [poly37, poly38, poly39, poly3] = poly40 := by decide +kernel

private theorem key20975648_sign : coefficientCheck8 poly40 = true := by decide +kernel

private theorem key20975648 : checkKey 20975648 = true :=
  checkSlices key20975648_slice0 key20975648_slice1 key20975648_slice2 key20975648_slice3 key20975648_sum key20975648_sign

private def poly41 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x800100000000000180001000000000010000010000000000c0000010000000010000000100000000c00000001)

private theorem key20975649_slice0 : cauchyMapAt8 20975649 c4Blocks d2c3Map = poly41 := (CompiledRows.c4Check 20975649).trans (by decide +kernel)

private def poly42 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000010)

private theorem key20975649_slice1 : cauchyMapAt8 20975649 P5Blocks negD2c2Map = poly42 := (CompiledRows.P5Check 20975649).trans (by decide +kernel)

private def poly43 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70001000000000007000010000000000700000010)

private theorem key20975649_slice2 : cauchyMapAt8 20975649 l5Blocks negL5Map = poly43 := (CompiledRows.l5Check 20975649).trans (by decide +kernel)

private theorem key20975649_slice3 : cauchyMapAt8 20975649 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20975649).trans (by decide +kernel)

private def poly44 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x100001000000000008000010000000000c000001000000000c00000001)

private theorem key20975649_sum : mergeRows8 32 [poly41, poly42, poly43, poly3] = poly44 := by decide +kernel

private theorem key20975649_sign : coefficientCheck8 poly44 = true := by decide +kernel

private theorem key20975649 : checkKey 20975649 = true :=
  checkSlices key20975649_slice0 key20975649_slice1 key20975649_slice2 key20975649_slice3 key20975649_sum key20975649_sign

private theorem batch18 : Checked [20975650, 20975664, 20975665] := checkedRun (by decide +kernel)

private def poly45 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x200210000000000040020010000000004002000010000000c0011010000000008001100010000000a001002000000001400100101000000060010000200000006000102000000000c0001010100000002000003000000000c000002010000000600000102)

private theorem key20979712_slice0 : cauchyMapAt8 20979712 c4Blocks d2c3Map = poly45 := (CompiledRows.c4Check 20979712).trans (by decide +kernel)

private def poly46 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30011010000000003001002000000000700100101)

private theorem key20979712_slice1 : cauchyMapAt8 20979712 P5Blocks negD2c2Map = poly46 := (CompiledRows.P5Check 20979712).trans (by decide +kernel)

private def poly47 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3002001000000000300200001000000030010020000000007001001010000000300000201)

private theorem key20979712_slice2 : cauchyMapAt8 20979712 l5Blocks negL5Map = poly47 := (CompiledRows.l5Check 20979712).trans (by decide +kernel)

private theorem key20979712_slice3 : cauchyMapAt8 20979712 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20979712).trans (by decide +kernel)

private def poly48 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x2002100000000000800110100000000080011000100000002001002000000000400100101000000060010000200000006000102000000000c00010101000000020000030000000008000002010000000600000102)

private theorem key20979712_sum : mergeRows8 32 [poly45, poly46, poly47, poly3] = poly48 := by decide +kernel

private theorem key20979712_sign : coefficientCheck8 poly48 = true := by decide +kernel

private theorem key20979712 : checkKey 20979712 = true :=
  checkSlices key20979712_slice0 key20979712_slice1 key20979712_slice2 key20979712_slice3 key20979712_sum key20979712_sign

private def poly49 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x4002000000000000800110000000000140010010000000004001000100000000c001000010000000c0001010000000006000100100000000c000002000000000a000001100000000c000001010000000400000011)

private theorem key20979713_slice0 : cauchyMapAt8 20979713 c4Blocks d2c3Map = poly49 := (CompiledRows.c4Check 20979713).trans (by decide +kernel)

private def poly50 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70010010000000003001000100000000300000110)

private theorem key20979713_slice1 : cauchyMapAt8 20979713 P5Blocks negD2c2Map = poly50 := (CompiledRows.P5Check 20979713).trans (by decide +kernel)

private def poly51 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3002000000000000700100100000000030010001000000003000002000000000300000110)

private theorem key20979713_slice2 : cauchyMapAt8 20979713 l5Blocks negL5Map = poly51 := (CompiledRows.l5Check 20979713).trans (by decide +kernel)

private theorem key20979713_slice3 : cauchyMapAt8 20979713 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20979713).trans (by decide +kernel)

private def poly52 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x800110000000000040010010000000003001000100000000c001000010000000c000101000000000600010010000000080000020000000002000001100000000c000001010000000400000011)

private theorem key20979713_sum : mergeRows8 32 [poly49, poly50, poly51, poly3] = poly52 := by decide +kernel

private theorem key20979713_sign : coefficientCheck8 poly52 = true := by decide +kernel

private theorem key20979713 : checkKey 20979713 = true :=
  checkSlices key20979713_slice0 key20979713_slice1 key20979713_slice2 key20979713_slice3 key20979713_sum key20979713_sign

private theorem batch21 : Checked [20979714] := checkedRun (by decide +kernel)

private def poly53 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x4002000000000000c00110000000000040010100000000014001001000000000200100010000000140010000100000002000110000000000c000101000000000c000100010000000400001100000000040000100100000006000002000000000200000110000000180000010100000002000000110000000600000002)

private theorem key20979728_slice0 : cauchyMapAt8 20979728 c4Blocks d2c3Map = poly53 := (CompiledRows.c4Check 20979728).trans (by decide +kernel)

private def poly54 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x300110000000000070010010000000007001000010000000100011000000000050001001000000003000001100000000300000011)

private theorem key20979728_slice1 : cauchyMapAt8 20979728 P5Blocks negD2c2Map = poly54 := (CompiledRows.P5Check 20979728).trans (by decide +kernel)

private def poly55 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x300200000000000070010010000000007001000010000000700000101)

private theorem key20979728_slice2 : cauchyMapAt8 20979728 l5Blocks negL5Map = poly55 := (CompiledRows.l5Check 20979728).trans (by decide +kernel)

private theorem key20979728_slice3 : cauchyMapAt8 20979728 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20979728).trans (by decide +kernel)

private def poly56 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x80011000000000004001010000000000400100100000000020010001000000004001000010000000c0001010000000005000100100000000c000100010000000400001100000000040000100100000006000002000000000100000110000000100000010100000001000000110000000600000002)

private theorem key20979728_sum : mergeRows8 32 [poly53, poly54, poly55, poly3] = poly56 := by decide +kernel

private theorem key20979728_sign : coefficientCheck8 poly56 = true := by decide +kernel

private theorem key20979728 : checkKey 20979728 = true :=
  checkSlices key20979728_slice0 key20979728_slice1 key20979728_slice2 key20979728_slice3 key20979728_sum key20979728_sign

private def poly57 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x14001000000000000c00010000000000040000100000000018000001000000000c000000100000000c00000001)

private theorem key20979729_slice0 : cauchyMapAt8 20979729 c4Blocks d2c3Map = poly57 := (CompiledRows.c4Check 20979729).trans (by decide +kernel)

private theorem key20979729_slice1 : cauchyMapAt8 20979729 P5Blocks negD2c2Map = poly42 := (CompiledRows.P5Check 20979729).trans (by decide +kernel)

private def poly58 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70010000000000007000001000000000300000010)

private theorem key20979729_slice2 : cauchyMapAt8 20979729 l5Blocks negL5Map = poly58 := (CompiledRows.l5Check 20979729).trans (by decide +kernel)

private theorem key20979729_slice3 : cauchyMapAt8 20979729 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20979729).trans (by decide +kernel)

private def poly59 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x4001000000000000c00010000000000040000100000000010000001000000000c00000001)

private theorem key20979729_sum : mergeRows8 32 [poly57, poly42, poly58, poly3] = poly59 := by decide +kernel

private theorem key20979729_sign : coefficientCheck8 poly59 = true := by decide +kernel

private theorem key20979729 : checkKey 20979729 = true :=
  checkSlices key20979729_slice0 key20979729_slice1 key20979729_slice2 key20979729_slice3 key20979729_sum key20979729_sign

private theorem batch24 : Checked [20979730] := checkedRun (by decide +kernel)

private def poly60 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xa0010000000000006000100000000000400001000000000060000010000000002000000100000000c00000001)

private theorem key20979744_slice0 : cauchyMapAt8 20979744 c4Blocks d2c3Map = poly60 := (CompiledRows.c4Check 20979744).trans (by decide +kernel)

private def poly61 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3001000000000000300000010)

private theorem key20979744_slice1 : cauchyMapAt8 20979744 P5Blocks negD2c2Map = poly61 := (CompiledRows.P5Check 20979744).trans (by decide +kernel)

private def poly62 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3001000000000000300000001)

private theorem key20979744_slice2 : cauchyMapAt8 20979744 l5Blocks negL5Map = poly62 := (CompiledRows.l5Check 20979744).trans (by decide +kernel)

private theorem key20979744_slice3 : cauchyMapAt8 20979744 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20979744).trans (by decide +kernel)

private def poly63 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x20010000000000006000100000000000400001000000000060000010000000001000000100000000800000001)

private theorem key20979744_sum : mergeRows8 32 [poly60, poly61, poly62, poly3] = poly63 := by decide +kernel

private theorem key20979744_sign : coefficientCheck8 poly63 = true := by decide +kernel

private theorem key20979744 : checkKey 20979744 = true :=
  checkSlices key20979744_slice0 key20979744_slice1 key20979744_slice2 key20979744_slice3 key20979744_sum key20979744_sign

private theorem batch26 : Checked [20979745, 20979760, 20983808, 20983809] := checkedRun (by decide +kernel)

private def poly64 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x60010000000000004000001000000000400000001)

private theorem key20983824_slice0 : cauchyMapAt8 20983824 c4Blocks d2c3Map = poly64 := (CompiledRows.c4Check 20983824).trans (by decide +kernel)

private def poly65 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1001000000000000100000010)

private theorem key20983824_slice1 : cauchyMapAt8 20983824 P5Blocks negD2c2Map = poly65 := (CompiledRows.P5Check 20983824).trans (by decide +kernel)

private theorem key20983824_slice2 : cauchyMapAt8 20983824 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 20983824).trans (by decide +kernel)

private theorem key20983824_slice3 : cauchyMapAt8 20983824 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 20983824).trans (by decide +kernel)

private def poly66 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x400100000000000040000010000000001000000100000000400000001)

private theorem key20983824_sum : mergeRows8 32 [poly64, poly65, poly3, poly3] = poly66 := by decide +kernel

private theorem key20983824_sign : coefficientCheck8 poly66 = true := by decide +kernel

private theorem key20983824 : checkKey 20983824 = true :=
  checkSlices key20983824_slice0 key20983824_slice1 key20983824_slice2 key20983824_slice3 key20983824_sum key20983824_sign

private theorem batch28 : Checked [20983825, 20983840, 21037056] := checkedRun (by decide +kernel)

private def poly67 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x20003000000000010000201000000000600020010000000080002000100000008000102000000000e000101100000001000010101000000080001001100000004000002100000000600000111)

private theorem key21037057_slice0 : cauchyMapAt8 21037057 c4Blocks d2c3Map = poly67 := (CompiledRows.c4Check 21037057).trans (by decide +kernel)

private def poly68 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30002001000000007000101100000000300010011)

private theorem key21037057_slice1 : cauchyMapAt8 21037057 P5Blocks negD2c2Map = poly68 := (CompiledRows.P5Check 21037057).trans (by decide +kernel)

private def poly69 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3000201000000000300010110)

private theorem key21037057_slice2 : cauchyMapAt8 21037057 l5Blocks negL5Map = poly69 := (CompiledRows.l5Check 21037057).trans (by decide +kernel)

private theorem key21037057_slice3 : cauchyMapAt8 21037057 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21037057).trans (by decide +kernel)

private def poly70 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x2000300000000000c0002010000000002000200100000000800020001000000080001020000000002000101100000001000010101000000040001001100000004000002100000000600000111)

private theorem key21037057_sum : mergeRows8 32 [poly67, poly68, poly69, poly3] = poly70 := by decide +kernel

private theorem key21037057_sign : coefficientCheck8 poly70 = true := by decide +kernel

private theorem key21037057 : checkKey 21037057 = true :=
  checkSlices key21037057_slice0 key21037057_slice1 key21037057_slice2 key21037057_slice3 key21037057_sum key21037057_sign

private theorem batch30 : Checked [21037058] := checkedRun (by decide +kernel)

private def poly71 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x200030000000000060002100000000008000201000000000200020010000000100002000100000008000111000000000e0001100100000004000101100000001000010101000000060001001100000008000100020000000600001101000000040000100200000004000001110000000200000012)

private theorem key21037072_slice0 : cauchyMapAt8 21037072 c4Blocks d2c3Map = poly71 := (CompiledRows.c4Check 21037072).trans (by decide +kernel)

private theorem key21037072_slice1 : cauchyMapAt8 21037072 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 21037072).trans (by decide +kernel)

private def poly72 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30002000100000003000110010000000300010011)

private theorem key21037072_slice2 : cauchyMapAt8 21037072 l5Blocks negL5Map = poly72 := (CompiledRows.l5Check 21037072).trans (by decide +kernel)

private theorem key21037072_slice3 : cauchyMapAt8 21037072 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21037072).trans (by decide +kernel)

private def poly73 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2000300000000000200021000000000080002010000000001000200100000000c00020001000000040001110000000002000110010000001000010101000000010001001100000008000100020000000600001101000000040000100200000004000001110000000200000012)

private theorem key21037072_sum : mergeRows8 32 [poly71, poly14, poly72, poly3] = poly73 := by decide +kernel

private theorem key21037072_sign : coefficientCheck8 poly73 = true := by decide +kernel

private theorem key21037072 : checkKey 21037072 = true :=
  checkSlices key21037072_slice0 key21037072_slice1 key21037072_slice2 key21037072_slice3 key21037072_sum key21037072_sign

private def poly74 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x10000200000000000e000110000000001000010100000000140001001000000010000100010000000600001100000000040000101000000008000010010000000c0000011000000002000000200000000a00000011)

private theorem key21037073_slice0 : cauchyMapAt8 21037073 c4Blocks d2c3Map = poly74 := (CompiledRows.c4Check 21037073).trans (by decide +kernel)

private def poly75 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x7000110000000000b000100100000000300001010)

private theorem key21037073_slice1 : cauchyMapAt8 21037073 P5Blocks negD2c2Map = poly75 := (CompiledRows.P5Check 21037073).trans (by decide +kernel)

private def poly76 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3000200000000000300011000000000070001001000000003000010100000000300000020)

private theorem key21037073_slice2 : cauchyMapAt8 21037073 l5Blocks negL5Map = poly76 := (CompiledRows.l5Check 21037073).trans (by decide +kernel)

private theorem key21037073_slice3 : cauchyMapAt8 21037073 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21037073).trans (by decide +kernel)

private def poly77 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xc000200000000000200011000000000100001010000000010000100010000000600001100000000030000101000000008000010010000000c0000011000000001000000200000000a00000011)

private theorem key21037073_sum : mergeRows8 32 [poly74, poly75, poly76, poly3] = poly77 := by decide +kernel

private theorem key21037073_sign : coefficientCheck8 poly77 = true := by decide +kernel

private theorem key21037073 : checkKey 21037073 = true :=
  checkSlices key21037073_slice0 key21037073_slice1 key21037073_slice2 key21037073_slice3 key21037073_sum key21037073_sign

private theorem batch33 : Checked [21037074, 21037088, 21037089] := checkedRun (by decide +kernel)

private def poly78 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x4001200000000001000110100000000100011000100000004001002000000000c0010010100000004001000020000000600020100000000060002000100000008000102000000002000010101000000080001000200000008000002010000000800000102)

private theorem key21041152_slice0 : cauchyMapAt8 21041152 c4Blocks d2c3Map = poly78 := (CompiledRows.c4Check 21041152).trans (by decide +kernel)

private def poly79 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x300110100000000030011000100000003001002000000000b001001010000000300100002)

private theorem key21041152_slice1 : cauchyMapAt8 21041152 P5Blocks negD2c2Map = poly79 := (CompiledRows.P5Check 21041152).trans (by decide +kernel)

private def poly80 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30011010000000003001100010000000700010101)

private theorem key21041152_slice2 : cauchyMapAt8 21041152 l5Blocks negL5Map = poly80 := (CompiledRows.l5Check 21041152).trans (by decide +kernel)

private theorem key21041152_slice3 : cauchyMapAt8 21041152 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21041152).trans (by decide +kernel)

private def poly81 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x400120000000000080011010000000008001100010000000600020100000000060002000100000008000102000000001800010101000000080001000200000008000002010000000800000102)

private theorem key21041152_sum : mergeRows8 32 [poly78, poly79, poly80, poly3] = poly81 := by decide +kernel

private theorem key21041152_sign : coefficientCheck8 poly81 = true := by decide +kernel

private theorem key21041152 : checkKey 21041152 = true :=
  checkSlices key21041152_slice0 key21041152_slice1 key21041152_slice2 key21041152_slice3 key21041152_sum key21041152_sign

private def poly82 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x10001100000000000c0010010000000006001000100000000800100001000000060002000000000020000101000000000c00010010000000100001000100000008000002000000000e0000011000000010000001010000000800000011)

private theorem key21041153_slice0 : cauchyMapAt8 21041153 c4Blocks d2c3Map = poly82 := (CompiledRows.c4Check 21041153).trans (by decide +kernel)

private def poly83 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3001100000000000b0010010000000003001000100000000700100001000000070001001000000007000001100000000300000011)

private theorem key21041153_slice1 : cauchyMapAt8 21041153 P5Blocks negD2c2Map = poly83 := (CompiledRows.P5Check 21041153).trans (by decide +kernel)

private def poly84 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x300110000000000030010001000000007000101000000000300000110)

private theorem key21041153_slice2 : cauchyMapAt8 21041153 l5Blocks negL5Map = poly84 := (CompiledRows.l5Check 21041153).trans (by decide +kernel)

private theorem key21041153_slice3 : cauchyMapAt8 21041153 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21041153).trans (by decide +kernel)

private def poly85 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x800110000000000010010001000000006000200000000001800010100000000040001001000000010000100010000000800000200000000020000011000000010000001010000000400000011)

private theorem key21041153_sum : mergeRows8 32 [poly82, poly83, poly84, poly3] = poly85 := by decide +kernel

private theorem key21041153_sign : coefficientCheck8 poly85 = true := by decide +kernel

private theorem key21041153 : checkKey 21041153 = true :=
  checkSlices key21041153_slice0 key21041153_slice1 key21041153_slice2 key21041153_slice3 key21041153_sum key21041153_sign

private theorem batch36 : Checked [21041154] := checkedRun (by decide +kernel)

private def poly86 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x10001100000000000600101000000000080010010000000002001000100000000c001000010000000600020000000000080001100000000010000101000000000400010010000000200001000100000006000011000000000c000010010000000400000110000000100000010100000006000000110000000800000002)

private theorem key21041168_slice0 : cauchyMapAt8 21041168 c4Blocks d2c3Map = poly86 := (CompiledRows.c4Check 21041168).trans (by decide +kernel)

private def poly87 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x30011000000000007001001000000000b001000010000000300011000000000070001001000000003000001100000000300000011)

private theorem key21041168_slice1 : cauchyMapAt8 21041168 P5Blocks negD2c2Map = poly87 := (CompiledRows.P5Check 21041168).trans (by decide +kernel)

private def poly88 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30011000000000003001010000000000300100010000000070001000100000003000010010000000300000011)

private theorem key21041168_slice2 : cauchyMapAt8 21041168 l5Blocks negL5Map = poly88 := (CompiledRows.l5Check 21041168).trans (by decide +kernel)

private theorem key21041168_slice3 : cauchyMapAt8 21041168 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21041168).trans (by decide +kernel)

private def poly89 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x800110000000000020010100000000001001000100000000600020000000000040001100000000010000101000000000300010010000000180001000100000006000011000000000800001001000000100000010100000001000000110000000800000002)

private theorem key21041168_sum : mergeRows8 32 [poly86, poly87, poly88, poly3] = poly89 := by decide +kernel

private theorem key21041168_sign : coefficientCheck8 poly89 = true := by decide +kernel

private theorem key21041168 : checkKey 21041168 = true :=
  checkSlices key21041168_slice0 key21041168_slice1 key21041168_slice2 key21041168_slice3 key21041168_sum key21041168_sign

private def poly90 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc0010000000000020000100000000000c00001000000000100000010000000014000000100000001000000001)

private theorem key21041169_slice0 : cauchyMapAt8 21041169 c4Blocks d2c3Map = poly90 := (CompiledRows.c4Check 21041169).trans (by decide +kernel)

private def poly91 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb001000000000000b00000010)

private theorem key21041169_slice1 : cauchyMapAt8 21041169 P5Blocks negD2c2Map = poly91 := (CompiledRows.P5Check 21041169).trans (by decide +kernel)

private def poly92 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70001000000000003000010000000000700000010)

private theorem key21041169_slice2 : cauchyMapAt8 21041169 l5Blocks negL5Map = poly92 := (CompiledRows.l5Check 21041169).trans (by decide +kernel)

private theorem key21041169_slice3 : cauchyMapAt8 21041169 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21041169).trans (by decide +kernel)

private def poly93 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x1800010000000000080000100000000010000001000000001000000001)

private theorem key21041169_sum : mergeRows8 32 [poly90, poly91, poly92, poly3] = poly93 := by decide +kernel

private theorem key21041169_sign : coefficientCheck8 poly93 = true := by decide +kernel

private theorem key21041169 : checkKey 21041169 = true :=
  checkSlices key21041169_slice0 key21041169_slice1 key21041169_slice2 key21041169_slice3 key21041169_sum key21041169_sign

private theorem batch39 : Checked [21041170, 21041184, 21041185, 21045248, 21045249] := checkedRun (by decide +kernel)

private theorem batch40 : Checked [21045250] := checkedRun (by decide +kernel)

private def poly94 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x100010000000000006000100000000000200001000000000080000010000000002000000100000001000000001)

private theorem key21045264_slice0 : cauchyMapAt8 21045264 c4Blocks d2c3Map = poly94 := (CompiledRows.c4Check 21045264).trans (by decide +kernel)

private theorem key21045264_slice1 : cauchyMapAt8 21045264 P5Blocks negD2c2Map = poly61 := (CompiledRows.P5Check 21045264).trans (by decide +kernel)

private theorem key21045264_slice2 : cauchyMapAt8 21045264 l5Blocks negL5Map = poly62 := (CompiledRows.l5Check 21045264).trans (by decide +kernel)

private theorem key21045264_slice3 : cauchyMapAt8 21045264 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 21045264).trans (by decide +kernel)

private def poly95 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x80010000000000006000100000000000200001000000000080000010000000001000000100000000c00000001)

private theorem key21045264_sum : mergeRows8 32 [poly94, poly61, poly62, poly3] = poly95 := by decide +kernel

private theorem key21045264_sign : coefficientCheck8 poly95 = true := by decide +kernel

private theorem key21045264 : checkKey 21045264 = true :=
  checkSlices key21045264_slice0 key21045264_slice1 key21045264_slice2 key21045264_slice3 key21045264_sum key21045264_sign

private theorem batch42 : Checked [21045265, 21045280, 21049344, 21049345, 21049360] := checkedRun (by decide +kernel)

private theorem batch43 : Checked [21102592, 21102593, 21102594, 21102608, 21102609] := checkedRun (by decide +kernel)

private theorem batch44 : Checked [21106688, 21106689, 21106690, 21106704, 21106705] := checkedRun (by decide +kernel)

private theorem batch45 : Checked [21110784, 21110785, 21110800] := checkedRun (by decide +kernel)

private def poly96 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x204030100000000060402020000000006040201010000000204010300000000060401020100000002030401000000000c030302000000000c030301010000000c0302030000000024030202010000000c0302010200000002030104000000000c030103010000000c03010202000000060204020000000006020401010000000c0203030000000024020302010000000c0203010200000006020204000000002402020301000000240202020200000006020104010000000c020103020000000201040300000000060104020100000002010304000000000c010303010000000c0103020200000006010204010000000c01020302)

private theorem key33554432_slice0 : cauchyMapAt8 33554432 c4Blocks d2c3Map = poly96 := (CompiledRows.c4Check 33554432).trans (by decide +kernel)

private theorem key33554432_slice1 : cauchyMapAt8 33554432 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 33554432).trans (by decide +kernel)

private def poly97 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x104020200000000030303020000000003030203000000000b03020201000000010204020000000003020303000000000b0203020100000001020204000000000b020203010000000b02020202)

private theorem key33554432_slice2 : cauchyMapAt8 33554432 l5Blocks negL5Map = poly97 := (CompiledRows.l5Check 33554432).trans (by decide +kernel)

private theorem key33554432_slice3 : cauchyMapAt8 33554432 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554432).trans (by decide +kernel)

private def poly98 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x2040301000000000404020200000000060402010100000002040103000000000604010201000000020304010000000008030302000000000c03030101000000080302030000000018030202010000000c0302010200000002030104000000000c030103010000000c0301020200000004020402000000000602040101000000080203030000000018020302010000000c0203010200000004020204000000001802020301000000180202020200000006020104010000000c020103020000000201040300000000060104020100000002010304000000000c010303010000000c0103020200000006010204010000000c01020302)

private theorem key33554432_sum : mergeRows8 32 [poly96, poly3, poly97, poly3] = poly98 := by decide +kernel

private theorem key33554432_sign : coefficientCheck8 poly98 = true := by decide +kernel

private theorem key33554432 : checkKey 33554432 = true :=
  checkSlices key33554432_slice0 key33554432_slice1 key33554432_slice2 key33554432_slice3 key33554432_sum key33554432_sign

private def poly99 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x20204001000000024020302000000001802030110000000180203010100000006020300110000002402020300000000320202021000000048020202010000003002020111000000060201040000000018020103100000001802010301000000300201021100000002020004100000000602000311000000060104020000000006010401100000000c0103030000000018010302100000001801030201000000120103011100000006010204000000001801020310000000180102030100000030010202110000000601010410000000120101031100000002000402100000000400030310000000060003021100000002000204100000000600020311) ++ wordPoly (nat_lit 18) (nat_lit 0x60402010000000002040200100000000604010200000000060401011000000002040002100000000c03030100000000040303001000000024030202000000001803020110000000180302010100000006030200110000000c03010300000000180301021000000018030102010000001203010111000000040300031000000006030002110000000602040100))

private theorem key33554433_slice0 : cauchyMapAt8 33554433 c4Blocks d2c3Map = poly99 := (CompiledRows.c4Check 33554433).trans (by decide +kernel)

private def poly100 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x104010110000000070302011000000007030102100000000503010111000000070203011000000011020202100000000b0202011100000007020103100000000b0201021100000001010401100000000701030210000000050103011100000007010203100000000b0102021100000001010104100000000501010311)

private theorem key33554433_slice1 : cauchyMapAt8 33554433 P5Blocks negD2c2Map = poly100 := (CompiledRows.P5Check 33554433).trans (by decide +kernel)

private def poly101 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb03020200000000070302011000000007030102100000000b0203020000000007020301100000000b02020300000000130202021000000017020202010000000b0202011100000007020103100000000b02010211000000070103021000000007010203100000000b01020211)

private theorem key33554433_slice2 : cauchyMapAt8 33554433 l5Blocks negL5Map = poly101 := (CompiledRows.l5Check 33554433).trans (by decide +kernel)

private theorem key33554433_slice3 : cauchyMapAt8 33554433 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554433).trans (by decide +kernel)

private def poly102 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x202040010000000180203020000000008020301100000001802030101000000060203001100000018020203000000000c0202021000000030020202010000001802020111000000060201040000000008020103100000001802010301000000180201021100000002020004100000000602000311000000060104020000000004010401100000000c01030300000000080103021000000018010302010000000c01030111000000060102040000000008010203100000001801020301000000180102021100000004010104100000000c0101031100000002000402100000000400030310000000060003021100000002000204100000000600020311) ++ wordPoly (nat_lit 18) (nat_lit 0x60402010000000002040200100000000604010200000000040401011000000002040002100000000c03030100000000040303001000000018030202000000000803020110000000180302010100000006030200110000000c03010300000000080301021000000018030102010000000c03010111000000040300031000000006030002110000000602040100))

private theorem key33554433_sum : mergeRows8 32 [poly99, poly100, poly101, poly3] = poly102 := by decide +kernel

private theorem key33554433_sign : coefficientCheck8 poly102 = true := by decide +kernel

private theorem key33554433 : checkKey 33554433 = true :=
  checkSlices key33554433_slice0 key33554433_slice1 key33554433_slice2 key33554433_slice3 key33554433_sum key33554433_sign

private def poly103 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0xc0302010000000006030200100000000c0301020000000012030101100000000203010020000000060300021000000002030001200000000c0203010000000006020300100000002402020200000000300202011000000006020200200000000c0201030000000030020102100000001002010120000000060200031000000006020002200000000c01030200000000120103011000000002010300200000000c010203000000003001020210000000100102012000000012010103100000001001010220000000020100032000000006000302100000000200030120000000060002031000000006000202200000000200010320)

private theorem key33554434_slice0 : cauchyMapAt8 33554434 c4Blocks d2c3Map = poly103 := (CompiledRows.c4Check 33554434).trans (by decide +kernel)

private def poly104 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x5030101100000000b020201100000000b02010210000000030201012000000005010301100000000b01020210000000030102012000000005010103100000000301010220)

private theorem key33554434_slice1 : cauchyMapAt8 33554434 P5Blocks negD2c2Map = poly104 := (CompiledRows.P5Check 33554434).trans (by decide +kernel)

private def poly105 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb020202000000000b0202011000000001020200200000000b02010210000000030201012000000001020002200000000b01020210000000030102012000000003010102200000000100020220)

private theorem key33554434_slice2 : cauchyMapAt8 33554434 l5Blocks negL5Map = poly105 := (CompiledRows.l5Check 33554434).trans (by decide +kernel)

private theorem key33554434_slice3 : cauchyMapAt8 33554434 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554434).trans (by decide +kernel)

private def poly106 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0xc0302010000000006030200100000000c030102000000000c030101100000000203010020000000060300021000000002030001200000000c0203010000000006020300100000001802020200000000180202011000000004020200200000000c0201030000000018020102100000000802010120000000060200031000000004020002200000000c010302000000000c0103011000000002010300200000000c01020300000000180102021000000008010201200000000c010103100000000801010220000000020100032000000006000302100000000200030120000000060002031000000004000202200000000200010320)

private theorem key33554434_sum : mergeRows8 32 [poly103, poly104, poly105, poly3] = poly106 := by decide +kernel

private theorem key33554434_sign : coefficientCheck8 poly106 = true := by decide +kernel

private theorem key33554434 : checkKey 33554434 = true :=
  checkSlices key33554434_slice0 key33554434_slice1 key33554434_slice2 key33554434_slice3 key33554434_sum key33554434_sign

private def poly107 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80103030000000010010302100000002401030201000000200103011100000018010301020000000601030012000000100102130000000048010212010000003c010211020000000a010203100000001801020301000000240102021100000024010202020000001e01020112000000120101130100000024010112020000000c010103110000001201010212000000020004120000000006000411010000000200040210000000040004011100000002000313000000000c000312010000000c0003110200000002000303100000000800030211000000060003011200000006000213010000000c0002120200000004000203110000000600020212) ++ (wordPoly (nat_lit 32) (nat_lit 0xc020300110000000c0203000200000032020212000000007202021101000000180202100200000018020203000000001a020202100000006c02020201000000340202011100000048020201020000000c02020012000000100201130000000048020112010000003c020111020000000a020103100000001802010301000000240201021100000024020102020000001e0201011200000006020013010000000c02001202000000040200031100000006020002120000000a010411000000000601041001000000060104020000000006010401100000000c01040101000000040104001100000018010312000000003c010311010000000c01031002) ++ (wordPoly (nat_lit 32) (nat_lit 0xc03030001000000260302110000000018030210010000002403020200000000140302011000000048030201010000000c030200110000000c0302000200000018030112000000003c030111010000000c0301100200000008030103000000001003010210000000240301020100000020030101110000001803010102000000060301001200000002030013000000000c030012010000000c0300110200000002030003100000000803000211000000060300011200000004020410000000000c020401000000000202040010000000060204000100000026020311000000001802031001000000240203020000000014020301100000004802030101) ++ wordPoly (nat_lit 19) (nat_lit 0x20403000000000004040210000000000c04020100000000020402001000000006040200010000000a040111000000000604011001000000060401020000000006040101100000000c04010101000000040401001100000002040012000000000604001101000000020400021000000004040001110000000203040000000000080303100000000018030301000000000403030010))))

private theorem key33554448_slice0 : cauchyMapAt8 33554448 c4Blocks d2c3Map = poly107 := (CompiledRows.c4Check 33554448).trans (by decide +kernel)

private def poly108 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x110202120000000035020211010000001702021002000000110202021000000023020201110000000b0202001200000003020113000000001702011201000000170201110200000003020103100000000f020102110000000b020101120000000301041100000000050104100100000003010401100000000301040011000000070103120000000017010311010000000b0103100200000007010302100000000f01030111000000050103001200000003010213000000001701021201000000170102110200000003010203100000000f010202110000000b0102011200000005010113010000000b0101120200000003010103110000000501010212) ++ wordPoly (nat_lit 24) (nat_lit 0x30402100000000003040200100000000304011100000000050401100100000003040101100000000304010011000000070303100000000007030300100000001103021100000000170302100100000011030201100000000f03020011000000070301120000000017030111010000000b0301100200000007030102100000000f030101110000000503010012000000030204100000000003020400100000001102031100000000170203100100000011020301100000000f02030011))

private theorem key33554448_slice1 : cauchyMapAt8 33554448 P5Blocks negD2c2Map = poly108 := (CompiledRows.P5Check 33554448).trans (by decide +kernel)

private def poly109 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7030102100000000f0301011100000003020401000000000f020311000000000b020302000000000702030110000000170203010100000013020212000000002f0202110100000007020203000000000b0202021000000023020202010000001702020111000000170202010200000003020113000000001702011201000000170201110200000003020103100000000f020102110000000b02010112000000030104110000000003010401100000000701031200000000170103110100000007010302100000000f0103011100000003010213000000001701021201000000170102110200000003010203100000000f010202110000000b01020112) ++ wordPoly (nat_lit 10) (nat_lit 0x3040201000000000304011100000000030401011000000007030301000000000f030211000000000b030202000000000703020110000000170302010100000007030112000000001703011101))

private theorem key33554448_slice2 : cauchyMapAt8 33554448 l5Blocks negL5Map = poly109 := (CompiledRows.l5Check 33554448).trans (by decide +kernel)

private theorem key33554448_slice3 : cauchyMapAt8 33554448 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554448).trans (by decide +kernel)

private def poly110 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc0104010100000008010312000000000c01031101000000080103030000000024010302010000001801030102000000080102130000000018010212010000000c01021102000000020102031000000018010203010000000401020211000000240102020200000006010201120000000c01011301000000180101120200000008010103110000000c01010212000000020004120000000006000411010000000200040210000000040004011100000002000313000000000c000312010000000c0003110200000002000303100000000800030211000000060003011200000006000213010000000c0002120200000004000203110000000600020212) ++ (wordPoly (nat_lit 32) (nat_lit 0x603000112000000080204010000000001020400100000000602040001000000040203110000000018020302000000000502030110000000300203010100000003020300110000000c020300020000000c020212000000000c0202110100000010020203000000000302020210000000480202020100000007020201110000003002020102000000080201130000000018020112010000000c020111020000000202010310000000180201030100000004020102110000002402010202000000060201011200000006020013010000000c0200120200000004020003110000000602000212000000020104110000000006010402000000000101040110) ++ wordPoly (nat_lit 32) (nat_lit 0x2040300000000000804020100000000010402001000000006040200010000000204011100000000060401020000000001040101100000000c0401010100000002040012000000000604001101000000020400021000000004040001110000000203040000000000100303010000000003030300100000000c03030001000000040302110000000018030202000000000503020110000000300302010100000003030200110000000c0302000200000008030112000000000c0301110100000008030103000000002403010201000000180301010200000002030013000000000c030012010000000c0300110200000002030003100000000803000211)))

private theorem key33554448_sum : mergeRows8 32 [poly107, poly108, poly109, poly3] = poly110 := by decide +kernel

private theorem key33554448_sign : coefficientCheck8 poly110 = true := by decide +kernel

private theorem key33554448 : checkKey 33554448 = true :=
  checkSlices key33554448_slice0 key33554448_slice1 key33554448_slice2 key33554448_slice3 key33554448_sum key33554448_sign

private def poly111 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240101031000000010010102200000005a010102110000002801010121000000060100131000000012010012110000000401000320000000080100022100000006000411000000000200041010000000080004011000000002000400200000000c000312000000000c000311100000001800031101000000060003101100000014000302100000000800030120000000180003011100000004000300210000000600021300000000100002121000000018000212010000001e000211110000000c0002031000000008000202200000001e0002021100000010000201210000000600011310000000120001121100000004000103200000000800010221) ++ (wordPoly (nat_lit 32) (nat_lit 0x100200121000000018020012010000001e020011110000000c0200031000000008020002200000001e02000211000000100200012100000006010410000000000c010401000000000a010400100000003c01031100000000100103101000000018010310010000002401030200000000500103011000000030010301010000000a010300200000001e0103001100000048010212000000003a010211100000007801021101000000240102101100000018010203000000006c01020210000000480102020100000018010201200000009c0102011100000014010200210000001201011300000000280101121000000048010112010000004e01011111) ++ (wordPoly (nat_lit 32) (nat_lit 0xc030012000000000c030011100000001803001101000000060300101100000014030002100000000803000120000000180300011100000004030000210000000602040000000000180203100000000048020301000000002402030010000000180203000100000072020211000000001e0202101000000030020210010000006c02020200000000980202011000000090020201010000000e02020020000000480202001100000048020112000000003a020111100000007802011101000000240201101100000018020103000000006c02010210000000480201020100000018020101200000009c0201011100000014020100210000000602001300) ++ wordPoly (nat_lit 21) (nat_lit 0x60402000000000006040110000000000c040101000000000a0401001000000006040011000000000204001010000000080400011000000002040000200000000c0303000000000018030210000000004803020100000000240302001000000018030200010000003c03011100000000100301101000000018030110010000002403010200000000500301011000000030030101010000000a030100200000001e03010011))))

private theorem key33554449_slice0 : cauchyMapAt8 33554449 c4Blocks d2c3Map = poly111 := (CompiledRows.c4Check 33554449).trans (by decide +kernel)

private def poly112 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x501041000000000050104001000000017010311000000000b0103101000000017010310010000001f0103011000000001010300200000001101030011000000170102120000000021010211100000002f010211010000001d01021011000000270102021000000003010201200000002f01020111000000070102002100000005010113000000001301011210000000170101120100000023010111110000000b010103100000001d0101021100000007010101210000000101001310000000050100121100000001000410100000000700031110000000050003101100000007000212100000000b0002111100000001000113100000000500011211) ++ wordPoly (nat_lit 31) (nat_lit 0x504011000000000050401001000000001040010100000001703021000000000170302001000000017030111000000000b0301101000000017030110010000001f03010110000000010301002000000011030100110000000703001110000000050300101100000017020310000000001702030010000000350202110000000015020210100000002f02021001000000470202011000000005020200200000002302020011000000170201120000000021020111100000002f020111010000001d02011011000000270201021000000003020101200000002f02010111000000070201002100000007020012100000000b02001111))

private theorem key33554449_slice1 : cauchyMapAt8 33554449 P5Blocks negD2c2Map = poly112 := (CompiledRows.P5Check 33554449).trans (by decide +kernel)

private def poly113 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f020111010000000b02011011000000270201021000000017020101200000002f02010111000000070201002100000007020012100000000b0200111100000007020002200000000702000121000000170103110000000007010310100000001f01030110000000070103002000000017010212000000001f010211100000002f010211010000000b01021011000000270102021000000017010201200000002f010201110000000701020021000000170101121000000023010111110000000f010102200000000f010101210000000700031110000000070003012000000007000212100000000b0002111100000007000202200000000700020121) ++ wordPoly (nat_lit 19) (nat_lit 0x17030201000000000703020010000000170301110000000007030110100000001f03010110000000070301002000000007030011100000000703000120000000170203010000000007020300100000002f020211000000000f0202101000000023020202000000003f020201100000002f020201010000000b020200200000000b0202001100000017020112000000001f02011110))

private theorem key33554449_slice2 : cauchyMapAt8 33554449 l5Blocks negL5Map = poly113 := (CompiledRows.l5Check 33554449).trans (by decide +kernel)

private def poly114 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x60201101100000004010310100000000601021011)

private theorem key33554449_slice3 : cauchyMapAt8 33554449 P6m6N6Blocks W0Map = poly114 := (CompiledRows.P6m6N6Check 33554449).trans (by decide +kernel)

private def poly115 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3c0102011100000004010200210000000c0101130000000003010112100000003001011201000000060101111100000018010103100000003c01010211000000100101012100000004010013100000000c01001211000000040100032000000008010002210000000600041100000000080004011000000002000400200000000c00031200000000030003111000000018000311010000001400030210000000180003011100000004000300210000000600021300000000180002120100000006000211110000000c000203100000001e00020211000000080002012100000004000113100000000c0001121100000004000103200000000800010221) ++ (wordPoly (nat_lit 32) (nat_lit 0x60020201010000000302020020000000180202001100000018020112000000000702011110000000180201110100000018020103000000001c02010210000000480201020100000003020101200000003c0201011100000004020100210000000602001300000000180200120100000006020011110000000c020003100000001e0200021100000008020001210000000c0104010000000004010400100000000c010311000000002401030200000000100103011000000030010301010000000c0103001100000018010212000000000701021110000000180102110100000018010203000000001c0102021000000048010202010000000301020120) ++ wordPoly (nat_lit 30) (nat_lit 0x6040200000000000c0401010000000004040100100000000604001100000000080400011000000002040000200000000c030300000000003003020100000000040302001000000018030200010000000c0301110000000003030110100000002403010200000000100301011000000030030101010000000c030100110000000c030012000000000303001110000000180300110100000014030002100000001803000111000000040300002100000006020400000000003002030100000000040203001000000018020300010000000c02021100000000070202101000000048020202000000001002020110)))

private theorem key33554449_sum : mergeRows8 32 [poly111, poly112, poly113, poly114] = poly115 := by decide +kernel

private def poly116 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010012110000000c010012200000000401000320000000080100022100000008010002300000000600041100000000080004011000000002000400200000000c000312000000001800031101000000140003111000000014000302100000001800030111000000180003012000000004000300210000000400030030000000060002130000000018000212010000001800021210000000060002111100000006000211200000000c000203100000001e000202110000001e000202200000000800020121000000080002013000000004000113100000000c000112110000000c00011220000000040001032000000008000102210000000800010230) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e02000220000000080200012100000008020001300000000c0104010000000004010400100000000c010311000000002401030200000000300103010100000040010301100000000c010300110000000c010300200000001801021200000000180102110100000010010211100000001801020300000000480102020100000064010202100000003c010201110000003801020120000000040102002100000004010200300000000c0101130000000030010112010000002c010112100000000601011111000000060101112000000018010103100000003c010102110000003c01010220000000100101012100000010010101300000000401001310) ++ (wordPoly (nat_lit 32) (nat_lit 0x18030001110000001803000120000000040300002100000004030000300000000602040000000000300203010000000018020300010000001c020300100000000c020211000000000702021010000000480202020000000060020201010000007002020110000000180202001100000014020200200000001802011200000000180201110100000010020111100000001802010300000000480201020100000064020102100000003c02010111000000380201012000000004020100210000000402010030000000060200130000000018020012010000001802001210000000060200111100000006020011200000000c020003100000001e02000211) ++ wordPoly (nat_lit 21) (nat_lit 0x6040200000000000c0401010000000004040100100000000604001100000000080400011000000002040000200000000c03030000000000300302010000000018030200010000001c030200100000000c0301110000000003030110100000002403010200000000300301010100000040030101100000000c030100110000000c030100200000000c03001200000000180300110100000014030011100000001403000210))))

private theorem key33554449_expand0 : expandPair8 0 poly115 = poly116 := by decide +kernel

private def poly117 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc00111120000000060020112000000006000211110000000c0011111100000006002011110000000c0002031000000018001103100000000c002003100000001e000202200000003c001102200000001e002002200000001e000202110000003c001102110000001e00200211000000080002013000000010001101300000000800200130000000080002012100000010001101210000000800200121000000040001131000000004001013100000000c000112200000000c001012200000000c000112110000000c00101211000000040001032000000004001003200000000800010230000000080010023000000008000102210000000800100221) ++ (wordPoly (nat_lit 32) (nat_lit 0x4800211101000000180030110100000014000302100000003c001202100000003c0021021000000014003002100000001800030120000000480012012000000048002101200000001800300120000000180003011100000048001201110000004800210111000000180030011100000004000300300000000c001200300000000c00210030000000040030003000000004000300210000000c001200210000000c00210021000000040030002100000006000213000000000c0011130000000006002013000000001800021210000000300011121000000018002012100000001800021201000000300011120100000018002012010000000600021120) ++ (wordPoly (nat_lit 32) (nat_lit 0x100110012100000004010013100000000c010012200000000c010012110000000401000320000000080100023000000008010002210000000600041100000000180013110000000024002211000000001800311100000000060040110000000008000401100000002000130110000000300022011000000020003101100000000800400110000000020004002000000008001300200000000c00220020000000080031002000000002004000200000000c00031200000000240012120000000024002112000000000c0030120000000014000311100000003c001211100000003c00211110000000140030111000000018000311010000004800121101) ++ (wordPoly (nat_lit 32) (nat_lit 0x48012002010000003801020120000000700111012000000038012001200000003c0102011100000078011101110000003c012001110000000401020030000000080111003000000004012000300000000401020021000000080111002100000004012000210000000c010113000000000c011013000000002c010112100000002c01101210000000300101120100000030011012010000000601011120000000060110112000000006010111110000000601101111000000180101031000000018011003100000003c010102200000003c011002200000003c010102110000003c01100211000000100101013000000010011001300000001001010121) ++ (wordPoly (nat_lit 32) (nat_lit 0xc001120110000000c001210110000000400130011000000030010301010000009001120101000000900121010100000030013001010000000c01030020000000240112002000000024012100200000000c013000200000000c01030011000000240112001100000024012100110000000c013000110000001801021200000000300111120000000018012012000000001001021110000000200111111000000010012011100000001801021101000000300111110100000018012011010000001801020300000000300111030000000018012003000000006401020210000000c801110210000000640120021000000048010202010000009001110201) ++ (wordPoly (nat_lit 32) (nat_lit 0x40210003000000004020100210000000402100021000000060200130000000018020012100000001802001201000000060200112000000006020011110000000c020003100000001e020002200000001e02000211000000080200013000000008020001210000000c010401000000003001130100000000480122010000000030013101000000000c01400100000000040104001000000010011300100000001801220010000000100131001000000004014000100000000c01031100000000240112110000000024012111000000000c0130110000000024010302000000006c011202000000006c0121020000000024013002000000004001030110) ++ (wordPoly (nat_lit 32) (nat_lit 0x4802020200000000900211020000000048022002000000007002020110000000e00211011000000070022001100000006002020101000000c0021101010000006002200101000000140202002000000028021100200000001402200020000000180202001100000030021100110000001802200011000000180201120000000018021012000000001002011110000000100210111000000018020111010000001802101101000000180201030000000018021003000000006402010210000000640210021000000048020102010000004802100201000000380201012000000038021001200000003c020101110000003c021001110000000402010030) ++ (wordPoly (nat_lit 32) (nat_lit 0xc031000110000000c0300120000000014030011100000001803001101000000140300021000000018030001200000001803000111000000040300003000000004030000210000000602040000000000180213000000000024022200000000001802310000000000060240000000000030020301000000009002120100000000900221010000000030023001000000001c02030010000000540212001000000054022100100000001c0230001000000018020300010000004802120001000000480221000100000018023000010000000c0202110000000018021111000000000c0220110000000007020210100000000f021110100000000702201010) ++ (wordPoly (nat_lit 32) (nat_lit 0xc04100100000000040401001000000004041000100000000604001100000000080400011000000002040000200000000c03030000000000240312000000000024032100000000000c033000000000003003020100000000600311010000000030032001000000001c0302001000000038031100100000001c032000100000001803020001000000300311000100000018032000010000000c030111000000000c03101100000000030301101000000003031010100000002403010200000000240310020000000040030101100000004003100110000000300301010100000030031001010000000c030100200000000c031000200000000c03010011) ++ wordPoly (nat_lit 4) (nat_lit 0x6040200000000000c0411000000000006042000000000000c04010100))))))))))

private theorem key33554449_expand4 : expandPair8 4 poly116 = poly117 := by decide +kernel

private def poly118 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x540002211000000024000230100000001800021201000000300002210100000018000230010000001e00020220000000420002112000000024000220200000001e0002021100000042000211110000002400022011000000080002013000000008000210300000000800020121000000080002102100000004000113100000000c000122100000000c00013110000000040001401000000004000103200000001800011220000000240001212000000010000130200000000c0001121100000018000121110000000c00013011000000080001023000000010000111300000000800012030000000080001022100000010000111210000000800012021) ++ (wordPoly (nat_lit 32) (nat_lit 0xc00103011000000080010023000000010001011300000000800102030000000080010022100000010001011210000000800102021000000060004110000000006000420000000000800040110000000080004101000000002000400200000000c0003120000000018000321000000000c0003300000000014000302100000003c0003111000000028000320100000001800031101000000180003200100000018000301200000001800031020000000180003011100000018000310110000000400030030000000040003002100000006000213000000001200022200000000120002310000000006000240000000000c000203100000003c00021210) ++ (wordPoly (nat_lit 32) (nat_lit 0xc001200210000000c00111300000000240011220000000024001131000000000c0011400000000018001103100000007800111210000000a80011211000000048001130100000003000111201000000600011210100000030001130010000003c00110220000000840011112000000048001120200000003c0011021100000084001111110000004800112011000000100011013000000010001110300000001000110121000000100011102100000004001013100000000c001022100000000c00103110000000040010401000000004001003200000001800101220000000240010212000000010001030200000000c001012110000001800102111) ++ (wordPoly (nat_lit 32) (nat_lit 0x24002030100000001800201201000000300020210100000018002030010000001e00200220000000420020112000000024002020200000001e00200211000000420020111100000024002020110000000800200130000000080020103000000008002001210000000800201021000000180013110000000018001320000000002000130110000000200013101000000008001300200000002400121200000000480012210000000024001230000000003c00120210000000b40012111000000078001220100000004800121101000000480012200100000048001201200000004800121020000000480012011100000048001210110000000c00120030) ++ (wordPoly (nat_lit 32) (nat_lit 0x18003001200000001800301020000000180030011100000018003010110000000400300030000000040030002100000024002211000000002400222000000000300022011000000030002210100000000c002200200000002400211200000000480021210000000024002130000000003c00210210000000b40021111000000078002120100000004800211101000000480021200100000048002101200000004800211020000000480021011100000048002110110000000c002100300000000c0021002100000006002013000000001200202200000000120020310000000006002040000000000c002003100000003c002012100000005400202110) ++ (wordPoly (nat_lit 32) (nat_lit 0x40100401000000004010003200000001801001220000000240100212000000010010030200000000c0100121100000018010021110000000c0100301100000008010002300000001001001130000000080100203000000008010002210000001001001121000000080100202100000006004011000000000600402000000000080040011000000008004010100000000200400020000000180031110000000018003120000000002000310110000000200031101000000008003100200000000c0030120000000018003021000000000c0030300000000014003002100000003c00301110000000280030201000000018003011010000001800302001) ++ (wordPoly (nat_lit 32) (nat_lit 0xa8010211010000006001022001000000380102012000000038010210200000003c010201110000003c01021011000000040102003000000004010200210000000c01011300000000240101220000000024010131000000000c0101400000000018010103100000007401011210000000a00101211000000044010130100000003001011201000000600101210100000030010130010000003c010102200000007e0101112000000042010120200000003c010102110000007e010111110000004201012011000000100101013000000010010110300000001001010121000000100101102100000004010013100000000c010022100000000c01003110) ++ (wordPoly (nat_lit 32) (nat_lit 0x600110210100000030011030010000003c011002200000007e0110112000000042011020200000003c011002110000007e01101111000000420110201100000010011001300000001001101030000000100110012100000010011010210000000c010401000000000c01041000000000040104001000000024010302000000005401031100000000300103200000000040010301100000004001031010000000300103010100000030010310010000000c010300200000000c0103001100000018010203000000006001021200000000780102210000000030010230000000006401020210000000d80102111000000074010220100000004801020201) ++ (wordPoly (nat_lit 32) (nat_lit 0x9001122000000000c001120110000000c00112101000000090011201010000009001121001000000240112002000000024011200110000003001110300000000c001111200000000f0011121000000006001113000000000c801110210000001b001111110000000e80111201000000090011102010000015001111101000000c0011120010000007001110120000000700111102000000078011101110000007801111011000000080111003000000008011100210000000c01101300000000240110220000000024011031000000000c0110400000000018011003100000007401101210000000a00110211000000044011030100000003001101201) ++ (wordPoly (nat_lit 32) (nat_lit 0x480122100000000018012200100000006c01210200000000fc012111000000009001212000000000c001210110000000c001211010000000900121010100000090012110010000002401210020000000240121001100000018012003000000006001201200000000780120210000000030012030000000006401200210000000d80120111000000074012020100000004801200201000000a8012011010000006001202001000000380120012000000038012010200000003c012001110000003c01201011000000040120003000000004012000210000003001130100000000300113100000000010011300100000006c01120200000000fc01121100) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c02001210000000540200211000000024020030100000001802001201000000300200210100000018020030010000001e02000220000000420200112000000024020020200000001e020002110000004202001111000000240200201100000008020001300000000802001030000000080200012100000008020010210000000c014001000000000c01401000000000040140001000000030013101000000003001311000000000100131001000000024013002000000005401301100000000300130200000000040013001100000004001301010000000300130010100000030013010010000000c013000200000000c013000110000004801220100) ++ (wordPoly (nat_lit 32) (nat_lit 0x1c02030010000000180203000100000048020202000000009c02021100000000540202200000000070020201100000006802021010000000600202010100000060020210010000001402020020000000180202001100000018020103000000006002011200000000780201210000000030020130000000006402010210000000d80201111000000074020120100000004802010201000000a8020111010000006002012001000000380201012000000038020110200000003c020101110000003c020110110000000402010030000000040201002100000006020013000000001202002200000000120200310000000006020040000000000c02000310) ++ (wordPoly (nat_lit 32) (nat_lit 0x900212010000000090021210000000005402120010000000480212000100000090021102000000013802111100000000a802112000000000e002110110000000d002111010000000c002110101000000c0021110010000002802110020000000300211001100000018021003000000006002101200000000780210210000000030021030000000006402100210000000d80210111000000074021020100000004802100201000000a8021011010000006002102001000000380210012000000038021010200000003c021001110000003c0210101100000004021000300000000402100021000000060204000000000030020301000000003002031000) ++ (wordPoly (nat_lit 32) (nat_lit 0x14030002100000003c0300111000000028030020100000001803001101000000180300200100000018030001200000001803001020000000180300011100000018030010110000000403000030000000040300002100000006024000000000001802310000000000300230010000000030023010000000001c0230001000000018023000010000002402220000000000900221010000000090022110000000005402210010000000480221000100000048022002000000009c0220110000000054022020000000007002200110000000680220101000000060022001010000006002201001000000140220002000000018022000110000001802130000) ++ (wordPoly (nat_lit 32) (nat_lit 0x18032000010000002403120000000000600311010000000060031110000000003803110010000000300311000100000024031002000000005403101100000000300310200000000040031001100000003c03101010000000300310010100000030031010010000000c031000200000000c031000110000000c03030000000000300302010000000030030210000000001c03020010000000180302000100000024030102000000005403011100000000300301200000000040030101100000003c03011010000000300301010100000030030110010000000c030100200000000c030100110000000c0300120000000018030021000000000c03003000) ++ wordPoly (nat_lit 19) (nat_lit 0x6042000000000000c041100000000000c041001000000000c04101000000000040410001000000006040200000000000c040101000000000c040110000000000404010010000000060400110000000006040020000000000804000110000000080400101000000002040000200000000c033000000000002403210000000000300320010000000030032010000000001c03200010))))))))))))))))

private theorem key33554449_expand2 : expandPair8 2 poly117 = poly118 := by decide +kernel

private theorem key33554449_positive : allNonneg8 (expandPair8 6 poly118) = true := by decide +kernel

private theorem key33554449_sign : coefficientCheck8 poly115 = true := checkFull key33554449_expand0 key33554449_expand4 key33554449_expand2 key33554449_positive

private theorem key33554449 : checkKey 33554449 = true :=
  checkSlices key33554449_slice0 key33554449_slice1 key33554449_slice2 key33554449_slice3 key33554449_sum key33554449_sign

private def poly119 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180103010000000018010300100000003c01021100000000240102101000000024010202000000007e01020110000000240102002000000024010112000000004e010111100000000c0101102000000048010102100000004801010120000000060101003000000012010012100000000a010011200000000e0100022000000004010001300000000c000311000000000600031010000000120003011000000006000300200000000c000212000000001e00021110000000040002102000000018000202100000001c00020120000000020002003000000012000112100000000a000111200000000e0001022000000004000101300000000200001220) ++ wordPoly (nat_lit 24) (nat_lit 0xc030200000000000c03011000000000180301010000000018030100100000000c030011000000000603001010000000120300011000000006030000200000000c02030000000000180202100000000048020201000000003c020200100000003c02011100000000240201101000000024020102000000007e0201011000000024020100200000000c020012000000001e02001110000000040200102000000018020002100000001c0200012000000002020000300000000c01031000))

private theorem key33554450_slice0 : cauchyMapAt8 33554450 c4Blocks d2c3Map = poly119 := (CompiledRows.c4Check 33554450).trans (by decide +kernel)

private def poly120 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0xb030110000000000b0301001000000005030010100000001702021000000000170202001000000017020111000000001d0201101000000023020101100000000b020100200000000b0200111000000003020010200000000b010310000000000b0103001000000017010211000000001d0102101000000023010201100000000b010200200000000b010112000000002301011110000000090101102000000017010102100000000f0101012000000001010100300000000501001210000000030100112000000005000310100000000b00021110000000030002102000000005000112100000000300011120)

private theorem key33554450_slice1 : cauchyMapAt8 33554450 P5Blocks negD2c2Map = poly120 := (CompiledRows.P5Check 33554450).trans (by decide +kernel)

private def poly121 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x17020201000000000b0202001000000017020111000000000b0201101000000023020101100000000b020100200000000b020011100000000b0200012000000017010211000000000b0102101000000023010201100000000b0102002000000023010111100000000301011020000000170101012000000003010011200000000b000211100000000b000201200000000300011120)

private theorem key33554450_slice2 : cauchyMapAt8 33554450 l5Blocks negL5Map = poly121 := (CompiledRows.l5Check 33554450).trans (by decide +kernel)

private theorem key33554450_slice3 : cauchyMapAt8 33554450 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554450).trans (by decide +kernel)

private def poly122 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1002000120000000020200003000000018010301000000000c010300100000000c010211000000000501021010000000240102020000000036010201100000000c010200200000001801011200000000060101111000000001010110200000003001010210000000200101012000000004010100300000000c0100121000000002010011200000000e0100022000000004010001300000000c00031100000000120003011000000006000300200000000c0002120000000006000211100000001800020210000000100002012000000002000200300000000c0001121000000002000111200000000e0001022000000004000101300000000200001220) ++ wordPoly (nat_lit 17) (nat_lit 0xc0302000000000018030101000000000c030100100000000c03001100000000120300011000000006030000200000000c02030000000000300202010000000018020200100000000c020111000000000502011010000000240201020000000036020101100000000c020100200000000c0200120000000006020011100000001802000210))

private theorem key33554450_sum : mergeRows8 32 [poly119, poly120, poly121, poly3] = poly122 := by decide +kernel

private theorem key33554450_sign : coefficientCheck8 poly122 = true := by decide +kernel

private theorem key33554450 : checkKey 33554450 = true :=
  checkSlices key33554450_slice0 key33554450_slice1 key33554450_slice2 key33554450_slice3 key33554450_sum key33554450_sign

private def poly123 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x40004001100000006000321000000000c000320010000000600031200000000080003111000000018000311010000000c000310110000000c0003100200000006000302100000000200030120000000100003011100000002000300210000000600030012000000060002220000000012000221010000000c0002200200000008000212100000001200021201000000100002111100000018000211020000000c0002101200000002000202200000000c0002021100000002000201210000000c00020112000000020002002200000006000122010000000c0001210200000008000112110000000c0001111200000002000102210000000200010122) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c010210020000001e01020210000000240102020100000004010201200000004801020111000000240102010200000004010200210000001e0102001200000010010122000000002a010121010000001801012002000000140101121000000036010112010000002001011111000000480101110200000018010110120000000401010220000000240101021100000002010101210000002401010112000000040101002200000006010022010000000c0100210200000008010012110000000c010011120000000201000221000000020100012200000002000420000000000400041100000000020004101000000006000410010000000400040110) ++ (wordPoly (nat_lit 32) (nat_lit 0x12020021010000000c0200200200000008020012100000001202001201000000100200111100000018020011020000000c0200101200000002020002200000000c0200021100000002020001210000000c0200011200000002020000220000000a010410000000000601040100000000060104001000000006010400010000000e0103200000000030010311000000000e010310100000003c010310010000000c0103020000000020010301100000002401030101000000020103002000000020010300110000000c010300020000001a010221000000002a010220010000003001021200000000180102111000000090010211010000002401021011) ++ (wordPoly (nat_lit 32) (nat_lit 0x2030000210000000603000012000000060204000000000026020310000000002402030100000000140203001000000024020300010000001802022000000000640202110000000016020210100000007202021001000000240202020000000034020201100000006c020201010000000402020020000000340202001100000024020200020000001a020121000000002a0201200100000030020112000000001802011110000000900201110100000024020110110000003c020110020000001e02010210000000240201020100000004020101200000004802010111000000240201010200000004020100210000001e020100120000000602002200) ++ (wordPoly (nat_lit 32) (nat_lit 0x6040100010000000204002000000000040400110000000002040010100000000604001001000000040400011000000004040000110000000c0303000000000026030210000000002403020100000000140302001000000024030200010000000e0301200000000030030111000000000e030110100000003c030110010000000c0301020000000020030101100000002403010101000000020301002000000020030100110000000c0301000200000006030021000000000c030020010000000603001200000000080300111000000018030011010000000c030010110000000c03001002000000060300021000000002030001200000001003000111) ++ wordPoly (nat_lit 4) (nat_lit 0x6040200000000000a0401100000000006040101000000000604010010))))))

private theorem key33554464_slice0 : cauchyMapAt8 33554464 c4Blocks d2c3Map = poly123 := (CompiledRows.c4Check 33554464).trans (by decide +kernel)

private def poly124 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb0201021000000002020101200000001f0201011100000002020100210000000b020100120000000301041000000000030104001000000001010320000000000f01031100000000010103101000000017010310010000000f010301100000000f01030011000000050102210000000005010220010000000b0102120000000003010211100000002f0102110100000017010210020000000b0102021000000002010201200000001f0102011100000002010200210000000b01020012000000030101220000000005010121010000000301011210000000110101120100000017010111020000000b0101021100000002010101210000000b01010112) ++ wordPoly (nat_lit 25) (nat_lit 0x30401100000000003040100100000001103021000000000110302001000000001030120000000000f03011100000000010301101000000017030110010000000f030101100000000f03010011000000110203100000000011020300100000000302022000000000230202110000000001020210100000003502021001000000230202011000000002020200200000002302020011000000050201210000000005020120010000000b0201120000000003020111100000002f020111010000001702011002))

private theorem key33554464_slice1 : cauchyMapAt8 33554464 P5Blocks negD2c2Map = poly124 := (CompiledRows.P5Check 33554464).trans (by decide +kernel)

private def poly125 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb0102021000000007010201200000001f0102011100000007010200210000000b0102001200000003010122000000001701012101000000170101200200000007010112100000001f01011111000000170101101200000003010102200000000701010121000000030101002200000001000420000000000300041010000000010004002000000003000321000000000b0003200100000007000311100000000f000310110000000300030120000000030003002100000001000222000000000b000221010000000b0002200200000003000212100000000f000211110000000b00021012000000010002022000000003000201210000000100020022) ++ (wordPoly (nat_lit 32) (nat_lit 0x270201101100000017020110020000000b0201021000000007020101200000001f0201011100000007020100210000000b0201001200000001020022000000000b020021010000000b0200200200000003020012100000000f020011110000000b02001012000000010200022000000003020001210000000102000022000000030104100000000003010400100000000b010320000000000f010311000000000f0103101000000017010310010000000f0103011000000003010300200000000f010300110000000f0102210000000023010220010000000b0102120000000017010211100000002f0102110100000027010210110000001701021002) ++ (wordPoly (nat_lit 32) (nat_lit 0xf030111000000000f0301101000000017030110010000000f0301011000000003030100200000000f0301001100000003030021000000000b0300200100000007030011100000000f030010110000000303000120000000030300002100000001020400000000000f020310000000000b0203010000000007020300100000000b020300010000001302022000000000270202110000000017020210100000002f020210010000000b0202020000000017020201100000002302020101000000050202002000000017020200110000000b020200020000000f0201210000000023020120010000000b0201120000000017020111100000002f02011101) ++ wordPoly (nat_lit 12) (nat_lit 0x1040200000000000304011000000000030401001000000001040020000000000304001010000000010400002000000003030300000000000f030210000000000b0302010000000007030200100000000b030200010000000b03012000))))

private theorem key33554464_slice2 : cauchyMapAt8 33554464 l5Blocks negL5Map = poly125 := (CompiledRows.l5Check 33554464).trans (by decide +kernel)

private theorem key33554464_slice3 : cauchyMapAt8 33554464 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554464).trans (by decide +kernel)

private def poly126 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x201000221000000020100012200000004000411000000000100041010000000060004100100000004000401100000000100040020000000040004001100000002000321000000000600031200000000180003110100000003000310110000000c0003100200000006000302100000000100030120000000100003011100000001000300210000000600030012000000040002220000000006000221010000000400021210000000120002120100000018000211020000000c0002021100000001000201210000000c0002011200000006000122010000000c0001210200000008000112110000000c0001111200000002000102210000000200010122) ++ (wordPoly (nat_lit 32) (nat_lit 0x100103110000000003010310100000000c010310010000000c01030200000000240103010100000001010300200000000c01030002000000040102210000000018010212000000000301021110000000300102110100000003010210110000000c01021002000000060102021000000024010202010000000101020120000000080102011100000024010201020000000101020021000000060102001200000008010122000000000c0101210100000008010112100000002401011201000000300101110200000018010102110000000301010121000000180101011200000006010022010000000c0100210200000008010012110000000c01001112) ++ (wordPoly (nat_lit 32) (nat_lit 0x3020210100000000c0202100100000018020202000000000702020110000000480202010100000007020200110000001802020002000000040201210000000018020112000000000302011110000000300201110100000003020110110000000c020110020000000602010210000000240201020100000001020101200000000802010111000000240201010200000001020100210000000602010012000000040200220000000006020021010000000402001210000000120200120100000018020011020000000c0200021100000001020001210000000c020001120000000201041000000000060104010000000001010400100000000601040001) ++ (wordPoly (nat_lit 32) (nat_lit 0x60400100100000004040001100000000104000020000000040400001100000008030300000000000403021000000000180302010000000005030200100000001803020001000000100301110000000003030110100000000c030110010000000c03010200000000240301010100000001030100200000000c0301000200000002030021000000000603001200000000180300110100000003030010110000000c0300100200000006030002100000000103000120000000100300011100000001030000210000000603000012000000040204000000000004020310000000001802030100000000050203001000000018020300010000001802021100) ++ wordPoly (nat_lit 7) (nat_lit 0x404020000000000020401100000000006040101000000000104010010000000060401000100000004040011000000000104001010)))))

private theorem key33554464_sum : mergeRows8 32 [poly123, poly124, poly125, poly3] = poly126 := by decide +kernel

private theorem key33554464_sign : coefficientCheck8 poly126 = true := by decide +kernel

private theorem key33554464 : checkKey 33554464 = true :=
  checkSlices key33554464_slice0 key33554464_slice1 key33554464_slice2 key33554464_slice3 key33554464_sum key33554464_sign

private def poly127 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1c000301100000000a00030020000000120003001100000012000221000000000600022010000000180002200100000012000212000000003000021110000000300002110100000002000210200000003600021011000000180002021000000012000201200000002a00020111000000010002003000000014000200210000000600012200000000060001211000000018000121010000000c000120110000001a0001121000000001000111200000003c000111110000000c000110210000000e000102200000000300010130000000140001012100000002000100310000000200002210000000060000211100000002000012200000000400001121) ++ (wordPoly (nat_lit 32) (nat_lit 0x6c010200110000002a010121000000000e01012010000000300101200100000036010112000000007001011110000000900101110100000002010110200000007e01011011000000480101021000000022010101200000007e01010111000000050101003000000030010100210000000601002200000000060100211000000018010021010000000c010020110000001a0100121000000001010011200000003c010011110000000c010010210000000e01000220000000030100013000000014010001210000000201000031000000060004100000000006000400100000000c00032000000000180003110000000018000310100000001800031001) ++ (wordPoly (nat_lit 32) (nat_lit 0x78020110010000002402010200000000900201011000000048020101010000001c020100200000006c0201001100000012020021000000000602002010000000180200200100000012020012000000003002001110000000300200110100000002020010200000003602001011000000180200021000000012020001200000002a020001110000000102000030000000140200002100000006010400000000003c010310000000002401030100000000380103001000000018010300010000002a0102200000000090010211000000005e0102101000000078010210010000002401020200000000900102011000000048010201010000001c01020020) ++ wordPoly (nat_lit 23) (nat_lit 0x6040100000000000604001000000000060400001000000024030200000000003c030110000000002403010100000000380301001000000018030100010000000c030020000000001803001100000000180300101000000018030010010000001c030001100000000a030000200000001203000011000000240203000000000072020210000000006c02020100000000660202001000000048020200010000002a0201200000000090020111000000005e02011010))))

private theorem key33554465_slice0 : cauchyMapAt8 33554465 c4Blocks d2c3Map = poly127 := (CompiledRows.c4Check 33554465).trans (by decide +kernel)

private def poly128 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5010220000000002f0102110000000021010210100000002f0102100100000037010201100000000101020020000000230102001100000005010121000000000501012010000000110101120000000027010111100000002f0101110100000004010110200000002301011011000000170101021000000002010101200000002901010111000000020101003000000007010100210000000101002110000000050100121000000002010011200000000b01001111000000070003101000000001000220100000000f0002111000000002000210200000000b000210110000000100012110000000050001121000000002000111200000000b00011111) ++ wordPoly (nat_lit 18) (nat_lit 0x1703011000000000170301001000000007030010100000003502021000000000350202001000000005020120000000002f0201110000000021020110100000002f0201100100000037020101100000000102010020000000230201001100000001020020100000000f0200111000000002020010200000000b0200101100000017010310000000001701030010))

private theorem key33554465_slice1 : cauchyMapAt8 33554465 P5Blocks negD2c2Map = poly128 := (CompiledRows.P5Check 33554465).trans (by decide +kernel)

private def poly129 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x47010210100000002f0102100100000037010201100000001f010200200000002301020011000000170101210000000007010120100000002f010120010000004f01011110000000030101102000000053010110110000002701010120000000170101002100000007010021100000000b01002011000000070100112000000007010010210000000b0003200000000017000310100000000b000300200000000b00022100000000030002201000000017000220010000001f000211100000000300021020000000230002101100000013000201200000000b0002002100000007000121100000000b0001201100000007000111200000000700011021) ++ wordPoly (nat_lit 30) (nat_lit 0xb03020000000000170301100000000017030100100000000b0300200000000017030010100000000b030000200000000b020300000000002f0202100000000023020201000000002b02020010000000170202000100000023020120000000002f0201110000000047020110100000002f0201100100000037020101100000001f0201002000000023020100110000000b02002100000000030200201000000017020020010000001f020011100000000302001020000000230200101100000013020001200000000b020000210000001701031000000000170103001000000023010220000000002f01021100))

private theorem key33554465_slice2 : cauchyMapAt8 33554465 l5Blocks negL5Map = poly129 := (CompiledRows.l5Check 33554465).trans (by decide +kernel)

private theorem key33554465_slice3 : cauchyMapAt8 33554465 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554465).trans (by decide +kernel)

private def poly130 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60004100000000006000400100000001800031100000000070003101000000018000310010000001c00030110000000010003002000000012000300110000000600022100000000120002120000000030000211010000000600021011000000180002021000000001000201200000002a000201110000000100020030000000080002002100000006000122000000000300012110000000180001210100000014000112100000000700011120000000300001111100000004000110210000000e000102200000000300010130000000140001012100000002000100310000000200002210000000060000211100000002000012200000000400001121) ++ (wordPoly (nat_lit 32) (nat_lit 0x801030010000000180103000100000030010211000000000b010210100000001801021001000000240102020000000020010201100000004801020101000000050102002000000024010200110000000c01012100000000240101120000000007010111100000006001011101000000020101102000000006010110110000003001010210000000030101012000000054010101110000000301010030000000100101002100000006010022000000000301002110000000180100210100000014010012100000000701001120000000300100111100000004010010210000000e01000220000000030100013000000014010001210000000201000031) ++ (wordPoly (nat_lit 32) (nat_lit 0x18030100010000001803001100000000070300101000000018030010010000001c030001100000000103000020000000120300001100000018020300000000000c0202100000000048020201000000000402020010000000300202000100000030020111000000000b020110100000001802011001000000240201020000000020020101100000004802010101000000050201002000000024020100110000000602002100000000120200120000000030020011010000000602001011000000180200021000000001020001200000002a020001110000000102000030000000080200002100000006010400000000000c010310000000002401030100) ++ wordPoly (nat_lit 7) (nat_lit 0x6040100000000000604001000000000060400001000000018030200000000000c0301100000000024030101000000000803010010))))

private theorem key33554465_sum : mergeRows8 32 [poly127, poly128, poly129, poly3] = poly130 := by decide +kernel

private theorem key33554465_sign : coefficientCheck8 poly130 = true := by decide +kernel

private theorem key33554465 : checkKey 33554465 = true :=
  checkSlices key33554465_slice0 key33554465_slice1 key33554465_slice2 key33554465_slice3 key33554465_sum key33554465_sign

private def poly131 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010300000000003c0102100000000024010201000000004e010200100000001801012000000000480101110000000066010110100000005a010101100000003c010100200000000c010021000000000c0100201000000030010011100000001601001020000000180100012000000006010000300000000c000310000000000c000300100000000c0002200000000018000211000000002a000210100000001e0002011000000018000200200000000c000121000000000c0001201000000030000111100000001600011020000000180001012000000006000100300000000600002110000000020000202000000008000011200000000200001030) ++ wordPoly (nat_lit 12) (nat_lit 0xc030100000000000c030010000000000c0300001000000024020200000000003c0201100000000024020101000000004e020100100000000c0200200000000018020011000000002a020010100000001e020001100000001802000020))

private theorem key33554466_slice0 : cauchyMapAt8 33554466 c4Blocks d2c3Map = poly131 := (CompiledRows.c4Check 33554466).trans (by decide +kernel)

private def poly132 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x170201100000000017020100100000000b0200101000000017010210000000001701020010000000170101110000000023010110100000001d010101100000000b010100200000000b0100111000000003010010200000000b000210100000000b000111100000000300011020)

private theorem key33554466_slice1 : cauchyMapAt8 33554466 P5Blocks negD2c2Map = poly132 := (CompiledRows.P5Check 33554466).trans (by decide +kernel)

private def poly133 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xb02020000000000170201100000000017020100100000000b0200200000000017020010100000000b020000200000001701021000000000170102001000000017010120000000003b0101101000000017010100200000000b010020100000000b010010200000000b0002200000000017000210100000000b000200200000000b000120100000000b000110200000000100002020)

private theorem key33554466_slice2 : cauchyMapAt8 33554466 l5Blocks negL5Map = poly133 := (CompiledRows.l5Check 33554466).trans (by decide +kernel)

private theorem key33554466_slice3 : cauchyMapAt8 33554466 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554466).trans (by decide +kernel)

private def poly134 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1e02010010000000180200110000000006020010100000001e020001100000000c020000200000000c010300000000000c0102100000000024010201000000001e01020010000000300101110000000006010110100000003c0101011000000018010100200000000c0100210000000024010011100000000601001020000000180100012000000006010000300000000c000310000000000c00030010000000180002110000000006000210100000001e000201100000000c000200200000000c000121000000002400011110000000060001102000000018000101200000000600010030000000060000211000000008000011200000000200001030) ++ wordPoly (nat_lit 6) (nat_lit 0xc030100000000000c030010000000000c0300001000000018020200000000000c020110000000002402010100))

private theorem key33554466_sum : mergeRows8 32 [poly131, poly132, poly133, poly3] = poly134 := by decide +kernel

private theorem key33554466_sign : coefficientCheck8 poly134 = true := by decide +kernel

private theorem key33554466 : checkKey 33554466 = true :=
  checkSlices key33554466_slice0 key33554466_slice1 key33554466_slice2 key33554466_slice3 key33554466_sum key33554466_sign

private def poly135 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x20004100000000002000400100000000600032000000000060003110000000008000310100000000c000310010000000600030110000000020003002000000008000300110000000c000221000000000100022010000000120002200100000010000211100000001200021101000000010002102000000010000210110000000c0002100200000004000201200000000c0002011100000002000200210000000600020012000000020001310000000004000121100000000c0001210100000003000120110000000c000120020000000200011120000000100001111100000003000110210000000c0001101200000004000101210000000200010022) ++ (wordPoly (nat_lit 32) (nat_lit 0x1a010220000000003001021100000000180102101000000048010210010000001e010201100000001801020101000000040102002000000024010200110000000c01020002000000200101210000000005010120100000002a01012001000000280101111000000036010111010000000501011020000000200101101100000024010110020000000801010120000000240101011100000002010100210000001201010012000000020100310000000004010021100000000c0100210100000003010020110000000c010020020000000201001120000000100100111100000003010010210000000c0100101200000004010001210000000201000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x8030000110000000c02030000000000320202100000000018020201000000001a0202001000000024020200010000001a020120000000003002011100000000180201101000000048020110010000001e020101100000001802010101000000040201002000000024020100110000000c020100020000000c020021000000000102002010000000120200200100000010020011100000001202001101000000010200102000000010020010110000000c0200100200000004020001200000000c020001110000000202000021000000060200001200000002010400000000001801031000000000080103010000000010010300100000000c01030001) ++ wordPoly (nat_lit 14) (nat_lit 0x204010000000000020400100000000002040000100000000c030200000000001803011000000000080301010000000010030100100000000c030100010000000603002000000000060300110000000008030010100000000c0300100100000006030001100000000203000020))))

private theorem key33554480_slice0 : cauchyMapAt8 33554480 c4Blocks d2c3Map = poly135 := (CompiledRows.c4Check 33554480).trans (by decide +kernel)

private def poly136 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x70301100000000007030100100000001102021000000000110202001000000005020120000000000b02011100000000030201101000000017020110010000000b0201011000000002020100200000000f020100110000000701031000000000070103001000000005010220000000000b01021100000000030102101000000017010210010000000b0102011000000002010200200000000f010200110000000701012100000000020101201000000005010120010000000701011110000000110101110100000002010110200000000b010110020000000b0101011100000002010100210000000501010012)

private theorem key33554480_slice1 : cauchyMapAt8 33554480 P5Blocks negD2c2Map = poly136 := (CompiledRows.P5Check 33554480).trans (by decide +kernel)

private def poly137 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7020100200000000f0201001100000003020021000000000b0200200100000007020011100000000f0200101100000003020001200000000302000021000000070103100000000007010300100000000f010220000000000b01021100000000170102101000000017010210010000000b0102011000000007010200200000000f01020011000000070101210000000017010120010000000f010111100000001f010110110000000701010120000000070101002100000003000320000000000700031010000000030003002000000003000221000000000b0002200100000007000211100000000f0002101100000003000201200000000300020021) ++ wordPoly (nat_lit 16) (nat_lit 0x303020000000000070301100000000007030100100000000303002000000000070300101000000003030000200000000302030000000000130202100000000007020201000000000b020200100000000b020200010000000f020120000000000b02011100000000170201101000000017020110010000000b02010110))

private theorem key33554480_slice2 : cauchyMapAt8 33554480 l5Blocks negL5Map = poly137 := (CompiledRows.l5Check 33554480).trans (by decide +kernel)

private theorem key33554480_slice3 : cauchyMapAt8 33554480 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554480).trans (by decide +kernel)

private def poly138 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010010120000000401000121000000020100002200000002000410000000000200040010000000020003200000000006000311000000000c000310010000000600030110000000010003002000000008000300110000000800022100000000010002201000000006000220010000000800021110000000120002110100000001000210200000000c000210020000000c0002011100000001000200210000000600020012000000020001310000000004000121100000000c0001210100000003000120110000000c000120020000000200011120000000100001111100000003000110210000000c0001101200000004000101210000000200010022) ++ (wordPoly (nat_lit 32) (nat_lit 0x6020000120000000201040000000000080103100000000008010301000000000c01030001000000040102200000000018010211000000000301021010000000180102100100000006010201100000001801020101000000010102002000000004010200110000000c01020002000000100101210000000003010120100000000c010120010000001001011110000000240101110100000003010110200000001801011002000000180101011100000003010100210000000c01010012000000020100310000000004010021100000000c0100210100000003010020110000000c01002002000000020100112000000010010011110000000301001021) ++ (wordPoly (nat_lit 32) (nat_lit 0x80301100000000008030101000000000c03010001000000020300200000000006030011000000000c0300100100000006030001100000000103000020000000080300001100000008020300000000000c02021000000000100202010000000003020200100000001802020001000000040201200000000018020111000000000302011010000000180201100100000006020101100000001802010101000000010201002000000004020100110000000c020100020000000802002100000000010200201000000006020020010000000802001110000000120200110100000001020010200000000c020010020000000c020001110000000102000021) ++ wordPoly (nat_lit 4) (nat_lit 0x204010000000000020400100000000002040000100000000803020000))))

private theorem key33554480_sum : mergeRows8 32 [poly135, poly136, poly137, poly3] = poly138 := by decide +kernel

private theorem key33554480_sign : coefficientCheck8 poly138 = true := by decide +kernel

private theorem key33554480 : checkKey 33554480 = true :=
  checkSlices key33554480_slice0 key33554480_slice1 key33554480_slice2 key33554480_slice3 key33554480_sum key33554480_sign

private def poly139 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2010020100000001801002001000000220100111000000005010010200000002a01001011000000100100012000000003010000300000000c010000210000000c000310000000000c00030010000000120002200000000012000211000000002000021010000000180002100100000014000201100000000a0002002000000012000200110000000c0001210000000002000120100000001800012001000000220001111000000005000110200000002a00011011000000100001012000000003000100300000000c00010021000000040000211000000001000020200000000600002011000000040000112000000001000010300000000400001021) ++ wordPoly (nat_lit 28) (nat_lit 0xc030100000000000c030010000000000c030000100000002402020000000000480201100000000018020101000000003c020100100000001802010001000000120200200000000012020011000000002002001010000000180200100100000014020001100000000a0200002000000012020000110000000c01030000000000480102100000000018010201000000003c0102001000000018010200010000002a010120000000003601011100000000480101101000000048010110010000003c01010110000000120101002000000036010100110000000c01002100))

private theorem key33554481_slice0 : cauchyMapAt8 33554481 c4Blocks d2c3Map = poly139 := (CompiledRows.c4Check 33554481).trans (by decide +kernel)

private def poly140 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x170201100000000017020100100000000702001010000000170102100000000017010200100000000501012000000000110101110000000013010110100000001701011001000000130101011000000002010100200000001101010011000000010100201000000005010011100000000201001020000000050100101100000007000210100000000100012010000000050001111000000002000110200000000500011011)

private theorem key33554481_slice1 : cauchyMapAt8 33554481 P5Blocks negD2c2Map = poly140 := (CompiledRows.P5Check 33554481).trans (by decide +kernel)

private def poly141 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xb02020000000000170201100000000017020100100000000b0200200000000017020010100000000b0200002000000017010210000000001701020010000000170101200000000037010110100000001701010020000000070100201000000007010010200000000b0002200000000017000210100000000b0002002000000007000120100000000700011020)

private theorem key33554481_slice2 : cauchyMapAt8 33554481 l5Blocks negL5Map = poly141 := (CompiledRows.l5Check 33554481).trans (by decide +kernel)

private theorem key33554481_slice3 : cauchyMapAt8 33554481 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554481).trans (by decide +kernel)

private def poly142 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc01002100000000070100201000000018010020010000001c010011100000000b010010200000002401001011000000100100012000000003010000300000000c010000210000000c000310000000000c000300100000000600022000000000120002110000000018000210010000001400020110000000010002002000000012000200110000000c00012100000000070001201000000018000120010000001c000111100000000b000110200000002400011011000000100001012000000003000100300000000c00010021000000040000211000000001000020200000000600002011000000040000112000000001000010300000000400001021) ++ wordPoly (nat_lit 26) (nat_lit 0xc030100000000000c030010000000000c030000100000001802020000000000180201100000000018020101000000000c0201001000000018020100010000000602002000000000120200110000000018020010010000001402000110000000010200002000000012020000110000000c01030000000000180102100000000018010201000000000c0102001000000018010200010000000c01012000000000240101110000000003010110100000003001011001000000280101011000000003010100200000002401010011))

private theorem key33554481_sum : mergeRows8 32 [poly139, poly140, poly141, poly3] = poly142 := by decide +kernel

private theorem key33554481_sign : coefficientCheck8 poly142 = true := by decide +kernel

private theorem key33554481 : checkKey 33554481 = true :=
  checkSlices key33554481_slice0 key33554481_slice1 key33554481_slice2 key33554481_slice3 key33554481_sum key33554481_sign

private def poly143 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc020100000000000c020010000000000c020000100000000c01020000000000240101100000000024010100100000000c010020000000001e010010100000000c010000200000000c000210000000000c000200100000000c000120000000001e000110100000000c0001002000000006000020100000000600001020)

private theorem key33554482_slice0 : cauchyMapAt8 33554482 c4Blocks d2c3Map = poly143 := (CompiledRows.c4Check 33554482).trans (by decide +kernel)

private def poly144 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb010110000000000b0101001000000005010010100000000500011010)

private theorem key33554482_slice1 : cauchyMapAt8 33554482 P5Blocks negD2c2Map = poly144 := (CompiledRows.P5Check 33554482).trans (by decide +kernel)

private theorem key33554482_slice2 : cauchyMapAt8 33554482 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33554482).trans (by decide +kernel)

private theorem key33554482_slice3 : cauchyMapAt8 33554482 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554482).trans (by decide +kernel)

private def poly145 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc020100000000000c020010000000000c020000100000000c01020000000000180101100000000018010100100000000c0100200000000018010010100000000c010000200000000c000210000000000c000200100000000c0001200000000018000110100000000c0001002000000006000020100000000600001020)

private theorem key33554482_sum : mergeRows8 32 [poly143, poly144, poly3, poly3] = poly145 := by decide +kernel

private theorem key33554482_sign : coefficientCheck8 poly145 = true := by decide +kernel

private theorem key33554482 : checkKey 33554482 = true :=
  checkSlices key33554482_slice0 key33554482_slice1 key33554482_slice2 key33554482_slice3 key33554482_sum key33554482_sign

private def poly146 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x802001010000000060200100100000002020000200000000402000011000000020103000000000010010210000000000a01020010000000060102000100000010010120000000001401011010000000120101100100000004010100200000000c010100110000000201003000000000040100201000000006010020010000000201001020000000080100101100000002010000210000000200031000000000020003001000000006000220000000000800021010000000060002100100000002000200200000000400020011000000020001300000000004000120100000000600012001000000020001102000000008000110110000000200010021) ++ wordPoly (nat_lit 8) (nat_lit 0x20301000000000002030010000000000203000010000000060202000000000010020110000000000a0201001000000006020100010000000602002000))

private theorem key33554496_slice0 : cauchyMapAt8 33554496 c4Blocks d2c3Map = poly146 := (CompiledRows.c4Check 33554496).trans (by decide +kernel)

private def poly147 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3020110000000000302010010000000030102100000000003010200100000000301012000000000030101101000000005010110010000000301010011)

private theorem key33554496_slice1 : cauchyMapAt8 33554496 P5Blocks negD2c2Map = poly147 := (CompiledRows.P5Check 33554496).trans (by decide +kernel)

private def poly148 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1020200000000000302011000000000030201001000000001020020000000000302001010000000010200002000000003010210000000000301020010000000030101200000000007010110100000000301010020000000010002200000000003000210100000000100020020)

private theorem key33554496_slice2 : cauchyMapAt8 33554496 l5Blocks negL5Map = poly148 := (CompiledRows.l5Check 33554496).trans (by decide +kernel)

private theorem key33554496_slice3 : cauchyMapAt8 33554496 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554496).trans (by decide +kernel)

private def poly149 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x202010010000000060201000100000004020020000000000402001010000000060200100100000004020000110000000201030000000000080102100000000002010200100000000601020001000000080101200000000008010110100000000c010110010000000801010011000000020100300000000004010020100000000601002001000000020100102000000008010010110000000201000021000000020003100000000002000300100000000400022000000000040002101000000006000210010000000400020011000000020001300000000004000120100000000600012001000000020001102000000008000110110000000200010021) ++ wordPoly (nat_lit 5) (nat_lit 0x2030100000000000203001000000000020300001000000004020200000000000802011000))

private theorem key33554496_sum : mergeRows8 32 [poly146, poly147, poly148, poly3] = poly149 := by decide +kernel

private theorem key33554496_sign : coefficientCheck8 poly149 = true := by decide +kernel

private theorem key33554496 : checkKey 33554496 = true :=
  checkSlices key33554496_slice0 key33554496_slice1 key33554496_slice2 key33554496_slice3 key33554496_sum key33554496_sign

private def poly150 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x6020100000000000602001000000000060200001000000006010200000000001201011000000000120101001000000006010020000000000e0100101000000006010000200000000600021000000000060002001000000006000120000000000e00011010000000060001002000000002000020100000000200001020)

private theorem key33554497_slice0 : cauchyMapAt8 33554497 c4Blocks d2c3Map = poly150 := (CompiledRows.c4Check 33554497).trans (by decide +kernel)

private def poly151 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x501011000000000050101001000000001010010100000000100011010)

private theorem key33554497_slice1 : cauchyMapAt8 33554497 P5Blocks negD2c2Map = poly151 := (CompiledRows.P5Check 33554497).trans (by decide +kernel)

private theorem key33554497_slice2 : cauchyMapAt8 33554497 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33554497).trans (by decide +kernel)

private theorem key33554497_slice3 : cauchyMapAt8 33554497 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554497).trans (by decide +kernel)

private def poly152 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x6020100000000000602001000000000060200001000000006010200000000000c010110000000000c0101001000000006010020000000000c0100101000000006010000200000000600021000000000060002001000000006000120000000000c00011010000000060001002000000002000020100000000200001020)

private theorem key33554497_sum : mergeRows8 32 [poly150, poly151, poly3, poly3] = poly152 := by decide +kernel

private theorem key33554497_sign : coefficientCheck8 poly152 = true := by decide +kernel

private theorem key33554497 : checkKey 33554497 = true :=
  checkSlices key33554497_slice0 key33554497_slice1 key33554497_slice2 key33554497_slice3 key33554497_sum key33554497_sign

private def poly153 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc100103020000000803030100000000180302020000000018030201010000000803010300000000180301020100000006020401000000002402030200000000240203010100000024020203000000006c0202020100000024020201020000000602010400000000240201030100000024020102020000000c010402000000000c010401010000001801030300000000480103020100000018010301020000000c01020400000000480102030100000048010202020000000c0101040100000018010103020000000200040300000000060004020100000002000304000000000c000303010000000c0003020200000006000204010000000c00020302) ++ (wordPoly (nat_lit 32) (nat_lit 0xc12030001000000321202020000000048120201010000000c1202000200000018120103000000004812010201000000241201010200000002120004000000000c120003010000000c120002020000000a11040100000000061104000100000026110302000000003c110301010000000c11030002000000261102030000000072110202010000003c110201020000000a110104000000003c110103010000003c1101020200000006110004010000000c1100030200000004100402000000000610040101000000081003030000000018100302010000000c100301020000000410020400000000181002030100000018100202020000000610010401) ++ wordPoly (nat_lit 9) (nat_lit 0x21303000000000010130201000000000613020001000000101301020000000012130101010000000213000300000000061300020100000002120400000000001812030100)))

private theorem key33554688_slice0 : cauchyMapAt8 33554688 c4Blocks d2c3Map = poly153 := (CompiledRows.c4Check 33554688).trans (by decide +kernel)

private def poly154 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x31302010000000003130102000000000513010101000000071203010000000011120202000000001712020101000000071201030000000017120102010000000b1201010200000003110401000000001111030200000000171103010100000011110203000000003511020201000000171102010200000003110104000000001711010301000000171101020200000003100402000000000510040101000000071003030000000017100302010000000b1003010200000003100204000000001710020301000000171002020200000005100104010000000b10010302)

private theorem key33554688_slice1 : cauchyMapAt8 33554688 P5Blocks negD2c2Map = poly154 := (CompiledRows.P5Check 33554688).trans (by decide +kernel)

private def poly155 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x31302010000000003130102000000000712030100000000131202020000000017120201010000000712010300000000171201020100000003110401000000000f1103020000000017110301010000000f110203000000002f11020201000000171102010200000003110104000000001711010301000000171101020200000007030202000000000b020302000000000b020203000000002302020201000000030104020000000007010303000000001701030201000000030102040000000017010203010000001701020202)

private theorem key33554688_slice2 : cauchyMapAt8 33554688 l5Blocks negL5Map = poly155 := (CompiledRows.l5Check 33554688).trans (by decide +kernel)

private theorem key33554688_slice3 : cauchyMapAt8 33554688 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554688).trans (by decide +kernel)

private def poly156 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc110003020000000803030100000000100302020000000018030201010000000803010300000000180301020100000006020401000000001802030200000000240203010100000018020203000000004802020201000000240202010200000006020104000000002402010301000000240201020200000008010402000000000c010401010000001001030300000000300103020100000018010301020000000801020400000000300102030100000030010202020000000c0101040100000018010103020000000200040300000000060004020100000002000304000000000c000303010000000c0003020200000006000204010000000c00020302) ++ wordPoly (nat_lit 31) (nat_lit 0x2130300000000000813020100000000061302000100000008130102000000000c1301010100000002130003000000000613000201000000021204000000000008120301000000000c120300010000000c1202020000000018120201010000000c1202000200000008120103000000001812010201000000181201010200000002120004000000000c120003010000000c120002020000000211040100000000061104000100000004110302000000000c110301010000000c1103000200000004110203000000000c110202010000000c1102010200000002110104000000000c110103010000000c110102020000000611000401))

private theorem key33554688_sum : mergeRows8 32 [poly153, poly154, poly155, poly3] = poly156 := by decide +kernel

private theorem key33554688_sign : coefficientCheck8 poly156 = true := by decide +kernel

private theorem key33554688 : checkKey 33554688 = true :=
  checkSlices key33554688_slice0 key33554688_slice1 key33554688_slice2 key33554688_slice3 key33554688_sum key33554688_sign

private def poly157 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480201020100000036020101110000000c0200031000000012020002110000000c0104010000000004010400100000004801030200000000300103011000000030010301010000000c0103001100000048010203000000006401020210000000900102020100000060010201110000000c0101040000000030010103100000003001010301000000600101021100000004010004100000000c01000311000000060004020000000006000401100000000c00030300000000180003021000000018000302010000001200030111000000060002040000000018000203100000001800020301000000300002021100000006000104100000001200010311) ++ (wordPoly (nat_lit 32) (nat_lit 0xa11000310000000181100030100000018110002110000000610040100000000021004001000000018100302000000000e100301100000001810030101000000061003001100000018100203000000001a1002021000000030100202010000001e1002011100000006100104000000000e1001031000000018100103010000001e10010211000000021000041000000006100003110000001803020100000000080302001000000018030102000000001803010110000000080300021000000024020301000000000c020300100000006c0202020000000048020201100000004802020101000000120202001100000024020103000000004802010210) ++ wordPoly (nat_lit 30) (nat_lit 0x61302000000000012130101000000000413010010000000061300020000000004130001100000000c1203000000000048120201000000000c12020010000000181202000100000048120102000000001c1201011000000048120101010000000c120100110000000c120003000000000c1200021000000018120002010000000c1200011100000006110400000000003c110301000000000a11030010000000181103000100000072110202000000002e11020110000000781102010100000018110200110000003c110103000000002e1101021000000078110102010000003c110101110000000611000400)))

private theorem key33554689_slice0 : cauchyMapAt8 33554689 c4Blocks d2c3Map = poly157 := (CompiledRows.c4Check 33554689).trans (by decide +kernel)

private def poly158 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x171101030000000007110102100000002f110102010000000b110101110000000510040100000000171003020000000001100301100000001710030101000000171002030000000005100202100000002f100202010000000b100201110000000510010400000000011001031000000017100103010000000b1001021100000007030101100000001702020110000000170201021000000011020101110000000f01030110000000230102021000000017010201110000000f01010310000000170101021100000001000401100000000700030210000000050003011100000007000203100000000b0002021100000001000104100000000500010311) ++ wordPoly (nat_lit 9) (nat_lit 0x51301010000000017120201000000001712010200000000031201011000000017120101010000001711030100000000351102020000000007110201100000002f11020101))

private theorem key33554689_slice1 : cauchyMapAt8 33554689 P5Blocks negD2c2Map = poly158 := (CompiledRows.P5Check 33554689).trans (by decide +kernel)

private def poly159 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x712000210000000171103010000000007110300100000002f110202000000001b110201100000002f110201010000000b1102001100000017110103000000001b110102100000002f11010201000000171101011100000007110003100000000b1100021100000007100301100000000f100202100000000b1002011100000007100103100000000b1001021100000023020202000000001702020110000000170201021000000017010302000000000f01030110000000170102030000000027010202100000002f0102020100000017010201110000000f010103100000001701010211000000070003021000000007000203100000000b00020211) ++ wordPoly (nat_lit 4) (nat_lit 0x1712020100000000071202001000000017120102000000000f12010110))

private theorem key33554689_slice2 : cauchyMapAt8 33554689 l5Blocks negL5Map = poly159 := (CompiledRows.l5Check 33554689).trans (by decide +kernel)

private theorem key33554689_slice3 : cauchyMapAt8 33554689 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554689).trans (by decide +kernel)

private def poly160 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480201020100000024020101110000000c0200031000000012020002110000000c0104010000000004010400100000003001030200000000100103011000000030010301010000000c0103001100000030010203000000001801020210000000600102020100000030010201110000000c0101040000000010010103100000003001010301000000300101021100000004010004100000000c01000311000000060004020000000004000401100000000c00030300000000080003021000000018000302010000000c00030111000000060002040000000008000203100000001800020301000000180002021100000004000104100000000c00010311) ++ (wordPoly (nat_lit 32) (nat_lit 0x18110201010000000c110200110000000c110103000000000a11010210000000181101020100000018110101110000000611000400000000021100031000000018110003010000000c110002110000000210040010000000041003011000000006100300110000000410020210000000061002011100000004100103100000000610010211000000021000041000000006100003110000001803020100000000080302001000000018030102000000001003010110000000080300021000000024020301000000000c02030010000000480202020000000018020201100000004802020101000000120202001100000024020103000000001802010210) ++ wordPoly (nat_lit 23) (nat_lit 0x6130200000000000c130101000000000413010010000000061300020000000004130001100000000c120300000000001812020100000000041202001000000018120200010000001812010200000000081201011000000030120101010000000c120100110000000c12000300000000041200021000000018120002010000000c1200011100000006110400000000000c11030100000000021103001000000018110300010000000c110202000000000a11020110)))

private theorem key33554689_sum : mergeRows8 32 [poly157, poly158, poly159, poly3] = poly160 := by decide +kernel

private theorem key33554689_sign : coefficientCheck8 poly160 = true := by decide +kernel

private theorem key33554689 : checkKey 33554689 = true :=
  checkSlices key33554689_slice0 key33554689_slice1 key33554689_slice2 key33554689_slice3 key33554689_sum key33554689_sign

private def poly161 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2100200200000000c100103000000001e10010210000000061001012000000006100003100000000210000220000000240202010000000012020200100000002402010200000000360201011000000006020100200000001202000210000000060200012000000018010301000000000c01030010000000480102020000000060010201100000000c010200200000001801010300000000600101021000000020010101200000000c010003100000000c010002200000000c00030200000000120003011000000002000300200000000c0002030000000030000202100000001000020120000000120001031000000010000102200000000200000320) ++ wordPoly (nat_lit 18) (nat_lit 0xc1202000000000024120101000000000c120100100000000c120002000000000c120001100000000c110300000000003c1102010000000018110200100000003c110102000000003c1101011000000004110100200000000c11000300000000181100021000000004110001200000000c10030100000000061003001000000018100202000000001e10020110))

private theorem key33554690_slice0 : cauchyMapAt8 33554690 c4Blocks d2c3Map = poly161 := (CompiledRows.c4Check 33554690).trans (by decide +kernel)

private def poly162 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xb12010100000000171102010000000017110102000000000b110101100000000b1003010000000017100202000000000b100201100000000b100103000000000b100102100000000110010120000000110201011000000017010201100000001701010210000000070101012000000005000301100000000b00020210000000030002012000000005000103100000000300010220)

private theorem key33554690_slice1 : cauchyMapAt8 33554690 P5Blocks negD2c2Map = poly162 := (CompiledRows.P5Check 33554690).trans (by decide +kernel)

private def poly163 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x17110201000000000b11020010000000171101020000000017110101100000000b110002100000000b100201100000000b100102100000001701020200000000170102011000000003010200200000001701010210000000070101012000000003010002200000000b0002021000000003000201200000000300010220)

private theorem key33554690_slice2 : cauchyMapAt8 33554690 l5Blocks negL5Map = poly163 := (CompiledRows.l5Check 33554690).trans (by decide +kernel)

private theorem key33554690_slice3 : cauchyMapAt8 33554690 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554690).trans (by decide +kernel)

private def poly164 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x61002011000000002100200200000000610010210000000041001012000000006100003100000000210000220000000240202010000000012020200100000002402010200000000240201011000000006020100200000001202000210000000060200012000000018010301000000000c010300100000003001020200000000300102011000000008010200200000001801010300000000300101021000000010010101200000000c0100031000000008010002200000000c000302000000000c0003011000000002000300200000000c00020300000000180002021000000008000201200000000c0001031000000008000102200000000200000320) ++ wordPoly (nat_lit 15) (nat_lit 0xc1202000000000018120101000000000c120100100000000c120002000000000c120001100000000c110300000000000c110201000000000c110200100000000c11010200000000181101011000000004110100200000000c110003000000000c1100021000000004110001200000000610030010))

private theorem key33554690_sum : mergeRows8 32 [poly161, poly162, poly163, poly3] = poly164 := by decide +kernel

private theorem key33554690_sign : coefficientCheck8 poly164 = true := by decide +kernel

private theorem key33554690 : checkKey 33554690 = true :=
  checkSlices key33554690_slice0 key33554690_slice1 key33554690_slice2 key33554690_slice3 key33554690_sum key33554690_sign

private def poly165 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2a0101011200000006010013010000000c0100120200000004010003110000000601000212000000080004110000000006000410010000000400040200000000060004011000000006000401010000000400040011000000120003120000000030000311010000000c0003100200000006000303000000000e0003021000000018000302010000001c000301110000000c0003010200000006000300120000000c0002130000000036000212010000003000021102000000080002031000000012000203010000001c00020211000000180002020200000018000201120000000c00011301000000180001120200000008000103110000000c00010212) ++ (wordPoly (nat_lit 32) (nat_lit 0x18020012010000001802001102000000040200031000000010020002110000000c0200011200000006010410000000001001040100000000040104001000000006010400010000003801031100000000240103100100000036010302000000002201030110000000600103010100000014010300110000000c010300020000004a01021200000000a801021101000000240102100200000024010203000000002801020210000000a2010202010000005001020111000000600102010200000012010200120000001601011300000000600101120100000054010111020000000e01010310000000240101030100000030010102110000003001010202) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e0301110000000012030110010000001203010200000000120301011000000024030101010000000c030100110000000603001200000000120300110100000006030002100000000c030001110000000402040000000000120203100000000036020301000000000a0203001000000018020300010000005802021100000000360202100100000054020202000000003002020110000000a2020201010000001c020200110000001802020002000000360201120000000084020111010000001802011002000000120201030000000024020102100000005402010201000000480201011100000030020101020000000c020100120000000402001300) ++ (wordPoly (nat_lit 32) (nat_lit 0x181003100100000012100302000000000c1003011000000024100301010000000c100300110000000c100300020000001a100212000000003c1002110100000018100210020000000c100203000000000e1002021000000036100202010000001c1002011100000024100201020000000c100200120000000a100113000000002a1001120100000024100111020000000610010310000000121001030100000014100102110000001810010202000000121001011200000006100013010000000c100012020000000410000311000000061000021200000006030300000000000c03021000000000240302010000000006030200100000001203020001) ++ (wordPoly (nat_lit 32) (nat_lit 0x38110301000000000a1103001000000030110300010000003c110211000000003c1102100100000058110202000000001a11020110000000a811020101000000181102001100000030110200020000002e11011200000000601101110100000024110110020000001e110103000000001211010210000000841101020100000024110101110000005411010102000000121101001200000008110013000000001e110012010000001811001102000000041100031000000012110003010000000c1100021100000018110002020000000c1100011200000004100410000000000610040100000000021004001000000006100400010000001410031100) ++ (wordPoly (nat_lit 32) (nat_lit 0x161301010000000006130100100000000c1301000100000008130011000000000613001001000000041300020000000006130001100000000613000101000000041300001100000012120300000000001a120210000000004a120201000000000e1202001000000036120200010000002e120111000000002a1201100100000036120102000000001c120101100000006012010101000000141201001100000018120100020000000c120012000000001e120011010000000c1200100200000006120003000000000812000210000000181200020100000010120001110000000c12000102000000061200001200000008110400000000001411031000) ++ wordPoly (nat_lit 2) (nat_lit 0xc130200000000000a13011000)))))))

private theorem key33554704_slice0 : cauchyMapAt8 33554704 c4Blocks d2c3Map = poly165 := (CompiledRows.c4Check 33554704).trans (by decide +kernel)

private def poly166 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb030101100000000b030100110000000f020310000000000f0203001000000023020211000000002f0202100100000023020201100000001f020200110000000f020112000000002f0201110100000017020110020000000f020102100000001f020101110000000b02010012000000030104100000000003010400100000001101031100000000170103100100000011010301100000000f01030011000000110102120000000035010211010000001701021002000000110102021000000023010201110000000b0102001200000003010113000000001701011201000000170101110200000003010103100000000f010102110000000b01010112) ++ (wordPoly (nat_lit 32) (nat_lit 0x11103001000000007110211000000000511021001000000231102020000000001110201100000003511020101000000031102001100000007110112000000000b110111010000000b110103000000002f110102010000001711010102000000031004010000000001100311000000000f100302000000001710030101000000051002120000000005100211010000000b1002030000000002100202100000002f1002020100000004100201110000001710020102000000031001130000000005100112010000001110010301000000041001021100000017100102020000000b030210000000000b030200100000000b030111000000001103011001) ++ wordPoly (nat_lit 14) (nat_lit 0x31301100000000003130101000000000313010010000000051202100000000011120201000000000512020010000000071201110000000005120110010000000f1201020000000005120101100000001712010101000000031201001100000001110310000000001111030100)))

private theorem key33554704_slice1 : cauchyMapAt8 33554704 P5Blocks negD2c2Map = poly166 := (CompiledRows.P5Check 33554704).trans (by decide +kernel)

private def poly167 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf020102100000001f02010111000000030104010000000017010311000000000f010302000000000f0103011000000017010301010000001b0102120000000047010211010000000b0102030000000013010202100000002f010202010000002701020111000000170102010200000003010113000000001701011201000000170101110200000003010103100000000f010102110000000b01010112000000030004110000000003000401100000000700031200000000170003110100000007000302100000000f0003011100000003000213000000001700021201000000170002110200000003000203100000000f000202110000000b00020112) ++ (wordPoly (nat_lit 32) (nat_lit 0x171100110200000003110003100000000f110002110000000b11000112000000031004100000000003100400100000000f1003110000000017100310010000000f100301100000000f100300110000000f100212000000002f1002110100000017100210020000000f100202100000001f100201110000000b1002001200000003100113000000001710011201000000171001110200000003100103100000000f100102110000000b100101120000000b030201000000000b030111000000000b030101100000000f0203010000000023020211000000001b0202020000000013020201100000002f020201010000000f020112000000002f02011101) ++ (wordPoly (nat_lit 32) (nat_lit 0x17120110010000000f12010200000000131201011000000017120101010000000f120100110000000712001200000000171200110100000007120002100000000f1200011100000003110400000000000f110310000000001711030100000000071103001000000017110300010000002b110211000000002f1102100100000023110202000000001b110201100000004711020101000000171102001100000017110200020000001b11011200000000471101110100000017110110020000000b1101030000000013110102100000002f11010201000000271101011100000017110101020000000b1101001200000003110013000000001711001201) ++ wordPoly (nat_lit 12) (nat_lit 0x3130200000000000313011000000000031301010000000003130100100000000313001100000000031300011000000007120300000000000f120210000000001b12020100000000071202001000000017120200010000001b12011100))))

private theorem key33554704_slice2 : cauchyMapAt8 33554704 l5Blocks negL5Map = poly167 := (CompiledRows.l5Check 33554704).trans (by decide +kernel)

private theorem key33554704_slice3 : cauchyMapAt8 33554704 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554704).trans (by decide +kernel)

private def poly168 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x120101011200000006010013010000000c01001202000000040100031100000006010002120000000400041100000000060004100100000004000402000000000200040110000000060004010100000004000400110000000a0003120000000018000311010000000c000310020000000600030300000000060003021000000018000302010000000c000301110000000c00030102000000060003001200000008000213000000001e000212010000001800021102000000040002031000000012000203010000000c0002021100000018000202020000000c000201120000000c00011301000000180001120200000008000103110000000c00010212) ++ (wordPoly (nat_lit 32) (nat_lit 0x3002010102000000040200130000000018020012010000001802001102000000040200031000000010020002110000000c0200011200000002010410000000000c0104010000000006010400010000000e010311000000000c010310010000002601030200000000480103010100000004010300110000000c010300020000001c010212000000002a010211010000000c010210020000001801020300000000020102021000000072010202010000000401020111000000480102010200000006010200120000000e01011300000000300101120100000024010111020000000601010310000000240101030100000010010102110000003001010202) ++ (wordPoly (nat_lit 32) (nat_lit 0x4100003110000000610000212000000060303000000000018030201000000000503020010000000120302000100000006030111000000001203010200000000050301011000000024030101010000000603001200000000120300110100000006030002100000000c03000111000000040204000000000002020310000000002602030100000000050203001000000018020300010000001002021100000000060202100100000038020202000000000702020110000000720202010100000003020200110000001802020002000000160201120000000024020111010000001202010300000000040201021000000054020102010000000802010111) ++ (wordPoly (nat_lit 32) (nat_lit 0x61101030000000001110102100000002411010201000000031101011100000024110101020000000611010012000000041100130000000006110012010000001211000301000000031100021100000018110002020000000210040100000000011004001000000006100400010000000210031100000000021003020000000003100301100000000c1003010100000003100300110000000c100300020000000410021200000000061002110100000006100202010000000c1002010200000002100113000000000c100112010000000c1001110200000002100103100000000810010211000000061001011200000006100013010000000c10001202) ++ (wordPoly (nat_lit 32) (nat_lit 0x4130000110000000a1203000000000004120210000000001c120201000000001e120200010000000a120111000000000c120110010000001612010200000000021201011000000030120101010000001812010002000000041200120000000006120011010000000c12001002000000061200030000000018120002010000000c120001020000000612000012000000041104000000000002110310000000000e11030100000000181103000100000008110211000000000611021001000000101102020000000003110201100000002a11020101000000031102001100000018110200020000000a110112000000000c110111010000000c11011002) ++ wordPoly (nat_lit 10) (nat_lit 0x81302000000000002130110000000000e1301010000000001130100100000000c1301000100000004130011000000000613001001000000041300020000000002130001100000000613000101))))))

private theorem key33554704_sum : mergeRows8 32 [poly165, poly166, poly167, poly3] = poly168 := by decide +kernel

private theorem key33554704_sign : coefficientCheck8 poly168 = true := by decide +kernel

private theorem key33554704 : checkKey 33554704 = true :=
  checkSlices key33554704_slice0 key33554704_slice1 key33554704_slice2 key33554704_slice3 key33554704_sum key33554704_sign

private def poly169 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600040100000000080004001000000030000311000000000c0003101000000018000310010000001800030200000000400003011000000018000301010000000800030020000000180003001100000036000212000000002c0002111000000060000211010000001e000210110000001200020300000000540002021000000030000202010000001200020120000000720002011100000010000200210000000c000113000000001e0001121000000030000112010000003c000111110000001a000103100000000a000102200000003c000102110000001c0001012100000004000013100000000c0000121100000002000003200000000400000221) ++ (wordPoly (nat_lit 32) (nat_lit 0x6010400000000002401031000000000600103010000000038010300100000001801030001000000a8010211000000002e010210100000004801021001000000a201020200000000ec01020110000000c0010201010000001601020020000000660102001100000060010112000000005801011110000000a80101110100000036010110110000002401010300000000a20101021000000060010102010000002201010120000000d8010101110000001c010100210000000601001300000000180100121000000018010012010000002a0100111100000010010003100000000a01000220000000240100021100000014010001210000000600041000) ++ (wordPoly (nat_lit 32) (nat_lit 0x110000220000000181000021100000004100001210000001203020000000000120301100000000024030101000000001e03010010000000120300110000000006030010100000001803000110000000060300002000000018020300000000003602021000000000a202020100000000540202001000000030020200010000008402011100000000260201101000000030020110010000005402010200000000ba02010110000000600201010100000018020100200000003c0201001100000018020012000000001c0200111000000030020011010000000c020010110000002c02000210000000120200012000000030020001110000000802000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x22110002100000003011000201000000011100012000000036110001110000000411000021000000061004000000000018100310000000002410030100000000161003001000000018100300010000003c100211000000000810021010000000301002100100000036100202000000004210020110000000481002010100000030100200110000002a100112000000000e100111100000004810011101000000121001101100000012100103000000003410010210000000301001020100000001100101200000004e1001011100000008100100210000000610001300000000041000121000000018100012010000000c100011110000000a10000310) ++ (wordPoly (nat_lit 32) (nat_lit 0x613000100000000061300001000000036120200000000002a120110000000006012010100000000261201001000000030120100010000001e1200110000000002120010100000001812001001000000181200020000000020120001100000001812000101000000121200001100000030110300000000003c11021000000000a8110201000000003811020010000000601102000100000060110111000000000c11011010000000481101100100000084110102000000006411010110000000a81101010100000001110100200000004e110100110000001e110012000000000a1100111000000030110011010000000c110010110000001211000300) ++ wordPoly (nat_lit 2) (nat_lit 0xc130100000000000613001000))))))

private theorem key33554705_slice0 : cauchyMapAt8 33554705 c4Blocks d2c3Map = poly169 := (CompiledRows.c4Check 33554705).trans (by decide +kernel)

private def poly170 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf020011100000000b020010110000001701031000000000170103001000000035010211000000001d010210100000002f0102100100000057010201100000000501020020000000230102001100000017010112000000002b010111100000002f010111010000002301011011000000350101021000000001010101200000003b01010111000000070101002100000007010012100000000b010011110000000700031010000000070003011000000013000211100000000b000210110000000f0002021000000002000201200000000b0002011100000009000112100000000b00011111000000050001031000000002000102200000000b00010211) ++ (wordPoly (nat_lit 32) (nat_lit 0x351102010000000005110200100000000b1101110000000005110110100000002f1101020000000009110101100000002f11010101000000011101002000000001110011100000001710030100000000051002110000000001100210100000002f1002020000000001100201100000002f100201010000000510011200000000031001111000000011100103000000002f1001020100000002100101200000000b100101110000001103011000000000110301001000000005030010100000002f020210000000002f020200100000002f0201110000000019020110100000002f02011001000000450201011000000003020100200000002302010011) ++ wordPoly (nat_lit 5) (nat_lit 0x5120110000000001712010100000000051201001000000001120010100000000511021000)))

private theorem key33554705_slice1 : cauchyMapAt8 33554705 P5Blocks negD2c2Map = poly170 := (CompiledRows.P5Check 33554705).trans (by decide +kernel)

private def poly171 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f010201100000002f0102010100000013010200200000000b0102001100000017010112000000002f010111100000002f010111010000000b010110110000002f010102100000001f010101200000002f01010111000000070101002100000007010012100000000b01001111000000070100022000000007010001210000001700031100000000070003101000000017000301100000000700030020000000170002120000000017000211100000002f000211010000000b000210110000001f000202100000001300020120000000230002011100000007000200210000000f00011210000000170001111100000007000102200000000700010121) ++ (wordPoly (nat_lit 32) (nat_lit 0x3110011100000002f110011010000001f110002100000002311000111000000171003100000000017100300100000002f1002110000000003100210100000002f100210010000003710020110000000231002001100000017100112000000000b100111100000002f100111010000000b100110110000001f10010210000000231001011100000007100012100000000b100011110000002f020201000000000f020200100000002f020111000000000f020110100000003f020101100000000f020100200000000f020011100000000f0200012000000017010301000000000701030010000000470102110000000017010210100000002f01020200) ++ wordPoly (nat_lit 19) (nat_lit 0x17120200000000001712011000000000171201010000000017120100100000001712001100000000171200011000000017110300000000002f1102100000000047110201000000002b110200100000002f11020001000000471101110000000003110110100000002f110110010000002f110102000000004b110101100000002f1101010100000023110100110000001711001200)))

private theorem key33554705_slice2 : cauchyMapAt8 33554705 l5Blocks negL5Map = poly171 := (CompiledRows.l5Check 33554705).trans (by decide +kernel)

private theorem key33554705_slice3 : cauchyMapAt8 33554705 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554705).trans (by decide +kernel)

private def poly172 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24010002110000000c0100012100000006000410000000000600040100000000080004001000000018000311000000000300031010000000180003100100000018000302000000002000030110000000180003010100000018000300110000001e0002120000000030000211010000000600021011000000120002030000000024000202100000003000020201000000420002011100000008000200210000000c00011300000000040001121000000030000112010000001800011111000000140001031000000004000102200000003000010211000000140001012100000004000013100000000c0000121100000002000003200000000400000221) ++ (wordPoly (nat_lit 32) (nat_lit 0x2c0200021000000002020001200000003002000111000000080200002100000006010400000000000c010310000000004801030100000000180103001000000018010300010000002a010211000000000701021010000000180102100100000072010202000000003401020110000000900102010100000003010200200000003601020011000000300101120000000003010111100000004801011101000000060101101100000024010103000000003c0101021000000060010102010000006c010101110000000c01010021000000060100130000000008010012100000001801001201000000120100111100000010010003100000000201000220) ++ (wordPoly (nat_lit 32) (nat_lit 0x61001101100000014100102100000001e1001011100000008100100210000000610001300000000031000121000000018100012010000000a10000310000000011000022000000018100002110000000410000121000000120302000000000024030101000000000c03010010000000120300110000000018030001100000000603000020000000180203000000000006020210000000007202020100000000140202001000000030020200010000002402011100000000030201101000000054020102000000003402010110000000600201010100000004020100200000001802010011000000180200120000000003020011100000003002001101) ++ (wordPoly (nat_lit 32) (nat_lit 0x61102001000000030110200010000000c110111000000000211011010000000181101100100000024110102000000000e11010110000000481101010100000003110100200000002a11010011000000061100120000000004110011100000000c1100101100000012110003000000000211000210000000301100020100000001110001200000001211000111000000041100002100000006100400000000000c1003010000000001100300100000001810030001000000061002110000000002100210100000000610020200000000081002011000000018100201010000000c100200110000000c1001120000000001100111100000001810011101) ++ wordPoly (nat_lit 18) (nat_lit 0xc130100000000000613001000000000061300010000000006130000100000001e120200000000000c12011000000000301201010000000008120100100000003012010001000000061200110000000018120010010000001812000200000000081200011000000018120001010000001212000011000000181103000000000006110210000000002a11020100)))))

private theorem key33554705_sum : mergeRows8 32 [poly169, poly170, poly171, poly3] = poly172 := by decide +kernel

private theorem key33554705_sign : coefficientCheck8 poly172 = true := by decide +kernel

private theorem key33554705 : checkKey 33554705 = true :=
  checkSlices key33554705_slice0 key33554705_slice1 key33554705_slice2 key33554705_slice3 key33554705_sum key33554705_sign

private def poly173 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240102100000000060010201000000005401020010000000540101110000000036010110100000003001010200000000ae0101011000000032010100200000000c010012000000002a0100111000000006010010200000001e01000210000000240100012000000002010000300000000c000310000000000c00030100000000120003001000000030000211000000001e0002101000000018000202000000005a000201100000001c0002002000000018000112000000003c000111100000000a000110200000003000010210000000320001012000000004000100300000000c00001210000000080000112000000008000002200000000200000130) ++ (wordPoly (nat_lit 32) (nat_lit 0x3011020000000000241101100000000054110101000000003c1101001000000018110011000000000c1100101000000018110002000000002a1100011000000006110000200000000c100300000000001810021000000000241002010000000024100200100000002410011100000000121001101000000018100102000000003c100101100000000c100100200000000c100012000000000c10001110000000021000102000000012100002100000000610000120000000180202000000000018020110000000003002010100000000300201001000000018020011000000000c0200101000000024020001100000000c020000200000000c01030000) ++ wordPoly (nat_lit 4) (nat_lit 0x18120100000000000c120010000000000c120001000000000c12000010)))

private theorem key33554706_slice0 : cauchyMapAt8 33554706 c4Blocks d2c3Map = poly173 := (CompiledRows.c4Check 33554706).trans (by decide +kernel)

private def poly174 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x1711010100000000171002010000000017100102000000000b10010110000000170201100000000017020100100000000b0200101000000017010210000000001701020010000000170101110000000023010110100000002f010101100000000b010100200000000b0100111000000003010010200000000b000210100000000b000201100000000b0001111000000003000110200000000b000102100000000300010120)

private theorem key33554706_slice1 : cauchyMapAt8 33554706 P5Blocks negD2c2Map = poly174 := (CompiledRows.P5Check 33554706).trans (by decide +kernel)

private def poly175 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x1711020000000000171101100000000017110101000000001711010010000000171100110000000017110001100000001710021000000000171002001000000017100111000000000b1001101000000017100101100000000b1000111000000017010201000000000b0102001000000017010111000000000b0101101000000023010101100000000b010100200000000b010011100000000b0100012000000017000211000000000b0002101000000017000201100000000b00020020000000170001111000000003000110200000000b000101200000000300001120)

private theorem key33554706_slice2 : cauchyMapAt8 33554706 l5Blocks negL5Map = poly175 := (CompiledRows.l5Check 33554706).trans (by decide +kernel)

private theorem key33554706_slice3 : cauchyMapAt8 33554706 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554706).trans (by decide +kernel)

private def poly176 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc01021000000000480102010000000030010200100000002401011100000000060101101000000030010102000000005a010101100000001a010100200000000c01001200000000120100111000000002010010200000001e01000210000000180100012000000002010000300000000c000310000000000c000301000000001200030010000000180002110000000006000210100000001800020200000000360002011000000010000200200000001800011200000000180001111000000002000110200000002400010210000000220001012000000004000100300000000c00001210000000040000112000000008000002200000000200000130) ++ wordPoly (nat_lit 30) (nat_lit 0x18120100000000000c120010000000000c120001000000000c1200001000000018110200000000000c11011000000000241101010000000024110100100000000c110010100000001811000200000000121100011000000006110000200000000c100300000000000c100201000000000c100200100000000c10011100000000061001101000000018100101100000000c100100200000000c10001200000000021000102000000012100002100000000610000120000000180202000000000030020101000000001802010010000000180200110000000024020001100000000c020000200000000c01030000))

private theorem key33554706_sum : mergeRows8 32 [poly173, poly174, poly175, poly3] = poly176 := by decide +kernel

private theorem key33554706_sign : coefficientCheck8 poly176 = true := by decide +kernel

private theorem key33554706 : checkKey 33554706 = true :=
  checkSlices key33554706_slice0 key33554706_slice1 key33554706_slice2 key33554706_slice3 key33554706_sum key33554706_sign

private def poly177 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1800031001000000060003020000000014000301100000000c00030101000000020003002000000010000300110000000c00022100000000120002200100000018000212000000000c0002111000000048000211010000001000021011000000180002100200000010000202100000001200020201000000020002012000000028000201110000000c0002010200000002000200210000000c0002001200000006000122000000000c000121010000000c0001200200000008000112100000001800011201000000080001111100000018000111020000000c00011012000000020001022000000010000102110000000c000101120000000200010022) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a010120010000002c010112000000001e010111100000008a01011101000000280101101100000030010110020000001c01010210000000240101020100000006010101200000004c0101011100000018010101020000000601010021000000180101001200000004010022000000000c010021010000000c0100200200000006010012100000000c010012010000000c010011110000000c010011020000000c0100101200000002010002200000000801000211000000020100012100000006010001120000000201000022000000040004100000000002000401000000000400040010000000060003200000000018000311000000000800031010) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c02010101000000040201002000000034020100110000000c020100020000000a02002100000000120200200100000008020012000000000e02001110000000240200110100000014020010110000000c0200100200000008020002100000000402000120000000180200011100000004020000210000000602000012000000040104000000000024010310000000002401030100000000180103001000000018010300010000001a010220000000006e010211000000001c010210100000006c0102100100000024010202000000003e010201100000006c010201010000000601020020000000380102001100000018010200020000001c01012100) ++ (wordPoly (nat_lit 32) (nat_lit 0x3100100210000000c10010012000000021000220000000002100012100000000c1000120100000003100011110000000c100011020000000810000211000000011000012100000006100001120000000c0302000000000014030110000000000c030101000000000c030100100000000c030100010000000403002000000000080300110000000004030010100000000c030010010000000803000110000000080300001100000012020300000000003e020210000000003c0202010000000022020200100000003602020001000000180201200000000050020111000000001a020110100000005a0201100100000012020102000000003402010110) ++ (wordPoly (nat_lit 32) (nat_lit 0x8110002100000001211000201000000011100012000000010110001110000000c110001020000000111000021000000061100001200000002100400000000000c100310000000000c1003010000000008100300100000000c100300010000002610021100000000031002101000000024100210010000000c1002020000000016100201100000002410020101000000011002002000000010100200110000000c100200020000000410012100000000141001120000000001100111100000003610011101000000071001101100000018100110020000000c10010210000000121001020100000003100101200000001c100101110000000c10010102) ++ (wordPoly (nat_lit 32) (nat_lit 0x2412010100000000141201001000000018120100010000000212002000000000101200110000000004120010100000000c1200100100000006120002000000000c120001100000000c1200010100000002120000200000000812000011000000121103000000000026110210000000003e110201000000001211020010000000361102000100000002110120000000004411011100000000011101101000000036110110010000001e110102000000002011010110000000541101010100000014110100110000001811010002000000021100210000000010110012000000000111001110000000241100110100000003110010110000000c11001002) ++ wordPoly (nat_lit 6) (nat_lit 0x61301000000000004130010000000000213000100000000041300001000000018120200000000001c12011000)))))))

private theorem key33554720_slice0 : cauchyMapAt8 33554720 c4Blocks d2c3Map = poly177 := (CompiledRows.c4Check 33554720).trans (by decide +kernel)

private def poly178 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4100101110000000b10010102000000070301100000000007030100100000001d020210000000001d02020010000000050201200000000017020111000000000502011010000000290201100100000017020101100000001b020100110000000f010310000000000f0103001000000005010220000000001d0102110000000003010210100000002f010210010000001d0102011000000002010200200000001f01020011000000070101210000000005010120010000000701011200000000050101111000000029010111010000001701011002000000070101021000000002010101200000001b0101011100000002010100210000000b01010012) ++ wordPoly (nat_lit 23) (nat_lit 0x712011000000000071201010000000007120100100000000511021000000000111102010000000005110200100000000b11011100000000021101101000000005110110010000000b110102000000000311010110000000171101010100000002110100200000000311010011000000071003010000000005100211000000000b10020200000000021002011000000017100201010000000710011200000000021001111000000005100111010000001110010201))

private theorem key33554720_slice1 : cauchyMapAt8 33554720 P5Blocks negD2c2Map = poly178 := (CompiledRows.P5Check 33554720).trans (by decide +kernel)

private def poly179 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x170102101000000017010210010000000b010202000000001b01020110000000170102010100000007010200200000000f010200110000000701012100000000170101200100000007010112000000000f0101111000000017010111010000001f01011011000000070101021000000007010101200000000f0101011100000007010100210000000300032000000000070003110000000007000310100000000700030110000000030003002000000003000221000000000b000220010000000700021200000000070002111000000017000211010000000f00021011000000070002021000000003000201200000000f000201110000000300020021) ++ (wordPoly (nat_lit 32) (nat_lit 0x171001110100000007100102100000000f100101110000000303020000000000070301100000000007030100100000000303002000000000070300101000000003030000200000000302030000000000130202100000000013020201000000000b020200100000000b020200010000000f02012000000000170201110000000017020110100000001702011001000000170201011000000007020100200000000f0201001100000003020021000000000b0200200100000007020011100000000f02001011000000030200012000000003020000210000000701031000000000070103010000000007010300100000000f010220000000002301021100) ++ wordPoly (nat_lit 28) (nat_lit 0x712020000000000071201100000000007120101000000000712010010000000071200110000000007120001100000000711030000000000131102100000000017110201000000000b1102001000000017110200010000001f1101110000000017110110010000000b11010200000000171101011000000017110101010000000f110100110000000711001200000000171100110100000007110002100000000f11000111000000071003100000000007100300100000001310021100000000171002100100000013100201100000000f100200110000000710011200)))

private theorem key33554720_slice2 : cauchyMapAt8 33554720 l5Blocks negL5Map = poly179 := (CompiledRows.l5Check 33554720).trans (by decide +kernel)

private theorem key33554720_slice3 : cauchyMapAt8 33554720 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554720).trans (by decide +kernel)

private def poly180 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1000031100000000180003100100000006000302000000000c000301100000000c000301010000000100030020000000100003001100000008000221000000000600022001000000100002120000000004000211100000003000021101000000180002100200000008000202100000001200020201000000010002012000000018000201110000000c0002010200000001000200210000000c0002001200000006000122000000000c000121010000000c0001200200000008000112100000001800011201000000080001111100000018000111020000000c00011012000000020001022000000010000102110000000c000101120000000200010022) ++ (wordPoly (nat_lit 32) (nat_lit 0x5401020101000000080102001100000018010200020000000c010121000000000c010120010000001c0101120000000008010111100000004801011101000000080101101100000018010110020000000c010102100000002401010201000000200101011100000018010101020000000c0101001200000004010022000000000c010021010000000c0100200200000006010012100000000c010012010000000c010011110000000c010011020000000c01001012000000020100022000000008010002110000000201000121000000060100011200000002010000220000000400041000000000020004010000000004000400100000000200032000) ++ (wordPoly (nat_lit 32) (nat_lit 0x280202010000000007020200100000002a020200010000000202012000000000200201110000000003020110100000001802011001000000120201020000000004020101100000003c02010101000000030201002000000008020100110000000c020100020000000602002100000000060200200100000008020012000000000602001110000000240200110100000004020010110000000c0200100200000008020002100000001802000111000000060200001200000004010400000000000c010310000000001c01030100000000180103000100000004010220000000002c01021100000000240102100100000018010202000000000401020110) ++ (wordPoly (nat_lit 32) (nat_lit 0xc100200020000000410012100000000041001120000000018100111010000000710011011000000181001100200000004100102100000000310010120000000101001011100000003100100210000000c10010012000000021000220000000002100012100000000c1000120100000003100011110000000c10001102000000081000021100000001100001210000000610000112000000080302000000000004030110000000000c0301010000000003030100100000000c03010001000000080300110000000003030010100000000c030010010000000803000110000000030300002000000008030000110000000e020300000000000c02021000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1102100000000014110201000000001e11020001000000021101200000000018110111000000001811011001000000061101020000000004110101100000002411010101000000021101002000000018110100020000000211002100000000081100120000000001110011100000000c1100110100000003110010110000000c11001002000000121100020100000001110001200000000c11000102000000011100002100000006110000120000000210040000000000041003100000000004100301000000000c100300010000000c1002110000000003100210100000000c1002100100000004100201100000000c100201010000000110020020) ++ wordPoly (nat_lit 19) (nat_lit 0x61301000000000004130010000000000213000100000000041300001000000010120200000000000c120110000000001412010100000000041201001000000018120100010000000212002000000000081200110000000004120010100000000c12001001000000061200020000000004120001100000000c12000101000000021200002000000008120000110000000a11030000))))))

private theorem key33554720_sum : mergeRows8 32 [poly177, poly178, poly179, poly3] = poly180 := by decide +kernel

private theorem key33554720_sign : coefficientCheck8 poly180 = true := by decide +kernel

private theorem key33554720 : checkKey 33554720 = true :=
  checkSlices key33554720_slice0 key33554720_slice1 key33554720_slice2 key33554720_slice3 key33554720_sum key33554720_sign

private def poly181 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc000301000000001c00030010000000120002200000000048000211000000003000021010000000300002100100000012000202000000005000020110000000180002010100000012000200200000002a000200110000000c000121000000000600012010000000180001200100000018000112000000003800011110000000300001110100000001000110200000003c00011011000000220001021000000016000101200000002a00010111000000030001003000000014000100210000000400002110000000060000201100000008000012100000000c000011110000000400001021000000040000022000000001000001300000000400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x18020010010000002c020001100000001402000020000000120200001100000018010300000000006c010210000000006c01020100000000700102001000000030010200010000002a010120000000008a010111000000006c0101101000000060010110010000002401010200000000a0010101100000003001010101000000280101002000000054010100110000000c01002100000000060100201000000018010020010000000c010012000000003201001110000000180100110100000002010010200000003001001011000000140100021000000016010001200000001801000111000000010100003000000010010000210000001800031000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc10030000000000241002100000000024100201000000001c100200100000001810020001000000361001110000000001100110100000003010011001000000121001020000000032100101100000001810010101000000071001002000000024100100110000000c1000120000000002100011100000001810001101000000011000102000000006100010110000000e10000210000000031000012000000012100001110000000c030100000000000c030010000000000c0300001000000036020200000000005a020110000000003c020101000000005e020100100000001802010001000000120200200000000024020011000000002a02001010) ++ wordPoly (nat_lit 16) (nat_lit 0x18120100000000000c120010000000000c120001000000000c12000010000000361102000000000036110110000000005411010100000000261101001000000030110100010000002411001100000000181100100100000012110002000000001e11000110000000181100010100000003110000200000001211000011))))

private theorem key33554721_slice0 : cauchyMapAt8 33554721 c4Blocks d2c3Map = poly181 := (CompiledRows.c4Check 33554721).trans (by decide +kernel)

private def poly182 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5110100100000000111001010000000171002010000000005100111000000000110011010000000111001020000000002100101100000001710010101000000290201100000000029020100100000000d020010100000002f010210000000002f010200100000000501012000000000290101110000000023010110100000002f010110010000003701010110000000230101001100000001010020100000000d0100111000000002010010200000000b010010110000000f00021010000000070002011000000001000120100000000f0001111000000002000110200000000b00011011000000050001021000000002000101200000000500010111) ++ wordPoly (nat_lit 2) (nat_lit 0x5110110000000001711010100))

private theorem key33554721_slice1 : cauchyMapAt8 33554721 P5Blocks negD2c2Map = poly182 := (CompiledRows.P5Check 33554721).trans (by decide +kernel)

private def poly183 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x171002001000000017100111000000000710011010000000171001011000000007100011100000000b02020000000000170201100000000017020100100000000b0200200000000017020010100000000b02000020000000170102100000000017010201000000001f01020010000000170101200000000017010111000000003f010110100000001f010101100000001f0101002000000007010020100000000701001110000000070100102000000007010001200000000b0002200000000017000211000000001f000210100000001700020110000000130002002000000007000120100000000f0001111000000007000110200000000700010120) ++ wordPoly (nat_lit 7) (nat_lit 0x1711020000000000171101100000000017110101000000001711010010000000171100110000000017110001100000001710021000))

private theorem key33554721_slice2 : cauchyMapAt8 33554721 l5Blocks negL5Map = poly183 := (CompiledRows.l5Check 33554721).trans (by decide +kernel)

private theorem key33554721_slice3 : cauchyMapAt8 33554721 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554721).trans (by decide +kernel)

private def poly184 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18000310000000000c000301000000001c0003001000000006000220000000003000021100000000300002100100000012000202000000003000020110000000180002010100000001000200200000002a000200110000000c0001210000000003000120100000001800012001000000180001120000000018000111100000003000011101000000070001102000000030000110110000001c0001021000000010000101200000002400010111000000030001003000000014000100210000000400002110000000060000201100000008000012100000000c000011110000000400001021000000040000022000000001000001300000000400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x40200101000000018020010010000002c0200011000000008020000200000001202000011000000180103000000000024010210000000005401020100000000200102001000000030010200010000000c01012000000000480101110000000008010110100000003001011001000000240101020000000048010101100000003001010101000000080101002000000030010100110000000c01002100000000030100201000000018010020010000000c010012000000001c0100111000000018010011010000000301001020000000240100101100000014010002100000000e01000120000000180100011100000001010000300000001001000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x1811000101000000031100002000000012110000110000000c100300000000000c100210000000000c100201000000000410020010000000181002000100000018100111000000000b1001101000000030100110010000001c10010110000000071001002000000024100100110000000c1000120000000005100011100000001810001101000000011000102000000006100010110000000e10000210000000031000012000000012100001110000000c030100000000000c030010000000000c030000100000002a0202000000000018020110000000003c020101000000001c02010010000000180201000100000006020020000000002402001100) ++ wordPoly (nat_lit 14) (nat_lit 0x18120100000000000c120010000000000c120001000000000c120000100000001e1102000000000018110110000000002411010100000000081101001000000030110100010000000c110011000000000111001010000000181100100100000012110002000000000611000110))))

private theorem key33554721_sum : mergeRows8 32 [poly181, poly182, poly183, poly3] = poly184 := by decide +kernel

private theorem key33554721_sign : coefficientCheck8 poly184 = true := by decide +kernel

private theorem key33554721 : checkKey 33554721 = true :=
  checkSlices key33554721_slice0 key33554721_slice1 key33554721_slice2 key33554721_slice3 key33554721_sum key33554721_sign

private def poly185 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc110000100000000c1002000000000018100110000000000c1001010000000018100100100000000c1000110000000006100010100000000c100001100000000c020100000000000c020010000000000c020000100000001801020000000000300101100000000018010101000000003c010100100000000c010020000000000c0100110000000024010010100000001201000110000000120100002000000018000210000000000c000201000000001e000200100000000c00012000000000180001110000000030000110100000001e00010110000000180001002000000006000020100000000c0000111000000008000010200000000600000120) ++ wordPoly (nat_lit 3) (nat_lit 0x18110100000000000c110010000000000c11000100))

private theorem key33554722_slice0 : cauchyMapAt8 33554722 c4Blocks d2c3Map = poly185 := (CompiledRows.c4Check 33554722).trans (by decide +kernel)

private def poly186 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xb10010100000000170101100000000017010100100000000b010010100000000b000110100000000500010110)

private theorem key33554722_slice1 : cauchyMapAt8 33554722 P5Blocks negD2c2Map = poly186 := (CompiledRows.P5Check 33554722).trans (by decide +kernel)

private theorem key33554722_slice2 : cauchyMapAt8 33554722 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33554722).trans (by decide +kernel)

private theorem key33554722_slice3 : cauchyMapAt8 33554722 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554722).trans (by decide +kernel)

private def poly187 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc110001000000000c110000100000000c10020000000000181001100000000018100100100000000c1000110000000006100010100000000c100001100000000c020100000000000c020010000000000c0200001000000018010200000000001801011000000000180101010000000024010100100000000c010020000000000c0100110000000018010010100000001201000110000000120100002000000018000210000000000c000201000000001e000200100000000c00012000000000180001110000000024000110100000001800010110000000180001002000000006000020100000000c0000111000000008000010200000000600000120) ++ wordPoly (nat_lit 2) (nat_lit 0x18110100000000000c11001000))

private theorem key33554722_sum : mergeRows8 32 [poly185, poly186, poly3, poly3] = poly187 := by decide +kernel

private theorem key33554722_sign : coefficientCheck8 poly187 = true := by decide +kernel

private theorem key33554722 : checkKey 33554722 = true :=
  checkSlices key33554722_slice0 key33554722_slice1 key33554722_slice2 key33554722_slice3 key33554722_sum key33554722_sign

private def poly188 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x40100210000000004010020100000000c0100200100000006010011100000000601001101000000020100102000000010010010110000000201000120000000040100011100000004010000210000000600031000000000020003010000000006000300100000000c000220000000000c00021100000000100002101000000012000210010000000800020110000000060002010100000004000200200000000c000200110000000200013000000000060001210000000004000120100000000c0001200100000008000111100000000c0001110100000002000110200000001000011011000000020001012000000008000101110000000400010021) ++ (wordPoly (nat_lit 32) (nat_lit 0x210001110000000061000110100000004100001110000000203010000000000020300100000000002030000100000000c020200000000001a02011000000000060201010000000010020100100000000c02010001000000080200200000000004020011000000000a020010100000000c02001001000000040200011000000002020000200000000802000011000000060103000000000024010210000000000c01020100000000160102001000000012010200010000001a01012000000000160101110000000020010110100000002a010110010000000e010101100000000c0101010100000006010100200000001c010100110000000201003000) ++ wordPoly (nat_lit 31) (nat_lit 0x6120100000000000412001000000000021200010000000004120000100000000c1102000000000016110110000000000a110101000000000e110100100000000c110100010000000411002000000000081100110000000006110010100000000611001001000000041100011000000006110001010000000211000020000000041100001100000002100300000000000c1002100000000004100201000000000810020010000000061002000100000006100120000000000a1001110000000008100110100000000c1001100100000006100101100000000610010101000000021001002000000008100100110000000210002100)))

private theorem key33554736_slice0 : cauchyMapAt8 33554736 c4Blocks d2c3Map = poly188 := (CompiledRows.c4Check 33554736).trans (by decide +kernel)

private def poly189 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x31101100000000003110101000000000311010010000000031002010000000003100111000000000510010101000000070201100000000007020100100000000b010210000000000b01020010000000070101200000000003010111000000000701011010000000110101100100000003010101100000000b01010011)

private theorem key33554736_slice1 : cauchyMapAt8 33554736 P5Blocks negD2c2Map = poly189 := (CompiledRows.P5Check 33554736).trans (by decide +kernel)

private def poly190 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x311020000000000031101100000000003110101000000000311010010000000031100110000000003110001100000000310021000000000031002001000000003100111000000000310010110000000030202000000000007020110000000000702010010000000030200200000000007020010100000000302000020000000070102100000000003010201000000000701020010000000070101200000000003010111000000000f010110100000000301010110000000070101002000000003000220000000000300021100000000070002101000000003000201100000000300020020)

private theorem key33554736_slice2 : cauchyMapAt8 33554736 l5Blocks negL5Map = poly190 := (CompiledRows.l5Check 33554736).trans (by decide +kernel)

private theorem key33554736_slice3 : cauchyMapAt8 33554736 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554736).trans (by decide +kernel)

private def poly191 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x201003000000000040100210000000004010020100000000c0100200100000006010011100000000601001101000000020100102000000010010010110000000201000120000000040100011100000004010000210000000600031000000000020003010000000006000300100000000800022000000000080002110000000008000210100000001200021001000000040002011000000006000201010000000c000200110000000200013000000000060001210000000004000120100000000c0001200100000008000111100000000c0001110100000002000110200000001000011011000000020001012000000008000101110000000400010021) ++ (wordPoly (nat_lit 32) (nat_lit 0x810010011000000021000210000000002100011100000000610001101000000041000011100000002030100000000000203001000000000020300001000000008020200000000000a0201100000000006020101000000000c020100010000000402002000000000040200110000000002020010100000000c02001001000000040200011000000001020000200000000802000011000000060103000000000010010210000000000801020100000000020102001000000012010200010000000a010120000000000e010111000000000801011010000000180101100100000006010101100000000c0101010100000001010100200000001001010011) ++ wordPoly (nat_lit 26) (nat_lit 0x61201000000000004120010000000000212000100000000041200001000000008110200000000000e11011000000000021101010000000006110100100000000c11010001000000041100200000000004110011000000000611001010000000061100100100000006110001010000000211000020000000041100001100000002100300000000000810021000000000041002001000000006100200010000000610012000000000021001110000000008100110100000000c1001100100000002100101100000000210010020)))

private theorem key33554736_sum : mergeRows8 32 [poly188, poly189, poly190, poly3] = poly191 := by decide +kernel

private theorem key33554736_sign : coefficientCheck8 poly191 = true := by decide +kernel

private theorem key33554736 : checkKey 33554736 = true :=
  checkSlices key33554736_slice0 key33554736_slice1 key33554736_slice2 key33554736_slice3 key33554736_sum key33554736_sign

private def poly192 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x61100001000000006100200000000000c1001100000000006100101000000000c100100100000000610001100000000021000101000000006100001100000000c020100000000000c020010000000000c0200001000000012010200000000002a010110000000000c010101000000002e010100100000000c0100200000000006010011000000001e0100101000000008010001100000000e010000200000001200021000000000060002010000000014000200100000000c000120000000000c0001110000000022000110100000000e0001011000000010000100200000000400002010000000040000111000000004000010200000000200000120) ++ wordPoly (nat_lit 3) (nat_lit 0xc1101000000000006110010000000000611000100))

private theorem key33554737_slice0 : cauchyMapAt8 33554737 c4Blocks d2c3Map = poly192 := (CompiledRows.c4Check 33554737).trans (by decide +kernel)

private def poly193 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x51001010000000011010110000000001101010010000000050100101000000005000110100000000100010110)

private theorem key33554737_slice1 : cauchyMapAt8 33554737 P5Blocks negD2c2Map = poly193 := (CompiledRows.P5Check 33554737).trans (by decide +kernel)

private theorem key33554737_slice2 : cauchyMapAt8 33554737 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33554737).trans (by decide +kernel)

private theorem key33554737_slice3 : cauchyMapAt8 33554737 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554737).trans (by decide +kernel)

private def poly194 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x611000100000000061100001000000006100200000000000c100110000000000c100100100000000610001100000000021000101000000006100001100000000c020100000000000c020010000000000c02000010000000120102000000000018010110000000000c010101000000001c010100100000000c010020000000000601001100000000180100101000000008010001100000000e010000200000001200021000000000060002010000000014000200100000000c000120000000000c000111000000001c000110100000000c0001011000000010000100200000000400002010000000040000111000000004000010200000000200000120) ++ wordPoly (nat_lit 2) (nat_lit 0xc110100000000000611001000))

private theorem key33554737_sum : mergeRows8 32 [poly192, poly193, poly3, poly3] = poly194 := by decide +kernel

private theorem key33554737_sign : coefficientCheck8 poly194 = true := by decide +kernel

private theorem key33554737 : checkKey 33554737 = true :=
  checkSlices key33554737_slice0 key33554737_slice1 key33554737_slice2 key33554737_slice3 key33554737_sum key33554737_sign

private def poly195 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x261002030000000072100202010000003c100201020000000a100104000000003c100103010000003c1001020200000006100004010000000c100003020000000c02030100000000240202020000000024020201010000000c02010300000000240201020100000006010401000000002401030200000000240103010100000024010203000000006c010202010000002401020102000000060101040000000024010103010000002401010202000000060004020000000006000401010000000c0003030000000024000302010000000c0003010200000006000204000000002400020301000000240002020200000006000104010000000c00010302) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a200201010000000c200200020000000e200103000000002a20010201000000182001010200000002200004000000000c200003010000000c2000020200000006120300000000003012020100000000121202000100000030120102000000003612010101000000061200030000000012120002010000000411040000000000301103010000000018110300010000006411020200000000901102010100000018110200020000003011010300000000901101020100000048110101020000000411000400000000181100030100000018110002020000000a10040100000000061004000100000026100302000000003c100301010000000c10030002) ++ wordPoly (nat_lit 18) (nat_lit 0x622020000000000102201010000000006220100010000000622000200000000062200010100000006210300000000001a2102010000000012210200010000001a210102000000002a210101010000000c21010002000000062100030000000012210002010000000c2100010200000002200400000000000e200301000000000c200300010000001820020200)))

private theorem key33554944_slice0 : cauchyMapAt8 33554944 c4Blocks d2c3Map = poly195 := (CompiledRows.c4Check 33554944).trans (by decide +kernel)

private def poly196 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x322010100000000052102010000000005210102000000000521010101000000012003010000000003200202000000000520020101000000012001030000000005200102010000000b120201000000000b1201020000000011120101010000000f1103010000000023110202000000002f110201010000000f110103000000002f110102010000001711010102000000031004010000000011100302000000001710030101000000111002030000000035100202010000001710020102000000031001040000000017100103010000001710010202)

private theorem key33554944_slice1 : cauchyMapAt8 33554944 P5Blocks negD2c2Map = poly196 := (CompiledRows.P5Check 33554944).trans (by decide +kernel)

private def poly197 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb200103000000002320010201000000172001010200000001200004000000000b200003010000000b200002020000000b120201000000000b120102000000000f1103010000000027110202000000002f110201010000000f110103000000002f1101020100000003100401000000000f1003020000000017100301010000000f100203000000002f1002020100000017100201020000000310010400000000171001030100000017100102020000000b020202000000000b010302000000000b010203000000002301020201000000010004020000000003000303000000000b0003020100000001000204000000000b000203010000000b00020202) ++ wordPoly (nat_lit 16) (nat_lit 0x1220200000000000322010100000000012200020000000003210300000000000f210201000000000b210200010000000f21010200000000172101010100000003210003000000000b2100020100000001200400000000000b200301000000000b20030001000000132002020000000023200201010000000b20020002))

private theorem key33554944_slice2 : cauchyMapAt8 33554944 l5Blocks negL5Map = poly197 := (CompiledRows.l5Check 33554944).trans (by decide +kernel)

private theorem key33554944_slice3 : cauchyMapAt8 33554944 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554944).trans (by decide +kernel)

private def poly198 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4100203000000000c100202010000000c1002010200000002100104000000000c100103010000000c1001020200000006100004010000000c100003020000000c02030100000000180202020000000024020201010000000c02010300000000240201020100000006010401000000001801030200000000240103010100000018010203000000004801020201000000240102010200000006010104000000002401010301000000240101020200000004000402000000000600040101000000080003030000000018000302010000000c0003010200000004000204000000001800020301000000180002020200000006000104010000000c00010302) ++ (wordPoly (nat_lit 32) (nat_lit 0x421020100000000062102000100000004210102000000000c210101010000000c21010002000000022100030000000006210002010000000c2100010200000006120300000000001812020100000000121202000100000018120102000000002412010101000000061200030000000012120002010000000411040000000000101103010000000018110300010000001811020200000000301102010100000018110200020000001011010300000000301101020100000030110101020000000411000400000000181100030100000018110002020000000210040100000000061004000100000004100302000000000c100301010000000c10030002) ++ wordPoly (nat_lit 6) (nat_lit 0x42202000000000008220101000000000622010001000000042200020000000006220001010000000221030000)))

private theorem key33554944_sum : mergeRows8 32 [poly195, poly196, poly197, poly3] = poly198 := by decide +kernel

private theorem key33554944_sign : coefficientCheck8 poly198 = true := by decide +kernel

private theorem key33554944 : checkKey 33554944 = true :=
  checkSlices key33554944_slice0 key33554944_slice1 key33554944_slice2 key33554944_slice3 key33554944_sum key33554944_sign

private def poly199 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc02020010000000240201020000000024020101100000000c0200021000000024010301000000000c010300100000006c0102020000000048010201100000004801020101000000120102001100000024010103000000004801010210000000480101020100000036010101110000000c0100031000000012010002110000000600040100000000020004001000000024000302000000001800030110000000180003010100000006000300110000002400020300000000320002021000000048000202010000003000020111000000060001040000000018000103100000001800010301000000300001021100000002000004100000000600000311) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1201001000000012120002000000000c1200011000000018110300000000009011020100000000181102001000000030110200010000009011010200000000381101011000000090110101010000001811010011000000181100030000000018110002100000003011000201000000181100011100000006100400000000003c100301000000000a10030010000000181003000100000072100202000000002e10020110000000781002010100000018100200110000003c100103000000002e1001021000000078100102010000003c1001011100000006100004000000000a10000310000000181000030100000018100002110000002402020100) ++ wordPoly (nat_lit 21) (nat_lit 0x622010000000000062200010000000012210200000000002a210101000000001821010001000000122100020000000018210001010000000c200300000000002a20020100000000022002001000000018200200010000002a200102000000000620010110000000302001010100000006200100110000000c2000030000000002200002100000001820000201000000062000011100000012120200000000003612010100)))

private theorem key33554945_slice0 : cauchyMapAt8 33554945 c4Blocks d2c3Map = poly199 := (CompiledRows.c4Check 33554945).trans (by decide +kernel)

private def poly200 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x52101010000000005200201000000000520010200000000012001011000000011120101000000002f110201000000002f1101020000000007110101100000002f110101010000001710030100000000351002020000000007100201100000002f10020101000000171001030000000007100102100000002f100102010000000b100101110000000b02010110000000170102011000000017010102100000001101010111000000070003011000000011000202100000000b0002011100000007000103100000000b00010211)

private theorem key33554945_slice1 : cauchyMapAt8 33554945 P5Blocks negD2c2Map = poly200 := (CompiledRows.P5Check 33554945).trans (by decide +kernel)

private def poly201 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x23200102000000002f200101010000000b2000030000000017200002010000002f110201000000000f110200100000002f110102000000001f110101100000000f11000210000000171003010000000007100300100000002f100202000000001b100201100000002f100201010000000b1002001100000017100103000000001b100102100000002f10010201000000171001011100000007100003100000000b100002110000002301020200000000170102011000000017010102100000000b0003020000000007000301100000000b00020300000000130002021000000017000202010000000b0002011100000007000103100000000b00010211) ++ wordPoly (nat_lit 6) (nat_lit 0xb2102000000000017210101000000000b210002000000000b2003000000000023200201000000001720020001))

private theorem key33554945_slice2 : cauchyMapAt8 33554945 l5Blocks negL5Map = poly201 := (CompiledRows.l5Check 33554945).trans (by decide +kernel)

private theorem key33554945_slice3 : cauchyMapAt8 33554945 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554945).trans (by decide +kernel)

private def poly202 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc02020010000000240201020000000018020101100000000c0200021000000024010301000000000c01030010000000480102020000000018010201100000004801020101000000120102001100000024010103000000001801010210000000480101020100000024010101110000000c01000310000000120100021100000006000401000000000200040010000000180003020000000008000301100000001800030101000000060003001100000018000203000000000c0002021000000030000202010000001800020111000000060001040000000008000103100000001800010301000000180001021100000002000004100000000600000311) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1201001000000012120002000000000c1200011000000018110300000000003011020100000000081102001000000030110200010000003011010200000000101101011000000060110101010000001811010011000000181100030000000008110002100000003011000201000000181100011100000006100400000000000c10030100000000021003001000000018100300010000000c100202000000000a1002011000000018100201010000000c100200110000000c100103000000000a10010210000000181001020100000018100101110000000610000400000000021000031000000018100003010000000c100002110000002402020100) ++ wordPoly (nat_lit 14) (nat_lit 0x622010000000000062200010000000006210200000000000c210101000000001821010001000000062100020000000018210001010000000220020010000000042001011000000006200100110000000220000210000000062000011100000012120200000000002412010100)))

private theorem key33554945_sum : mergeRows8 32 [poly199, poly200, poly201, poly3] = poly202 := by decide +kernel

private theorem key33554945_sign : coefficientCheck8 poly202 = true := by decide +kernel

private theorem key33554945 : checkKey 33554945 = true :=
  checkSlices key33554945_slice0 key33554945_slice1 key33554945_slice2 key33554945_slice3 key33554945_sum key33554945_sign

private def poly203 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x620000110000000181102000000000048110101000000001811010010000000181100020000000018110001100000000c100300000000003c1002010000000018100200100000003c100102000000003c1001011000000004100100200000000c100003000000001810000210000000041000012000000024010201000000001201020010000000240101020000000036010101100000000601010020000000120100021000000006010001200000000c0003010000000006000300100000002400020200000000300002011000000006000200200000000c000103000000003000010210000000100001012000000006000003100000000600000220) ++ wordPoly (nat_lit 6) (nat_lit 0xc210100000000000c210001000000000c20020000000000182001010000000006200100100000000c20000200))

private theorem key33554946_slice0 : cauchyMapAt8 33554946 c4Blocks d2c3Map = poly203 := (CompiledRows.c4Check 33554946).trans (by decide +kernel)

private def poly204 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1711010100000000171002010000000017100102000000000b1001011000000011010101100000000b000201100000000b000102100000000300010120)

private theorem key33554946_slice1 : cauchyMapAt8 33554946 P5Blocks negD2c2Map = poly204 := (CompiledRows.P5Check 33554946).trans (by decide +kernel)

private def poly205 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb2002000000000017200101000000000b2000020000000017100201000000000b10020010000000171001020000000017100101100000000b100002100000000b000202000000000b0002011000000001000200200000000b0001021000000003000101200000000100000220)

private theorem key33554946_slice2 : cauchyMapAt8 33554946 l5Blocks negL5Map = poly205 := (CompiledRows.l5Check 33554946).trans (by decide +kernel)

private theorem key33554946_slice3 : cauchyMapAt8 33554946 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554946).trans (by decide +kernel)

private def poly206 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x620000110000000181102000000000030110101000000001811010010000000181100020000000018110001100000000c100300000000000c100201000000000c100200100000000c10010200000000181001011000000004100100200000000c100003000000000c10000210000000041000012000000024010201000000001201020010000000240101020000000024010101100000000601010020000000120100021000000006010001200000000c0003010000000006000300100000001800020200000000180002011000000004000200200000000c000103000000001800010210000000080001012000000006000003100000000400000220) ++ wordPoly (nat_lit 3) (nat_lit 0xc210100000000000c210001000000000620010010))

private theorem key33554946_sum : mergeRows8 32 [poly203, poly204, poly205, poly3] = poly206 := by decide +kernel

private theorem key33554946_sign : coefficientCheck8 poly206 = true := by decide +kernel

private theorem key33554946 : checkKey 33554946 = true :=
  checkSlices key33554946_slice0 key33554946_slice1 key33554946_slice2 key33554946_slice3 key33554946_sum key33554946_sign

private def poly207 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2010013000000000c010012010000000c0100110200000002010003100000000801000211000000060100011200000002000410000000000400040100000000020004001000000012000311000000000c0003100100000012000302000000000e0003011000000018000301010000000800030011000000180002120000000036000211010000000c000210020000000c000203000000000e0002021000000036000202010000001c000201110000001800020102000000060002001200000006000113000000001800011201000000180001110200000004000103100000000c000103010000000c000102110000000c000102020000000c00010112) ++ (wordPoly (nat_lit 32) (nat_lit 0x12020200010000001e0201110000000012020110010000001202010200000000120201011000000024020101010000000c020100110000000602001200000000120200110100000006020002100000000c0200011100000002010400000000000c01031000000000240103010000000008010300100000000c010300010000003e0102110000000024010210010000003c0102020000000024010201100000006c0102010100000014010200110000000c01020002000000240101120000000054010111010000000c010110020000000c0101030000000018010102100000003c01010201000000300101011100000018010101020000000601010012) ++ (wordPoly (nat_lit 32) (nat_lit 0xc10031000000000241003010000000008100300100000001810030001000000261002110000000024100210010000003e1002020000000012100201100000006c10020101000000101002001100000018100200020000001c100112000000003610011101000000181001100200000014100103000000000a100102100000005a10010201000000141001011100000030100101020000000c1001001200000004100013000000000c100012010000000c1000110200000002100003100000000c1000030100000004100002110000000c10000202000000061000011200000006020300000000000c0202100000000024020201000000000602020010) ++ (wordPoly (nat_lit 32) (nat_lit 0x14120110000000002c120101000000000c12010010000000181201000100000010120011000000000c1200100100000008120002000000000c120001100000000c120001010000000812000011000000181103000000000026110210000000006e11020100000000161102001000000048110200010000004411011100000000361101100100000050110102000000002a110101100000008a110101010000001c110100110000001811010002000000101100120000000024110011010000000c1100100200000008110003000000000a11000210000000241100020100000014110001110000000c1100010200000006110000120000000410040000) ++ wordPoly (nat_lit 30) (nat_lit 0x6220100000000000222001000000000042200010000000002220000100000000c2102000000000004210110000000001c2101010000000004210100100000000c2101000100000002210011000000000a2100020000000002210001100000000c2100010100000006200300000000001a20020100000000012002001000000012200200010000000220011100000000182001020000000005200101100000002a2001010100000003200100110000000c20010002000000022000120000000004200003000000000120000210000000122000020100000003200001110000000c200001020000001812020000)))))

private theorem key33554960_slice0 : cauchyMapAt8 33554960 c4Blocks d2c3Map = poly207 := (CompiledRows.c4Check 33554960).trans (by decide +kernel)

private def poly208 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x291101010100000003110100110000000f1003010000000005100211000000001d1002020000000002100201100000002f1002010100000007100112000000000510011101000000071001030000000002100102100000002910010201000000041001011100000017100101020000000b020210000000000b020200100000000b0201110000000011020110010000000b020101100000000b02010011000000070103100000000007010300100000001101021100000000170102100100000011010201100000000f01020011000000070101120000000017010111010000000b0101100200000007010102100000000f010101110000000501010012) ++ wordPoly (nat_lit 15) (nat_lit 0x721010100000000052002010000000005200102000000000220010110000000052001010100000007120110000000000712010100000000071201001000000005110210000000001d1102010000000005110200100000000b11011100000000051101100100000017110102000000000511010110))

private theorem key33554960_slice1 : cauchyMapAt8 33554960 P5Blocks negD2c2Map = poly208 := (CompiledRows.P5Check 33554960).trans (by decide +kernel)

private def poly209 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17100210010000001310020200000000131002011000000017100201010000000f10020011000000071001120000000017100111010000000710010300000000071001021000000017100102010000000f100101110000000b020201000000000b020111000000000b020101100000000701030100000000170102110000000013010202000000000f0102011000000017010201010000000701011200000000170101110100000007010102100000000f0101011100000007000311000000000300030200000000070003011000000007000212000000001700021101000000030002030000000007000202100000000b000202010000000f00020111) ++ (wordPoly (nat_lit 32) (nat_lit 0x3200300000000000f200201000000000b200200010000000f20010200000000172001010100000003200003000000000b200002010000000712020000000000071201100000000007120101000000000712010010000000071200110000000007120001100000000711030000000000131102100000000023110201000000000b1102001000000017110200010000001f1101110000000017110110010000001711010200000000171101011000000017110101010000000f110100110000000711001200000000171100110100000007110002100000000f110001110000000710031000000000071003010000000007100300100000001310021100) ++ wordPoly (nat_lit 3) (nat_lit 0x32102000000000007210101000000000321000200)))

private theorem key33554960_slice2 : cauchyMapAt8 33554960 l5Blocks negL5Map = poly209 := (CompiledRows.l5Check 33554960).trans (by decide +kernel)

private theorem key33554960_slice3 : cauchyMapAt8 33554960 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554960).trans (by decide +kernel)

private def poly210 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2010013000000000c010012010000000c010011020000000201000310000000080100021100000006010001120000000200041000000000040004010000000002000400100000000a000311000000000c000310010000000e0003020000000006000301100000001800030101000000080003001100000010000212000000001e000211010000000c00021002000000080002030000000006000202100000002a000202010000000c000201110000001800020102000000060002001200000006000113000000001800011201000000180001110200000004000103100000000c000103010000000c000102110000000c000102020000000c00010112) ++ (wordPoly (nat_lit 32) (nat_lit 0xc100002020000000610000112000000060203000000000018020201000000000502020010000000120202000100000006020111000000001202010200000000050201011000000024020101010000000602001200000000120200110100000006020002100000000c02000111000000020104000000000004010310000000001c010301000000000c0103000100000014010211000000000c0102100100000028010202000000000201020110000000540102010100000004010200110000000c01020002000000140101120000000024010111010000000c0101030000000008010102100000003c0101020100000010010101110000001801010102) ++ (wordPoly (nat_lit 32) (nat_lit 0xc110011010000000c1100100200000008110003000000000211000210000000241100020100000004110001110000000c110001020000000611000012000000041004000000000004100310000000000c1003010000000018100300010000000c100211000000000c100210010000000c10020200000000241002010100000018100200020000000c1001120000000018100111010000001810011002000000041001030000000004100102100000001810010201000000081001011100000018100101020000000c1001001200000004100013000000000c100012010000000c1000110200000002100003100000000c100003010000000410000211) ++ (wordPoly (nat_lit 32) (nat_lit 0xc2001010100000003200100110000000c2001000200000002200012000000000120000210000000062000020100000003200001110000000c20000102000000101202000000000004120110000000001c120101000000000312010010000000181201000100000008120011000000000c12001001000000081200020000000004120001100000000c12000101000000081200001100000010110300000000000c110210000000002c11020100000000041102001000000030110200010000001811011100000000181101100100000020110102000000000c110101100000004811010101000000081101001100000018110100020000000811001200) ++ wordPoly (nat_lit 20) (nat_lit 0x622010000000000022200100000000004220001000000000222000010000000082102000000000004210110000000000c2101010000000004210100100000000c210100010000000221001100000000062100020000000002210001100000000c210001010000000220030000000000042002010000000001200200100000000620020001000000022001110000000002200102000000000320010110)))))

private theorem key33554960_sum : mergeRows8 32 [poly207, poly208, poly209, poly3] = poly210 := by decide +kernel

private theorem key33554960_sign : coefficientCheck8 poly210 = true := by decide +kernel

private theorem key33554960 : checkKey 33554960 = true :=
  checkSlices key33554960_slice0 key33554960_slice1 key33554960_slice2 key33554960_slice3 key33554960_sum key33554960_sign

private def poly211 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6010010110000001c010002100000000c01000120000000180100011100000004010000210000000c000310000000001800030100000000140003001000000036000211000000001000021010000000180002100100000036000202000000005400020110000000300002010100000008000200200000001e0002001100000018000112000000001e00011110000000300001110100000012000110110000000c00010300000000360001021000000018000102010000000a000101200000003c00010111000000080001002100000008000012100000000c000011110000000400000310000000020000022000000006000002110000000400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x610001110000000181000110100000006100010110000000c100003000000001610000210000000181000020100000003100001200000001e100001110000001202020000000000120201100000000024020101000000001e0201001000000012020011000000000602001010000000180200011000000006020000200000000c0103000000000024010210000000006c010201000000003c01020010000000180102000100000054010111000000001c0101101000000018010110010000003c010102000000008401010110000000300101010100000012010100200000001e010100110000000c0100120000000014010011100000001801001101) ++ (wordPoly (nat_lit 32) (nat_lit 0x320000110000000182000010100000018120100000000000c120010000000000c120001000000000c12000010000000481102000000000036110110000000008a110101000000003a11010010000000301101000100000024110011000000000411001010000000181100100100000024110002000000002e1100011000000018110001010000001211000011000000181003000000000024100210000000006c10020100000000281002001000000030100200010000003610011100000000061001101000000030100110010000005a1001020000000046100101100000006010010101000000031001002000000030100100110000000c10001200) ++ wordPoly (nat_lit 7) (nat_lit 0xc210100000000000c2100010000000012200200000000002a20010100000000032001001000000018200100010000001220000200))))

private theorem key33554961_slice0 : cauchyMapAt8 33554961 c4Blocks d2c3Map = poly211 := (CompiledRows.c4Check 33554961).trans (by decide +kernel)

private def poly212 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x52001010000000005110110000000002911010100000000051101001000000001110010100000002f1002010000000005100111000000000110011010000000291001020000000001100101100000002f100101010000001102011000000000110201001000000005020010100000001701021000000000170102001000000017010111000000000f0101101000000017010110010000002b01010110000000010101002000000011010100110000000701001110000000050100101100000007000210100000000f00020110000000090001111000000005000110110000000d0001021000000002000101200000000b00010111)

private theorem key33554961_slice1 : cauchyMapAt8 33554961 P5Blocks negD2c2Map = poly212 := (CompiledRows.P5Check 33554961).trans (by decide +kernel)

private def poly213 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb20000200000000171102000000000017110110000000001711010100000000171101001000000017110011000000001711000110000000171002100000000017100201000000001f1002001000000017100111000000000710011010000000171001020000000027100101100000000710001110000000071000021000000017010201000000000701020010000000170101110000000007010110100000001f01010110000000070101002000000007010011100000000701000120000000170002110000000007000210100000000b000202000000001f0002011000000007000200200000000f0001111000000007000102100000000700010120) ++ wordPoly (nat_lit 2) (nat_lit 0xb200200000000001720010100))

private theorem key33554961_slice2 : cauchyMapAt8 33554961 l5Blocks negL5Map = poly213 := (CompiledRows.l5Check 33554961).trans (by decide +kernel)

private theorem key33554961_slice3 : cauchyMapAt8 33554961 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554961).trans (by decide +kernel)

private def poly214 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc01001200000000040100111000000018010011010000001c010002100000000401000120000000180100011100000004010000210000000c00031000000000180003010000000014000300100000001e0002110000000018000210010000002a00020200000000240002011000000030000201010000001e000200110000001800011200000000040001111000000030000111010000000c000110110000000c000103000000002000010210000000180001020100000004000101200000003000010111000000080001002100000008000012100000000c000011110000000400000310000000020000022000000006000002110000000400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x18100102000000001c100101100000003010010101000000031001002000000030100100110000000c100012000000000110001110000000181000110100000006100010110000000c100003000000000e10000210000000181000020100000003100001200000001e10000111000000120202000000000024020101000000000c020100100000001202001100000000180200011000000006020000200000000c010300000000000c0102100000000054010201000000001c010200100000001801020001000000240101110000000004010110100000003c010102000000003801010110000000300101010100000008010100200000000c01010011) ++ (wordPoly (nat_lit 32) (nat_lit 0xc2100010000000006200200000000000c200101000000000320010010000000182001000100000006200002000000000320000110000000182000010100000018120100000000000c120010000000000c120001000000000c120000100000003011020000000000181101100000000048110101000000001c1101001000000030110100010000000c1100110000000002110010100000001811001001000000241100020000000016110001100000001811000101000000121100001100000018100300000000000c10021000000000241002010000000008100200100000003010020001000000181001110000000003100110100000003010011001) ++ wordPoly (nat_lit 1) (nat_lit 0xc21010000))))

private theorem key33554961_sum : mergeRows8 32 [poly211, poly212, poly213, poly3] = poly214 := by decide +kernel

private theorem key33554961_sign : coefficientCheck8 poly214 = true := by decide +kernel

private theorem key33554961 : checkKey 33554961 = true :=
  checkSlices key33554961_slice0 key33554961_slice1 key33554961_slice2 key33554961_slice3 key33554961_sum key33554961_sign

private def poly215 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18110100000000000c110010000000000c110001000000000c1100001000000018100200000000001810011000000000301001010000000024100100100000000c1000110000000006100010100000000c1000020000000018100001100000000c010200000000000c01011000000000180101010000000018010100100000000c010011000000000601001010000000120100011000000006010000200000000c0002100000000018000201000000001800020010000000180001110000000012000110100000000c0001020000000030000101100000000e000100200000000c00001110000000020000102000000006000002100000000800000120) ++ wordPoly (nat_lit 2) (nat_lit 0xc200100000000000c20000100))

private theorem key33554962_slice0 : cauchyMapAt8 33554962 c4Blocks d2c3Map = poly215 := (CompiledRows.c4Check 33554962).trans (by decide +kernel)

private def poly216 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x17100101000000000b010110000000000b01010010000000050100101000000005000110100000000b00010110)

private theorem key33554962_slice1 : cauchyMapAt8 33554962 P5Blocks negD2c2Map = poly216 := (CompiledRows.P5Check 33554962).trans (by decide +kernel)

private theorem key33554962_slice2 : cauchyMapAt8 33554962 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33554962).trans (by decide +kernel)

private theorem key33554962_slice3 : cauchyMapAt8 33554962 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554962).trans (by decide +kernel)

private def poly217 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0xc200100000000000c2000010000000018110100000000000c110010000000000c110001000000000c1100001000000018100200000000001810011000000000181001010000000024100100100000000c1000110000000006100010100000000c1000020000000018100001100000000c0102000000000018010101000000000c010100100000000c01001100000000120100011000000006010000200000000c000210000000001800020100000000180002001000000018000111000000000c000110100000000c0001020000000024000101100000000e000100200000000c00001110000000020000102000000006000002100000000800000120)

private theorem key33554962_sum : mergeRows8 32 [poly215, poly216, poly3, poly3] = poly217 := by decide +kernel

private theorem key33554962_sign : coefficientCheck8 poly217 = true := by decide +kernel

private theorem key33554962 : checkKey 33554962 = true :=
  checkSlices key33554962_slice0 key33554962_slice1 key33554962_slice2 key33554962_slice3 key33554962_sum key33554962_sign

private def poly218 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x601002001000000020100120000000006010011100000000c0100110100000008010010110000000201000210000000020100012000000008010001110000000201000021000000060003100000000006000301000000000600030010000000060002200000000018000211000000000800021010000000120002100100000006000202000000001000020110000000120002010100000002000200200000000c0002001100000006000121000000000600012001000000060001120000000008000111100000001800011101000000080001101100000004000102100000000600010201000000020001012000000010000101110000000200010021) ++ (wordPoly (nat_lit 32) (nat_lit 0x41000120000000002100011100000000c1000110100000002100002100000000610000201000000081000011100000006020200000000000a020110000000000602010100000000060201001000000006020100010000000202002000000000040200110000000002020010100000000602001001000000040200011000000004020000110000000601030000000000180102100000000018010201000000000e0102001000000012010200010000000a0101200000000020010111000000000c010110100000001e01011001000000060101020000000014010101100000001801010101000000020101002000000014010100110000000401002100) ++ (wordPoly (nat_lit 32) (nat_lit 0x41200100000000002120001000000000412000010000000181102000000000020110110000000002011010100000000141101001000000018110100010000000411002000000000101100110000000006110010100000000c1100100100000004110002000000000a110001100000000c11000101000000021100002000000008110000110000000610030000000000181002100000000018100201000000001010020010000000121002000100000006100120000000002010011100000000081001101000000018100110010000000a1001020000000014100101100000001e10010101000000021001002000000010100100110000000210002100) ++ wordPoly (nat_lit 14) (nat_lit 0x621010000000000022100100000000004210001000000000221000010000000062002000000000006200110000000000a200101000000000420010010000000062001000100000004200011000000000220000200000000022000011000000006200001010000000612010000))))

private theorem key33554976_slice0 : cauchyMapAt8 33554976 c4Blocks d2c3Map = poly218 := (CompiledRows.c4Check 33554976).trans (by decide +kernel)

private def poly219 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x3200101000000000711011000000000071101010000000007110100100000000b10020100000000071001110000000003100102000000001110010101000000030201100000000003020100100000000b010210000000000b01020010000000030101200000000007010111000000000301011010000000110101100100000007010101100000000b01010011)

private theorem key33554976_slice1 : cauchyMapAt8 33554976 P5Blocks negD2c2Map = poly219 := (CompiledRows.P5Check 33554976).trans (by decide +kernel)

private def poly220 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7110200000000000711011000000000071101010000000007110100100000000711001100000000071100011000000007100210000000000310020100000000071002001000000007100111000000000310010200000000071001011000000001020200000000000302011000000000030201001000000001020020000000000302001010000000010200002000000003010210000000000701020100000000030102001000000003010120000000000701011100000000070101101000000007010101100000000301010020000000010002200000000007000211000000000300021010000000010002020000000007000201100000000100020020) ++ wordPoly (nat_lit 3) (nat_lit 0x12002000000000003200101000000000120000200))

private theorem key33554976_slice2 : cauchyMapAt8 33554976 l5Blocks negL5Map = poly220 := (CompiledRows.l5Check 33554976).trans (by decide +kernel)

private theorem key33554976_slice3 : cauchyMapAt8 33554976 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554976).trans (by decide +kernel)

private def poly221 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4010021000000000601002001000000020100120000000006010011100000000c010011010000000801001011000000020100021000000002010001200000000801000111000000020100002100000006000310000000000600030100000000060003001000000004000220000000001000021100000000040002101000000012000210010000000400020200000000080002011000000012000201010000000c0002001100000006000121000000000600012001000000060001120000000008000111100000001800011101000000080001101100000004000102100000000600010201000000020001012000000010000101110000000200010021) ++ (wordPoly (nat_lit 32) (nat_lit 0x10100100110000000210002100000000041000120000000002100011100000000c100011010000000210000210000000061000020100000008100001110000000402020000000000020201100000000006020101000000000102010010000000060201000100000004020011000000000102001010000000060200100100000004020001100000000102000020000000040200001100000006010300000000000801021000000000100102010000000001010200100000001201020001000000020101200000000010010111000000000c0101100100000006010102000000000401010110000000180101010100000001010100200000000801010011) ++ (wordPoly (nat_lit 32) (nat_lit 0x6200001010000000612010000000000041200100000000002120001000000000412000010000000101102000000000010110110000000001011010100000000041101001000000018110100010000000411002000000000081100110000000006110010100000000c11001001000000041100020000000002110001100000000c110001010000000211000020000000081100001100000006100300000000001010021000000000081002010000000008100200100000001210020001000000061001200000000010100111000000000810011010000000181001100100000002100102000000000c100101100000000c100101010000000210010020) ++ wordPoly (nat_lit 11) (nat_lit 0x6210100000000000221001000000000042100010000000002210000100000000420020000000000062001100000000002200101000000000420010010000000062001000100000004200011000000000220000110))))

private theorem key33554976_sum : mergeRows8 32 [poly218, poly219, poly220, poly3] = poly221 := by decide +kernel

private theorem key33554976_sign : coefficientCheck8 poly221 = true := by decide +kernel

private theorem key33554976 : checkKey 33554976 = true :=
  checkSlices key33554976_slice0 key33554976_slice1 key33554976_slice2 key33554976_slice3 key33554976_sum key33554976_sign

private def poly222 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1e100101000000001c100100100000000c1000110000000004100010100000000610000200000000101000011000000006020100000000000602001000000000060200001000000012010200000000001e010110000000001801010100000000260101001000000006010020000000000c01001100000000120100101000000010010001100000000a01000020000000120002100000000012000201000000001800020010000000060001200000000018000111000000001a00011010000000060001020000000022000101100000000e0001002000000002000020100000000800001110000000020000102000000002000002100000000400000120) ++ wordPoly (nat_lit 8) (nat_lit 0x620010000000000062000010000000018110100000000000c110010000000000c110001000000000c1100001000000012100200000000001810011000))

private theorem key33554977_slice0 : cauchyMapAt8 33554977 c4Blocks d2c3Map = poly222 := (CompiledRows.c4Check 33554977).trans (by decide +kernel)

private def poly223 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x111001010000000011010110000000001101010010000000050100101000000005000110100000000500010110)

private theorem key33554977_slice1 : cauchyMapAt8 33554977 P5Blocks negD2c2Map = poly223 := (CompiledRows.P5Check 33554977).trans (by decide +kernel)

private theorem key33554977_slice2 : cauchyMapAt8 33554977 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33554977).trans (by decide +kernel)

private theorem key33554977_slice3 : cauchyMapAt8 33554977 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33554977).trans (by decide +kernel)

private def poly224 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc100101000000001c100100100000000c1000110000000004100010100000000610000200000000101000011000000006020100000000000602001000000000060200001000000012010200000000000c010110000000001801010100000000140101001000000006010020000000000c010011000000000c0100101000000010010001100000000a0100002000000012000210000000001200020100000000180002001000000006000120000000001800011100000000140001101000000006000102000000001c000101100000000e0001002000000002000020100000000800001110000000020000102000000002000002100000000400000120) ++ wordPoly (nat_lit 8) (nat_lit 0x620010000000000062000010000000018110100000000000c110010000000000c110001000000000c1100001000000012100200000000001810011000))

private theorem key33554977_sum : mergeRows8 32 [poly222, poly223, poly3, poly3] = poly224 := by decide +kernel

private theorem key33554977_sign : coefficientCheck8 poly224 = true := by decide +kernel

private theorem key33554977 : checkKey 33554977 = true :=
  checkSlices key33554977_slice0 key33554977_slice1 key33554977_slice2 key33554977_slice3 key33554977_sum key33554977_sign

private def poly225 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x301102010000000012110200010000003011010200000000361101010100000006110003000000001211000201000000021004000000000018100301000000000c10030001000000321002020000000048100201010000000c1002000200000018100103000000004810010201000000241001010200000002100004000000000c100003010000000c100002020000000801030100000000180102020000000018010201010000000801010300000000180101020100000002000401000000000c000302000000000c000301010000000c0002030000000024000202010000000c0002010200000002000104000000000c000103010000000c00010202) ++ wordPoly (nat_lit 17) (nat_lit 0x23101000000000002310001000000000c2102000000000020210101000000000c210100010000000c210002000000000c2100010100000006200300000000001a2002010000000012200200010000001a200102000000002a200101010000000c20010002000000062000030000000012200002010000000c200001020000000611030000))

private theorem key33555200_slice0 : cauchyMapAt8 33555200 c4Blocks d2c3Map = poly225 := (CompiledRows.c4Check 33555200).trans (by decide +kernel)

private def poly226 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x7210101000000000520020100000000052001020000000005200101010000000b110201000000000b110102000000001111010101000000071003010000000011100202000000001710020101000000071001030000000017100102010000000b10010102)

private theorem key33555200_slice1 : cauchyMapAt8 33555200 P5Blocks negD2c2Map = poly226 := (CompiledRows.P5Check 33555200).trans (by decide +kernel)

private def poly227 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x3210200000000000721010100000000032100020000000003200300000000000f200201000000000b200200010000000f20010200000000172001010100000003200003000000000b200002010000000b110201000000000b11010200000000071003010000000013100202000000001710020101000000071001030000000017100102010000000701020200000000030003020000000003000203000000000b00020201)

private theorem key33555200_slice2 : cauchyMapAt8 33555200 l5Blocks negL5Map = poly227 := (CompiledRows.l5Check 33555200).trans (by decide +kernel)

private theorem key33555200_slice3 : cauchyMapAt8 33555200 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33555200).trans (by decide +kernel)

private def poly228 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x181102010000000012110200010000001811010200000000241101010100000006110003000000001211000201000000021004000000000008100301000000000c100300010000000c1002020000000018100201010000000c1002000200000008100103000000001810010201000000181001010200000002100004000000000c100003010000000c1000020200000008010301000000001001020200000000180102010100000008010103000000001801010201000000020004010000000008000302000000000c00030101000000080002030000000018000202010000000c0002010200000002000104000000000c000103010000000c00010202) ++ wordPoly (nat_lit 17) (nat_lit 0x2310100000000000231000100000000082102000000000010210101000000000c2101000100000008210002000000000c2100010100000002200300000000000420020100000000062002000100000004200102000000000c200101010000000c20010002000000022000030000000006200002010000000c200001020000000611030000))

private theorem key33555200_sum : mergeRows8 32 [poly225, poly226, poly227, poly3] = poly228 := by decide +kernel

private theorem key33555200_sign : coefficientCheck8 poly228 = true := by decide +kernel

private theorem key33555200 : checkKey 33555200 = true :=
  checkSlices key33555200_slice0 key33555200_slice1 key33555200_slice2 key33555200_slice3 key33555200_sum key33555200_sign

private def poly229 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc1101001000000012110002000000000c110001100000000c1003000000000048100201000000000c10020010000000181002000100000048100102000000001c1001011000000048100101010000000c100100110000000c100003000000000c1000021000000018100002010000000c10000111000000180102010000000008010200100000001801010200000000180101011000000008010002100000000c00030100000000040003001000000024000202000000001800020110000000180002010100000006000200110000000c0001030000000018000102100000001800010201000000120001011100000004000003100000000600000211) ++ wordPoly (nat_lit 9) (nat_lit 0xc210100000000000c2100010000000012200200000000002a2001010000000018200100010000001220000200000000182000010100000012110200000000003611010100))

private theorem key33555201_slice0 : cauchyMapAt8 33555201 c4Blocks d2c3Map = poly229 := (CompiledRows.c4Check 33555201).trans (by decide +kernel)

private def poly230 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x520010100000000111101010000000017100201000000001710010200000000031001011000000017100101010000000701010110000000070002011000000007000102100000000500010111)

private theorem key33555201_slice1 : cauchyMapAt8 33555201 P5Blocks negD2c2Map = poly230 := (CompiledRows.P5Check 33555201).trans (by decide +kernel)

private def poly231 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xb2002000000000017200101000000000b200002000000001710020100000000071002001000000017100102000000000f1001011000000007100002100000000b0002020000000007000201100000000700010210)

private theorem key33555201_slice2 : cauchyMapAt8 33555201 l5Blocks negL5Map = poly231 := (CompiledRows.l5Check 33555201).trans (by decide +kernel)

private theorem key33555201_slice3 : cauchyMapAt8 33555201 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33555201).trans (by decide +kernel)

private def poly232 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc1101001000000012110002000000000c110001100000000c100300000000001810020100000000041002001000000018100200010000001810010200000000081001011000000030100101010000000c100100110000000c10000300000000041000021000000018100002010000000c10000111000000180102010000000008010200100000001801010200000000100101011000000008010002100000000c00030100000000040003001000000018000202000000000800020110000000180002010100000006000200110000000c00010300000000080001021000000018000102010000000c0001011100000004000003100000000600000211) ++ wordPoly (nat_lit 9) (nat_lit 0xc210100000000000c2100010000000006200200000000000c2001010000000018200100010000000620000200000000182000010100000012110200000000002411010100))

private theorem key33555201_sum : mergeRows8 32 [poly229, poly230, poly231, poly3] = poly232 := by decide +kernel

private theorem key33555201_sign : coefficientCheck8 poly232 = true := by decide +kernel

private theorem key33555201 : checkKey 33555201 = true :=
  checkSlices key33555201_slice0 key33555201_slice1 key33555201_slice2 key33555201_slice3 key33555201_sum key33555201_sign

private def poly233 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xc200100000000000c200001000000000c1002000000000024100101000000000c100100100000000c100002000000000c100001100000000c0002010000000006000200100000000c000102000000001200010110000000020001002000000006000002100000000200000120)

private theorem key33555202_slice0 : cauchyMapAt8 33555202 c4Blocks d2c3Map = poly233 := (CompiledRows.c4Check 33555202).trans (by decide +kernel)

private def poly234 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb100101000000000500010110)

private theorem key33555202_slice1 : cauchyMapAt8 33555202 P5Blocks negD2c2Map = poly234 := (CompiledRows.P5Check 33555202).trans (by decide +kernel)

private theorem key33555202_slice2 : cauchyMapAt8 33555202 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33555202).trans (by decide +kernel)

private theorem key33555202_slice3 : cauchyMapAt8 33555202 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33555202).trans (by decide +kernel)

private def poly235 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xc200100000000000c200001000000000c1002000000000018100101000000000c100100100000000c100002000000000c100001100000000c0002010000000006000200100000000c000102000000000c00010110000000020001002000000006000002100000000200000120)

private theorem key33555202_sum : mergeRows8 32 [poly233, poly234, poly3, poly3] = poly235 := by decide +kernel

private theorem key33555202_sign : coefficientCheck8 poly235 = true := by decide +kernel

private theorem key33555202 : checkKey 33555202 = true :=
  checkSlices key33555202_slice0 key33555202_slice1 key33555202_slice2 key33555202_slice3 key33555202_sum key33555202_sign

private def poly236 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc100002010000000410000111000000020103000000000004010210000000000c01020100000000020102001000000006010200010000000a010111000000000601011001000000060101020000000006010101100000000c01010101000000040101001100000002010012000000000601001101000000020100021000000004010001110000000200031000000000060003010000000002000300100000000c0002110000000006000210010000000c0002020000000008000201100000001200020101000000040002001100000006000112000000000c00011101000000020001030000000004000102100000000c000102010000000800010111) ++ (wordPoly (nat_lit 32) (nat_lit 0x4200100100000000c200100010000000420001100000000082000020000000002200001100000000c200001010000000c110200000000000a11011000000000161101010000000006110100100000000c1101000100000008110011000000000611001001000000041100020000000006110001100000000611000101000000041100001100000006100300000000000c1002100000000024100201000000000810020010000000121002000100000016100111000000000c100110010000001a100102000000000e100101100000002a1001010100000008100100110000000410001200000000061000110100000002100003000000000210000210) ++ wordPoly (nat_lit 9) (nat_lit 0x230010000000000023000010000000006210100000000000221001000000000042100010000000002210000100000000c2002000000000006200110000000001a20010100)))

private theorem key33555216_slice0 : cauchyMapAt8 33555216 c4Blocks d2c3Map = poly236 := (CompiledRows.c4Check 33555216).trans (by decide +kernel)

private def poly237 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x7200101000000000311011000000000031101010000000003110100100000000b10020100000000031001110000000007100102000000001110010101000000030102100000000003010200100000000301011100000000050101100100000003010101100000000301010011)

private theorem key33555216_slice1 : cauchyMapAt8 33555216 P5Blocks negD2c2Map = poly237 := (CompiledRows.P5Check 33555216).trans (by decide +kernel)

private def poly238 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x32002000000000007200101000000000320000200000000031102000000000003110110000000000311010100000000031101001000000003110011000000000311000110000000031002100000000007100201000000000310020010000000031001110000000007100102000000000310010110000000030102010000000003010111000000000301010110000000030002110000000003000202000000000300020110)

private theorem key33555216_slice2 : cauchyMapAt8 33555216 l5Blocks negL5Map = poly238 := (CompiledRows.l5Check 33555216).trans (by decide +kernel)

private theorem key33555216_slice3 : cauchyMapAt8 33555216 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33555216).trans (by decide +kernel)

private def poly239 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x610001101000000021000030000000002100002100000000c10000201000000041000011100000002010300000000000801020100000000010102001000000006010200010000000201011100000000060101020000000001010101100000000c01010101000000020100120000000006010011010000000201000210000000040100011100000002000310000000000600030100000000020003001000000008000211000000000600021001000000080002020000000004000201100000001200020101000000040002001100000006000112000000000c00011101000000020001030000000004000102100000000c000102010000000800010111) ++ (wordPoly (nat_lit 32) (nat_lit 0x82002000000000006200110000000000a2001010000000004200100100000000c200100010000000420001100000000042000020000000002200001100000000c20000101000000081102000000000002110110000000000e1101010000000001110100100000000c11010001000000041100110000000006110010010000000411000200000000021100011000000006110001010000000411000011000000061003000000000008100210000000001010020100000000041002001000000012100200010000000e100111000000000c100110010000000a100102000000000a10010110000000181001010100000008100100110000000410001200) ++ wordPoly (nat_lit 6) (nat_lit 0x23001000000000002300001000000000621010000000000022100100000000004210001000000000221000010)))

private theorem key33555216_sum : mergeRows8 32 [poly236, poly237, poly238, poly3] = poly239 := by decide +kernel

private theorem key33555216_sign : coefficientCheck8 poly239 = true := by decide +kernel

private theorem key33555216 : checkKey 33555216 = true :=
  checkSlices key33555216_slice0 key33555216_slice1 key33555216_slice2 key33555216_slice3 key33555216_sum key33555216_sign

private def poly240 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc200001000000000c1101000000000006110010000000000611000100000000061100001000000012100200000000000c100110000000002a100101000000001410010010000000061000110000000002100010100000000c100002000000000e10000110000000060102000000000006010110000000000c010101000000000a010100100000000601001100000000020100101000000008010001100000000201000020000000060002100000000012000201000000000c000200100000000c0001110000000006000110100000000c000102000000001a000101100000000400010020000000040000111000000004000002100000000200000120) ++ wordPoly (nat_lit 1) (nat_lit 0xc20010000))

private theorem key33555217_slice0 : cauchyMapAt8 33555217 c4Blocks d2c3Map = poly240 := (CompiledRows.c4Check 33555217).trans (by decide +kernel)

private def poly241 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x111001010000000005010110000000000501010010000000010100101000000001000110100000000500010110)

private theorem key33555217_slice1 : cauchyMapAt8 33555217 P5Blocks negD2c2Map = poly241 := (CompiledRows.P5Check 33555217).trans (by decide +kernel)

private theorem key33555217_slice2 : cauchyMapAt8 33555217 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33555217).trans (by decide +kernel)

private theorem key33555217_slice3 : cauchyMapAt8 33555217 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33555217).trans (by decide +kernel)

private def poly242 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0xc200100000000000c200001000000000c1101000000000006110010000000000611000100000000061100001000000012100200000000000c1001100000000018100101000000001410010010000000061000110000000002100010100000000c100002000000000e1000011000000006010200000000000c010101000000000401010010000000060100110000000008010001100000000201000020000000060002100000000012000201000000000c000200100000000c0001110000000004000110100000000c0001020000000014000101100000000400010020000000040000111000000004000002100000000200000120)

private theorem key33555217_sum : mergeRows8 32 [poly240, poly241, poly3, poly3] = poly242 := by decide +kernel

private theorem key33555217_sign : coefficientCheck8 poly242 = true := by decide +kernel

private theorem key33555217 : checkKey 33555217 = true :=
  checkSlices key33555217_slice0 key33555217_slice1 key33555217_slice2 key33555217_slice3 key33555217_sum key33555217_sign

private def poly243 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x230010000000000023000010000000006200200000000001020010100000000062001000100000006200002000000000620000101000000021003000000000010100201000000000610020001000000101001020000000012100101010000000210000300000000061000020100000002000301000000000600020200000000060002010100000002000103000000000600010201)

private theorem key33555456_slice0 : cauchyMapAt8 33555456 c4Blocks d2c3Map = poly243 := (CompiledRows.c4Check 33555456).trans (by decide +kernel)

private def poly244 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x320010100000000031002010000000003100102000000000510010101)

private theorem key33555456_slice1 : cauchyMapAt8 33555456 P5Blocks negD2c2Map = poly244 := (CompiledRows.P5Check 33555456).trans (by decide +kernel)

private def poly245 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x12002000000000003200101000000000120000200000000031002010000000003100102000000000100020200)

private theorem key33555456_slice2 : cauchyMapAt8 33555456 l5Blocks negL5Map = poly245 := (CompiledRows.l5Check 33555456).trans (by decide +kernel)

private theorem key33555456_slice3 : cauchyMapAt8 33555456 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33555456).trans (by decide +kernel)

private def poly246 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x23001000000000002300001000000000420020000000000082001010000000006200100010000000420000200000000062000010100000002100300000000000810020100000000061002000100000008100102000000000c100101010000000210000300000000061000020100000002000301000000000400020200000000060002010100000002000103000000000600010201)

private theorem key33555456_sum : mergeRows8 32 [poly243, poly244, poly245, poly3] = poly246 := by decide +kernel

private theorem key33555456_sign : coefficientCheck8 poly246 = true := by decide +kernel

private theorem key33555456 : checkKey 33555456 = true :=
  checkSlices key33555456_slice0 key33555456_slice1 key33555456_slice2 key33555456_slice3 key33555456_sum key33555456_sign

private theorem batch85 : Checked [33555457] := checkedRun (by decide +kernel)

private def poly247 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24020203000000006c0202020100000024020201020000000c020104000000004802010301000000480201020200000006020004010000000c02000302000000100113020000000012011301010000001801120300000000480112020100000024011201020000000a011104000000003c011103010000003c0111020200000006011004010000000c01100302000000080103030000000018010302010000000601020400000000240102030100000024010202020000000c0101040100000018010103020000000200130300000000060013020100000002001204000000000c001203010000000c0012020200000006001104010000000c00110302) ++ (wordPoly (nat_lit 32) (nat_lit 0x604000201000000020313000000000018031201000000000c0312000100000026031102000000003c031101010000000c03110002000000080310030000000018031002010000000c0310010200000008030301000000002403020200000000240302010100000018030103000000004803010201000000180301010200000002030004000000000c030003010000000c0300020200000010021301000000000602130001000000320212020000000048021201010000000c02120002000000260211030000000072021102010000003c0211010200000004021004000000001802100301000000180210020200000018020302000000001802030101) ++ wordPoly (nat_lit 9) (nat_lit 0x2041200000000000a0411010000000006041100010000000404100200000000060410010100000006040201000000000c040102000000000c040101010000000204000300)))

private theorem key33558528_slice0 : cauchyMapAt8 33558528 c4Blocks d2c3Map = poly247 := (CompiledRows.c4Check 33558528).trans (by decide +kernel)

private def poly248 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x30411010000000003041002000000000504100101000000070312010000000011031102000000001703110101000000070310030000000017031002010000000b0310010200000003021301000000001102120200000000170212010100000011021103000000003502110201000000170211010200000003021004000000001702100301000000170210020200000003011302000000000501130101000000070112030000000017011202010000000b0112010200000003011104000000001701110301000000170111020200000005011004010000000b01100302)

private theorem key33558528_slice1 : cauchyMapAt8 33558528 P5Blocks negD2c2Map = poly248 := (CompiledRows.P5Check 33558528).trans (by decide +kernel)

private def poly249 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x304110100000000030401020000000007031201000000000f0311020000000017031101010000000b03020200000000070301030000000017030102010000000302130100000000130212020000000017021201010000000f021103000000002f02110201000000170211010200000007020302000000000b020203000000002302020201000000030201040000000017020103010000001702010202000000030113020000000007011203000000001701120201000000030111040000000017011103010000001701110202)

private theorem key33558528_slice2 : cauchyMapAt8 33558528 l5Blocks negL5Map = poly249 := (CompiledRows.l5Check 33558528).trans (by decide +kernel)

private theorem key33558528_slice3 : cauchyMapAt8 33558528 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558528).trans (by decide +kernel)

private def poly250 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1002030200000000180203010100000018020203000000004802020201000000240202010200000008020104000000003002010301000000300201020200000006020004010000000c0200030200000008011302000000000c0113010100000008011203000000001801120201000000180112010200000002011104000000000c011103010000000c01110202000000080103030000000018010302010000000601020400000000240102030100000024010202020000000c0101040100000018010103020000000200130300000000060013020100000002001204000000000c001203010000000c0012020200000006001104010000000c00110302) ++ wordPoly (nat_lit 31) (nat_lit 0x20412000000000002041101000000000604110001000000060402010000000008040102000000000c0401010100000002040003000000000604000201000000020313000000000008031201000000000c0312000100000004031102000000000c031101010000000c0311000200000008030301000000001803020200000000240302010100000010030103000000003003010201000000180301010200000002030004000000000c030003010000000c03000202000000080213010000000006021300010000000c0212020000000018021201010000000c0212000200000004021103000000000c021102010000000c02110102))

private theorem key33558528_sum : mergeRows8 32 [poly247, poly248, poly249, poly3] = poly250 := by decide +kernel

private theorem key33558528_sign : coefficientCheck8 poly250 = true := by decide +kernel

private theorem key33558528 : checkKey 33558528 = true :=
  checkSlices key33558528_slice0 key33558528_slice1 key33558528_slice2 key33558528_slice3 key33558528_sum key33558528_sign

private def poly251 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1001100310000000180110030100000024011002110000001801030200000000180103011000000024010203000000004801020210000000480102020100000036010201110000000c0101040000000030010103100000003001010301000000600101021100000006010004100000001201000311000000060013020000000006001301100000000c0012030000000010001202100000001800120201000000120012011100000006001104000000000c0011031000000018001103010000001e001102110000000200100410000000060010031100000008000302100000000c00020310000000120002021100000004000104100000000c00010311) ++ (wordPoly (nat_lit 32) (nat_lit 0x3a0211011000000078021101010000001e0211001100000018021003000000001e0210021000000030021002010000002402100111000000180203010000000008020300100000006c02020200000000480202011000000048020201010000001202020011000000480201030000000064020102100000009002010201000000600201011100000006020004000000001802000310000000180200030100000030020002110000001201130100000000060113001000000048011202000000002801120110000000480112010100000012011200110000003c011103000000003a0111021000000078011102010000004e011101110000000601100400) ++ wordPoly (nat_lit 30) (nat_lit 0x604110000000000060410010000000002041000100000000c040101000000000404010010000000060400020000000006040001100000000c031200000000003c031101000000000c031100100000001803110001000000180310020000000010031001100000001803100101000000060310001100000024030201000000000c030200100000004803010200000000300301011000000030030101010000000c030100110000000c0300030000000018030002100000001803000201000000120300011100000006021300000000004802120100000000100212001000000018021200010000007202110200)))

private theorem key33558529_slice0 : cauchyMapAt8 33558529 c4Blocks d2c3Map = poly251 := (CompiledRows.c4Check 33558529).trans (by decide +kernel)

private def poly252 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2302010210000000170201011100000007020003100000000b02000211000000050113010000000001011300100000001701120200000000130112011000000017011201010000000501120011000000170111030000000021011102100000002f01110201000000230111011100000005011004000000000b0110031000000017011003010000001d011002110000000701030110000000170102021000000011010201110000000f0101031000000017010102110000000101000410000000050100031100000001001301100000000700120210000000050012011100000007001103100000000b0011021100000001001004100000000500100311) ++ wordPoly (nat_lit 23) (nat_lit 0x504100100000000010410001000000001040001100000001703110100000000070311001000000017031002000000000b03100110000000170310010100000005031000110000000f030101100000000703000210000000050300011100000017021201000000000702120010000000350211020000000021021101100000002f021101010000000b02110011000000170210030000000015021002100000002f021002010000001d021001110000001702020110))

private theorem key33558529_slice1 : cauchyMapAt8 33558529 P5Blocks negD2c2Map = poly252 := (CompiledRows.P5Check 33558529).trans (by decide +kernel)

private def poly253 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf030101100000000703000210000000170212010000000007021200100000002f021102000000001f021101100000002f021101010000000b021100110000000f021002100000000b0210011100000023020202000000001702020110000000170201030000000027020102100000002f02010201000000170201011100000007020003100000000b020002110000001701120200000000170112011000000017011103000000001f011102100000002f01110201000000230111011100000007011003100000000b0110021100000017010202100000000f010103100000001701010211000000070012021000000007001103100000000b00110211) ++ wordPoly (nat_lit 4) (nat_lit 0x1703110100000000070311001000000007031001100000001703010200))

private theorem key33558529_slice2 : cauchyMapAt8 33558529 l5Blocks negL5Map = poly253 := (CompiledRows.l5Check 33558529).trans (by decide +kernel)

private def poly254 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x60210011100000004011201100000000601110111)

private theorem key33558529_slice3 : cauchyMapAt8 33558529 P6m6N6Blocks W0Map = poly254 := (CompiledRows.P6m6N6Check 33558529).trans (by decide +kernel)

private def poly255 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc01110300000000070111021000000018011102010000000c01110111000000030110031000000005011002110000001801030200000000100103011000000024010203000000001801020210000000480102020100000024010201110000000c0101040000000010010103100000003001010301000000300101021100000004010004100000000c01000311000000060013020000000004001301100000000c0012030000000018001202010000000c00120111000000060011040000000003001103100000001800110301000000060011021100000008000302100000000c00020310000000120002021100000004000104100000000c00010311) ++ (wordPoly (nat_lit 32) (nat_lit 0xc030100110000000c03000300000000080300021000000018030002010000000c030001110000000602130000000000180212010000000018021200010000000c021102000000000702110110000000180211010100000006021100110000000702100210000000180203010000000008020300100000004802020200000000180202011000000048020201010000001202020011000000300201030000000018020102100000006002010201000000300201011100000006020004000000000802000310000000180200030100000018020002110000000c011301000000000401130010000000180112020000000030011201010000000c01120011) ++ wordPoly (nat_lit 15) (nat_lit 0x6041100000000000c040101000000000404010010000000060400020000000004040001100000000c031200000000000c0311010000000003031100100000001803110001000000030310011000000024030201000000000c03020010000000300301020000000010030101100000003003010101)))

private theorem key33558529_sum : mergeRows8 32 [poly251, poly252, poly253, poly254] = poly255 := by decide +kernel

private theorem key33558529_sign : coefficientCheck8 poly255 = true := by decide +kernel

private theorem key33558529 : checkKey 33558529 = true :=
  checkSlices key33558529_slice0 key33558529_slice1 key33558529_slice2 key33558529_slice3 key33558529_sum key33558529_sign

private def poly256 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc0200030000000030020002100000001002000120000000240112010000000012011200100000003c011102000000004e011101100000000a011100200000000c0110030000000024011002100000000c01100120000000240102020000000036010201100000000601020020000000180101030000000060010102100000002001010120000000120100031000000010010002200000000c00120200000000120012011000000002001200200000000c001103000000001e001102100000000a0011012000000006001003100000000400100220000000120002021000000006000201200000000c000103100000000c000102200000000200000320) ++ wordPoly (nat_lit 19) (nat_lit 0xc031100000000000c03100100000000060310001000000018030101000000000c030100100000000c03000200000000120300011000000002030000200000000c021200000000003c021101000000001e0211001000000018021002000000002402100110000000040210002000000024020201000000001202020010000000480201020000000060020101100000000c02010020))

private theorem key33558530_slice0 : cauchyMapAt8 33558530 c4Blocks d2c3Map = poly256 := (CompiledRows.c4Check 33558530).trans (by decide +kernel)

private def poly257 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0xb031001000000000503100010000000050300011000000017021101000000000b0211001000000017021002000000001d02100110000000030210002000000017020101100000000b0200021000000003020001200000000b0112010000000005011200100000001701110200000000230111011000000003011100200000000b011003000000001d0110021000000009011001200000001101020110000000170101021000000007010101200000000501000310000000030100022000000005001201100000000b00110210000000030011012000000005001003100000000300100220)

private theorem key33558530_slice1 : cauchyMapAt8 33558530 P5Blocks negD2c2Map = poly257 := (CompiledRows.P5Check 33558530).trans (by decide +kernel)

private def poly258 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x17021101000000000b021100100000000b021001100000001702010200000000170201011000000003020100200000000b0200021000000003020001200000001701110200000000230111011000000003011100200000000b0110021000000003011001200000001701010210000000070101012000000003010002200000000b0011021000000003001101200000000300010220)

private theorem key33558530_slice2 : cauchyMapAt8 33558530 l5Blocks negL5Map = poly258 := (CompiledRows.l5Check 33558530).trans (by decide +kernel)

private theorem key33558530_slice3 : cauchyMapAt8 33558530 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558530).trans (by decide +kernel)

private def poly259 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3002010200000000300201011000000008020100200000000c020003000000001802000210000000080200012000000018011201000000000c011200100000000c0111020000000006011101100000000201110020000000050110021000000001011001200000002401020200000000240102011000000006010200200000001801010300000000300101021000000010010101200000000c0100031000000008010002200000000c001202000000000c0012011000000002001200200000000c0011030000000006001102100000000200110120000000120002021000000006000201200000000c0001031000000008000102200000000200000320) ++ wordPoly (nat_lit 12) (nat_lit 0xc0311000000000018030101000000000c030100100000000c030002000000000c0300011000000002030000200000000c021200000000000c021101000000000602110010000000050210011000000024020201000000001202020010))

private theorem key33558530_sum : mergeRows8 32 [poly256, poly257, poly258, poly3] = poly259 := by decide +kernel

private theorem key33558530_sign : coefficientCheck8 poly259 = true := by decide +kernel

private theorem key33558530 : checkKey 33558530 = true :=
  checkSlices key33558530_slice0 key33558530_slice1 key33558530_slice2 key33558530_slice3 key33558530_sum key33558530_sign

private def poly260 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8001203000000000800120210000000240012020100000010001201110000001800120102000000060012001200000008001113000000001e001112010000001800111102000000040011031000000018001103010000000c0011021100000024001102020000000c0011011200000006001013010000000c001012020000000400100311000000060010021200000008000312000000001800031101000000080003021000000010000301110000000600021300000000240002120100000024000211020000000600020310000000180002021100000012000201120000000c00011301000000180001120200000008000103110000000c00010212) ++ (wordPoly (nat_lit 32) (nat_lit 0x300103010100000010010300110000004801021200000000b4010211010000002401021002000000180102030000000030010202100000006c0102020100000060010201110000004801020102000000120102001200000020010113000000009001011201000000780101110200000014010103100000003001010301000000480101021100000048010102020000003c01010112000000120100130100000024010012020000000c01000311000000120100021200000008001311000000000600131001000000060013020000000006001301100000000c0013010100000004001300110000000c001212000000001e001211010000000c00121002) ++ (wordPoly (nat_lit 32) (nat_lit 0xa011310000000002001130100000000060113001000000012011300010000002e011211000000002a0112100100000048011202000000001c011201100000009001120101000000140112001100000024011200020000002e011112000000006001111101000000240111100200000028011103000000001201110210000000b4011102010000002401110111000000780111010200000012011100120000000a011013000000002a011012010000002401101102000000060110031000000018011003010000001401100211000000240110020200000012011001120000002801031100000000180103100100000018010302000000001801030110) ++ (wordPoly (nat_lit 32) (nat_lit 0x48021002010000001c0210011100000030021001020000000c021000120000001002031000000000300203010000000008020300100000001802030001000000720202110000000048020210010000006c020202000000003c02020110000000d802020101000000240202001100000024020200020000006402011200000000e402011101000000300201100200000030020103000000003402010210000000d802010201000000680201011100000090020101020000001802010012000000100200130000000048020012010000003c020011020000000a020003100000001802000301000000240200021100000024020002020000001e02000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x30030110010000004803010200000000280301011000000090030101010000001803010011000000180301000200000018030012000000003c030011010000000c0300100200000008030003000000001003000210000000240300020100000020030001110000001803000102000000060300001200000010021300000000001a0212100000000064021201000000000e0212001000000048021200010000003c021111000000003c0211100100000072021102000000001a02110110000000e40211010100000018021100110000003c021100020000001a021012000000003c02101101000000180210100200000010021003000000000e02100210) ++ (wordPoly (nat_lit 32) (nat_lit 0x8041001000000000204100010000000060410000100000006040200000000000804011000000000180401010000000004040100100000000c040100010000000a040011000000000604001001000000060400020000000006040001100000000c040001010000000404000011000000180312000000000014031110000000004c031101000000000a031100100000003c031100010000001403101100000000180310100100000018031002000000000c0310011000000030031001010000000c031000110000000c031000020000000803030000000000180302100000000048030201000000000c0302001000000024030200010000004c03011100) ++ wordPoly (nat_lit 2) (nat_lit 0xa041100000000000404101000)))))))

private theorem key33558544_slice0 : cauchyMapAt8 33558544 c4Blocks d2c3Map = poly260 := (CompiledRows.c4Check 33558544).trans (by decide +kernel)

private def poly261 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x23011002020000000b011001120000000f0103110000000017010310010000000f010301100000000f0103001100000017010212000000004701021101000000230102100200000017010202100000002f01020111000000110102001200000007010113000000002f010112010000002f0101110200000007010103100000001f01010211000000170101011200000005010013010000000b01001202000000030100031100000005010002120000000300130110000000030013001100000007001202100000000f00120111000000050012001200000003001103100000000f001102110000000b0011011200000003001003110000000500100212) ++ (wordPoly (nat_lit 32) (nat_lit 0x4702010111000000170201001200000003020013000000001702001201000000170200110200000003020003100000000f020002110000000b02000112000000030113100000000007011301000000000701130010000000050113000100000007011211000000000501121001000000170112020000000017011201100000002f0112010100000013011200110000000b0112000200000007011112000000000b011111010000000f011103000000001101110210000000470111020100000023011101110000002f011101020000000b0111001200000003011013000000000501101201000000030110031000000017011003010000000b01100211) ++ (wordPoly (nat_lit 32) (nat_lit 0xf0300011100000005030000120000000302130000000000050212100000000023021201000000000d02120010000000170212000100000007021111000000000502111001000000350211020000000013021101100000006b0211010100000013021100110000001702110002000000050210120000000005021011010000000f02100300000000050210021000000047021002010000000b021001110000002f0210010200000005021000120000000f020310000000000f020300100000003502021100000000470202100100000035020201100000002f0202001100000023020112000000006b020111010000002f020110020000002302010210) ++ wordPoly (nat_lit 30) (nat_lit 0x30411000000000007041001000000000504100001000000070401100000000007040100100000000304001100000000050400100100000003040001100000000304000011000000070312000000000001031110000000002303110100000000050311001000000017031100010000000103101100000000170310020000000003031001100000002f0310010100000003031000110000000b031000020000001703021000000000170302001000000023030111000000002f0301100100000023030101100000001f03010011000000070300120000000017030011010000000b030010020000000703000210))))

private theorem key33558544_slice1 : cauchyMapAt8 33558544 P5Blocks negD2c2Map = poly261 := (CompiledRows.P5Check 33558544).trans (by decide +kernel)

private def poly262 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f011101020000000b0111001200000003011013000000001701101201000000170110110200000003011003100000000f011002110000000b011001120000000f010311000000000f010301100000001701021200000000470102110100000017010202100000002f0102011100000007010113000000002f010112010000002f0101110200000007010103100000001f010102110000001701010112000000030013110000000003001301100000000700121200000000170012110100000007001202100000000f0012011100000003001113000000001700111201000000170011110200000003001103100000000f001102110000000b00110112) ++ (wordPoly (nat_lit 32) (nat_lit 0x23020202000000001702020110000000470202010100000027020112000000005f020111010000000f02010300000000170201021000000047020102010000002f020101110000002f0201010200000003020013000000001702001201000000170200110200000003020003100000000f020002110000000b020001120000000301131000000000070113010000000003011300100000001b01121100000000170112100100000017011202000000000f011201100000002f011201010000000f011200110000001b01111200000000470111110100000017011110020000000f011103000000000f0111021000000047011102010000001f01110111) ++ (wordPoly (nat_lit 32) (nat_lit 0x17031010010000000f031001100000000f0310001100000017030201000000001f0301110000000017030102000000000f030101100000002f030101010000000703001200000000170300110100000007030002100000000f0300011100000003021300000000000f021210000000002702120100000000070212001000000017021200010000002b021111000000002f021110010000002f0211020000000017021101100000005f02110101000000170211001100000017021100020000000f021012000000002f0210110100000017021010020000000f021002100000001f021001110000000b021000120000000f020301000000002f02021100) ++ wordPoly (nat_lit 12) (nat_lit 0x3041100000000000304101000000000030410001000000007040101000000000304001100000000030400011000000007031200000000000f031110000000001f03110100000000070311001000000017031100010000000f03101100))))

private theorem key33558544_slice2 : cauchyMapAt8 33558544 l5Blocks negL5Map = poly262 := (CompiledRows.l5Check 33558544).trans (by decide +kernel)

private def poly263 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x60210001200000002011300100000000601110012)

private theorem key33558544_slice3 : cauchyMapAt8 33558544 P6m6N6Blocks W0Map = poly263 := (CompiledRows.P6m6N6Check 33558544).trans (by decide +kernel)

private def poly264 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc00130101000000040012120000000006001211010000000c001210020000000800120300000000070012021000000024001202010000000f0012011100000018001201020000000400111300000000060011120100000003001103100000001800110301000000130011021100000024001102020000000b0011011200000006001013010000000c0010120200000008000312000000001800031101000000080003021000000010000301110000000600021300000000240002120100000024000211020000000600020310000000180002021100000012000201120000000c00011301000000180001120200000008000103110000000c00010212) ++ (wordPoly (nat_lit 32) (nat_lit 0x180111010200000002011013000000000c011012010000000c0110110200000001011003100000000701100211000000050110011200000008010311000000001801030200000000070103011000000030010301010000001801021200000000240102110100000018010203000000006c01020201000000480102010200000010010113000000003001011201000000180101110200000004010103100000003001010301000000080101021100000048010102020000000c010101120000000c01001301000000180100120200000008010003110000000c010002120000000400131100000000060013100100000006001302000000000100130110) ++ (wordPoly (nat_lit 32) (nat_lit 0x18020111010000002002010300000000070201021000000090020102010000000f020101110000006002010102000000080200130000000018020012010000000c02001102000000020200031000000018020003010000000402000211000000240200020200000006020001120000000201131000000000100113010000000003011300100000000c011300010000000a011211000000000c0112100100000018011202000000000b0112011000000030011201010000000f0112001100000018011200020000000a011112000000000c011111010000000c0111100200000008011103000000000f0111021000000024011102010000001f01110111) ++ (wordPoly (nat_lit 32) (nat_lit 0x180301000200000008030012000000000c0300110100000008030003000000002403000201000000180300010200000008021300000000000402121000000000180212010000000007021200100000001802120001000000080211110000000006021110010000000c021102000000001102110110000000180211010100000013021100110000000c021100020000000402101200000000060210110100000007021002100000000f021001110000002002030100000000070203001000000018020300010000000c020211000000004802020200000000110202011000000090020201010000000b0202001100000024020200020000001802011200) ++ wordPoly (nat_lit 27) (nat_lit 0x20411000000000001041000100000000604020000000000100401010000000003040100100000000c040100010000000204001100000000060400020000000001040001100000000c0400010100000008031200000000000203111000000000080311010000000003031100100000000c03110001000000020310110000000007031001100000000703100011000000080303000000000030030201000000000b030200100000002403020001000000080301110000000030030102000000000b0301011000000060030101010000000703010011)))))

private theorem key33558544_sum : mergeRows8 32 [poly260, poly261, poly262, poly263] = poly264 := by decide +kernel

private theorem key33558544_sign : coefficientCheck8 poly264 = true := by decide +kernel

private theorem key33558544 : checkKey 33558544 = true :=
  checkSlices key33558544_slice0 key33558544_slice1 key33558544_slice2 key33558544_slice3 key33558544_sum key33558544_sign

private def poly265 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80011002100000006001013000000000600101210000000180010120100000012001011110000000c001003100000001e001002110000000800100121000000180003110000000008000310100000002000030110000000080003002000000024000212000000002400021110000000480002110100000012000210110000003c00020210000000180002012000000048000201110000000c000200210000000c00011300000000200001121000000030000112010000003c00011111000000180001031000000010000102200000003c0001021100000020000101210000000600001310000000120000121100000004000003200000000800000221) ++ (wordPoly (nat_lit 32) (nat_lit 0xd80101021000000090010102010000003001010120000001380101011100000028010100210000001201001300000000280100121000000048010012010000004e01001111000000240100031000000010010002200000005a01000211000000280100012100000006001310000000000c001301000000000a001300100000001e001211000000000600121010000000180012100100000024001202000000003000120110000000300012010100000002001200200000001e001200110000001e001112000000001000111110000000300011110100000012001110110000001800110300000000300011021000000048001102010000005400110111) ++ (wordPoly (nat_lit 32) (nat_lit 0x600111110000000014011110100000004801111001000000b4011102000000009801110110000000f00111010100000072011100110000002a011012000000001401101110000000480110110100000018011010110000001801100300000000440110021000000048011002010000006c011001110000000c01100021000000180103100000000030010301000000002801030010000000b401021100000000300102101000000048010210010000006c01020200000000f00102011000000090010201010000001e010200200000005a0102001100000090010112000000007401011110000000f00101110100000048010110110000003001010300) ++ (wordPoly (nat_lit 32) (nat_lit 0x5802100110000000600210010100000002021000200000003c0210001100000018020300000000004802021000000000d8020201000000006c020200100000004802020001000000e4020111000000003c020110100000006002011001000000d802010200000001300201011000000120020101010000001c02010020000000900201001100000048020012000000003a020011100000007802001101000000240200101100000018020003000000006c02000210000000480200020100000018020001200000009c02000111000000140200002100000012011300000000002a0112100000000090011201000000003c011200100000004801120001) ++ wordPoly (nat_lit 32) (nat_lit 0x6041000000000000c0401000000000006040010000000000c040001000000000a040000100000003c03110000000000180310100000000030031001000000001c031000100000001803100001000000240302000000000030030110000000009003010100000000480301001000000030030100010000003c03001100000000100300101000000018030010010000002403000200000000500300011000000030030001010000000a030000200000001e0300001100000048021200000000003c02111000000000e402110100000000520211001000000078021100010000003c021011000000000c0210101000000030021010010000004802100200)))))

private theorem key33558545_slice0 : cauchyMapAt8 33558545 c4Blocks d2c3Map = poly265 := (CompiledRows.c4Check 33558545).trans (by decide +kernel)

private def poly266 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4f0101021000000007010101200000005f010101110000000f0101002100000005010013000000001301001210000000170100120100000023010011110000000b010003100000001d010002110000000701000121000000050013001000000001001210100000001f00120110000000010012002000000011001200110000000300111110000000270011021000000003001101200000002f00110111000000070011002100000001001012100000000b001003100000001d0010021100000007001001210000000700031010000000170002111000000011000210110000000f00011210000000170001111100000001000013100000000500001211) ++ (wordPoly (nat_lit 32) (nat_lit 0x702000021000000050113000000000005011210000000002f01120100000000270112001000000017011200010000000b011111000000000701111010000000470111020000000067011101100000005f0111010100000005011100200000003b011100110000000501101200000000070110111000000017011003000000002f01100210000000470110020100000053011001110000000701100021000000170103100000000017010300100000004701021100000000230102101000000047010210010000005f01020110000000050102002000000035010200110000002f0101120000000043010111100000005f010111010000003b01011011) ++ (wordPoly (nat_lit 32) (nat_lit 0x17030011000000000b0300101000000017030010010000001f0300011000000001030000200000001103000011000000170212000000000005021110000000006b0211010000000035021100100000002f0211000100000005021011000000000302101010000000470210020000000037021001100000005f021001010000002902100011000000470202100000000047020200100000006b020111000000002b020110100000005f020110010000008f020101100000000b020100200000004702010011000000170200120000000021020011100000002f020011010000001d02001011000000270200021000000003020001200000002f02000111) ++ wordPoly (nat_lit 9) (nat_lit 0x5041000000000000504001000000000050400001000000017031100000000002f031001000000000f0310001000000017031000010000002f030110000000002f03010010))))

private theorem key33558545_slice1 : cauchyMapAt8 33558545 P5Blocks negD2c2Map = poly266 := (CompiledRows.P5Check 33558545).trans (by decide +kernel)

private def poly267 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17010200200000002f010112000000003f010111100000005f0101110100000017010110110000004f010102100000002f010101200000005f010101110000000f01010021000000170100121000000023010011110000000f010002200000000f01000121000000170012110000000007001210100000001f001201100000000700120020000000170011120000000007001111100000002f001111010000000b0011101100000027001102100000002f00110111000000070011002100000007001012100000000b00101111000000170002111000000017000201200000000f0001121000000017000111110000000f000102200000000f00010121) ++ (wordPoly (nat_lit 32) (nat_lit 0x5f020101010000001702010020000000170201001100000017020012000000001f020011100000002f020011010000000b02001011000000270200021000000017020001200000002f02000111000000070200002100000017011210000000002f01120100000000270112001000000047011111000000000f011110100000002f0111100100000047011102000000005f011101100000005f0111010100000003011100200000003b0111001100000017011012000000000f011011100000002f01101101000000170110101100000027011002100000002f011001110000000701100021000000470102110000000017010210100000005f01020110) ++ wordPoly (nat_lit 26) (nat_lit 0x1703110000000000170310100000000017031000100000002f030101000000000f03010010000000170300110000000007030010100000001f03000110000000070300002000000017021200000000002f021110000000005f0211010000000037021100100000002f021100010000002f0210110000000007021010100000002f021010010000003f0210011000000003021000200000002302100011000000470202010000000017020200100000005f020111000000001f0201101000000047020102000000007f02010110)))

private theorem key33558545_slice2 : cauchyMapAt8 33558545 l5Blocks negL5Map = poly267 := (CompiledRows.l5Check 33558545).trans (by decide +kernel)

private def poly268 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x60210001100000006020010110000000401120010000000060111001100000004010210100000000c01011011)

private theorem key33558545_slice3 : cauchyMapAt8 33558545 P6m6N6Blocks W0Map = poly268 := (CompiledRows.P6m6N6Check 33558545).trans (by decide +kernel)

private def poly269 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6001112000000000400111110000000060011101100000018001103000000001f00110210000000480011020100000003001101200000000b001101110000000700110021000000060010130000000003001012100000001800101201000000060010111100000018000311000000002000030110000000080003002000000024000212000000000b0002111000000048000211010000003c0002021000000048000201110000000c000200210000000c0001130000000030000112010000000c0001111100000018000103100000003c00010211000000100001012100000004000013100000000c0000121100000004000003200000000800000221) ++ (wordPoly (nat_lit 32) (nat_lit 0x7010210100000006c0102020000000030010201100000009001020101000000240102001100000030010112000000000f0101111000000030010111010000003001010300000000380101021000000090010102010000000701010120000000780101011100000008010100210000000c0100130000000003010012100000003001001201000000060100111100000018010003100000003c01000211000000100100012100000006001310000000000c00130100000000040013001000000006001211000000000300121010000000180012100100000024001202000000000f00120110000000300012010100000007001200200000000c00120011) ++ (wordPoly (nat_lit 32) (nat_lit 0x702010020000000300201001100000018020012000000000702001110000000180200110100000018020003000000001c02000210000000480200020100000003020001200000003c0200011100000004020000210000000c011300000000000c0112100000000030011201000000000f0112001000000030011200010000000c011111000000000301111010000000180111100100000024011102000000002f01110110000000300111010100000009011100200000000c0110120000000003011011100000001801101101000000130110021000000017011001110000000301100021000000300103010000000010010300100000002401021100) ++ (wordPoly (nat_lit 32) (nat_lit 0xc0400010000000004040000100000000c031100000000000b0310001000000024030200000000006003010100000000080301001000000030030100010000000c0300110000000003030010100000002403000200000000100300011000000030030001010000000c030000110000001802120000000000060211100000000018021101000000001b02110010000000180211000100000006021011000000001f0210011000000001021000200000000b02100011000000180203000000000090020201000000000c02020010000000480202000100000018020111000000000f0201101000000090020102000000002002010110000000c002010101) ++ wordPoly (nat_lit 1) (nat_lit 0xc04010000)))))

private theorem key33558545_sum : mergeRows8 32 [poly265, poly266, poly267, poly268] = poly269 := by decide +kernel

private theorem key33558545_sign : coefficientCheck8 poly269 = true := by decide +kernel

private theorem key33558545 : checkKey 33558545 = true :=
  checkSlices key33558545_slice0 key33558545_slice1 key33558545_slice2 key33558545_slice3 key33558545_sum key33558545_sign

private def poly270 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010010200000004801000210000000480100012000000006010000300000000c0012100000000018001201000000001800120010000000180011110000000012001110100000002400110200000000480011011000000012001100200000000c0010120000000012001011100000000400101020000000180010021000000010001001200000000200100030000000240002110000000012000210100000003600020110000000120002002000000018000112000000003c00011110000000080001102000000030000102100000003800010120000000040001003000000012000012100000000a000011200000000e000002200000000400000130) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c0211000000000018021010000000003002100100000000300210001000000024020200000000003002011000000000900201010000000078020100100000003c02001100000000240200101000000024020002000000007e02000110000000240200002000000024011200000000002401111000000000780111010000000060011100100000002401101100000000180110101000000024011002000000005a011001100000001801100020000000240102100000000048010201000000004801020010000000780101110000000048010110100000004801010200000000fc01010110000000480101002000000024010012000000004e01001110) ++ wordPoly (nat_lit 5) (nat_lit 0xc0310000000000018030100000000000c0300100000000018030001000000001803000010)))

private theorem key33558546_slice0 : cauchyMapAt8 33558546 c4Blocks d2c3Map = poly270 := (CompiledRows.c4Check 33558546).trans (by decide +kernel)

private def poly271 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1d0200101000000023020001100000000b020000200000000b011200000000002f011101000000002f01110010000000230110020000000047011001100000001101100020000000230102100000000023010200100000002f010111000000003b01011010000000470101011000000017010100200000000b010012000000002301001110000000090100102000000017010002100000000f0100012000000001010000300000000b0012001000000023001101100000000b0011002000000017001002100000000f00100120000000010010003000000011000210100000001700011110000000070001102000000005000012100000000300001120) ++ wordPoly (nat_lit 9) (nat_lit 0xb031000000000000b030010000000000b0300001000000017021100000000002f0210010000000023021000100000002f020110000000002f020100100000001702001100))

private theorem key33558546_slice1 : cauchyMapAt8 33558546 P5Blocks negD2c2Map = poly271 := (CompiledRows.P5Check 33558546).trans (by decide +kernel)

private def poly272 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x1702110000000000170210100000000017021000100000002f02010100000000170201001000000017020011000000000b0200101000000023020001100000000b0200002000000017011110000000002f011101000000002f011100100000001701101100000000170110101000000023011001100000000b011000200000002f0101110000000017010110100000004701010110000000170101002000000023010011100000000301001020000000170100012000000017001111000000000b0011101000000023001101100000000b001100200000000b001011100000000300101020000000170001111000000017000101200000000300001120)

private theorem key33558546_slice2 : cauchyMapAt8 33558546 l5Blocks negL5Map = poly272 := (CompiledRows.l5Check 33558546).trans (by decide +kernel)

private theorem key33558546_slice3 : cauchyMapAt8 33558546 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558546).trans (by decide +kernel)

private def poly273 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240102001000000018010111000000000b0101101000000048010102000000006c0101011000000018010100200000001801001200000000060100111000000001010010200000003001000210000000200100012000000004010000300000000c0012100000000018001201000000000c001200100000000600111010000000240011020000000005001100200000000c00101200000000060010111000000024000211000000003600020110000000120002002000000018000112000000000c000111100000003000010210000000200001012000000004000100300000000c0000121000000002000011200000000e000002200000000400000130) ++ wordPoly (nat_lit 20) (nat_lit 0x180301000000000018030001000000000c030000100000000c021100000000000b021000100000002402020000000000600201010000000030020100100000000c020011000000000502001010000000240200020000000036020001100000000c0200002000000018011200000000000c0111100000000018011101000000000c01101100000000110110011000000005011000200000004801020100))

private theorem key33558546_sum : mergeRows8 32 [poly270, poly271, poly272, poly3] = poly273 := by decide +kernel

private theorem key33558546_sign : coefficientCheck8 poly273 = true := by decide +kernel

private theorem key33558546 : checkKey 33558546 = true :=
  checkSlices key33558546_slice0 key33558546_slice1 key33558546_slice2 key33558546_slice3 key33558546_sum key33558546_sign

private def poly274 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10000300110000001200022100000000240002200100000012000212000000001800021110000000480002110100000024000210110000002400021002000000120002021000000006000201200000003000020111000000060002002100000012000200120000000c0001220000000024000121010000001800012002000000100001121000000024000112010000002000011111000000300001110200000018000110120000000400010220000000180001021100000004000101210000001800010112000000040001002200000006000022010000000c0000210200000008000012110000000c0000111200000002000002210000000200000122) ++ (wordPoly (nat_lit 32) (nat_lit 0xc0012020000000010001201100000002400120101000000020012002000000010001200110000000c001200020000000200112100000000180011120000000001001111100000003c00111101000000030011101100000018001110020000000c00110210000000240011020100000001001101200000001800110111000000240011010200000001001100210000000c00110012000000020010220000000002001012100000001200101201000000030010111100000018001011020000000c0010021100000001001001210000000c0010011200000008000320000000001000031100000000080003101000000018000310010000001000030110) ++ (wordPoly (nat_lit 32) (nat_lit 0x30010111100000012001011101000000480101101100000078010110020000003c01010210000000480101020100000008010101200000009001010111000000480101010200000008010100210000003c0101001200000010010022000000002a010021010000001801002002000000140100121000000036010012010000002001001111000000480100110200000018010010120000000401000220000000240100021100000002010001210000002401000112000000040100002200000008001310000000000600130100000000060013001000000006001300010000000200122000000000180012110000000004001210100000001e00121001) ++ (wordPoly (nat_lit 32) (nat_lit 0x24011100110000003c0111000200000004011021000000001e011012000000000101101110000000540110110100000007011010110000002401101002000000120110021000000024011002010000000301100120000000280110011100000024011001020000000301100021000000120110001200000028010310000000001801030100000000180103001000000018010300010000002a0102200000000090010211000000002a01021010000000b401021001000000240102020000000060010201100000006c01020101000000060102002000000060010200110000002401020002000000340101210000000054010120010000006001011200) ++ (wordPoly (nat_lit 32) (nat_lit 0x48020102000000006802010110000000d8020101010000000802010020000000680201001100000048020100020000001a020021000000002a0200200100000030020012000000001802001110000000900200110100000024020010110000003c020010020000001e02000210000000240200020100000004020001200000004802000111000000240200010200000004020000210000001e0200001200000010011300000000002e0112100000000048011201000000001c01120010000000480112000100000002011120000000005c01111100000000010111101000000060011110010000003c011102000000002401110110000000b401110101) ++ (wordPoly (nat_lit 32) (nat_lit 0x30030011000000000e030010100000003c030010010000000c0300020000000020030001100000002403000101000000020300002000000020030000110000000c0300000200000032021200000000003c0211100000000072021101000000001a021100100000007202110001000000340210110000000003021010100000003c0210100100000018021002000000001c02100110000000480210010100000001021000200000001c021000110000001802100002000000180203000000000072020210000000006c020201000000003c020200100000006c020200010000003002012000000000c8020111000000002c02011010000000e402011001) ++ wordPoly (nat_lit 17) (nat_lit 0x4041000000000000c040100000000000a040010000000000604000100000000060400001000000006040000010000002603110000000000140310100000000018031001000000000c03100010000000180310000100000024030200000000004c030110000000004803010100000000280301001000000048030100010000000e03002000)))))))

private theorem key33558560_slice0 : cauchyMapAt8 33558560 c4Blocks d2c3Map = poly274 := (CompiledRows.c4Check 33558560).trans (by decide +kernel)

private def poly275 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7010111100000005f010111010000002f01011002000000170101021000000004010101200000003f0101011100000004010100210000001701010012000000030100220000000005010021010000000301001210000000110100120100000017010011020000000b0100021100000002010001210000000b01000112000000030013001000000001001210100000000f001201100000000f00120011000000050011111000000003001110110000000b0011021000000002001101200000001f0011011100000002001100210000000b00110012000000030010121000000003001011110000000b0010021100000002001001210000000b00100112) ++ (wordPoly (nat_lit 32) (nat_lit 0x17011200010000000f0111110000000001011110100000000b011110010000001701110200000000230111011000000047011101010000000401110020000000230111001100000017011100020000000b0110120000000003011011100000000b0110110100000003011010110000000b01100210000000230110020100000002011001200000001701100111000000230110010200000002011000210000000b011000120000000f010310000000000f0103001000000005010220000000002f01021100000000050102101000000047010210010000002f010201100000002f010200110000000b010121000000000b010120010000001701011200) ++ (wordPoly (nat_lit 32) (nat_lit 0xb021011000000000102101010000000050210100100000017021002000000000b0210011000000047021001010000000b021000110000001702100002000000350202100000000035020200100000000702012000000000470201110000000003020110100000006b02011001000000470201011000000004020100200000004702010011000000050200210000000005020020010000000b0200120000000003020011100000002f0200110100000017020010020000000b0200021000000002020001200000001f0200011100000002020000210000000b020000120000000301130000000000070112100000000017011201000000001701120010) ++ wordPoly (nat_lit 21) (nat_lit 0x30410000000000003040010000000000304000010000000110311000000000001031010000000001703100100000000030310001000000017031000010000002303011000000000230301001000000001030020000000000f03001100000000010300101000000017030010010000000f030001100000000f0300001100000011021200000000000702111000000000350211010000000013021100100000003502110001))))

private theorem key33558560_slice1 : cauchyMapAt8 33558560 P5Blocks negD2c2Map = poly275 := (CompiledRows.P5Check 33558560).trans (by decide +kernel)

private def poly276 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17001210010000000f0012011000000004001200200000000f001200110000000b0011120000000004001111100000002f00111101000000080011101100000017001110020000000b0011021000000004001101200000001f0011011100000004001100210000000b0011001200000007000320000000000f0003101000000007000300200000000b00022100000000230002200100000017000211100000002f000210110000000b000201200000000b0002002100000003000122000000001700012101000000170001200200000007000112100000001f000111110000001700011012000000030001022000000007000101210000000300010022) ++ (wordPoly (nat_lit 32) (nat_lit 0x23010220000000002f010211000000002f0102101000000047010210010000002f010201100000000b010200200000002f010200110000001f01012100000000470101200100000017010112000000002f010111100000005f010111010000004f010110110000002f0101100200000017010102100000000f010101200000003f010101110000000f01010021000000170101001200000003010022000000001701002101000000170100200200000007010012100000001f010011110000001701001012000000030100022000000007010001210000000301000022000000030013100000000003001300100000000f001211000000000400121010) ++ (wordPoly (nat_lit 32) (nat_lit 0x17020010020000000b0200021000000007020001200000001f0200011100000007020000210000000b0200001200000003011300000000001b0112100000000017011201000000000f01120010000000170112000100000037011111000000000801111010000000470111100100000017011102000000001f01110110000000470111010100000004011100200000001f0111001100000017011100020000000b0110120000000004011011100000002f01101101000000080110101100000017011010020000000b0110021000000004011001200000001f0110011100000004011000210000000b011000120000000f010310000000000f01030010) ++ (wordPoly (nat_lit 32) (nat_lit 0x13021200000000002b021110000000002f0211010000000017021100100000002f021100010000001f0210110000000004021010100000002f021010010000001f0210011000000004021000200000001f0210001100000007020300000000002f0202100000000023020201000000001702020010000000230202000100000027020120000000004f020111000000002f020110100000005f0201100100000017020102000000002f0201011000000047020101010000000b020100200000002f0201001100000017020100020000000f0200210000000023020020010000000b0200120000000017020011100000002f020011010000002702001011) ++ wordPoly (nat_lit 18) (nat_lit 0x304010000000000030400100000000003040000100000000f031100000000000f031010000000000f031000100000000b030200000000001f0301100000000017030101000000000f0301001000000017030100010000000b030020000000000f030011000000000f0300101000000017030010010000000f0300011000000003030000200000000f03000011)))))

private theorem key33558560_slice2 : cauchyMapAt8 33558560 l5Blocks negL5Map = poly276 := (CompiledRows.l5Check 33558560).trans (by decide +kernel)

private theorem key33558560_slice3 : cauchyMapAt8 33558560 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558560).trans (by decide +kernel)

private def poly277 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x70010111100000018001011020000001000031100000000070003101000000018000310010000001000030110000000070003002000000010000300110000000600022100000000120002120000000048000211010000000b0002101100000024000210020000001200020210000000050002012000000030000201110000000500020021000000120002001200000008000122000000000c0001210100000008000112100000002400011201000000300001110200000018000102110000000300010121000000180001011200000006000022010000000c0000210200000008000012110000000c0000111200000002000002210000000200000122) ++ (wordPoly (nat_lit 32) (nat_lit 0x3001001102000000180100021100000003010001210000001801000112000000040013100000000006001301000000000100130010000000060013000100000002001220000000000800121100000000060012101000000006001210010000000c001202000000000f00120110000000240012010100000006001200200000000f001200110000000c0012000200000002001121000000000c0011120000000003001111100000000c001111010000000b00110210000000240011020100000004001101200000002700110111000000240011010200000004001100210000000b00110012000000020010220000000001001012100000001200101201) ++ (wordPoly (nat_lit 32) (nat_lit 0x2011001200000000f0110011100000002011000210000000501100012000000080103100000000018010301000000000701030010000000180103000100000030010211000000000b01021010000000240102100100000024010202000000006c01020101000000050102002000000024010200020000000801012100000000300101120000000007010111100000006001011101000000070101101100000018010110020000000c01010210000000480101020100000003010101200000001001010111000000480101010200000003010100210000000c0101001200000008010022000000000c0100210100000008010012100000002401001201) ++ (wordPoly (nat_lit 32) (nat_lit 0x300200110100000003020010110000000c02001002000000060200021000000024020002010000000102000120000000080200011100000024020001020000000102000021000000060200001200000008011300000000000a0112100000000018011201000000000b0112001000000018011200010000000201112000000000140111110000000004011110100000000c011110010000000c011102000000001f01110110000000240111010100000008011100200000001f011100110000000c01110002000000040110210000000006011012000000000101101110000000180110110100000003011010110000000c011010020000000501100210) ++ (wordPoly (nat_lit 32) (nat_lit 0xc030010010000000c03000200000000240300010100000001030000200000000c030000020000000c0212000000000008021110000000000c0211010000000011021100100000000c021100010000000802101100000000010210101000000006021010010000000f0210011000000002021000200000000f0210001100000010020300000000000c0202100000000048020201000000001102020010000000480202000100000030020111000000000702011010000000180201100100000030020102000000000f0201011000000090020101010000000f020100110000003002010002000000040200210000000018020012000000000302001110) ++ wordPoly (nat_lit 15) (nat_lit 0x80401000000000002040010000000000604000100000000010400001000000006040000010000000403110000000000020310100000000007031000100000001803020000000000080301100000000030030101000000000b03010010000000300301000100000010030011000000000303001010))))))

private theorem key33558560_sum : mergeRows8 32 [poly274, poly275, poly276, poly3] = poly277 := by decide +kernel

private theorem key33558560_sign : coefficientCheck8 poly277 = true := by decide +kernel

private theorem key33558560 : checkKey 33558560 = true :=
  checkSlices key33558560_slice0 key33558560_slice1 key33558560_slice2 key33558560_slice3 key33558560_sum key33558560_sign

private def poly278 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240002200000000048000211000000004800021010000000480002100100000054000201100000001e00020020000000360002001100000024000121000000000c00012010000000300001200100000024000112000000006000011110000000600001110100000004000110200000006c00011011000000300001021000000024000101200000005400010111000000030001003000000028000100210000000600002200000000060000211000000018000021010000000c000020110000001a0000121000000001000011200000003c000011110000000c000010210000000e00000220000000030000013000000014000001210000000200000031) ++ (wordPoly (nat_lit 32) (nat_lit 0x2010010200000007e01001011000000480100021000000022010001200000007e010001110000000501000030000000300100002100000006001300000000001e001210000000002400120100000000200012001000000018001200010000003c001111000000000c00111010000000300011100100000024001102000000003c0011011000000048001101010000000100110020000000360011001100000012001012000000000800101110000000300010110100000003001010200000001200101011000000180010021000000001001001200000002a001001110000000100100030000000080010002100000018000310000000001800030010) ++ (wordPoly (nat_lit 32) (nat_lit 0x6001111000000000b4011101000000005e01110010000000780111000100000054011011000000000c011010100000004801101001000000240110020000000058011001100000004801100101000000030110002000000048011000110000001801030000000000b4010210000000006c01020100000000a801020010000000480102000100000054010120000000012001011100000000bc01011010000000f0010110010000004801010200000001200101011000000090010101010000003801010020000000d8010100110000002a010021000000000e010020100000003001002001000000360100120000000070010011100000009001001101) ++ wordPoly (nat_lit 27) (nat_lit 0x604000000000000180310000000000048030100000000003c0300100000000024030001000000003803000010000000180300000100000072021100000000003c0210100000000048021001000000003a0210001000000030021000010000006c02020000000000e402011000000000d802010100000000cc0201001000000090020100010000002a0200200000000090020011000000005e0200101000000078020010010000002402000200000000900200011000000048020001010000001c020000200000006c020000110000004801120000))))

private theorem key33558561_slice0 : cauchyMapAt8 33558561 c4Blocks d2c3Map = poly278 := (CompiledRows.c4Check 33558561).trans (by decide +kernel)

private def poly279 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x501002010000000110100120000000027010011100000002f010011010000000401001020000000230100101100000017010002100000000201000120000000290100011100000002010000300000000701000021000000170012001000000007001110100000003700110110000000010011002000000023001100110000000700101110000000010010102000000017001002100000000200100120000000290010011100000002001000300000000700100021000000170002101000000003000120100000001f00011110000000040001102000000017000110110000000100002110000000050000121000000002000011200000000b00001111) ++ (wordPoly (nat_lit 32) (nat_lit 0x2f021000010000006b020110000000006b0201001000000005020020000000002f0200110000000021020010100000002f0200100100000037020001100000000102000020000000230200001100000017011200000000000b01111000000000470111010000000045011100100000002f011100010000000b011011000000000b0110101000000023011002000000003b01100110000000470110010100000002011000200000003501100011000000470102100000000047010200100000000b010120000000005f0101110000000043010110100000005f010110010000006f01010110000000030101002000000047010100110000000501002100) ++ wordPoly (nat_lit 7) (nat_lit 0x1703100000000000170300100000000017030000100000003502110000000000050210100000000047021001000000002102100010)))

private theorem key33558561_slice1 : cauchyMapAt8 33558561 P5Blocks negD2c2Map = poly279 := (CompiledRows.P5Check 33558561).trans (by decide +kernel)

private def poly280 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7010020100000002f010020010000004f010011100000000301001020000000530100101100000027010001200000001701000021000000170012100000000017001200100000002f001111000000002f001110010000003700110110000000040011002000000023001100110000000f0010111000000004001010200000000b00101011000000230002200000000047000210100000002300020020000000170001210000000007000120100000002f000120010000003f00011110000000070001102000000047000110110000002700010120000000170001002100000007000021100000000b0000201100000007000011200000000700001021) ++ (wordPoly (nat_lit 32) (nat_lit 0x5f02011000000000470201010000000057020100100000002f0201000100000023020020000000002f0200110000000047020010100000002f0200100100000037020001100000001f0200002000000023020000110000001701120000000000470111100000000047011101000000003f011100100000002f011100010000002f0110110000000007011010100000002f011010010000003701100110000000040110002000000023011000110000004701021000000000470102001000000047010120000000005f010111000000008f010110100000005f010110010000006f010101100000003f0101002000000047010100110000001701002100) ++ wordPoly (nat_lit 7) (nat_lit 0x1703010000000000170300100000000017030000100000002f021100000000002f021010000000002f021000100000002302020000)))

private theorem key33558561_slice2 : cauchyMapAt8 33558561 l5Blocks negL5Map = poly280 := (CompiledRows.l5Check 33558561).trans (by decide +kernel)

private theorem key33558561_slice3 : cauchyMapAt8 33558561 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558561).trans (by decide +kernel)

private def poly281 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf00101110000000300010110100000001001010200000000600101011000000180003100000000018000300100000004800021100000000170002101000000048000210010000005400020110000000050002002000000036000200110000000c00012100000000240001120000000060000111010000000c000110110000003000010210000000030001012000000054000101110000000300010030000000100001002100000006000022000000000300002110000000180000210100000014000012100000000700001120000000300000111100000004000010210000000e00000220000000030000013000000014000001210000000200000031) ++ (wordPoly (nat_lit 32) (nat_lit 0x48010200010000006001011100000000170101101000000030010110010000004801010200000000400101011000000090010101010000000b0101002000000048010100110000000c0100210000000024010012000000000701001110000000600100110100000002010010200000000601001011000000300100021000000003010001200000005401000111000000030100003000000010010000210000000600130000000000060012100000000024001201000000000f0012001000000018001200010000000c00111100000000040011101000000024001102000000003300110110000000480011010100000011001100110000001200101200) ++ (wordPoly (nat_lit 32) (nat_lit 0x18030000010000000c02110000000000060210100000000017021000100000004802020000000000180201100000000090020101000000000802010010000000600201000100000030020011000000000b0200101000000018020010010000002402000200000000200200011000000048020001010000000502000020000000240200001100000018011200000000000c011110000000002401110100000000270111001000000018011100010000001801101100000000070110101000000018011010010000001b0110011000000002011000200000001101100011000000180103000000000024010210000000006c010201000000001801020010) ++ wordPoly (nat_lit 5) (nat_lit 0x60400000000000030030100000000000c0300100000000024030001000000000803000010))))

private theorem key33558561_sum : mergeRows8 32 [poly278, poly279, poly280, poly3] = poly281 := by decide +kernel

private theorem key33558561_sign : coefficientCheck8 poly281 = true := by decide +kernel

private theorem key33558561 : checkKey 33558561 = true :=
  checkSlices key33558561_slice0 key33558561_slice1 key33558561_slice2 key33558561_slice3 key33558561_sum key33558561_sign

private def poly282 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240110010000000036011000100000002401020000000000780101100000000048010101000000009c010100100000001801002000000000480100110000000066010010100000005a010001100000003c010000200000000c00120000000000180011100000000024001101000000002a00110010000000180010110000000012001010100000001e001001100000000c00100020000000240002100000000024000200100000001800012000000000300001110000000054000110100000003c0001011000000030000100200000000c000021000000000c000020100000003000001110000000160000102000000018000001200000000600000030) ++ wordPoly (nat_lit 8) (nat_lit 0xc03000000000000180210000000000048020100000000003c0200100000000024020001000000004e020000100000003c011100000000002401101000))

private theorem key33558562_slice0 : cauchyMapAt8 33558562 c4Blocks d2c3Map = poly282 := (CompiledRows.c4Check 33558562).trans (by decide +kernel)

private def poly283 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x1702100000000000170200100000000017020000100000001701110000000000230110010000000029011000100000002f010110000000002f01010010000000170100110000000023010010100000001d010001100000000b0100002000000017001100100000001d001001100000000b0010002000000017000110100000000b000011100000000300001020)

private theorem key33558562_slice1 : cauchyMapAt8 33558562 P5Blocks negD2c2Map = poly283 := (CompiledRows.P5Check 33558562).trans (by decide +kernel)

private def poly284 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x1702010000000000170200100000000017020000100000001701110000000000170110100000000017011000100000002f010110000000002f0101001000000017010020000000003b010010100000001701000020000000170011100000000017001100100000000b0010101000000017000120000000002f0001101000000017000100200000000b000020100000000b00001020)

private theorem key33558562_slice2 : cauchyMapAt8 33558562 l5Blocks negL5Map = poly284 := (CompiledRows.l5Check 33558562).trans (by decide +kernel)

private theorem key33558562_slice3 : cauchyMapAt8 33558562 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558562).trans (by decide +kernel)

private def poly285 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0xc0300000000000030020100000000000c0200100000000024020001000000001e020000100000000c011100000000000c011010000000000b011000100000002401020000000000180101100000000048010101000000003c01010010000000300100110000000006010010100000003c0100011000000018010000200000000c0012000000000024001101000000000500110010000000180010110000000006001010100000002400021000000000240002001000000030000111000000000c000110100000003c0001011000000018000100200000000c000021000000002400001110000000060000102000000018000001200000000600000030)

private theorem key33558562_sum : mergeRows8 32 [poly282, poly283, poly284, poly3] = poly285 := by decide +kernel

private theorem key33558562_sign : coefficientCheck8 poly285 = true := by decide +kernel

private theorem key33558562 : checkKey 33558562 = true :=
  checkSlices key33558562_slice0 key33558562_slice1 key33558562_slice2 key33558562_slice3 key33558562_sum key33558562_sign

private def poly286 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80003100000000008000300100000001200022000000000120002110000000018000210100000002400021001000000120002011000000006000200200000001800020011000000180001210000000003000120100000002400012001000000200001111000000024000111010000000300011020000000200001101100000018000110020000000800010120000000180001011100000004000100210000000c00010012000000020000310000000004000021100000000c0000210100000003000020110000000c000020020000000200001120000000100000111100000003000010210000000c0000101200000004000001210000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a0100200100000028010011100000003601001101000000050100102000000020010010110000002401001002000000080100012000000024010001110000000201000021000000120100001200000002001300000000000c00121000000000080012010000000008001200100000000c001200010000000200112000000000180011110000000001001110100000001e001110010000000c00110110000000180011010100000001001100200000000c001100110000000c0011000200000004001021000000000400101110000000120010110100000003001010110000000c001010020000000c0010011100000001001000210000000600100012) ++ (wordPoly (nat_lit 32) (nat_lit 0x24020000110000000c0200000200000018011200000000002e01111000000000280111010000000012011100100000003c0111000100000004011020000000001e0110110000000001011010100000002a0110100100000012011001100000001801100101000000030110002000000014011000110000000c011000020000000801030000000000480102100000000018010201000000003001020010000000240102000100000034010120000000006001011100000000300101101000000090010110010000003c01010110000000300101010100000008010100200000004801010011000000180101000200000020010021000000000501002010) ++ wordPoly (nat_lit 24) (nat_lit 0x204000000000000080310000000000018030100000000001803001000000000080300010000000010030000100000000c0300000100000026021100000000001a0210100000000010021001000000000e021000100000001802100001000000240202000000000064020110000000003002010100000000340201001000000048020100010000001a020020000000003002001100000000180200101000000048020010010000001e0200011000000018020001010000000402000020))))

private theorem key33558576_slice0 : cauchyMapAt8 33558576 c4Blocks d2c3Map = poly286 := (CompiledRows.c4Check 33558576).trans (by decide +kernel)

private def poly287 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb011000110000000b01100002000000170102100000000017010200100000000b01012000000000170101110000000007010110100000002f01011001000000170101011000000004010100200000001f010100110000000701002100000000020100201000000005010020010000000701001110000000110100110100000002010010200000000b010010020000000b0100011100000002010000210000000501000012000000070012001000000005001110100000000b0011011000000002001100200000000f001100110000000700101110000000020010102000000003001010110000000b0010011100000002001000210000000500100012) ++ wordPoly (nat_lit 28) (nat_lit 0x70310000000000007030010000000000703000010000000110211000000000005021010000000000f02100100000000050210001000000017021000010000002302011000000000230201001000000005020020000000000b02001100000000030200101000000017020010010000000b0200011000000002020000200000000f02000011000000070112000000000007011110000000000f01110100000000110111001000000017011100010000000b01101100000000030110101000000005011010010000000b0110011000000017011001010000000201100020))

private theorem key33558576_slice1 : cauchyMapAt8 33558576 P5Blocks negD2c2Map = poly287 := (CompiledRows.P5Check 33558576).trans (by decide +kernel)

private def poly288 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x170102100000000017010200100000001f0101200000000017010111000000002f010110100000002f0101100100000017010101100000000f010100200000001f01010011000000070100210000000017010020010000000f010011100000001f0100101100000007010001200000000701000021000000070012100000000007001200100000000b00111100000000040011101000000017001110010000000b0011011000000004001100200000000f001100110000000b0002200000000017000210100000000b00020020000000070001210000000017000120010000000f000111100000001f0001101100000007000101200000000700010021) ++ wordPoly (nat_lit 29) (nat_lit 0x703010000000000070300100000000007030000100000000f021100000000000f021010000000000f021000100000000b0202000000000027020110000000000f02010100000000170201001000000017020100010000000f020020000000000b02001100000000170200101000000017020010010000000b0200011000000007020000200000000f0200001100000007011200000000001b011110000000000f011101000000000f0111001000000017011100010000000b01101100000000040110101000000017011010010000000b0110011000000004011000200000000f01100011))

private theorem key33558576_slice2 : cauchyMapAt8 33558576 l5Blocks negL5Map = poly288 := (CompiledRows.l5Check 33558576).trans (by decide +kernel)

private theorem key33558576_slice3 : cauchyMapAt8 33558576 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558576).trans (by decide +kernel)

private def poly289 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x20010102000000007001010110000000c0010100200000008000310000000000800030010000000060002200000000012000211000000002400021001000000120002011000000005000200200000001800020011000000100001210000000003000120100000000c000120010000001000011110000000240001110100000003000110200000001800011002000000180001011100000003000100210000000c00010012000000020000310000000004000021100000000c0000210100000003000020110000000c000020020000000200001120000000100000111100000003000010210000000c0000101200000004000001210000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0xc010101100000003001010101000000030101002000000008010100110000001801010002000000100100210000000003010020100000000c010020010000001001001110000000240100110100000003010010200000001801001002000000180100011100000003010000210000000c0100001200000002001300000000000400121000000000080012010000000007001200100000000c0012000100000002001120000000000c00111100000000030011101000000006001110010000000b001101100000001800110101000000040011002000000013001100110000000c00110002000000040010210000000003001011100000001200101101) ++ (wordPoly (nat_lit 32) (nat_lit 0x200201010000000007020100100000003002010001000000040200200000000018020011000000000302001010000000180200100100000006020001100000001802000101000000010200002000000004020000110000000c0200000200000008011200000000000a0111100000000008011101000000000f011100100000000c011100010000000401102000000000060110110000000001011010100000000c0110100100000005011001100000000201100020000000070110001100000008010300000000001801021000000000180102010000000024010200010000000801012000000000300101110000000007010110100000003001011001) ++ wordPoly (nat_lit 10) (nat_lit 0x2040000000000001003010000000000080300100000000008030001000000000c0300000100000004021100000000000402101000000000070210001000000018020200000000001802011000))))

private theorem key33558576_sum : mergeRows8 32 [poly286, poly287, poly288, poly3] = poly289 := by decide +kernel

private theorem key33558576_sign : coefficientCheck8 poly289 = true := by decide +kernel

private theorem key33558576 : checkKey 33558576 = true :=
  checkSlices key33558576_slice0 key33558576_slice1 key33558576_slice2 key33558576_slice3 key33558576_sum key33558576_sign

private def poly290 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3c01000110000000120100002000000036010000110000000c001200000000001e001110000000001800110100000000180011001000000018001100010000001200101100000000020010101000000018001010010000001400100110000000010010002000000012001000110000002400021000000000240002001000000024000120000000002400011100000000400001101000000030000110010000002800010110000000140001002000000024000100110000000c0000210000000002000020100000001800002001000000220000111000000005000010200000002a00001011000000100000012000000003000000300000000c00000021) ++ wordPoly (nat_lit 21) (nat_lit 0xc0300000000000018021000000000004802010000000000480200100000000018020001000000003c0200001000000018020000010000003c011100000000002a01101000000000180110010000000024011000100000001801100001000000240102000000000090010110000000003001010100000000780101001000000030010100010000002a01002000000000360100110000000048010010100000004801001001))

private theorem key33558577_slice0 : cauchyMapAt8 33558577 c4Blocks d2c3Map = poly290 := (CompiledRows.c4Check 33558577).trans (by decide +kernel)

private def poly291 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x170210000000000017020010000000001702000010000000170111000000000005011010000000001701100100000000170110001000000017011000010000002f010110000000002f010100100000000501002000000000110100110000000013010010100000001701001001000000130100011000000002010000200000001101000011000000170011001000000005001010100000001300100110000000020010002000000011001000110000000f000110100000000100002010000000050000111000000002000010200000000500001011)

private theorem key33558577_slice1 : cauchyMapAt8 33558577 P5Blocks negD2c2Map = poly291 := (CompiledRows.P5Check 33558577).trans (by decide +kernel)

private def poly292 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x1702010000000000170200100000000017020000100000001701110000000000170110100000000017011000100000002f010110000000002f0101001000000017010020000000003701001010000000170100002000000017001110000000001700110010000000070010101000000017000120000000002f00011010000000170001002000000007000020100000000700001020)

private theorem key33558577_slice2 : cauchyMapAt8 33558577 l5Blocks negL5Map = poly292 := (CompiledRows.l5Check 33558577).trans (by decide +kernel)

private theorem key33558577_slice3 : cauchyMapAt8 33558577 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558577).trans (by decide +kernel)

private def poly293 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010020000000002401001100000000030100101000000030010010010000002801000110000000030100002000000024010000110000000c00120000000000060011100000000018001101000000001700110010000000180011000100000012001011000000000b001010100000001800101001000000240002100000000024000200100000000c00012000000000240001110000000030000110010000002800010110000000030001002000000024000100110000000c00002100000000070000201000000018000020010000001c000011100000000b000010200000002400001011000000100000012000000003000000300000000c00000021) ++ wordPoly (nat_lit 14) (nat_lit 0xc030000000000003002010000000000180200100000000018020001000000000c0200001000000018020000010000000c011100000000000c011010000000000b0110001000000024010200000000003001011000000000300101010000000018010100100000003001010001))

private theorem key33558577_sum : mergeRows8 32 [poly290, poly291, poly292, poly3] = poly293 := by decide +kernel

private theorem key33558577_sign : coefficientCheck8 poly293 = true := by decide +kernel

private theorem key33558577 : checkKey 33558577 = true :=
  checkSlices key33558577_slice0 key33558577_slice1 key33558577_slice2 key33558577_slice3 key33558577_sum key33558577_sign

private def poly294 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xc020000000000000c011000000000001801010000000000240100100000000024010000100000000c001100000000000c001010000000000c00100010000000180001100000000018000100100000000c000020000000001e000010100000000c00000020)

private theorem key33558578_slice0 : cauchyMapAt8 33558578 c4Blocks d2c3Map = poly294 := (CompiledRows.c4Check 33558578).trans (by decide +kernel)

private def poly295 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb011000000000000b010010000000000b010000100000000b001000100000000500001010)

private theorem key33558578_slice1 : cauchyMapAt8 33558578 P5Blocks negD2c2Map = poly295 := (CompiledRows.P5Check 33558578).trans (by decide +kernel)

private theorem key33558578_slice2 : cauchyMapAt8 33558578 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33558578).trans (by decide +kernel)

private theorem key33558578_slice3 : cauchyMapAt8 33558578 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558578).trans (by decide +kernel)

private def poly296 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc020000000000001801010000000000180100100000000018010000100000000c001100000000000c00101000000000180001100000000018000100100000000c0000200000000018000010100000000c00000020)

private theorem key33558578_sum : mergeRows8 32 [poly294, poly295, poly3, poly3] = poly296 := by decide +kernel

private theorem key33558578_sign : coefficientCheck8 poly296 = true := by decide +kernel

private theorem key33558578 : checkKey 33558578 = true :=
  checkSlices key33558578_slice0 key33558578_slice1 key33558578_slice2 key33558578_slice3 key33558578_sum key33558578_sign

private def poly297 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60110001000000006011000010000000601020000000000200101100000000014010100100000000c0101000100000010010020000000001401001010000000120100100100000004010000200000000c0100001100000002001200000000000800111000000000040011001000000006001100010000000200102000000000020010101000000006001010010000000400100011000000060002100000000006000200100000000c0001200000000010000110100000000c0001100100000004000100200000000800010011000000020000300000000004000020100000000600002001000000020000102000000008000010110000000200000021) ++ wordPoly (nat_lit 8) (nat_lit 0x20300000000000004021000000000000c0201000000000010020010000000000a0200001000000006020000010000000a011100000000000a01101000))

private theorem key33558592_slice0 : cauchyMapAt8 33558592 c4Blocks d2c3Map = poly297 := (CompiledRows.c4Check 33558592).trans (by decide +kernel)

private def poly298 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x302100000000000030200100000000003020000100000000301110000000000030110100000000003011000100000000501100001000000070101100000000007010100100000000301002000000000030100101000000005010010010000000301000011000000030011001000000003001010100000000300100011)

private theorem key33558592_slice1 : cauchyMapAt8 33558592 P5Blocks negD2c2Map = poly298 := (CompiledRows.P5Check 33558592).trans (by decide +kernel)

private def poly299 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x302010000000000030200100000000003020000100000000301110000000000030110100000000003011000100000000701011000000000070101001000000003010020000000000701001010000000030100002000000003001110000000000300110010000000030001200000000007000110100000000300010020)

private theorem key33558592_slice2 : cauchyMapAt8 33558592 l5Blocks negL5Map = poly299 := (CompiledRows.l5Check 33558592).trans (by decide +kernel)

private theorem key33558592_slice3 : cauchyMapAt8 33558592 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558592).trans (by decide +kernel)

private def poly300 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x20200001000000006020000010000000201110000000000020110100000000001011000100000000601020000000000100101100000000004010100100000000c01010001000000080100200000000008010010100000000c010010010000000801000011000000020012000000000004001110000000000300110010000000060011000100000002001020000000000100101010000000060010100100000006000210000000000600020010000000080001200000000008000110100000000c000110010000000800010011000000020000300000000004000020100000000600002001000000020000102000000008000010110000000200000021) ++ wordPoly (nat_lit 3) (nat_lit 0x20300000000000008020100000000000802001000))

private theorem key33558592_sum : mergeRows8 32 [poly297, poly298, poly299, poly3] = poly300 := by decide +kernel

private theorem key33558592_sign : coefficientCheck8 poly300 = true := by decide +kernel

private theorem key33558592 : checkKey 33558592 = true :=
  checkSlices key33558592_slice0 key33558592_slice1 key33558592_slice2 key33558592_slice3 key33558592_sum key33558592_sign

private def poly301 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x60200000000000006011000000000000c01010000000000120100100000000012010000100000000600110000000000060010100000000006001000100000000c000110000000000c0001001000000006000020000000000e000010100000000600000020)

private theorem key33558593_slice0 : cauchyMapAt8 33558593 c4Blocks d2c3Map = poly301 := (CompiledRows.c4Check 33558593).trans (by decide +kernel)

private def poly302 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5011000000000000501001000000000050100001000000005001000100000000100001010)

private theorem key33558593_slice1 : cauchyMapAt8 33558593 P5Blocks negD2c2Map = poly302 := (CompiledRows.P5Check 33558593).trans (by decide +kernel)

private theorem key33558593_slice2 : cauchyMapAt8 33558593 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33558593).trans (by decide +kernel)

private theorem key33558593_slice3 : cauchyMapAt8 33558593 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558593).trans (by decide +kernel)

private def poly303 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x6020000000000000c010100000000000c010010000000000c01000010000000060011000000000006001010000000000c000110000000000c0001001000000006000020000000000c000010100000000600000020)

private theorem key33558593_sum : mergeRows8 32 [poly301, poly302, poly3, poly3] = poly303 := by decide +kernel

private theorem key33558593_sign : coefficientCheck8 poly303 = true := by decide +kernel

private theorem key33558593 : checkKey 33558593 = true :=
  checkSlices key33558593_slice0 key33558593_slice1 key33558593_slice2 key33558593_slice3 key33558593_sum key33558593_sign

private def poly304 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xe4011102010000007801110102000000080110040000000030011003010000003001100202000000300103020000000030010301010000004801020300000000d80102020100000048010201020000001801010400000000900101030100000090010102020000000c010004010000001801000302000000100013020000000012001301010000001800120300000000480012020100000024001201020000000a001104000000003c001103010000003c0011020200000006001004010000000c00100302000000080003030000000018000302010000000600020400000000240002030100000024000202020000000c000104010000001800010302) ++ (wordPoly (nat_lit 32) (nat_lit 0x180311000100000010031002000000001803100101000000180302010000000030030102000000003003010101000000080300030000000018030002010000000602130000000000480212010000000024021200010000007202110200000000b402110101000000240211000200000018021003000000004802100201000000240210010200000018020301000000006c020202000000006c020201010000004802010300000000d802010201000000480201010200000006020004000000002402000301000000240200020200000020011301000000000c011300010000006401120200000000900112010100000018011200020000004c01110300) ++ (wordPoly (nat_lit 32) (nat_lit 0x7211020200000000b41102010100000024110200020000004c11010300000000e41101020100000078110101020000000a110004000000003c110003010000003c110002020000000c1013010000000006101300010000001e1012020000000030101201010000000c101200020000001610110300000000421011020100000024101101020000000410100400000000181010030100000018101002020000001010030200000000181003010100000018100203000000004810020201000000241002010200000008100104000000003010010301000000301001020200000006100004010000000c1000030200000008031200000000002803110100) ++ (wordPoly (nat_lit 32) (nat_lit 0x613100001000000061302000000000020130101000000000c130100010000001013000200000000121300010100000010121200000000003a1211010000000024121100010000001e1210020000000030121001010000000c121000020000000812030000000000481202010000000024120200010000006412010200000000901201010100000018120100020000001812000300000000481200020100000024120001020000000a111300000000003a11120100000000241112000100000048111102000000007211110101000000181111000200000016111003000000004211100201000000241110010200000028110301000000001811030001) ++ wordPoly (nat_lit 2) (nat_lit 0xa131100000000000c13100100)))))

private theorem key33558784_slice0 : cauchyMapAt8 33558784 c4Blocks d2c3Map = poly304 := (CompiledRows.c4Check 33558784).trans (by decide +kernel)

private def poly305 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f100103010000002f1001020200000005100004010000000b100003020000000f031101000000000f031002000000001703100101000000170212010000000035021102000000004702110101000000170210030000000047021002010000002302100102000000070113010000000023011202000000002f0112010100000023011103000000006b011102010000002f0111010200000007011004000000002f011003010000002f0110020200000003001302000000000500130101000000070012030000000017001202010000000b0012010200000003001104000000001700110301000000170011020200000005001004010000000b00100302) ++ (wordPoly (nat_lit 32) (nat_lit 0x2b111102000000004d1111010100000017111100020000000d11100300000000291110020100000017111001020000000f110301000000003511020200000000471102010100000023110103000000006b110102010000002f1101010200000003110004000000001711000301000000171100020200000009101301000000000510130001000000151012020000000023101201010000000b101200020000000d101103000000002910110201000000171011010200000001101004000000000b101003010000000b101002020000000f1003020000000017100301010000001710020300000000471002020100000023100201020000000710010400) ++ wordPoly (nat_lit 21) (nat_lit 0x31311000000000009131001000000000513100001000000071301010000000003130002000000000513000101000000071212000000000021121101000000001712110001000000151210020000000023121001010000000b12100002000000171202010000000023120102000000002f12010101000000071200030000000017120002010000000b12000102000000031113000000000021111201000000001711120001)))

private theorem key33558784_slice1 : cauchyMapAt8 33558784 P5Blocks negD2c2Map = poly305 := (CompiledRows.P5Check 33558784).trans (by decide +kernel)

private def poly306 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf101103000000002f1011020100000017101101020000000310100400000000171010030100000017101002020000000f031101000000000f0301020000000017021201000000002f021102000000004702110101000000230202020000000017020103000000004702010201000000070113010000000027011202000000002f011201010000001f011103000000005f011102010000002f011101020000000f010302000000001701020300000000470102020100000007010104000000002f010103010000002f01010202000000030013020000000007001203000000001700120201000000030011040000000017001103010000001700110202) ++ (wordPoly (nat_lit 32) (nat_lit 0x31300020000000007121200000000001f1211010000000017121100010000000f121002000000001712100101000000171202010000000027120102000000002f120101010000000712000300000000171200020100000003111300000000001f1112010000000017111200010000002b11110200000000471111010100000017111100020000000f111003000000002f1110020100000017111001020000000f110301000000002f1102020000000047110201010000001f110103000000005f110102010000002f1101010200000003110004000000001711000301000000171100020200000003101301000000000f101202000000001710120101) ++ wordPoly (nat_lit 3) (nat_lit 0x31311000000000003131001000000000713010100)))

private theorem key33558784_slice2 : cauchyMapAt8 33558784 l5Blocks negL5Map = poly306 := (CompiledRows.l5Check 33558784).trans (by decide +kernel)

private def poly307 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xc11100102000000021013010000000004101201010000000c10110102)

private theorem key33558784_slice3 : cauchyMapAt8 33558784 P6m6N6Blocks W0Map = poly307 := (CompiledRows.P6m6N6Check 33558784).trans (by decide +kernel)

private def poly308 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc01130001000000180112020000000030011201010000001801120002000000080111030000000018011102010000001801110102000000200103020000000030010301010000003001020300000000900102020100000048010201020000001001010400000000600101030100000060010102020000000c01000401000000180100030200000008001302000000000c0013010100000008001203000000001800120201000000180012010200000002001104000000000c001103010000000c00110202000000080003030000000018000302010000000600020400000000240002030100000024000202020000000c000104010000001800010302) ++ (wordPoly (nat_lit 32) (nat_lit 0xc11000202000000071012020000000007101201010000000710110300000000171011020100000001101004000000000b101003010000000b10100202000000080312000000000008031101000000001803110001000000180302010000000020030102000000003003010101000000080300030000000018030002010000000602130000000000180212010000000024021200010000000c0211020000000024021101010000002402110002000000180203010000000048020202000000006c020201010000003002010300000000900201020100000048020101020000000602000400000000240200030100000024020002020000001001130100) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1300010100000007121101000000000b1211000100000007121002000000000b12100101000000081203000000000018120201000000002412020001000000181201020000000030120101010000001812010002000000081200030000000018120002010000001812000102000000021113000000000007111201000000000b111200010000000f111102000000002311110101000000171111000200000007111003000000001711100201000000081103010000000018110300010000000c110202000000002411020101000000241102000200000008110103000000001811010201000000181101010200000002110004000000000c11000301) ++ wordPoly (nat_lit 6) (nat_lit 0x2131100000000000113100100000000061302000000000010130101000000000c130100010000000813000200))))

private theorem key33558784_sum : mergeRows8 32 [poly304, poly305, poly306, poly307] = poly308 := by decide +kernel

private def poly309 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18010003020000003001000311000000180100032000000008001302000000000c001301010000000c0013011000000008001203000000001800120201000000180012021000000018001201020000003000120111000000180012012000000002001104000000000c001103010000000c001103100000000c0011020200000018001102110000000c001102200000000800030300000000180003020100000018000302100000000600020400000000240002030100000024000203100000002400020202000000480002021100000024000202200000000c000104010000000c00010410000000180001030200000030000103110000001800010320) ++ (wordPoly (nat_lit 32) (nat_lit 0x10011301000000000c011300010000000c011300100000001801120200000000300112010100000030011201100000001801120002000000300112001100000018011200200000000801110300000000180111020100000018011102100000001801110102000000300111011100000018011101200000002001030200000000300103010100000030010301100000003001020300000000900102020100000090010202100000004801020102000000900102011100000048010201200000001001010400000000600101030100000060010103100000006001010202000000c00101021100000060010102200000000c010004010000000c01000410) ++ (wordPoly (nat_lit 32) (nat_lit 0x20030102000000003003010101000000300301011000000008030003000000001803000201000000180300021000000006021300000000001802120100000000240212000100000024021200100000000c0211020000000024021101010000002402110110000000240211000200000048021100110000002402110020000000180203010000000048020202000000006c020201010000006c02020110000000300201030000000090020102010000009002010210000000480201010200000090020101110000004802010120000000060200040000000024020003010000002402000310000000240200020200000048020002110000002402000220) ++ (wordPoly (nat_lit 32) (nat_lit 0x24110200020000004811020011000000241102002000000008110103000000001811010201000000181101021000000018110101020000003011010111000000181101012000000002110004000000000c110003010000000c110003100000000c1100020200000018110002110000000c1100022000000007101202000000000710120101000000071012011000000007101103000000001710110201000000171011021000000001101004000000000b101003010000000b101003100000000b1010020200000017101002110000000b1010022000000008031200000000000803110100000000180311000100000018031100100000001803020100) ++ (wordPoly (nat_lit 32) (nat_lit 0x2412020010000000181201020000000030120101010000003012010110000000181201000200000030120100110000001812010020000000081200030000000018120002010000001812000210000000181200010200000030120001110000001812000120000000021113000000000007111201000000000b111200010000000b111200100000000f111102000000002311110101000000231111011000000017111100020000002f1111001100000017111100200000000711100300000000171110020100000017111002100000000811030100000000181103000100000018110300100000000c1102020000000024110201010000002411020110) ++ wordPoly (nat_lit 18) (nat_lit 0x2131100000000000113100100000000061302000000000010130101000000000c130100010000000c1301001000000008130002000000000c130001010000000c1300011000000007121101000000000b121100010000000b1211001000000007121002000000000b121001010000000b12100110000000081203000000000018120201000000002412020001))))))

private theorem key33558784_expand0 : expandPair8 0 poly308 = poly309 := by decide +kernel

private def poly310 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300030011100000018001201020000003000210102000000180030010200000006000204000000000e0011040000000008002004000000002400020310000000540011031000000030002003100000002400020301000000540011030100000030002003010000002400020220000000540011022000000030002002200000004800020211000000a80011021100000060002002110000002400020202000000540011020200000030002002020000000c000104100000000c001004100000000c000104010000000c00100401000000180001032000000018001003200000003000010311000000300010031100000018000103020000001800100302) ++ (wordPoly (nat_lit 32) (nat_lit 0x18010003200000003001000311000000180100030200000008001302000000001800220200000000180031020000000008004002000000000c00130110000000240022011000000024003101100000000c004001100000000c00130101000000240022010100000024003101010000000c0040010100000008000303000000002000120300000000280021030000000010003003000000001800030210000000600012021000000078002102100000003000300210000000180003020100000060001202010000007800210201000000300030020100000018001201200000003000210120000000180030012000000030001201110000006000210111) ++ (wordPoly (nat_lit 32) (nat_lit 0x30010203000000006801110300000000380120030000000090010202100000013801110210000000a80120021000000090010202010000013801110201000000a8012002010000004801020120000000a801110120000000600120012000000090010201110000015001110111000000c0012001110000004801020102000000a801110102000000600120010200000010010104000000001001100400000000600101031000000060011003100000006001010301000000600110030100000060010102200000006001100220000000c001010211000000c001100211000000600101020200000060011002020000000c010004100000000c01000401) ++ (wordPoly (nat_lit 32) (nat_lit 0x3001220100000000300131010000000010014001000000000c01130010000000240122001000000024013100100000000c014000100000000c01130001000000240122000100000024013100010000000c0140000100000020010302000000007801120200000000900121020000000038013002000000003001030110000000c001120110000000f00121011000000060013001100000003001030101000000c001120101000000f0012101010000006001300101000000180112002000000030012100200000001801300020000000300112001100000060012100110000003001300011000000180112000200000030012100020000001801300002) ++ (wordPoly (nat_lit 32) (nat_lit 0x54022002000000006c02020110000000fc0211011000000090022001100000006c02020101000000fc0211010100000090022001010000002402110020000000240220002000000048021100110000004802200011000000240211000200000024022000020000003002010300000000300210030000000090020102100000009002100210000000900201020100000090021002010000004802010120000000480210012000000090020101110000009002100111000000480201010200000048021001020000000602000400000000240200031000000024020003010000002402000220000000480200021100000024020002020000001001130100) ++ (wordPoly (nat_lit 32) (nat_lit 0x18030201000000003803110100000000200320010000000018031100100000001803200010000000180311000100000018032000010000002003010200000000200310020000000030030101100000003003100110000000300301010100000030031001010000000803000300000000180300021000000018030002010000000602130000000000120222000000000012023100000000000602400000000000180203010000000060021201000000007802210100000000300230010000000024021200100000004802210010000000240230001000000024021200010000004802210001000000240230000100000048020202000000009c02110200) ++ (wordPoly (nat_lit 32) (nat_lit 0x1811010102000000181110010200000002110004000000000c110003100000000c110003010000000c1100022000000018110002110000000c1100020200000007101202000000000f10210200000000071030020000000007101201100000000f10210110000000071030011000000007101201010000000f10210101000000071030010100000007101103000000000710200300000000171011021000000017102002100000001710110201000000171020020100000001101004000000000b101003100000000b101003010000000b1010022000000017101002110000000b10100202000000080312000000000010032100000000000803300000) ++ (wordPoly (nat_lit 32) (nat_lit 0x81121010000000018110300100000003c1112001000000030112100100000000c1130001000000018110300010000003c1112000100000030112100010000000c113000010000000c11020200000000081111020000000003112002000000002411020110000000241111011000000024110201010000002411110101000000241102002000000030111100200000000c11200020000000481102001100000060111100110000001811200011000000241102000200000030111100020000000c112000020000000811010300000000181101021000000018110102010000001811010120000000181110012000000030110101110000003011100111) ++ (wordPoly (nat_lit 32) (nat_lit 0x2812110100000000101220010000000024120200100000003c12110010000000181220001000000024120200010000003c121100010000001812200001000000181201020000000010121002000000003012010110000000241210011000000030120101010000002412100101000000181201002000000018121000200000003012010011000000301210001100000018120100020000001812100002000000081200030000000018120002100000001812000201000000181200012000000030120001110000001812000102000000021113000000000006112200000000000611310000000000021140000000000008110301000000001011120100) ++ wordPoly (nat_lit 17) (nat_lit 0x6130200000000000e13110000000000081320000000000010130101000000000e131001000000000c130100100000000c131000100000000c130100010000000c1310000100000008130002000000000c130001100000000c1300010100000008120300000000001812120000000000181221000000000008123000000000001812020100))))))))))

private theorem key33558784_expand4 : expandPair8 4 poly309 = poly310 := by decide +kernel

private def poly311 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24000230010000002400020220000000480002112000000024000220200000004800020211000000900002111100000048000220110000002400020202000000480002110200000024000220020000000c000104100000003000011310000000480001221000000030000131100000000c000140100000000c000104010000003000011301000000480001220100000030000131010000000c00014001000000180001032000000048000112200000004800012120000000180001302000000030000103110000009000011211000000900001211100000030000130110000001800010302000000480001120200000048000121020000001800013002) ++ (wordPoly (nat_lit 32) (nat_lit 0x480010212000000018001030200000003000100311000000900010121100000090001021110000003000103011000000180010030200000048001012020000004800102102000000180010300200000008000303000000001800031200000000180003210000000008000330000000001800030210000000300003111000000018000320100000001800030201000000300003110100000018000320010000000600020400000000180002130000000024000222000000001800023100000000060002400000000024000203100000006c000212100000006c00022110000000240002301000000024000203010000006c000212010000006c00022101) ++ (wordPoly (nat_lit 32) (nat_lit 0x540011220000000038001131000000000e001140000000005400110310000000fc00111210000000fc0011211000000054001130100000005400110301000000fc00111201000000fc0011210100000054001130010000005400110220000000a8001111200000005400112020000000a8001102110000015000111111000000a8001120110000005400110202000000a80011110200000054001120020000000c001004100000003000101310000000480010221000000030001031100000000c001040100000000c001004010000003000101301000000480010220100000030001031010000000c0010400100000018001003200000004800101220) ++ (wordPoly (nat_lit 32) (nat_lit 0x30002020200000006000200211000000c00020111100000060002020110000003000200202000000600020110200000030002020020000000800130200000000100013110000000008001320000000000c001301100000000c001310100000000c001301010000000c0013100100000020001203000000006000121200000000600012210000000020001230000000006000120210000000c00012111000000060001220100000006000120201000000c00012110100000060001220010000001800120120000000180012102000000030001201110000003000121011000000180012010200000018001210020000000e001104000000003800111300) ++ (wordPoly (nat_lit 32) (nat_lit 0x240022100100000028002103000000007800211200000000780021210000000028002130000000007800210210000000f00021111000000078002120100000007800210201000000f0002111010000007800212001000000300021012000000030002110200000006000210111000000600021101100000030002101020000003000211002000000080020040000000020002013000000003000202200000000200020310000000008002040000000003000200310000000900020121000000090002021100000003000203010000000300020030100000090002012010000009000202101000000300020300100000030002002200000006000201120) ++ (wordPoly (nat_lit 32) (nat_lit 0xc004010100000000c004001010000000c0040100100000018003102000000003000311100000000180031200000000024003101100000002400311010000000240031010100000024003110010000001000300300000000300030120000000030003021000000001000303000000000300030021000000060003011100000003000302010000000300030020100000060003011010000003000302001000000180030012000000018003010200000003000300111000000300030101100000018003001020000001800301002000000180022020000000030002211000000001800222000000000240022011000000024002210100000002400220101) ++ (wordPoly (nat_lit 32) (nat_lit 0xc0010102110000018001011111000000c0010120110000006001010202000000c00101110200000060010120020000000c010004100000003001001310000000480100221000000030010031100000000c010040100000000c010004010000003001001301000000480100220100000030010031010000000c010040010000001801000320000000480100122000000048010021200000001801003020000000300100031100000090010012110000009001002111000000300100301100000018010003020000004801001202000000480100210200000018010030020000000800400200000000100040110000000008004020000000000c00400110) ++ (wordPoly (nat_lit 32) (nat_lit 0x300102030000000090010212000000009001022100000000300102300000000090010202100000012001021110000000900102201000000090010202010000012001021101000000900102200100000048010201200000004801021020000000900102011100000090010210110000004801020102000000480102100200000010010104000000004001011300000000600101220000000040010131000000001001014000000000600101031000000120010112100000012001012110000000600101301000000060010103010000012001011201000001200101210100000060010130010000006001010220000000c0010111200000006001012020) ++ (wordPoly (nat_lit 32) (nat_lit 0x15001111011000000a801110102000000a80111100200000010011004000000004001101300000000600110220000000040011031000000001001104000000000600110031000000120011012100000012001102110000000600110301000000060011003010000012001101201000001200110210100000060011030010000006001100220000000c0011011200000006001102020000000c0011002110000018001101111000000c0011020110000006001100202000000c00110110200000060011020020000002001030200000000400103110000000020010320000000003001030110000000300103101000000030010301010000003001031001) ++ (wordPoly (nat_lit 32) (nat_lit 0x6001201020000000c001200111000000c00120101100000060012001020000006001201002000000100113010000000010011310000000000c011300100000000c011300010000007801120200000000f0011211000000007801122000000000c001120110000000c001121010000000c001120101000000c0011210010000001801120020000000300112001100000018011200020000006801110300000001380111120000000138011121000000006801113000000001380111021000000270011111100000013801112010000001380111020100000270011111010000013801112001000000a801110120000000a8011110200000015001110111) ++ (wordPoly (nat_lit 32) (nat_lit 0x60013001100000006001301010000000600130010100000060013010010000001801300020000000300130001100000018013000020000003001220100000000300122100000000024012200100000002401220001000000900121020000000120012111000000009001212000000000f001210110000000f001211010000000f001210101000000f0012110010000003001210020000000600121001100000030012100020000003801200300000000a801201200000000a8012021000000003801203000000000a8012002100000015001201110000000a801202010000000a8012002010000015001201101000000a8012020010000006001200120) ++ (wordPoly (nat_lit 32) (nat_lit 0x180200130000000024020022000000001802003100000000060200400000000024020003100000006c020012100000006c02002110000000240200301000000024020003010000006c020012010000006c020021010000002402003001000000240200022000000048020011200000002402002020000000480200021100000090020011110000004802002011000000240200020200000048020011020000002402002002000000100140010000000010014010000000000c014000100000000c014000010000003001310100000000300131100000000024013100100000002401310001000000380130020000000070013011000000003801302000) ++ (wordPoly (nat_lit 32) (nat_lit 0x480210012000000048021010200000009002100111000000900210101100000048021001020000004802101002000000180203010000000018020310000000004802020200000000900202110000000048020220000000006c020201100000006c020210100000006c020201010000006c0202100100000030020103000000009002011200000000900201210000000030020130000000009002010210000001200201111000000090020120100000009002010201000001200201110100000090020120010000004802010120000000480201102000000090020101110000009002011011000000480201010200000048020110020000000602000400) ++ (wordPoly (nat_lit 32) (nat_lit 0x9002200110000000900220101000000090022001010000009002201001000000240220002000000048022000110000002402200002000000060213000000000060021201000000006002121000000000240212001000000024021200010000009c0211020000000138021111000000009c02112000000000fc02110110000000fc02111010000000fc02110101000000fc021110010000002402110020000000480211001100000024021100020000003002100300000000900210120000000090021021000000003002103000000000900210021000000120021011100000009002102010000000900210020100000120021011010000009002102001) ++ (wordPoly (nat_lit 32) (nat_lit 0x180302100000000020030102000000004003011100000000200301200000000030030101100000003003011010000000300301010100000030030110010000000803000300000000180300120000000018030021000000000803003000000000180300021000000030030011100000001803002010000000180300020100000030030011010000001803002001000000060240000000000012023100000000003002300100000000300230100000000024023000100000002402300001000000120222000000000078022101000000007802211000000000480221001000000048022100010000005402200200000000a8022011000000005402202000) ++ (wordPoly (nat_lit 32) (nat_lit 0xb10100301000000231010120100000023101021010000000b101030010000000b1010022000000017101011200000000b1010202000000017101002110000002f1010111100000017101020110000000b1010020200000017101011020000000b101020020000000803300000000000100321000000000020032001000000002003201000000000180320001000000018032000010000000803120000000000380311010000000038031110000000001803110010000000180311000100000020031002000000004003101100000000200310200000000030031001100000003003101010000000300310010100000030031010010000001803020100) ++ (wordPoly (nat_lit 32) (nat_lit 0x17102002100000002f10201110000000171020201000000017102002010000002f10201101000000171020200100000007101202000000000f1012110000000007101220000000000710120110000000071012101000000007101201010000000710121001000000071011030000000017101112000000001710112100000000071011300000000017101102100000002f10111110000000171011201000000017101102010000002f101111010000001710112001000000011010040000000007101013000000000b10102200000000071010310000000001101040000000000b10100310000000231010121000000023101021100000000b10103010) ++ (wordPoly (nat_lit 32) (nat_lit 0xc110030100000000c11000301000000241100120100000024110021010000000c110030010000000c1100022000000018110011200000000c110020200000001811000211000000301100111100000018110020110000000c1100020200000018110011020000000c1100200200000007103002000000000f10301100000000071030200000000007103001100000000710301010000000071030010100000007103010010000000f102102000000001f102111000000000f102120000000000f102101100000000f102110100000000f102101010000000f102110010000000710200300000000171020120000000017102021000000000710203000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1102200000000024110201100000002411021010000000241102010100000024110210010000002411020020000000481102001100000024110200020000000811010300000000181101120000000018110121000000000811013000000000181101021000000030110111100000001811012010000000181101020100000030110111010000001811012001000000181101012000000018110110200000003011010111000000301101101100000018110101020000001811011002000000021100040000000008110013000000000c11002200000000081100310000000002110040000000000c1100031000000024110012100000002411002110) ++ (wordPoly (nat_lit 32) (nat_lit 0x71120110000000003112020000000000c1120002000000018112000110000000c112000020000000211130000000000101112010000000010111210000000003c111200100000003c11120001000000081111020000000010111111000000000811112000000000241111011000000024111110100000002411110101000000241111100100000030111100200000006011110011000000301111000200000018111001200000001811101020000000301110011100000030111010110000001811100102000000181110100200000008110301000000000811031000000000181103001000000018110300010000000c110202000000001811021100) ++ (wordPoly (nat_lit 32) (nat_lit 0x3012011010000000301201010100000030120110010000001812010020000000301201001100000018120100020000000812000300000000181200120000000018120021000000000812003000000000181200021000000030120011100000001812002010000000181200020100000030120011010000001812002001000000181200012000000018120010200000003012000111000000301200101100000018120001020000001812001002000000021140000000000006113100000000000c113000100000000c11300001000000061122000000000008112101000000000811211000000000301121001000000030112100010000000311200200) ++ (wordPoly (nat_lit 32) (nat_lit 0xc130001010000000c130010010000000812300000000000181221000000000010122001000000001012201000000000181220001000000018122000010000001812120000000000281211010000000028121110000000003c121100100000003c121100010000001012100200000000201210110000000010121020000000002412100110000000241210101000000024121001010000002412101001000000181210002000000030121000110000001812100002000000081203000000000018120201000000001812021000000000241202001000000024120200010000001812010200000000301201110000000018120120000000003012010110) ++ wordPoly (nat_lit 16) (nat_lit 0x8132000000000000e131100000000000e131001000000000e131010000000000c131000100000000c131000010000000613020000000000101301010000000010130110000000000c130100100000000c130100010000000813000200000000101300110000000008130020000000000c130001100000000c13001010)))))))))))))))))))))))

private theorem key33558784_expand2 : expandPair8 2 poly310 = poly311 := by decide +kernel

private theorem key33558784_positive : allNonneg8 (expandPair8 6 poly311) = true := by decide +kernel

private theorem key33558784_sign : coefficientCheck8 poly308 = true := checkFull key33558784_expand0 key33558784_expand4 key33558784_expand2 key33558784_positive

private theorem key33558784 : checkKey 33558784 = true :=
  checkSlices key33558784_slice0 key33558784_slice1 key33558784_slice2 key33558784_slice3 key33558784_sum key33558784_sign

private def poly312 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x12001010201000000c0010101110000000c010004000000003001000310000000300100030100000060010002110000001200130100000000060013001000000048001202000000002800120110000000480012010100000012001200110000003c001103000000003a0011021000000078001102010000004e0011011100000006001004000000001000100310000000180010030100000024001002110000001800030200000000180003011000000024000203000000004800020210000000480002020100000036000201110000000c0001040000000030000103100000003000010301000000600001021100000006000004100000001200000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x480210010100000012021000110000006c020201000000002402020010000000d80201020000000090020101100000009002010101000000240201001100000024020003000000004802000210000000480200020100000036020001110000000c01130000000000900112010000000020011200100000003001120001000000e4011102000000007401110110000000f0011101010000003c0111001100000030011003000000003c011002100000006001100201000000480110011100000030010301000000001001030010000000d8010202000000009001020110000000900102010100000024010200110000009001010300000000c801010210) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1011001100000018101003000000000a10100210000000301010020100000012101001110000001810030100000000081003001000000048100202000000002a10020110000000481002010100000012100200110000003010010300000000341001021000000060100102010000003c1001011100000006100004000000000e1000031000000018100003010000001e1000021100000018031100000000001803100100000000080310001000000030030101000000001003010010000000180300020000000018030001100000002402120000000000b4021101000000002402110010000000480211000100000048021002000000003002100110) ++ (wordPoly (nat_lit 32) (nat_lit 0x301201000100000048120002000000001c1200011000000048120001010000000c1200001100000024111200000000007211110100000000101111001000000030111100010000004211100200000000121110011000000048111001010000000c111000110000001811030000000000b4110201000000001e110200100000004811020001000000e4110102000000005c11010110000000f01101010100000030110100110000003c110003000000002e1100021000000078110002010000003c110001110000000610130000000000301012010000000006101200100000001810120001000000421011020000000014101101100000004810110101) ++ wordPoly (nat_lit 11) (nat_lit 0x6131000000000000c13010000000000121300010000000004130000100000002412110000000000301210010000000004121000100000001812100001000000241202000000000090120101000000001812010010)))))

private theorem key33558785_slice0 : cauchyMapAt8 33558785 c4Blocks d2c3Map = poly312 := (CompiledRows.c4Check 33558785).trans (by decide +kernel)

private def poly313 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f0111010100000017011100110000002f011003000000002b011002100000005f011002010000003b011001110000002f0102011000000047010102100000002f010101110000000f010003100000001701000211000000050013010000000001001300100000001700120200000000130012011000000017001201010000000500120011000000170011030000000021001102100000002f00110201000000230011011100000005001004000000000b0010031000000017001003010000001d001002110000000700030110000000170002021000000011000201110000000f00010310000000170001021100000001000004100000000500000311) ++ (wordPoly (nat_lit 32) (nat_lit 0xb10100300000000071010021000000017101002010000000b1010011100000017100301000000004710020200000000051002011000000047100201010000002f100103000000000b100102100000005f1001020100000017100101110000000510000400000000011000031000000017100003010000000b100002110000001703100100000000070310001000000007030001100000004702110100000000170211001000000047021002000000002302100110000000470210010100000011021000110000002f02010110000000170200021000000011020001110000002f011201000000000f011200100000006b011102000000004301110110) ++ (wordPoly (nat_lit 32) (nat_lit 0x17121100000000002312100100000000031210001000000017121000010000002f1201010000000017120002000000000312000110000000171200010100000017111200000000004d1111010000000007111100100000002f1111000100000029111002000000000f111001100000002f111001010000000b1110001100000047110201000000006b110102000000000f110101100000005f11010101000000171100030000000007110002100000002f110002010000000b11000111000000051013000000000023101201000000000110120010000000171012000100000029101102000000000d101101100000002f101101010000000b10110011) ++ wordPoly (nat_lit 2) (nat_lit 0x5131000000000000513000100))))

private theorem key33558785_slice1 : cauchyMapAt8 33558785 P5Blocks negD2c2Map = poly313 := (CompiledRows.P5Check 33558785).trans (by decide +kernel)

private def poly314 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1702110010000000170210011000000047020102000000002f0201011000000017020002100000002f011201000000000f011200100000005f011102000000003f011101100000005f0111010100000017011100110000001f01100210000000170110011100000047010202000000002f010201100000002f010103000000004f010102100000005f010102010000002f010101110000000f0100031000000017010002110000001700120200000000170012011000000017001103000000001f001102100000002f00110201000000230011011100000007001003100000000b0010021100000017000202100000000f000103100000001700010211) ++ (wordPoly (nat_lit 32) (nat_lit 0x471111010000000003111100100000002f111100010000002f1110020000000003111001100000002f11100101000000471102010000000017110200100000005f1101020000000037110101100000005f11010101000000171101001100000017110003000000001b110002100000002f110002010000001711000111000000171012010000000007101200100000002f101102000000000b101101100000002f101101010000000b10110011000000171010030000000003101002100000002f101002010000000b1010011100000017100201100000001f10010210000000171001011100000007100003100000000b100002110000004702110100) ++ wordPoly (nat_lit 7) (nat_lit 0x171211000000000017121001000000002f120101000000000f1201001000000017120002000000000f120001100000001711120000)))

private theorem key33558785_slice2 : cauchyMapAt8 33558785 l5Blocks negL5Map = poly314 := (CompiledRows.l5Check 33558785).trans (by decide +kernel)

private def poly315 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x61110010100000004101201000000000610110101000000060110011100000004001201100000000600110111)

private theorem key33558785_slice3 : cauchyMapAt8 33558785 P6m6N6Blocks W0Map = poly315 := (CompiledRows.P6m6N6Check 33558785).trans (by decide +kernel)

private def poly316 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240102001100000060010103000000003001010210000000c00101020100000060010101110000000c010004000000001001000310000000300100030100000030010002110000000c001301000000000400130010000000180012020000000030001201010000000c001200110000000c00110300000000070011021000000018001102010000000c00110111000000030010031000000005001002110000001800030200000000100003011000000024000203000000001800020210000000480002020100000024000201110000000c0001040000000010000103100000003000010301000000300001021100000004000004100000000c00000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x100301001000000018030002000000001003000110000000240212000000000024021101000000000b0211001000000048021100010000000b021001100000006c020201000000002402020010000000900201020000000030020101100000009002010101000000240201001100000024020003000000001802000210000000480200020100000024020001110000000c011300000000003001120100000000300112000100000018011102000000000f0111011000000030011101010000000c011100110000000f01100210000000050110011100000030010301000000001001030010000000900102020000000030010201100000009001020101) ++ (wordPoly (nat_lit 32) (nat_lit 0x1111100101000000181103000000000024110201000000000611020010000000481102000100000018110102000000001411010110000000301101010100000018110100110000000c110003000000000a1100021000000018110002010000001811000111000000071012010000000003101200100000001710110200000000051011011000000011101101010000000b101100110000000b1010030000000001101002100000001710100201000000051010011100000008100300100000000c10020110000000121002001100000008100102100000000c100101110000000410000310000000061000021100000018031100000000003003010100) ++ wordPoly (nat_lit 19) (nat_lit 0xc130100000000000c1300010000000004130000100000000b121100000000000b1210010000000024120200000000003012010100000000081201001000000030120100010000001812000200000000081200011000000030120001010000000c120000110000000b11120000000000231111010000000004111100100000002f1111000100000017111002000000000111100110))))

private theorem key33558785_sum : mergeRows8 32 [poly312, poly313, poly314, poly315] = poly316 := by decide +kernel

private theorem key33558785_sign : coefficientCheck8 poly316 = true := by decide +kernel

private theorem key33558785 : checkKey 33558785 = true :=
  checkSlices key33558785_slice0 key33558785_slice1 key33558785_slice2 key33558785_slice3 key33558785_sum key33558785_sign

private def poly317 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x36020001100000000602000020000000180112000000000078011101000000003c01110010000000300110020000000048011001100000000801100020000000480102010000000024010200100000009001010200000000c0010101100000001801010020000000180100030000000060010002100000002001000120000000240012010000000012001200100000003c001102000000004e001101100000000a001100200000000c0010030000000024001002100000000c0010012000000024000202000000003600020110000000060002002000000018000103000000006000010210000000200001012000000012000003100000001000000220) ++ (wordPoly (nat_lit 32) (nat_lit 0x181201000000000024120001000000000c12000010000000181111000000000024111001000000000c111000100000002411020000000000781101010000000030110100100000003c110002000000003c1100011000000004110000200000000c1012000000000024101101000000000c101100100000001810100200000000121010011000000002101000200000002410020100000000121002001000000030100102000000003c1001011000000004100100200000000c100003000000001e100002100000000610000120000000240211000000000024021001000000001202100010000000480201010000000024020100100000002402000200) ++ wordPoly (nat_lit 1) (nat_lit 0xc12100000)))

private theorem key33558786_slice0 : cauchyMapAt8 33558786 c4Blocks d2c3Map = poly317 := (CompiledRows.c4Check 33558786).trans (by decide +kernel)

private def poly318 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb10100110000000011010002000000023100201000000002f1001020000000017100101100000000b100003000000000b1000021000000001100001200000002302100100000000110210001000000011020001100000002f0111010000000017011100100000002f011002000000003b0110011000000007011000200000002f01010110000000170100021000000007010001200000000b0012010000000005001200100000001700110200000000230011011000000003001100200000000b001003000000001d00100210000000090010012000000011000201100000001700010210000000070001012000000005000003100000000300000220) ++ wordPoly (nat_lit 12) (nat_lit 0xb121000000000000b12000100000000171111000000000017111001000000000b111000100000002f1101010000000017110002000000000b110001100000000b1012000000000017101101000000000b101100100000000b10100200))

private theorem key33558786_slice1 : cauchyMapAt8 33558786 P5Blocks negD2c2Map = poly318 := (CompiledRows.P5Check 33558786).trans (by decide +kernel)

private def poly319 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x171111000000000017111001000000002f1101010000000017110100100000001711000200000000171100011000000017101101000000000b1011001000000017101002000000000b1010011000000017100101100000000b100002100000002f01110100000000170111001000000017011001100000002f010102000000002f010101100000000701010020000000170100021000000007010001200000001700110200000000230011011000000003001100200000000b001002100000000300100120000000170001021000000007000101200000000300000220)

private theorem key33558786_slice2 : cauchyMapAt8 33558786 l5Blocks negL5Map = poly319 := (CompiledRows.l5Check 33558786).trans (by decide +kernel)

private theorem key33558786_slice3 : cauchyMapAt8 33558786 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558786).trans (by decide +kernel)

private def poly320 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48020101000000002402010010000000240200020000000024020001100000000602000020000000180112000000000018011101000000000c011100100000000b011001100000004801020100000000240102001000000060010102000000006001010110000000100101002000000018010003000000003001000210000000100100012000000018001201000000000c001200100000000c0011020000000006001101100000000200110020000000050010021000000001001001200000002400020200000000240002011000000006000200200000001800010300000000300001021000000010000101200000000c000003100000000800000220) ++ wordPoly (nat_lit 21) (nat_lit 0x181201000000000018120001000000000c1200001000000017111100000000000b111001000000002411020000000000181101010000000018110100100000000c11000200000000181100011000000004110000200000000b101101000000000b101100100000000b10100200000000051010011000000012100200100000000c100101100000000410010020000000061000021000000004100001200000002402110000))

private theorem key33558786_sum : mergeRows8 32 [poly317, poly318, poly319, poly3] = poly320 := by decide +kernel

private theorem key33558786_sign : coefficientCheck8 poly320 = true := by decide +kernel

private theorem key33558786 : checkKey 33558786 = true :=
  checkSlices key33558786_slice0 key33558786_slice1 key33558786_slice2 key33558786_slice3 key33558786_sum key33558786_sign

private def poly321 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x40010031000000012001003010000000c0010021100000018001002020000000c0010011200000020000311000000001800031001000000100003020000000018000301100000001800030101000000100003001100000036000212000000009000021101000000240002100200000012000203000000002a00020210000000480002020100000054000201110000002400020102000000120002001200000018000113000000006c000112010000006000011102000000100001031000000024000103010000003800010211000000300001020200000030000101120000000c00001301000000180000120200000008000003110000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x24010100120000001601001300000000600100120100000054010011020000000e010003100000002401000301000000300100021100000030010002020000002a010001120000000800131000000000160013010000000006001300100000000c0013000100000020001211000000001e00121001000000380012020000000016001201100000006c00120101000000100012001100000018001200020000002200111200000000420011110100000018001110020000001e001103000000000c001102100000009000110201000000180011011100000060001101020000000c00110012000000060010130000000018001012010000001800101102) ++ (wordPoly (nat_lit 32) (nat_lit 0x26011101100000017401110101000000240111001100000060011100020000002601101200000000540110110100000024011010020000001801100300000000140110021000000072011002010000002801100111000000480110010200000012011000120000001801031000000000400103010000000010010300100000001801030001000000a8010211000000006c01021001000000a201020200000000660102011000000120010201010000003c010200110000002401020002000000940101120000000150010111010000004801011002000000480101030000000050010102100000014401010201000000a001010111000000c001010102) ++ (wordPoly (nat_lit 32) (nat_lit 0x72021001010000001c02100011000000180210000200000010020300000000003602021000000000a2020201000000001e020200100000004802020001000000b0020111000000006c02011001000000a8020102000000006002010110000001440201010100000038020100110000003002010002000000360200120000000084020011010000001802001002000000120200030000000024020002100000005402000201000000480200011100000030020001020000000c02000012000000160113000000000026011210000000009c0112010000000016011200100000006c011200010000005e011111000000005a01111001000000b601110200) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a100012010000002410001102000000061000031000000012100003010000001410000211000000181000020200000012100001120000001e031100000000000c031010000000001803100100000000060310001000000012031000010000001203020000000000180301100000000048030101000000000c0301001000000024030100010000001e0300110000000012030010010000001203000200000000120300011000000024030001010000000c0300001100000038021200000000003002111000000000b602110100000000180211001000000090021100010000002e02101100000000360210100100000038021002000000001c02100110) ++ (wordPoly (nat_lit 32) (nat_lit 0x3610110200000000011011011000000066101101010000001810110002000000061010120000000006101011010000000c10100300000000011010021000000036101002010000000310100111000000241010010200000010100310000000001810030100000000081003001000000018100300010000003c100211000000004810021001000000361002020000000024100201100000006c100201010000002410020011000000241002000200000034100112000000007810011101000000301001100200000018100103000000001c100102100000006c100102010000003810010111000000481001010200000018100100120000000a10001300) ++ (wordPoly (nat_lit 32) (nat_lit 0x341110020000000001111001100000006011100101000000181110000200000020110300000000003c11021000000000a8110201000000001e11020010000000901102000100000078110111000000007811011001000000b01101020000000034110101100000015011010101000000301101001100000060110100020000002e11001200000000601100110100000024110010020000001e11000300000000121100021000000084110002010000002411000111000000541100010200000012110000120000000a1013000000000008101210000000002e10120100000000061012001000000024101200010000000a101111000000000610111001) ++ wordPoly (nat_lit 30) (nat_lit 0x81310000000000018130100000000000a13001000000000161300010000000006130000100000000c130000010000002e1211000000000008121010000000002e1210010000000006121000100000001e121000010000003612020000000000341201100000000094120101000000001c120100100000006c120100010000002e120011000000002a1200100100000036120002000000001c120001100000006012000101000000141200001100000018120000020000002c111200000000000c111110000000007611110100000000021111001000000054111100010000000a111011000000000611101001))))))))

private theorem key33558800_slice0 : cauchyMapAt8 33558800 c4Blocks d2c3Map = poly321 := (CompiledRows.c4Check 33558800).trans (by decide +kernel)

private def poly322 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f0101100200000023010102100000004701010111000000170101001200000003010013000000001701001201000000170100110200000003010003100000000f010002110000000b010001120000000300130100000000030013001000000001001211000000000f00120200000000110012011000000017001201010000000f00120011000000050011120000000005001111010000000b001103000000000f001102100000002f001102010000001f0011011100000017001101020000000b0011001200000003001013000000000500101201000000030010031000000011001003010000000b0010021100000017001002020000000b00100112) ++ (wordPoly (nat_lit 32) (nat_lit 0x17020010020000000f020002100000001f020001110000000b02000012000000030113000000000005011210000000003301120100000000150112001000000017011200010000000d011111000000000501111001000000530111020000000023011101100000009b01110101000000230111001100000017011100020000000d011012000000000b0110110100000017011003000000000b011002100000007101100201000000170110011100000047011001020000000b011000120000000f010310000000000f010300100000003501021100000000470102100100000035010201100000002f0102001100000023010112000000006b01011101) ++ (wordPoly (nat_lit 32) (nat_lit 0x5100012010000001110000301000000041000021100000017100002020000000b0311000000000017031001000000001103100001000000170301100000000017030100100000000b0300110000000011030010010000000b030001100000000b030000110000000f02120000000000030211100000000053021101000000000f021100100000002f02110001000000070210110000000037021002000000000b0210011000000071021001010000000b0210001100000017021000020000002f020210000000002f0202001000000047020111000000005f0201100100000047020101100000003f020100110000000f020012000000002f02001101) ++ (wordPoly (nat_lit 32) (nat_lit 0xb110011010000000b110003000000002f110002010000001711000102000000031013000000000001101210000000001d1012010000000001101200100000001710120001000000071011110000000005101110010000001f101102000000000210110110000000411011010100000017101100020000000510101200000000051010110100000005101003000000001d1010020100000017101001020000000f1003010000000005100211000000002f1002020000000047100201010000000b100112000000000b10011101000000171001030000000004100102100000005f1001020100000008100101110000002f100101020000000310001300) ++ (wordPoly (nat_lit 32) (nat_lit 0x251210010000000003121000100000001d121000010000000b1201100000000023120101000000000b12010010000000071200110000000005120010010000000f1200020000000005120001100000001712000101000000031200001100000013111200000000000311111000000000431111010000000003111100100000003b11110001000000071110110000000005111010010000002311100200000000471110010100000017111000020000000511021000000000351102010000000005110200100000000f110111000000000b11011001000000471101020000000003110101100000006b1101010100000007110100110000000711001200) ++ wordPoly (nat_lit 6) (nat_lit 0x71310000000000003130010000000000313000100000000031300001000000017121100000000000112101000))))))

private theorem key33558800_slice1 : cauchyMapAt8 33558800 P5Blocks negD2c2Map = poly322 := (CompiledRows.P5Check 33558800).trans (by decide +kernel)

private def poly323 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf010002110000000b01000112000000030013100000000003001301000000000300130010000000130012110000000017001210010000000f001202000000000f0012011000000017001201010000000f001200110000000f001112000000002f0011110100000017001110020000000b001103000000000b001102100000002f00110201000000170011011100000017001101020000000b001100120000000f000311000000000f000301100000001700021200000000470002110100000017000202100000002f0002011100000007000113000000002f000112010000002f0001110200000007000103100000001f000102110000001700010112) ++ (wordPoly (nat_lit 32) (nat_lit 0x37011201000000000f0112001000000017011200010000003b0111110000000047011110010000004b0111020000000023011101100000008f01110101000000270111001100000017011100020000000f011012000000002f0110110100000017011010020000000f011002100000001f011001110000000b011000120000000f0103010000000047010211000000002f010202000000002f01020110000000470102010100000037010112000000008f01011101000000170101030000000027010102100000005f010102010000004f010101110000002f010101020000000301001300000000170100120100000017010011020000000301000310) ++ (wordPoly (nat_lit 32) (nat_lit 0x3100013000000001710001201000000171000110200000003100003100000000f100002110000000b100001120000000b031100000000000b031010000000000b0310001000000017030101000000000b030011000000000b030001100000000f0212000000000023021110000000004b0211010000000013021100100000002f021100010000001f021011000000002f021010010000001f021001100000001f021000110000002f020201000000004702011100000000370201020000000027020101100000005f020101010000000f020012000000002f020011010000000f020002100000001f0200011100000003011300000000001701121000) ++ (wordPoly (nat_lit 32) (nat_lit 0xb1100030000000013110002100000002f11000201000000271100011100000017110001020000000b110000120000000310130000000000031012100000000017101201000000001710120001000000231011020000000008101101100000004710110101000000081011001100000017101100020000000b1010030000000004101002100000002f10100201000000081010011100000017101001020000000f100310000000000f100300100000002f1002110000000047100210010000002f100201100000002f100200110000001f100112000000005f100111010000002f100110020000001f100102100000003f100101110000001710010012) ++ (wordPoly (nat_lit 32) (nat_lit 0x37120101000000000f120100100000002f120100010000001b1200110000000017120010010000000f12000200000000131200011000000017120001010000000f12000011000000171112000000000007111110000000003f1111010000000003111100100000002f111100010000001f1110020000000004111001100000002f111001010000000f110300000000002f1102100000000047110201000000001711020010000000471102000100000057110111000000005f11011001000000471101020000000037110101100000008f110101010000002f110100110000002f110100020000001b1100120000000047110011010000001711001002) ++ wordPoly (nat_lit 10) (nat_lit 0x713010000000000031300100000000003130001000000000313000010000000131211000000000003121010000000000f12100100000000031210001000000017120200000000001f12011000))))))

private theorem key33558800_slice2 : cauchyMapAt8 33558800 l5Blocks negL5Map = poly323 := (CompiledRows.l5Check 33558800).trans (by decide +kernel)

private theorem key33558800_slice3 : cauchyMapAt8 33558800 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558800).trans (by decide +kernel)

private def poly324 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30001101020000000b001100120000000200101300000000120010120100000018001011020000001000031100000000180003100100000010000302000000000800030110000000180003010100000010000300110000001e000212000000004800021101000000240002100200000012000203000000001200020210000000480002020100000024000201110000002400020102000000120002001200000010000113000000003c000112010000003000011102000000080001031000000024000103010000001800010211000000300001020200000018000101120000000c00001301000000180000120200000008000003110000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x180101100200000030010103000000000401010210000000e401010201000000080101011100000090010101020000000c010100120000000e01001300000000300100120100000024010011020000000601000310000000240100030100000010010002110000003001000202000000120100011200000004001310000000000e0013010000000001001300100000000c001300010000000a00121100000000060012100100000018001202000000000b001201100000003c001201010000000f0012001100000018001200020000000c001112000000000c0011110100000006001103000000000f0011021000000030001102010000001f00110111) ++ (wordPoly (nat_lit 32) (nat_lit 0x5402000201000000080200011100000030020001020000000e01130000000000080112100000000030011201000000000f011200100000003c0112000100000014011111000000000c0111100100000016011102000000002101110110000000480111010100000027011100110000003001110002000000080110120000000018011011010000000c0110100200000007011002100000000f0110011100000005011000120000000801031000000000300103010000000018010300010000002a0102110000000024010210010000007201020200000000d8010201010000000c01020011000000240102000200000038010112000000005401011101) ++ (wordPoly (nat_lit 32) (nat_lit 0x30030101000000000b03010010000000240301000100000006030011000000001203000200000000050300011000000024030001010000001802120000000000080211100000000016021101000000000b021100100000003002110001000000060210110000000006021010010000000f021001100000000f021000110000001002030000000000060202100000000072020201000000001102020010000000480202000100000020020111000000000c0201100100000070020102000000000f02010110000000e402010101000000070201001100000030020100020000001602001200000000240200110100000012020003000000000402000210) ++ (wordPoly (nat_lit 32) (nat_lit 0xd10110200000000081011011000000023101101010000000810110011000000171011000200000005101003000000000210100210000000171010020100000004101001110000000b10100102000000081003010000000007100300100000001810030001000000061002110000000006100202000000000b1002011000000024100201010000000b10020011000000241002000200000008100112000000000c100111010000000c10010201000000181001010200000002100013000000000c100012010000000c10001102000000021000031000000008100002110000000610000112000000060311000000000005031000100000001203020000) ++ (wordPoly (nat_lit 32) (nat_lit 0x511110010000000171111000100000002111011000000000f1110020000000002111001100000001711100101000000101103000000000006110210000000002a11020100000000481102000100000010110111000000000c11011001000000201101020000000007110101100000005411010101000000071101001100000030110100020000000a110012000000000c110011010000000c1100100200000006110003000000000111000210000000241100020100000003110001110000002411000102000000061100001200000002101300000000000210121000000000071012010000000004101200100000000b101200010000000210111100) ++ wordPoly (nat_lit 20) (nat_lit 0x101301000000000002130010000000000e1300010000000001130000100000000c1300000100000002121100000000000212101000000000071210010000000001121000100000001e12020000000000081201100000000038120101000000003c120100010000000a120011000000000c1200100100000016120002000000000212000110000000301200010100000018120000020000000d11110100)))))))

private theorem key33558800_sum : mergeRows8 32 [poly321, poly322, poly323, poly3] = poly324 := by decide +kernel

private def poly325 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48000202010000005a0002021000000024000201020000006c00020111000000480002012000000012000200120000002400020021000000120002003000000010000113000000003c000112010000003c0001121000000030000111020000006000011111000000300001112000000024000103010000002c000103100000003000010202000000780001021100000048000102200000001800010112000000300001012100000018000101300000000c000013010000000c00001310000000180000120200000030000012110000001800001220000000080000031100000008000003200000000c0000021200000018000002210000000c00000230) ++ (wordPoly (nat_lit 32) (nat_lit 0xc001111010000000c001111100000000600110300000000300011020100000020001102100000003000110102000000400011011100000010001101200000000b0011001200000017001100210000000b00110030000000020010130000000012001012010000001200101210000000180010110200000030001011110000001800101120000000100003110000000018000310010000001800031010000000100003020000000018000301010000002000030110000000100003001100000010000300200000001e00021200000000480002110100000048000211100000002400021002000000480002101100000024000210200000001200020300) ++ (wordPoly (nat_lit 32) (nat_lit 0x98010101200000000c0101001200000018010100210000000c010100300000000e010013000000003001001201000000300100121000000024010011020000004801001111000000240100112000000024010003010000002a0100031000000030010002020000007001000211000000400100022000000012010001120000002401000121000000120100013000000004001310000000000e001301000000000c001300010000000a001300100000000a001211000000000600121001000000060012101000000018001202000000003c0012010100000030001201100000001800120002000000200012001100000008001200200000000c00111200) ++ (wordPoly (nat_lit 32) (nat_lit 0x18011010110000000c0110102000000007011002100000000f011001110000000f0110012000000005011000120000000b01100021000000050110003000000008010310000000003001030100000000180103000100000018010300100000002a01021100000000240102100100000024010210100000007201020200000000d801020101000000d8010201100000002401020002000000540102001100000030010200200000003801011200000000540101110100000054010111100000001801011002000000300101101100000018010110200000003001010300000000e401010201000000e80101021000000090010101020000012801010111) ++ (wordPoly (nat_lit 32) (nat_lit 0xe402010101000000d4020101100000003002010002000000580201001100000028020100200000001602001200000000240200110100000024020011100000001202000300000000540200020100000058020002100000003002000102000000680200011100000038020001200000000e01130000000000080112100000000030011201000000003c011200010000002c0112001000000014011111000000000c011110010000000c011110100000001601110200000000480111010100000026011101100000003001110002000000380111001100000008011100200000000801101200000000180110110100000018011011100000000c01101002) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1000012100000006100001300000000603110000000000050310001000000012030200000000003003010100000000240301000100000018030100100000000603001100000000120300020000000024030001010000001e03000110000000180212000000000008021110000000001602110100000000300211000100000024021100100000000602101100000000060210100100000006021010100000000f021001100000000f021000110000000f021000200000001002030000000000060202100000000072020201000000004802020001000000360202001000000020020111000000000c020110010000000c020110100000007002010200) ++ (wordPoly (nat_lit 32) (nat_lit 0x15101002100000000b1010010200000013101001110000000710100120000000081003010000000018100300010000001010030010000000061002110000000006100202000000002410020101000000181002011000000024100200020000003c10020011000000181002002000000008100112000000000c100111010000000c100111100000000c100102010000000c1001021000000018100101020000003010010111000000181001012000000002100013000000000c100012010000000c100012100000000c1000110200000018100011110000000c100011200000000210000310000000081000021100000008100002200000000610000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x3011010002000000581101001100000028110100200000000a110012000000000c110011010000000c110011100000000c1100100200000018110010110000000c1100102000000006110003000000002411000201000000221100021000000024110001020000004411000111000000201100012000000006110000120000000c1100002100000006110000300000000210130000000000021012100000000007101201000000000b10120001000000071012001000000002101111000000000d1011020000000023101101010000001b10110110000000171011000200000027101100110000000f1011002000000005101003000000001710100201) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e12020000000000081201100000000038120101000000003c120100010000003c120100100000000a120011000000000c120010010000000c120010100000001612000200000000301200010100000032120001100000001812000002000000301200001100000018120000200000000d1111010000000017111100010000001d1111001000000002111011000000000f1110020000000017111001010000001511100110000000101103000000000006110210000000002a110201000000004811020001000000481102001000000010110111000000000c110110010000000c11011010000000201101020000000054110101010000004c11010110) ++ wordPoly (nat_lit 9) (nat_lit 0x101301000000000002130010000000000e130001000000000c130000010000000a130000100000000212110000000000021210100000000007121001000000000112100010))))))))))

private theorem key33558800_expand0 : expandPair8 0 poly324 = poly325 := by decide +kernel

private def poly326 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3000011120000000480010112000000060000111110000009000101111000000300001110200000048001011020000002c000103100000002c00100310000000240001030100000024001003010000004800010220000000480010022000000078000102110000007800100211000000300001020200000030001002020000001800010130000000180010013000000030000101210000003000100121000000180001011200000018001001120000000c000013100000000c00001301000000180000122000000030000012110000001800001202000000080000032000000008000003110000000c0000023000000018000002210000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a0011030000000018002003000000005a00020210000000d4001102100000007a002002100000004800020201000000c00011020100000078002002010000004800020120000000a00011012000000058002001200000006c000201110000011800110111000000ac00200111000000240002010200000078001101020000005400200102000000120002003000000018001100300000000600200030000000240002002100000030001100210000000c00200021000000120002001200000018001100120000000600200012000000100001130000000012001013000000003c000112100000004e001012100000003c000112010000004e00101201) ++ (wordPoly (nat_lit 32) (nat_lit 0xc0002101010000005400300101000000100003002000000038001200200000004000210020000000180030002000000010000300110000005000120011000000700021001100000030003000110000001800120002000000300021000200000018003000020000001e0002120000000048001112000000002a0020120000000048000211100000009c00111110000000540020111000000048000211010000009c0011110100000054002011010000002400021020000000480011102000000024002010200000004800021011000000900011101100000048002010110000002400021002000000480011100200000024002010020000001200020300) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a003101000000000e004001000000000a001300100000001e002200100000001e003100100000000a004000100000000c00130001000000240022000100000024003100010000000c0040000100000010000311000000003a0012110000000044002111000000001a0030110000000018000310100000004e0012101000000054002110100000001e0030101000000018000310010000004e0012100100000054002110010000001e00301001000000100003020000000048001202000000006000210200000000280030020000000020000301100000009000120110000000c000210110000000500030011000000018000301010000008400120101) ++ (wordPoly (nat_lit 32) (nat_lit 0x9801010120000000880110012000000128010101110000011801100111000000900101010200000090011001020000000c01010030000000060110003000000018010100210000000c011000210000000c0101001200000006011000120000000e01001300000000300100121000000030010012010000002401001120000000480100111100000024010011020000002a01000310000000240100030100000040010002200000007001000211000000300100020200000012010001300000002401000121000000120100011200000004001310000000000c002210000000000c0031100000000004004010000000000e001301000000002a00220100) ++ (wordPoly (nat_lit 32) (nat_lit 0x1d601110110000000fe01200110000000d801020101000001f80111010100000120012001010000003001020020000000680111002000000038012000200000005401020011000000e0011100110000008c012000110000002401020002000000780111000200000054012000020000003801011200000000400110120000000054010111100000006c0110111000000054010111010000006c0110110100000018010110200000002401101020000000300101101100000048011010110000001801011002000000240110100200000030010103000000003001100300000000e801010210000000e001100210000000e401010201000000e401100201) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a012200000000002a013100000000000e0140000000000008010310000000002001121000000000280121100000000010013010000000003001030100000000c001120100000000f001210100000000600130010000000018010300100000007401120010000000a001210010000000440130001000000018010300010000008401120001000000c00121000100000054013000010000002a0102110000000068011111000000003e012011000000002401021010000000540111101000000030012010100000002401021001000000540111100100000030012010010000007201020200000000fa011102000000008801200200000000d801020110) ++ (wordPoly (nat_lit 32) (nat_lit 0x5a022000100000004802020001000000c0021100010000007802200001000000200201110000000026021011000000000c0201101000000012021010100000000c02011001000000120210100100000070020102000000007002100200000000d402010110000000c402100110000000e402010101000000e4021001010000002802010020000000180210002000000058020100110000004802100011000000300201000200000030021000020000001602001200000000240200111000000024020011010000001202000300000000580200021000000054020002010000003802000120000000680200011100000030020001020000000e01130000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1000110200000002100003100000000810000220000000081000021100000006100001300000000c10000121000000061000011200000012030200000000002a031100000000001803200000000000300301010000000030031001000000001803010010000000120310001000000024030100010000002403100001000000060300110000000012030002000000001e0300011000000024030001010000001002030000000000480212000000000060022100000000002802300000000000060202100000000014021110000000000e022010000000007202020100000000fa02110100000000880220010000000036020200100000009002110010) ++ (wordPoly (nat_lit 32) (nat_lit 0x24101101010000001810020020000000201011002000000008102000200000003c1002001100000050101100110000001410200011000000241002000200000030101100020000000c10200002000000081001120000000008101012000000000c100111100000000c101011100000000c100111010000000c1010110100000005101003000000000c1001021000000009101002100000000c100102010000000b101002010000001810010120000000101010012000000030100101110000001c1010011100000018100101020000000c1010010200000002100013000000000c100012100000000c100012010000000c100011200000001810001111) ++ (wordPoly (nat_lit 32) (nat_lit 0x241100010200000006110000300000000c1100002100000006110000120000000210130000000000061022000000000006103100000000000210400000000000021012100000000004102110000000000210301000000000081003010000000010101201000000000810210100000000101003001000000028101200100000002010210010000000081030001000000018100300010000003c1012000100000030102100010000000c1030000100000006100211000000000e1011110000000008102011000000000610020200000000011011020000000007102002000000001810020110000000141011011000000003102001100000002410020101) ++ (wordPoly (nat_lit 32) (nat_lit 0x481102000100000078111100010000003011200001000000101101110000000012111011000000000c110110100000000c111010100000000c110110010000000c11101001000000201101020000000010111002000000004c11010110000000361110011000000054110101010000003c111001010000002811010020000000281110002000000058110100110000005811100011000000301101000200000030111000020000000a110012000000000c110011100000000c110011010000000c1100102000000018110010110000000c1100100200000006110003000000002211000210000000241100020100000020110001200000004411000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x3e12110000000000201220000000000008120110000000000a12101000000000381201010000000030121001000000003c120100100000003a121000100000003c120100010000003c121000010000000a120011000000000c120010100000000c12001001000000161200020000000032120001100000003012000101000000181200002000000030120000110000001812000002000000101103000000000030111200000000003011210000000000101130000000000006110210000000000c1111100000000006112010000000002a1102010000000046111101000000001c11200100000000481102001000000072111100100000002a11200010) ++ wordPoly (nat_lit 7) (nat_lit 0x1013010000000000101310000000000002130010000000000e130001000000000a130000100000000c130000010000001e12020000))))))))))))))

private theorem key33558800_expand4 : expandPair8 4 poly325 = poly326 := by decide +kernel

private def poly327 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30000101210000003000011021000000180001011200000018000110120000000c00001310000000240000221000000024000031100000000c000040100000000c00001301000000240000220100000024000031010000000c00004001000000080000032000000030000012200000004800002120000000200000302000000008000003110000004800001211000000780000211100000038000030110000001800001202000000300000210200000018000030020000000c0000023000000018000011300000000c000020300000001800000221000000300000112100000018000020210000000c0000021200000018000011120000000c00002012) ++ (wordPoly (nat_lit 32) (nat_lit 0x48000201200000006c000210200000006c00020111000000b4000210110000002400020102000000480002100200000012000200300000002400020021000000120002001200000010000113000000003000012200000000300001310000000010000140000000002c00010310000000c000011210000000fc0001211000000068000130100000002400010301000000a800011201000000e40001210100000060000130010000004800010220000000c000011120000000780001202000000078000102110000015000011111000000d80001201100000030000102020000009000011102000000600001200200000018000101300000001800011030) ++ (wordPoly (nat_lit 32) (nat_lit 0x90001020200000007800100211000001800010111100000108001020110000003000100202000000a800101102000000780010200200000018001001300000001800101030000000300010012100000030001010210000001800100112000000180010101200000010000302000000003000031100000000200003200000000020000301100000003800031010000000180003010100000030000310010000001000030020000000100003001100000012000203000000005400021200000000720002210000000030000230000000005a00020210000000fc00021110000000a2000220100000004800020201000000d8000211010000009000022001) ++ (wordPoly (nat_lit 32) (nat_lit 0xc6001112000000010e001121000000007200113000000000d40011021000000244001111100000017000112010000000c0001102010000021c001111010000015c00112001000000a000110120000000e8001110200000011800110111000001a8001110110000007800110102000000c00011100200000018001100300000003000110021000000180011001200000012001013000000003600102200000000360010310000000012001040000000002c00100310000000d20010121000000120001021100000007a001030100000002400100301000000ba00101201000001080010210100000072001030010000004800100220000000d800101120) ++ (wordPoly (nat_lit 32) (nat_lit 0x9c0020210000000042002030000000007a002002100000014800201110000000ce0020201000000078002002010000014400201101000000cc0020200100000058002001200000007c00201020000000ac00200111000000f4002010110000005400200102000000780020100200000006002000300000000c0020002100000006002000120000000e0013010000000012001310000000000a001300100000000c001300010000004800120200000000ca0012110000000082001220000000009000120110000000de001210100000008400120101000000d2001210010000003800120020000000500012001100000018001200020000002a00110300) ++ (wordPoly (nat_lit 32) (nat_lit 0xa004000100000000c004000010000002a0031010000000036003110000000001e00310010000000240031000100000028003002000000006a00301100000000420030200000000050003001100000006e00301010000000540030010100000072003010010000001800300020000000300030001100000018003000020000002a0022010000000036002210000000001e00220010000000240022000100000060002102000000010400211100000000a400212000000000c0002101100000011400211010000000c000210101000001140021100100000040002100200000007000210011000000300021000200000018002003000000007200201200) ++ (wordPoly (nat_lit 32) (nat_lit 0xc0101003000000018010100210000000c010100120000000e010013000000002a010022000000002a010031000000000e010040000000002a01000310000000ae01001210000000de010021100000005a0100301000000024010003010000009c01001201000000cc0100210100000054010030010000004001000220000000a401001120000000640100202000000070010002110000012801001111000000b8010020110000003001000202000000840100110200000054010020020000001201000130000000120100103000000024010001210000002401001021000000120100011200000012010010120000000e004001000000001200401000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc011000210000000601100012000000300103010000000038010310000000001801030010000000180103000100000072010202000000010e010211000000009c01022000000000d801020110000000fc01021010000000d801020101000000fc010210010000003001020020000000540102001100000024010200020000003001010300000000c80101120000000100010121000000006801013000000000e80101021000000224010111100000013c01012010000000e4010102010000021c0101110100000138010120010000009801010120000000b001011020000001280101011100000158010110110000009001010102000000a801011002) ++ (wordPoly (nat_lit 32) (nat_lit 0xe01130000000000c001120100000000e00112100000000074011200100000008401120001000000fa011102000000025c011111000000016201112000000001d6011101100000022a01111010000001f8011101010000024c011110010000006801110020000000e00111001100000078011100020000003001100300000000d00110120000000110011021000000007001103000000000e0011002100000022c011011100000014c01102010000000e401100201000002340110110100000150011020010000008801100120000000ac01101020000001180110011100000160011010110000009001100102000000b4011010020000000601100030) ++ (wordPoly (nat_lit 32) (nat_lit 0xd4020011100000007c020020100000005402000201000000cc0200110100000078020020010000003802000120000000380200102000000068020001110000006802001011000000300200010200000030020010020000000e014000000000002a0131000000000060013001000000007001301000000000440130001000000054013000010000002a01220000000000f0012101000000011801211000000000a001210010000000c00121000100000088012002000000014e01201100000000c601202000000000fe012001100000012e012010100000012001200101000001500120100100000038012000200000008c012000110000005401200002) ++ (wordPoly (nat_lit 32) (nat_lit 0x9002110010000000c002110001000000700210020000000106021011000000009602102000000000c402100110000000d602101010000000e402100101000000f60210100100000018021000200000004802100011000000300210000200000010020300000000007202020100000000780202100000000036020200100000004802020001000000700201020000000100020111000000009002012000000000d402010110000000e002011010000000e402010101000000f00201100100000028020100200000005802010011000000300201000200000012020003000000004c02001200000000620200210000000028020030000000005802000210) ++ (wordPoly (nat_lit 32) (nat_lit 0x6100010300000000c100001210000000c100010210000000610000112000000061000101200000018032000000000002a0311000000000030031001000000003003101000000000120310001000000024031000010000001203020000000000300301010000000030030110000000001803010010000000240301000100000012030002000000002a0300110000000018030020000000001e030001100000001e030010100000002403000101000000240300100100000028023000000000006002210000000000880220010000000096022010000000005a0220001000000078022000010000004802120000000000fa021101000000010e02111000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc10010210000000241001111000000018100120100000000c10010201000000241001110100000018100120010000001810010120000000181001102000000030100101110000003010011011000000181001010200000018100110020000000210001300000000061000220000000006100031000000000210004000000000021000031000000012100012100000001e100021100000000e100030100000000c1000120100000018100021010000000c1000300100000008100002200000001c1000112000000014100020200000000810000211000000281000111100000020100020110000000c100011020000000c100020020000000610000130) ++ (wordPoly (nat_lit 32) (nat_lit 0x5101003000000000910101200000000011010210000000002101030000000000910100210000000071010111000000002101020100000000b101002010000000b10101101000000101010012000000010101010200000001c101001110000001c101010110000000c101001020000000c101010020000000810030100000000081003100000000010100300100000001810030001000000061002020000000012100211000000000c10022000000000181002011000000018100210100000002410020101000000241002100100000018100200200000003c100200110000002410020002000000081001120000000010100121000000000810013000) ++ (wordPoly (nat_lit 32) (nat_lit 0x2104000000000000610310000000000021030100000000008103000100000000c10300001000000061022000000000008102101000000000c10211000000000201021001000000030102100010000000710200200000000071020110000000003102001100000000310201010000000081020002000000014102000110000000c1020000200000002101300000000001010120100000000121012100000000028101200100000003c1012000100000001101102000000000a101111000000000c101120000000001410110110000000141011101000000024101101010000002410111001000000201011002000000050101100110000003010110002) ++ (wordPoly (nat_lit 32) (nat_lit 0x3011021000000000481102001000000048110200010000002011010200000000501101110000000030110120000000004c1101011000000058110110100000005411010101000000601101100100000028110100200000005811010011000000301101000200000006110003000000001c1100120000000026110021000000001011003000000000221100021000000050110011100000002e1100201000000024110002010000005411001101000000301100200100000020110001200000002c1100102000000044110001110000005c110010110000002411000102000000301100100200000006110000300000000c110000210000000611000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x3612001100000000201200200000000032120001100000003e1200101000000030120001010000003c12001001000000181200002000000030120000110000001812000002000000101130000000000030112100000000001c1120010000000022112010000000002a11200010000000301120000100000030111200000000004611110100000000521111100000000072111100100000007811110001000000101110020000000032111011000000002211102000000000361110011000000042111010100000003c11100101000000481110100100000028111000200000005811100011000000301110000200000010110300000000002a11020100) ++ wordPoly (nat_lit 18) (nat_lit 0x101310000000000010130100000000000e1300010000000010130010000000000a130000100000000c1300000100000020122000000000003e1211000000000030121001000000003a121010000000003a121000100000003c121000010000001e12020000000000381201010000000040120110000000003c120100100000003c120100010000001612000200))))))))))))))))))

private theorem key33558800_expand2 : expandPair8 2 poly326 = poly327 := by decide +kernel

private theorem key33558800_positive : allNonneg8 (expandPair8 6 poly327) = true := by decide +kernel

private theorem key33558800_sign : coefficientCheck8 poly324 = true := checkFull key33558800_expand0 key33558800_expand4 key33558800_expand2 key33558800_positive

private theorem key33558800 : checkKey 33558800 = true :=
  checkSlices key33558800_slice0 key33558800_slice1 key33558800_slice2 key33558800_slice3 key33558800_sum key33558800_sign

private def poly328 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1001001200000004e0010011100000008001000210000001800031000000000180003010000000020000300100000009000021100000000240002101000000048000210010000004800020200000000c0000201100000004800020101000000180002002000000048000200110000006c000112000000005800011110000000c0000111010000003c000110110000002400010300000000a80001021000000060000102010000002400010120000000e40001011100000020000100210000000c000013000000001e0000121000000030000012010000003c000011110000001a000003100000000a000002200000003c000002110000001c00000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x180010101010000002c01010020000000cc0101001100000060010012000000005801001110000000a80100110100000036010010110000002401000300000000a20100021000000060010002010000002201000120000000d8010001110000001c010000210000000c001300000000001e001210000000006c001201000000003000120010000000300012000100000042001111000000001000111010000000300011100100000090001102000000007600110110000000c000110101000000540011001100000018001012000000000e0010111000000030001011010000001200101011000000120010030000000034001002100000003000100201) ++ (wordPoly (nat_lit 32) (nat_lit 0x60020100010000008402001100000000260200101000000030020010010000005402000200000000ba02000110000000600200010100000018020000200000003c020000110000006c011200000000005a0111100000000174011101000000008201110010000000c00111000100000054011011000000001201101010000000480110100100000072011002000000008c01100110000000900110010100000002011000200000005a0110001100000018010300000000006c010210000000012001020100000000a801020010000000480102000100000150010111000000005c0101101000000090010110010000014401010200000001d801010110) ++ (wordPoly (nat_lit 32) (nat_lit 0x48100200010000007810011100000000101001101000000060100110010000006c100102000000008410010110000000901001010100000060100100110000002a100012000000000e100011100000004810001101000000121000101100000012100003000000003410000210000000301000020100000001100001200000004e10000111000000081000002100000012031000000000002403010000000000120300100000000024030001000000001e030000100000009002110000000000360210100000000072021001000000004402100010000000300210000100000048020200000000006c020110000000014402010100000000a802010010) ++ (wordPoly (nat_lit 32) (nat_lit 0x61110100000000060111001000000000c1110001000000030111000010000009011020000000000781101100000000150110101000000007011010010000000c01101000100000060110011000000000c11001010000000481100100100000084110002000000006411000110000000a81100010100000001110000200000004e11000011000000241012000000000006101110000000006610110100000000101011001000000030101100010000000610101100000000021010101000000036101002000000000a1010011000000048101001010000000c10100011000000181003000000000048100210000000006c100201000000004210020010) ++ wordPoly (nat_lit 8) (nat_lit 0xc130000000000001e121000000000006c120100000000002a120010000000006012000100000000261200001000000030120000010000005411110000))))))

private theorem key33558801_slice0 : cauchyMapAt8 33558801 c4Blocks d2c3Map = poly328 := (CompiledRows.c4Check 33558801).trans (by decide +kernel)

private def poly329 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x350100021000000001010001200000003b01000111000000070100002100000017001201000000001f00120010000000050011110000000003001110100000002f0011020000000059001101100000002f0011010100000003001100200000002f001100110000000500101200000000050010111000000011001003000000002b001002100000002f001002010000004700100111000000070010002100000017000210100000001700020110000000270001111000000017000110110000001f000102100000000400010120000000170001011100000009000012100000000b00001111000000050000031000000002000002200000000b00000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x2f021000010000005f020110000000005f020100100000002f0200110000000019020010100000002f02001001000000450200011000000003020000200000002302000011000000170112000000000005011110000000009b011101000000005d011100100000002f011100010000000b011011000000000501101010000000710110020000000063011001100000008f011001010000004701100011000000470102100000000047010200100000006b010111000000003b010110100000005f01011001000000af010101100000000b01010020000000470101001100000017010012000000002b010011100000002f010011010000002301001011) ++ (wordPoly (nat_lit 32) (nat_lit 0x9110001100000002f11000101000000011100002000000017101200000000000510111000000000411011010000000007101100100000002f10110001000000051010110000000001101010100000001d101002000000000b101001100000002f101001010000000b1010001100000047100201000000000b1001110000000003100110100000005f1001020000000003100101100000005f100101010000000510001200000000031000111000000011100003000000002f1000020100000002100001200000000b100001110000001103100000000000110300100000000011030000100000002f0211000000000071021001000000002b02100010) ++ wordPoly (nat_lit 15) (nat_lit 0x1d121000000000000512001000000000171200010000000005120000100000003b11110000000000051110100000000047111001000000000b111000100000002f111000010000000b110110000000006b110101000000000b110100100000000b1100110000000005110010100000002f11000200))))

private theorem key33558801_slice1 : cauchyMapAt8 33558801 P5Blocks negD2c2Map = poly329 := (CompiledRows.P5Check 33558801).trans (by decide +kernel)

private def poly330 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x701000021000000170012100000000017001201000000001f001200100000002f0011110000000007001110100000002f001110010000002f001102000000004f001101100000002f001101010000002f001100110000000f001011100000000b001010110000000f0010021000000004001001200000000b0010011100000047000211000000001700021010000000470002011000000017000200200000002f000112000000002f000111100000005f0001110100000017000110110000003f00010210000000270001012000000047000101110000000f000100210000000f00001210000000170000111100000007000002200000000700000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x1f020100100000002f020011000000000f020010100000003f020001100000000f02000020000000170112000000000047011110000000008f011101000000005f011100100000002f011100010000002f011011000000000f011010100000002f011010010000004f0110011000000003011000200000002301100011000000470102010000000017010200100000008f010111000000002f010110100000005f01010200000000bf010101100000005f010101010000002701010020000000170101001100000017010012000000002f010011100000002f010011010000000b010010110000002f010002100000001f010001200000002f01000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x5f11010001000000471100110000000003110010100000002f110010010000002f110002000000004b110001100000002f1100010100000023110000110000001710120000000000471011010000000004101100100000002f101100010000002f1010020000000004101001100000002f10100101000000471002100000000047100200100000005f1001110000000007100110100000005f100110010000006f10010110000000471001001100000017100012000000000b100011100000002f100011010000000b100010110000001f1000021000000023100001110000002f021100000000002f021010000000002f021000100000005f02010100) ++ wordPoly (nat_lit 10) (nat_lit 0x2f120100000000001712001000000000171200010000000017120000100000002f111100000000002f1110010000000047110200000000005f110110000000008f110101000000005711010010))))

private theorem key33558801_slice2 : cauchyMapAt8 33558801 l5Blocks negL5Map = poly330 := (CompiledRows.l5Check 33558801).trans (by decide +kernel)

private theorem key33558801_slice3 : cauchyMapAt8 33558801 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558801).trans (by decide +kernel)

private def poly331 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7001011100000003000101101000000060010101100000007001002100000000200100120000000050010011100000018000310000000001800030100000000200003001000000048000211000000000b00021010000000480002100100000048000202000000006000020110000000480002010100000048000200110000003c0001120000000060000111010000000c00011011000000240001030000000048000102100000006000010201000000840001011100000010000100210000000c000013000000000400001210000000300000120100000018000011110000001400000310000000040000022000000030000002110000001400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x4801020010000000480102000100000054010111000000000f010110100000003001011001000000e4010102000000006801010110000001200101010100000007010100200000006c01010011000000300100120000000003010011100000004801001101000000060100101100000024010003000000003c0100021000000060010002010000006c010001110000000c010000210000000c0013000000000006001210000000003c001201000000000f0012001000000030001200010000000c00111100000000040011101000000030001102000000003300110110000000600011010100000003001100200000000b001100110000001200101200) ++ (wordPoly (nat_lit 32) (nat_lit 0x240301000000000024030001000000000c0300001000000030021100000000000602101000000000170210001000000048020200000000000c02011000000000e4020101000000002802010010000000600201000100000024020011000000000302001010000000540200020000000034020001100000006002000101000000040200002000000018020000110000003c011200000000000c0111100000000048011101000000003b01110010000000600111000100000018011011000000000301101010000000180110100100000027011001100000000101100020000000110110001100000018010300000000002401021000000000d801020100) ++ (wordPoly (nat_lit 32) (nat_lit 0xc110011000000000211001010000000181100100100000024110002000000000e11000110000000481100010100000003110000200000002a110000110000000b1012000000000023101101000000000c101100100000002f1011000100000017101002000000000210100110000000171010010100000018100300000000002410020100000000051002001000000048100200010000000c1001110000000004100110100000000c100102000000001010010110000000301001010100000018100100110000000c1000120000000001100011100000001810001101000000061000101100000014100002100000001e100001110000000810000021) ++ wordPoly (nat_lit 13) (nat_lit 0xc130000000000003c120100000000000c120010000000003012000100000000081200001000000030120000010000001711110000000000171110010000000048110200000000000c1101100000000054110101000000000c110100100000006011010001)))))

private theorem key33558801_sum : mergeRows8 32 [poly328, poly329, poly330, poly3] = poly331 := by decide +kernel

private theorem key33558801_sign : coefficientCheck8 poly331 = true := by decide +kernel

private theorem key33558801 : checkKey 33558801 = true :=
  checkSlices key33558801_slice0 key33558801_slice1 key33558801_slice2 key33558801_slice3 key33558801_sum key33558801_sign

private def poly332 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24010200000000004801011000000000c001010100000000a801010010000000540100110000000036010010100000003001000200000000ae01000110000000320100002000000018001200000000001800111000000000600011010000000048001100100000001800101100000000120010101000000018001002000000004200100110000000100010002000000024000210000000002400020100000000360002001000000060000111000000003c000110100000003000010200000000b400010110000000380001002000000018000012000000003c000011100000000a00001020000000300000021000000032000001200000000400000030) ++ wordPoly (nat_lit 27) (nat_lit 0x181200000000000018111000000000006011010000000000241100100000000054110001000000003c11000010000000181011000000000024101001000000000c1010001000000024100200000000003010011000000000481001010000000048100100100000002410001100000000121000101000000018100002000000003c100001100000000c10000020000000180210000000000030020100000000001802001000000000300200010000000030020000100000006001110000000000240110100000000048011001000000004801100010))

private theorem key33558802_slice0 : cauchyMapAt8 33558802 c4Blocks d2c3Map = poly332 := (CompiledRows.c4Check 33558802).trans (by decide +kernel)

private def poly333 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x17111000000000001711000100000000171011000000000017101001000000000b101000100000002f1001010000000017100002000000000b10000110000000170210000000000017020010000000001702000010000000170111000000000047011001000000003b011000100000002f010110000000002f01010010000000170100110000000023010010100000002f010001100000000b010000200000001700110100000000230011001000000017001002000000003b001001100000000f00100020000000170001101000000017000101100000000b0000111000000003000010200000000b000002100000000300000120)

private theorem key33558802_slice1 : cauchyMapAt8 33558802 P5Blocks negD2c2Map = poly333 := (CompiledRows.P5Check 33558802).trans (by decide +kernel)

private def poly334 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x2f11010000000000171100100000000017110001000000001711000010000000171011000000000017101001000000002f100110000000002f1001001000000017100011000000000b1000101000000017100001100000001701110000000000170110100000000017011000100000002f01010100000000170101001000000017010011000000000b0100101000000023010001100000000b010000200000001700111000000000170011010000000023001100100000000b001010100000000b001001100000002f0001110000000017000110100000002f000101100000001700010020000000170000111000000003000010200000000b00000120)

private theorem key33558802_slice2 : cauchyMapAt8 33558802 l5Blocks negL5Map = poly334 := (CompiledRows.l5Check 33558802).trans (by decide +kernel)

private theorem key33558802_slice3 : cauchyMapAt8 33558802 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558802).trans (by decide +kernel)

private def poly335 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180200001000000030011100000000000c011010000000000b0110001000000024010200000000001801011000000000900101010000000060010100100000002401001100000000060100101000000030010002000000005a010001100000001a010000200000001800120000000000300011010000000018001011000000000600101010000000050010011000000024000210000000002400020100000000360002001000000030000111000000000c0001101000000030000102000000006c000101100000002000010020000000180000120000000018000011100000000200001020000000240000021000000022000001200000000400000030) ++ wordPoly (nat_lit 16) (nat_lit 0x181200000000000030110100000000000c110010000000002411000100000000241100001000000017101100000000000b101001000000002410020000000000181001010000000018100100100000000c10001100000000061000101000000018100001100000000c1000002000000030020100000000003002000100))

private theorem key33558802_sum : mergeRows8 32 [poly332, poly333, poly334, poly3] = poly335 := by decide +kernel

private theorem key33558802_sign : coefficientCheck8 poly335 = true := by decide +kernel

private theorem key33558802 : checkKey 33558802 = true :=
  checkSlices key33558802_slice0 key33558802_slice1 key33558802_slice2 key33558802_slice3 key33558802_sum key33558802_sign

private def poly336 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480002100100000012000202000000003c000201100000002400020101000000060002002000000030000200110000001800012100000000240001200100000030000112000000001800011110000000900001110100000020000110110000003000011002000000200001021000000024000102010000000400010120000000500001011100000018000101020000000400010021000000180001001200000006000022000000000c000021010000000c0000200200000008000012100000001800001201000000080000111100000018000011020000000c00001012000000020000022000000010000002110000000c000001120000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x28001201000000001000120010000000240012000100000002001120000000003a0011110000000001001110100000003c001110010000001e0011020000000018001101100000006c0011010100000001001100200000001800110011000000240011000200000004001021000000000c0010120000000002001011100000002a001011010000000300101011000000180010100200000008001002100000001200100201000000010010012000000018001001110000000c0010010200000001001000210000000c00100012000000100003100000000008000301000000001000030010000000120002200000000048000211000000001800021010) ++ (wordPoly (nat_lit 32) (nat_lit 0x180110000200000010010300000000006c010210000000006c01020100000000480102001000000048010200010000003401012000000000dc010111000000003801011010000000d80101100100000048010102000000007c01010110000000d8010101010000000c01010020000000700101001100000030010100020000001c010021000000002a010020010000002c010012000000001e010011100000008a01001101000000280100101100000030010010020000001c01000210000000240100020100000006010001200000004c0100011100000018010001020000000601000021000000180100001200000006001300000000001800121000) ++ (wordPoly (nat_lit 32) (nat_lit 0x2602101000000000280210010000000016021000100000002a0210000100000036020200000000007c02011000000000780201010000000044020100100000006c02010001000000180200200000000050020011000000001a020010100000005a02001001000000120200020000000034020001100000003c02000101000000040200002000000034020000110000000c020000020000003801120000000000520111100000000088011101000000002401110010000000900111000100000004011020000000003e011011000000004e0110100100000018011002000000002201100110000000540110010100000001011000200000002801100011) ++ (wordPoly (nat_lit 32) (nat_lit 0x2410020100000000181002001000000024100200010000004c100111000000000710011010000000481001100100000018100102000000002c1001011000000048100101010000000310010020000000201001001100000018100100020000000410002100000000141000120000000001100011100000003610001101000000071000101100000018100010020000000c10000210000000121000020100000003100001200000001c100001110000000c1000010200000003100000210000000c100000120000000803100000000000180301000000000014030010000000000c030001000000000c030000100000000c030000010000004402110000) ++ (wordPoly (nat_lit 32) (nat_lit 0xe11101000000000261110010000000006111000100000001e1110000100000036110200000000004c110110000000007c1101010000000024110100100000006c1101000100000002110020000000004411001100000000011100101000000036110010010000001e11000200000000201100011000000054110001010000001411000011000000181100000200000010101200000000000a101110000000002a1011010000000024101100010000000c10101100000000011010101000000006101010010000000c101002000000000210100110000000241010010100000001101000200000000c1010000200000008100300000000002410021000) ++ wordPoly (nat_lit 8) (nat_lit 0x613000000000000101210000000000030120100000000001c120010000000002412000100000000141200001000000018120000010000002e11110000)))))))

private theorem key33558816_slice0 : cauchyMapAt8 33558816 c4Blocks d2c3Map = poly336 := (CompiledRows.c4Check 33558816).trans (by decide +kernel)

private def poly337 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3f01010011000000070100210000000005010020010000000701001200000000050100111000000029010011010000001701001002000000070100021000000002010001200000001b0100011100000002010000210000000b0100001200000007001201000000000f00120010000000050011110000000005001110100000000b001102000000001b00110110000000170011010100000002001100200000001f00110011000000070010120000000005001011100000000500101101000000030010101100000007001002100000001100100201000000020010012000000017001001110000000b0010010200000002001000210000000b00100012) ++ (wordPoly (nat_lit 32) (nat_lit 0x2702100100000000070210001000000029021000010000003b020110000000003b02010010000000050200200000000017020011000000000502001010000000290200100100000017020001100000001b020000110000000f0112000000000009011110000000003b011101000000001f011100100000002f01110001000000150110110000000005011010100000000501101001000000170110020000000013011001100000005301100101000000170110001100000017011000020000002f010210000000002f010200100000000b010120000000003b0101110000000007010110100000005f010110010000003b010101100000000401010020) ++ (wordPoly (nat_lit 32) (nat_lit 0x1711000101000000021100002000000003110000110000000710120000000000051011100000000015101101000000000310110010000000171011000100000009101011000000000210101010000000051010100100000005101002000000000310100110000000171010010100000002101000200000000b1010000200000017100201000000000b10011100000000171001020000000004100101100000002f10010101000000071000120000000002100011100000000510001101000000111000020100000004100001110000000b100001020000000703100000000000070300100000000007030000100000001d021100000000000502101000) ++ wordPoly (nat_lit 17) (nat_lit 0xf12100000000000071200100000000007120001000000000712000010000000171111000000000005111010000000001d1110010000000003111000100000001d111000010000000b1101100000000023110101000000000b110100100000000b11001100000000021100101000000005110010010000000b110002000000000311000110))))

private theorem key33558816_slice1 : cauchyMapAt8 33558816 P5Blocks negD2c2Map = poly337 := (CompiledRows.P5Check 33558816).trans (by decide +kernel)

private def poly338 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17010011010000001f01001011000000070100021000000007010001200000000f0100011100000007010000210000000f0012100000000007001201000000000f001200100000001b0011110000000004001110100000002f001110010000000b001102000000001700110110000000170011010100000004001100200000001f001100110000000b000220000000001700021100000000170002101000000017000201100000000b00020020000000070001210000000017000120010000000f000112000000000f000111100000002f000111010000001f000110110000000f0001021000000007000101200000001f000101110000000700010021) ++ (wordPoly (nat_lit 32) (nat_lit 0x17020010100000001702001001000000170200011000000007020000200000000f020000110000000f01120000000000330111100000000037011101000000001f011100100000002f011100010000001b0110110000000004011010100000002f011010010000001b0110011000000004011000200000001f011000110000001701021000000000170102010000000017010200100000001f0101200000000047010111000000002f010110100000002f01011001000000170101020000000037010101100000002f010101010000000f010100200000001f010100110000000701002100000000170100200100000007010012000000000f01001110) ++ (wordPoly (nat_lit 32) (nat_lit 0x17110001010000000f1100001100000007101200000000000310111000000000171011010000000017101100010000000b10100200000000041010011000000017101001010000001710021000000000171002001000000027100111000000002f1001100100000027100101100000001f100100110000000710001200000000171000110100000007100002100000000f100001110000000703010000000000070300100000000007030000100000001b021100000000001b021010000000001b021000100000000b0202000000000027020110000000002702010100000000170201001000000017020100010000000f020020000000001702001100) ++ wordPoly (nat_lit 17) (nat_lit 0xf12010000000000071200100000000007120001000000000712000010000000131111000000000003111010000000000f111001000000000311100010000000171102000000000027110110000000002f1101010000000017110100100000002f110100010000001f1100110000000017110010010000000b110002000000001711000110))))

private theorem key33558816_slice2 : cauchyMapAt8 33558816 l5Blocks negL5Map = poly338 := (CompiledRows.l5Check 33558816).trans (by decide +kernel)

private theorem key33558816_slice3 : cauchyMapAt8 33558816 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558816).trans (by decide +kernel)

private def poly339 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300002110000000048000210010000001200020200000000240002011000000024000201010000000500020020000000300002001100000010000121000000000c000120010000002000011200000000080001111000000060000111010000003000011002000000100001021000000024000102010000000300010120000000300001011100000018000101020000000300010021000000180001001200000006000022000000000c000021010000000c0000200200000008000012100000001800001201000000080000111100000018000011020000000c00001012000000020000022000000010000002110000000c000001120000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x80100101100000018010010020000000c010002100000002401000201000000200100011100000018010001020000000c010000120000000600130000000000080012100000000018001201000000000f0012001000000024001200010000000200112000000000180011110000000003001110100000000c0011100100000006001102000000001b001101100000003c001101010000000400110020000000270011001100000024001100020000000400102100000000040010120000000003001011100000002400101101000000070010101100000018001010020000001000031000000000080003010000000010000300100000000600022000) ++ (wordPoly (nat_lit 32) (nat_lit 0x30200002000000008020000110000000c020000020000001801120000000000140111100000000014011101000000001b01110010000000300111000100000004011020000000000c01101100000000010110101000000018011010010000000d0110011000000002011000200000000f01100011000000100103000000000024010210000000005401020100000000480102000100000008010120000000005801011100000000480101100100000030010102000000000801010110000000a801010101000000100101001100000030010100020000000c010021000000000c010020010000001c0100120000000008010011100000004801001101) ++ (wordPoly (nat_lit 32) (nat_lit 0x31001002000000018100100020000000410002100000000041000120000000018100011010000000710001011000000181000100200000004100002100000000310000120000000101000011100000003100000210000000c10000012000000100301000000000004030010000000000c0300010000000003030000100000000c030000010000000a0211000000000004021010000000000d021000100000002a02020000000000180201100000000050020101000000000f0201001000000054020100010000000202002000000000200200110000000003020010100000001802001001000000120200020000000004020001100000003c02000101) ++ (wordPoly (nat_lit 32) (nat_lit 0x2111100000000000411101000000000071110010000000001111000100000001e11020000000000181101100000000028110101000000003c1101000100000002110020000000001811001100000000181100100100000006110002000000000411000110000000241100010100000002110000200000001811000002000000031011010000000003101100100000000b101100010000000210101100000000051010020000000002101001100000000b1010010100000008100300000000000c100210000000000c10020100000000241002000100000018100111000000000710011010000000181001100100000008100101100000001810010101) ++ wordPoly (nat_lit 6) (nat_lit 0x61300000000000020120100000000000c12001000000000141200010000000004120000100000001812000001))))))

private theorem key33558816_sum : mergeRows8 32 [poly336, poly337, poly338, poly3] = poly339 := by decide +kernel

private theorem key33558816_sign : coefficientCheck8 poly339 = true := by decide +kernel

private theorem key33558816 : checkKey 33558816 = true :=
  checkSlices key33558816_slice0 key33558816_slice1 key33558816_slice2 key33558816_slice3 key33558816_sum key33558816_sign

private def poly340 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x800101010000000300010100100000012001002000000003800100110000000180010010100000001001000200000002a0010001100000048000210000000002400020100000000540002001000000024000120000000009000011100000000600001101000000060000110010000002400010200000000a0000101100000003000010101000000240001002000000054000100110000000c000021000000000600002010000000180000200100000018000012000000003800001110000000300000110100000001000010200000003c00001011000000220000021000000016000001200000002a0000011100000003000000300000001400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0xc030000000000002a021000000000006c020100000000005a020010000000003c020001000000005e02000010000000180200000100000090011100000000004e011010000000005401100100000000500110001000000030011000010000004801020000000000d801011000000000d801010100000000e00101001000000060010100010000002a010020000000008a010011000000006c0100101000000060010010010000002401000200000000a00100011000000030010001010000002801000020000000540100001100000024001200000000003c001110000000006c001101000000003c0011001000000048001100010000002a00101100) ++ wordPoly (nat_lit 25) (nat_lit 0x18120000000000001e111000000000006c110100000000003611001000000000541100010000000026110000100000003011000001000000241011000000000006101010000000002410100100000000041010001000000018101000010000002410020000000000481001100000000048100101000000003810010010000000301001000100000036100011000000000110001010000000301000100100000012100002000000003210000110000000181000010100000007100000200000002410000011)))

private theorem key33558817_slice0 : cauchyMapAt8 33558817 c4Blocks d2c3Map = poly340 := (CompiledRows.c4Check 33558817).trans (by decide +kernel)

private def poly341 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x29020000100000002f011100000000000501101000000000530110010000000037011000100000002f011000010000005f010110000000005f010100100000000501002000000000290100110000000023010010100000002f01001001000000370100011000000023010000110000001700110100000000370011001000000005001011000000000700101010000000110010020000000033001001100000001700100101000000020010002000000029001000110000001f000110100000000f0001011000000001000020100000000f0000111000000002000010200000000b00001011000000050000021000000002000001200000000500000111) ++ wordPoly (nat_lit 17) (nat_lit 0x1d11100000000000051100100000000017110001000000000511000010000000171011000000000005101010000000001710100100000000031010001000000017101000010000002f100101000000000510001100000000011000101000000011100002000000000210000110000000171000010100000029021000000000002902001000))

private theorem key33558817_slice1 : cauchyMapAt8 33558817 P5Blocks negD2c2Map = poly341 := (CompiledRows.P5Check 33558817).trans (by decide +kernel)

private def poly342 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f100100100000001710001100000000071000101000000017100001100000001702010000000000170200100000000017020000100000002f011100000000002f011010000000002f011000100000002f010110000000002f010101000000003f01010010000000170100200000000017010011000000003f010010100000001f010001100000001f010000200000002f00111000000000170011010000000037001100100000000f00101010000000070010011000000017000120000000002f000111000000003f000110100000002f00010110000000270001002000000007000020100000000f0000111000000007000010200000000700000120) ++ wordPoly (nat_lit 7) (nat_lit 0x2f11010000000000171100100000000017110001000000001711000010000000171011000000000017101001000000002f10011000))

private theorem key33558817_slice2 : cauchyMapAt8 33558817 l5Blocks negL5Map = poly342 := (CompiledRows.l5Check 33558817).trans (by decide +kernel)

private theorem key33558817_slice3 : cauchyMapAt8 33558817 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558817).trans (by decide +kernel)

private def poly343 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001110000000003c001101000000003300110010000000480011000100000024001011000000000f00101010000000300010100100000003001001100000004800021000000000240002010000000054000200100000000c0001200000000060000111000000006000011001000000240001020000000060000101100000003000010101000000030001002000000054000100110000000c0000210000000003000020100000001800002001000000180000120000000018000011100000003000001101000000070000102000000030000010110000001c000002100000001000000120000000240000011100000003000000300000001400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x810010010000000301001000100000018100011000000000b1000101000000030100010010000001c10000110000000071000002000000024100000110000000c03000000000000540201000000000018020010000000003c020001000000001c02000010000000180200000100000030011100000000001801101000000000170110001000000048010200000000004801011000000000a801010100000000400101001000000060010100010000000c01002000000000480100110000000008010010100000003001001001000000240100020000000048010001100000003001000101000000080100002000000030010000110000002400120000) ++ wordPoly (nat_lit 11) (nat_lit 0x18120000000000003c1101000000000018110010000000002411000100000000081100001000000030110000010000000b101100000000000b10100100000000241002000000000018100110000000001810010100)))

private theorem key33558817_sum : mergeRows8 32 [poly340, poly341, poly342, poly3] = poly343 := by decide +kernel

private theorem key33558817_sign : coefficientCheck8 poly343 = true := by decide +kernel

private theorem key33558817 : checkKey 33558817 = true :=
  checkSlices key33558817_slice0 key33558817_slice1 key33558817_slice2 key33558817_slice3 key33558817_sum key33558817_sign

private def poly344 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x18110000000000000c10100000000000181001000000000018100010000000000c1000010000000018100000100000000c0200000000000018011000000000003001010000000000300100100000000018010001000000003c01000010000000240011000000000018001010000000000c001001000000001e00100010000000300001100000000018000101000000003c000100100000000c00002000000000180000110000000030000010100000001e000001100000001800000020)

private theorem key33558818_slice0 : cauchyMapAt8 33558818 c4Blocks d2c3Map = poly344 := (CompiledRows.c4Check 33558818).trans (by decide +kernel)

private def poly345 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xb101000000000000b100001000000001701100000000000170100100000000017010000100000000b001001000000001d001000100000000b000010100000000500000110)

private theorem key33558818_slice1 : cauchyMapAt8 33558818 P5Blocks negD2c2Map = poly345 := (CompiledRows.P5Check 33558818).trans (by decide +kernel)

private theorem key33558818_slice2 : cauchyMapAt8 33558818 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33558818).trans (by decide +kernel)

private theorem key33558818_slice3 : cauchyMapAt8 33558818 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558818).trans (by decide +kernel)

private def poly346 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x18110000000000001810010000000000181000100000000018100000100000000c02000000000000300101000000000018010010000000001801000100000000240100001000000024001100000000001800101000000000300001100000000018000101000000003c000100100000000c000020000000001800001100000000240000101000000018000001100000001800000020)

private theorem key33558818_sum : mergeRows8 32 [poly344, poly345, poly3, poly3] = poly346 := by decide +kernel

private theorem key33558818_sign : coefficientCheck8 poly346 = true := by decide +kernel

private theorem key33558818 : checkKey 33558818 = true :=
  checkSlices key33558818_slice0 key33558818_slice1 key33558818_slice2 key33558818_slice3 key33558818_sum key33558818_sign

private def poly347 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xa001101000000000c0011001000000018001100010000000400102000000000060010110000000004001010100000001200101001000000040010011000000006001001010000000c00100011000000120002100000000006000201000000001200020010000000180001200000000018000111000000002000011010000000240001100100000010000101100000000c00010101000000080001002000000018000100110000000200003000000000060000210000000004000020100000000c0000200100000008000011100000000c0000110100000002000010200000001000001011000000020000012000000008000001110000000400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1000100100000006100001100000000610000101000000021000002000000008100000110000000203000000000000080210000000000018020100000000001a02001000000000060200010000000010020000100000000c020000010000001e01110000000000180110100000000008011001000000000e0110001000000012011000010000001201020000000000480101100000000018010101000000002c0101001000000024010100010000001a01002000000000160100110000000020010010100000002a010010010000000e010001100000000c0100010100000006010000200000001c0100001100000008001200000000001800111000) ++ wordPoly (nat_lit 20) (nat_lit 0x6120000000000000811100000000000181101000000000016110010000000000a110001000000000e110000100000000c110000010000000a10110000000000061010100000000004101001000000000410100010000000061010000100000006100200000000001810011000000000081001010000000010100100100000000c1001000100000006100020000000000a100011000000000810001010)))

private theorem key33558832_slice0 : cauchyMapAt8 33558832 c4Blocks d2c3Map = poly347 := (CompiledRows.c4Check 33558832).trans (by decide +kernel)

private def poly348 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x311000010000000031011000000000003101010000000000110100100000000031010001000000005101000010000000710010100000000031000110000000005100001010000000702100000000000070200100000000007020000100000000b01110000000000070110100000000007011001000000000701100010000000110110000100000017010110000000001701010010000000070100200000000003010011000000000701001010000000110100100100000003010001100000000b0100001100000003001101000000000b0011001000000003001011000000000700101010000000030010011000000005001001010000000b00100011) ++ wordPoly (nat_lit 3) (nat_lit 0x71110000000000003110010000000000311000100))

private theorem key33558832_slice1 : cauchyMapAt8 33558832 P5Blocks negD2c2Map = poly348 := (CompiledRows.P5Check 33558832).trans (by decide +kernel)

private def poly349 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x7110100000000000311001000000000031100010000000003110000100000000310110000000000031010010000000007100110000000000710010010000000031000110000000003100001100000000702010000000000070200100000000007020000100000000b011100000000000b011010000000000b011000100000000f0101100000000007010101000000000f01010010000000070100200000000003010011000000000f01001010000000030100011000000007010000200000000b0011100000000003001101000000000b00110010000000070001200000000007000111000000000f0001101000000007000101100000000700010020)

private theorem key33558832_slice2 : cauchyMapAt8 33558832 l5Blocks negL5Map = poly349 := (CompiledRows.l5Check 33558832).trans (by decide +kernel)

private theorem key33558832_slice3 : cauchyMapAt8 33558832 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558832).trans (by decide +kernel)

private def poly350 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x101000020000000100100001100000008001200000000000c0011100000000002001101000000000b0011001000000018001100010000000400102000000000020010110000000003001010100000001200101001000000120002100000000006000201000000001200020010000000100001200000000010000111000000001000011010000000240001100100000008000101100000000c0001010100000018000100110000000200003000000000060000210000000004000020100000000c0000200100000008000011100000000c0000110100000002000010200000001000001011000000020000012000000008000001110000000400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x21010100000000001101001000000000610020000000000101001100000000008100100100000000c100100010000000610002000000000021000110000000008100010100000000c10001001000000021000011000000002100000200000000810000011000000020300000000000010020100000000000a0200100000000006020001000000000c02000001000000060111000000000004011010000000000501100010000000120102000000000020010110000000001001010100000000040101001000000024010100010000000a010020000000000e010011000000000801001010000000180100100100000006010001100000000c01000101) ++ wordPoly (nat_lit 7) (nat_lit 0x61200000000000010110100000000000e11001000000000021100010000000006110000100000000c110000010000000210110000)))

private theorem key33558832_sum : mergeRows8 32 [poly347, poly348, poly349, poly3] = poly350 := by decide +kernel

private theorem key33558832_sign : coefficientCheck8 poly350 = true := by decide +kernel

private theorem key33558832 : checkKey 33558832 = true :=
  checkSlices key33558832_slice0 key33558832_slice1 key33558832_slice2 key33558832_slice3 key33558832_sum key33558832_sign

private def poly351 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc1100000000000006101000000000000c100100000000000c1000100000000006100001000000000c100000100000000c02000000000000120110000000000024010100000000002a010010000000000c010001000000002e01000010000000180011000000000012001010000000000600100100000000140010001000000024000110000000000c0001010000000028000100100000000c000020000000000c0000110000000022000010100000000e000001100000001000000020)

private theorem key33558833_slice0 : cauchyMapAt8 33558833 c4Blocks d2c3Map = poly351 := (CompiledRows.c4Check 33558833).trans (by decide +kernel)

private def poly352 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x51010000000000005100001000000001101100000000000110100100000000011010000100000000500100100000000130010001000000005000010100000000100000110)

private theorem key33558833_slice1 : cauchyMapAt8 33558833 P5Blocks negD2c2Map = poly352 := (CompiledRows.P5Check 33558833).trans (by decide +kernel)

private theorem key33558833_slice2 : cauchyMapAt8 33558833 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33558833).trans (by decide +kernel)

private theorem key33558833_slice3 : cauchyMapAt8 33558833 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33558833).trans (by decide +kernel)

private def poly353 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xc110000000000000c100100000000000c100010000000000c100000100000000c02000000000000240101000000000018010010000000000c010001000000001c010000100000001800110000000000120010100000000024000110000000000c0001010000000028000100100000000c000020000000000c000011000000001c000010100000000c000001100000001000000020)

private theorem key33558833_sum : mergeRows8 32 [poly351, poly352, poly3, poly3] = poly353 := by decide +kernel

private theorem key33558833_sign : coefficientCheck8 poly353 = true := by decide +kernel

private theorem key33558833 : checkKey 33558833 = true :=
  checkSlices key33558833_slice0 key33558833_slice1 key33558833_slice2 key33558833_slice3 key33558833_sum key33558833_sign

private def poly354 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4801100201000000240110010200000018010301000000006c010202000000006c010201010000004801010300000000d801010201000000480101010200000006010004000000002401000301000000240100020200000010001301000000000600130001000000320012020000000048001201010000000c00120002000000260011030000000072001102010000003c001101020000000400100400000000180010030100000018001002020000001800030200000000180003010100000024000203000000006c0002020100000024000201020000000c000104000000004800010301000000480001020200000006000004010000000c00000302) ++ (wordPoly (nat_lit 32) (nat_lit 0x1810110002000000161010030000000042101002010000002410100102000000281003010000000018100300010000007210020200000000b41002010100000024100200020000004c10010300000000e41001020100000078100101020000000a100004000000003c100003010000003c100002020000000c021200000000003c021101000000002402110001000000180210020000000024021001010000002402020100000000480201020000000048020101010000000c0200030000000024020002010000000601130000000000480112010000000024011200010000007201110200000000b40111010100000024011100020000001801100300) ++ (wordPoly (nat_lit 32) (nat_lit 0x18200100020000000e200003000000002a2000020100000018200001020000001e1211000000000024121001000000001212100001000000121202000000000060120101000000002412010001000000301200020000000036120001010000002011120000000000741111010000000048111100010000003c1110020000000060111001010000001811100002000000101103000000000090110201000000004811020001000000c811010200000001201101010100000030110100020000003011000300000000901100020100000048110001020000000a101300000000003a10120100000000241012000100000048101102000000007210110101) ++ wordPoly (nat_lit 23) (nat_lit 0x4221000000000000c220100000000001022000100000000062200000100000008211100000000000a2110010000000006211000010000001221020000000000342101010000000024210100010000001a210002000000002a210001010000000c2100000200000006201200000000000a2011010000000006201100010000000420100200000000062010010100000008200300000000002a20020100000000242002000100000030200102000000005420010101))))

private theorem key33559040_slice0 : cauchyMapAt8 33559040 c4Blocks d2c3Map = poly354 := (CompiledRows.c4Check 33559040).trans (by decide +kernel)

private def poly355 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4d1011010100000017101100020000000d10100300000000291010020100000017101001020000000f100301000000003510020200000000471002010100000023100103000000006b100102010000002f10010102000000031000040000000017100003010000001710000202000000170211010000000017021002000000002302100101000000170112010000000035011102000000004701110101000000170110030000000047011002010000002301100102000000030013010000000011001202000000001700120101000000110011030000000035001102010000001700110102000000030010040000000017001003010000001700100202) ++ (wordPoly (nat_lit 32) (nat_lit 0x1201200000000000520110100000000052011000100000003201002000000000520100101000000052002010000000007200102000000000b20010101000000012000030000000005200002010000000b121100000000001d12100100000000111210000100000017120101000000000b1200020000000011120001010000000f1112000000000043111101000000002f111100010000002b11100200000000471110010100000017111000020000002f1102010000000047110102000000005f110101010000000f110003000000002f1100020100000017110001020000000310130000000000211012010000000017101200010000002b10110200) ++ wordPoly (nat_lit 8) (nat_lit 0x32210000000000003220001000000000521110000000000072110010000000005211000010000000b2101010000000005210002000000000521000101)))

private theorem key33559040_slice1 : cauchyMapAt8 33559040 P5Blocks negD2c2Map = poly355 := (CompiledRows.P5Check 33559040).trans (by decide +kernel)

private def poly356 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf101003000000002f1010020100000017101001020000000f100301000000002f1002020000000047100201010000001f100103000000005f100102010000002f100101020000000310000400000000171000030100000017100002020000001702110100000000170201020000000017011201000000002f0111020000000047011101010000002301020200000000170101030000000047010102010000000300130100000000130012020000000017001201010000000f001103000000002f00110201000000170011010200000007000302000000000b000203000000002300020201000000030001040000000017000103010000001700010202) ++ (wordPoly (nat_lit 32) (nat_lit 0x1721000101000000032012000000000003201101000000000720030000000000232002010000000023200200010000002720010200000000472001010100000017200100020000000b20000300000000232000020100000017200001020000000b121100000000000b1210010000000017120101000000000b120002000000000f111200000000003f111101000000002f111100010000001f111002000000002f111001010000002f110201000000004f110102000000005f110101010000000f110003000000002f1100020100000003101300000000001f1012010000000017101200010000002b1011020000000047101101010000001710110002) ++ wordPoly (nat_lit 8) (nat_lit 0x3220100000000000322000100000000032111000000000003211001000000000b210200000000001f2101010000000017210100010000000f21000200)))

private theorem key33559040_slice2 : cauchyMapAt8 33559040 l5Blocks negL5Map = poly356 := (CompiledRows.l5Check 33559040).trans (by decide +kernel)

private theorem key33559040_slice3 : cauchyMapAt8 33559040 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559040).trans (by decide +kernel)

private def poly357 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180112010000000024011200010000000c0111020000000024011101010000002401110002000000180103010000000048010202000000006c01020101000000300101030000000090010102010000004801010102000000060100040000000024010003010000002401000202000000080013010000000006001300010000000c0012020000000018001201010000000c0012000200000004001103000000000c001102010000000c001101020000001000030200000000180003010100000018000203000000004800020201000000240002010200000008000104000000003000010301000000300001020200000006000004010000000c00000302) ++ (wordPoly (nat_lit 32) (nat_lit 0x101100030000000030110002010000003011000102000000021013000000000007101201000000000b101200010000000f1011020000000023101101010000001710110002000000071010030000000017101002010000000b10100102000000081003010000000018100300010000000c100202000000002410020101000000241002000200000008100103000000001810010201000000181001010200000002100004000000000c100003010000000c100002020000000c021200000000000c0211010000000024021100010000002402020100000000300201020000000048020101010000000c0200030000000024020002010000000601130000) ++ wordPoly (nat_lit 28) (nat_lit 0x8220100000000000822000100000000062200000100000001211100000000000121100100000000062102000000000008210101000000000c2101000100000004210002000000000c210001010000000c2100000200000006121100000000000512100100000000121202000000000030120101000000002412010001000000181200020000000024120001010000000f1111010000000017111100010000000f111002000000001711100101000000101103000000000030110201000000004811020001000000301101020000000060110101010000003011010002)))

private theorem key33559040_sum : mergeRows8 32 [poly354, poly355, poly356, poly3] = poly357 := by decide +kernel

private theorem key33559040_sign : coefficientCheck8 poly357 = true := by decide +kernel

private theorem key33559040 : checkKey 33559040 = true :=
  checkSlices key33559040_slice0 key33559040_slice1 key33559040_slice2 key33559040_slice3 key33559040_sum key33559040_sign

private def poly358 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x900101010100000024010100110000002401000300000000480100021000000048010002010000003601000111000000060013000000000048001201000000001000120010000000180012000100000072001102000000003a0011011000000078001101010000001e0011001100000018001003000000001e0010021000000030001002010000002400100111000000180003010000000008000300100000006c0002020000000048000201100000004800020101000000120002001100000048000103000000006400010210000000900001020100000060000101110000000600000400000000180000031000000018000003010000003000000211) ++ (wordPoly (nat_lit 32) (nat_lit 0xc101000110000001810030000000000b4100201000000001e100200100000004810020001000000e4100102000000005c10010110000000f01001010100000030100100110000003c100003000000002e1000021000000078100002010000003c10000111000000240211000000000024021001000000000c0210001000000048020101000000001802010010000000240200020000000024020001100000002401120000000000b4011101000000002401110010000000480111000100000048011002000000003001100110000000480110010100000012011000110000006c010201000000002401020010000000d8010102000000009001010110) ++ (wordPoly (nat_lit 32) (nat_lit 0x22010001000000024200200000000005420010100000000042001001000000030200100010000002a200002000000000620000110000000302000010100000006200000110000001212100000000000241201000000000036120001000000000c120000100000004811110000000000601110010000000008111000100000003011100001000000481102000000000120110101000000003011010010000000601101000100000090110002000000003811000110000000901100010100000018110000110000002410120000000000721011010000000010101100100000003010110001000000421010020000000012101001100000004810100101) ++ wordPoly (nat_lit 7) (nat_lit 0x622000000000000062110000000000024210100000000002a21000100000000182100000100000006201100000000000620100100))))

private theorem key33559041_slice0 : cauchyMapAt8 33559041 c4Blocks d2c3Map = poly358 := (CompiledRows.c4Check 33559041).trans (by decide +kernel)

private def poly359 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f10010101000000171000030000000007100002100000002f100002010000000b1000011100000023021001000000000b021000100000000b020001100000004701110100000000170111001000000047011002000000002301100110000000470110010100000011011000110000002f010101100000001701000210000000110100011100000017001201000000000700120010000000350011020000000021001101100000002f001101010000000b00110011000000170010030000000015001002100000002f001002010000001d0010011100000017000201100000002300010210000000170001011100000007000003100000000b00000211) ++ wordPoly (nat_lit 29) (nat_lit 0x52110000000000005210001000000000520110000000000052010010000000001201000100000000b2001010000000005200002000000000120000110000000111210000000000011120001000000002f11110000000000471110010000000007111000100000002f111000010000005f110101000000002f1100020000000007110001100000002f1100010100000017101200000000004d1011010000000007101100100000002f1011000100000029101002000000000f101001100000002f101001010000000b1010001100000047100201000000006b100102000000000f10010110))

private theorem key33559041_slice1 : cauchyMapAt8 33559041 P5Blocks negD2c2Map = poly359 := (CompiledRows.P5Check 33559041).trans (by decide +kernel)

private def poly360 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x471002010000000017100200100000005f1001020000000037100101100000005f10010101000000171001001100000017100003000000001b100002100000002f10000201000000171000011100000047011101000000001701110010000000170110011000000047010102000000002f010101100000001701000210000000170012010000000007001200100000002f001102000000001f001101100000002f001101010000000b001100110000000f001002100000000b0010011100000023000202000000001700020110000000170001030000000027000102100000002f00010201000000170001011100000007000003100000000b00000211) ++ wordPoly (nat_lit 20) (nat_lit 0x17210100000000001721000100000000232002000000000047200101000000002f2001000100000023200002000000002f200001010000002f111100000000002f111001000000005f110101000000001f110100100000002f110002000000001f110001100000001710120000000000471011010000000003101100100000002f101100010000002f1010020000000003101001100000002f10100101))

private theorem key33559041_slice2 : cauchyMapAt8 33559041 l5Blocks negL5Map = poly360 := (CompiledRows.l5Check 33559041).trans (by decide +kernel)

private theorem key33559041_slice3 : cauchyMapAt8 33559041 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559041).trans (by decide +kernel)

private def poly361 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2401020010000000900101020000000030010101100000009001010101000000240101001100000024010003000000001801000210000000480100020100000024010001110000000600130000000000180012010000000018001200010000000c001102000000000700110110000000180011010100000006001100110000000700100210000000050010011100000018000301000000000800030010000000480002020000000018000201100000004800020101000000120002001100000030000103000000001800010210000000600001020100000030000101110000000600000400000000080000031000000018000003010000001800000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x601100010100000018110000110000000b10120000000000231011010000000004101100100000002f10110001000000171010020000000001101001100000001710100101000000181003000000000024100201000000000610020010000000481002000100000018100102000000001410010110000000301001010100000018100100110000000c100003000000000a100002100000001810000201000000181000011100000024021100000000004802010100000000180201001000000024020002000000001802000110000000240112000000000024011101000000000b0111001000000048011100010000000b011001100000006c01020100) ++ wordPoly (nat_lit 18) (nat_lit 0x6220000000000000c210100000000000c210001000000001821000001000000042001001000000004200001100000000620000011000000241201000000000024120001000000000c1200001000000017111100000000001711100100000000481102000000000060110101000000001011010010000000601101000100000030110002000000001011000110)))

private theorem key33559041_sum : mergeRows8 32 [poly358, poly359, poly360, poly3] = poly361 := by decide +kernel

private theorem key33559041_sign : coefficientCheck8 poly361 = true := by decide +kernel

private theorem key33559041 : checkKey 33559041 = true :=
  checkSlices key33559041_slice0 key33559041_slice1 key33559041_slice2 key33559041_slice3 key33559041_sum key33559041_sign

private def poly362 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1811000010000000181011000000000024101001000000000c101000100000002410020000000000781001010000000030100100100000003c100002000000003c100001100000000410000020000000240111000000000024011001000000001201100010000000480101010000000024010100100000002401000200000000360100011000000006010000200000000c001200000000003c001101000000001e0011001000000018001002000000002400100110000000040010002000000024000201000000001200020010000000480001020000000060000101100000000c000100200000000c0000030000000030000002100000001000000120) ++ wordPoly (nat_lit 7) (nat_lit 0xc21000000000000182001000000000018200001000000000620000010000000181110000000000030110100000000004811000100))

private theorem key33559042_slice0 : cauchyMapAt8 33559042 c4Blocks d2c3Map = poly362 := (CompiledRows.c4Check 33559042).trans (by decide +kernel)

private def poly363 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x17111000000000001711000100000000171011000000000017101001000000000b101000100000002f1001010000000017100002000000000b1000011000000023011001000000001101100010000000110100011000000017001101000000000b0011001000000017001002000000001d00100110000000030010002000000017000101100000000b000002100000000300000120)

private theorem key33559042_slice1 : cauchyMapAt8 33559042 P5Blocks negD2c2Map = poly363 := (CompiledRows.P5Check 33559042).trans (by decide +kernel)

private def poly364 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x17200100000000001720000100000000171011000000000017101001000000002f1001010000000017100100100000001710000200000000171000011000000017001101000000000b001100100000000b001001100000001700010200000000170001011000000003000100200000000b000002100000000300000120)

private theorem key33559042_slice2 : cauchyMapAt8 33559042 l5Blocks negL5Map = poly364 := (CompiledRows.l5Check 33559042).trans (by decide +kernel)

private theorem key33559042_slice3 : cauchyMapAt8 33559042 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559042).trans (by decide +kernel)

private def poly365 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0xc21000000000000062000001000000030110100000000003011000100000000181100001000000017101100000000000b101001000000002410020000000000181001010000000018100100100000000c10000200000000181000011000000004100000200000002401110000000000480101010000000024010100100000002401000200000000240100011000000006010000200000000c001200000000000c0011010000000006001100100000000500100110000000240002010000000012000200100000003000010200000000300001011000000008000100200000000c0000030000000018000002100000000800000120)

private theorem key33559042_sum : mergeRows8 32 [poly362, poly363, poly364, poly3] = poly365 := by decide +kernel

private theorem key33559042_sign : coefficientCheck8 poly365 = true := by decide +kernel

private theorem key33559042 : checkKey 33559042 = true :=
  checkSlices key33559042_slice0 key33559042_slice1 key33559042_slice2 key33559042_slice3 key33559042_sum key33559042_sign

private def poly366 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80010030000000006001002100000002a001002010000000c00100111000000180010010200000006001000120000000800031000000000100003010000000008000300100000003600021100000000240002100100000036000202000000002a000201100000004800020101000000180002001100000030000112000000006c00011101000000180001100200000018000103000000001c000102100000006c00010201000000380001011100000030000101020000000c0001001200000006000013000000001800001201000000180000110200000004000003100000000c000003010000000c000002110000000c000002020000000c00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x24010200010000007c01011100000000480101100100000078010102000000004801010110000000d80101010100000028010100110000001801010002000000240100120000000054010011010000000c010010020000000c0100030000000018010002100000003c0100020100000030010001110000001801000102000000060100001200000006001300000000000c0012100000000038001201000000000800120010000000240012000100000022001111000000001e0011100100000044001102000000000c0011011000000090001101010000000c0011001100000024001100020000000c0010120000000018001011010000000c00101002) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e021100000000000c021010000000001802100100000000060210001000000012021000010000001202020000000000180201100000000048020101000000000c0201001000000024020100010000001e0200110000000012020010010000001202000200000000120200011000000024020001010000000c0200001100000028011200000000002401111000000000880111010000000012011100100000006c011100010000002001101100000000240110100100000028011002000000001401100110000000540110010100000014011000110000000c01100002000000080103000000000024010210000000006c010201000000001801020010) ++ (wordPoly (nat_lit 32) (nat_lit 0x181100000200000020101200000000000a10111000000000641011010000000048101100010000000c1010110000000006101010010000002a10100200000000011010011000000054101001010000001810100002000000101003000000000024100210000000006c10020100000000181002001000000048100200010000004c1001110000000048100110010000007c100102000000002410010110000000d810010101000000201001001100000030100100020000001c100012000000003610001101000000181000100200000014100003000000000a100002100000005a10000201000000141000011100000030100001020000000c10000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x12200200000000003420010100000000032001001000000024200100010000000220001100000000182000020000000005200001100000002a2000010100000003200000110000000c200000020000001012100000000000301201000000000014120010000000002c120001000000000c1200001000000018120000010000004c111100000000000e111010000000004a111001000000000a11100010000000301110000100000048110200000000004c11011000000000dc110101000000002c1101001000000090110100010000004411001100000000361100100100000050110002000000002a110001100000008a110001010000001c11000011) ++ wordPoly (nat_lit 11) (nat_lit 0x6220000000000000821100000000000182101000000000004210010000000001c2100010000000004210000100000000c2100000100000008201100000000000a2010010000000001201000100000000620100001))))))

private theorem key33559056_slice0 : cauchyMapAt8 33559056 c4Blocks d2c3Map = poly366 := (CompiledRows.c4Check 33559056).trans (by decide +kernel)

private def poly367 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x27011002000000000b0110011000000053011001010000000b011000110000000b011000020000001701021000000000170102001000000023010111000000002f0101100100000023010101100000001f01010011000000070100120000000017010011010000000b0100100200000007010002100000000f0100011100000005010000120000000f00120100000000070012001000000005001111000000001d001102000000000f001101100000002f001101010000000f00110011000000070010120000000005001011010000000700100300000000050010021000000029001002010000000b0010011100000017001001020000000500100012) ++ (wordPoly (nat_lit 32) (nat_lit 0x91010110000000005101010010000001b101002000000003b1010010100000017101000020000002f100201000000000b100111000000003b1001020000000004100101100000005f1001010100000007100012000000000510001101000000071000030000000002100002100000002910000201000000041000011100000017100001020000000b0211000000000017021001000000001102100001000000170201100000000017020100100000000b0200110000000011020010010000000b020001100000000b02000011000000070112000000000001011110000000003b011101000000000d0111001000000017011100010000000901101100) ++ (wordPoly (nat_lit 32) (nat_lit 0x72100010000000005201100000000000720100100000000022010001000000005201000010000000b200101000000000520000200000000022000011000000005200001010000000f12100000000000071200100000000007120001000000000712000010000000231111000000000005111010000000003b1110010000000007111000100000002f111000010000000b110110000000003b110101000000000b110100100000000b11001100000000051100100100000017110002000000000511000110000000291100010100000003110000110000000f101200000000000510111000000000371011010000000003101100100000002f10110001) ++ wordPoly (nat_lit 1) (nat_lit 0x721100000))))

private theorem key33559056_slice1 : cauchyMapAt8 33559056 P5Blocks negD2c2Map = poly367 := (CompiledRows.P5Check 33559056).trans (by decide +kernel)

private def poly368 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17011100010000000f0110110000000017011010010000000f011001100000000f0110001100000017010201000000002f0101110000000027010102000000001f010101100000002f010101010000000701001200000000170100110100000007010002100000000f0100011100000007001210000000000f0012010000000007001200100000000f0011110000000017001110010000001b001102000000000b001101100000002f001101010000000f0011001100000017000211000000000b0002020000000017000201100000000f000112000000002f0001110100000007000103000000000f0001021000000017000102010000001f00010111) ++ (wordPoly (nat_lit 32) (nat_lit 0xf10120000000000031011100000000037101101000000002f101100010000001b1010020000000004101001100000002f1010010100000017100210000000001710020100000000171002001000000027100111000000002f10011001000000271001020000000027100101100000002f100101010000001f10010011000000071000120000000017100011010000000710000300000000071000021000000017100002010000000f100001110000000b021100000000000b021010000000000b0210001000000017020101000000000b020011000000000b020001100000000701120000000000170111100000000037011101000000000f01110010) ++ wordPoly (nat_lit 28) (nat_lit 0x7210100000000000721000100000000032011000000000003201001000000000b200200000000001f2001010000000017200100010000000f2000020000000017200001010000000f120100000000000712001000000000071200010000000007120000100000001f1111000000000003111010000000001b11100100000000031110001000000017110200000000002711011000000000471101010000000017110100100000002f110100010000001f1100110000000017110010010000001711000200000000171100011000000017110001010000000f11000011)))

private theorem key33559056_slice2 : cauchyMapAt8 33559056 l5Blocks negL5Map = poly368 := (CompiledRows.l5Check 33559056).trans (by decide +kernel)

private theorem key33559056_slice3 : cauchyMapAt8 33559056 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559056).trans (by decide +kernel)

private def poly369 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300011010100000013001100110000002400110002000000040010120000000012001011010000000c001010020000000800031000000000100003010000000008000300100000001e0002110000000024000210010000002a0002020000000012000201100000004800020101000000180002001100000020000112000000003c00011101000000180001100200000010000103000000000c000102100000005400010201000000180001011100000030000101020000000c0001001200000006000013000000001800001201000000180000110200000004000003100000000c000003010000000c000002110000000c000002020000000c00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c0111000100000006011011000000000c011010010000000701100110000000070110001100000008010300000000000c01021000000000540102010000000024010200010000002801011100000000180101100100000050010102000000000401010110000000a80101010100000008010100110000001801010002000000140100120000000024010011010000000c0100030000000008010002100000003c0100020100000010010001110000001801000102000000060013000000000004001210000000001800120100000000070012001000000024001200010000000c0011110000000006001110010000000a001102000000000f00110110) ++ (wordPoly (nat_lit 32) (nat_lit 0x10100300000000000c1002100000000024100201000000004810020001000000181001110000000018100110010000001810010200000000481001010100000030100100020000000c1000120000000018100011010000001810001002000000041000030000000004100002100000001810000201000000081000011100000018100001020000000c1000001200000006021100000000000502100010000000120202000000000030020101000000000b020100100000002402010001000000060200110000000012020002000000000502000110000000240200010100000018011200000000000a0111100000000014011101000000000b01110010) ++ (wordPoly (nat_lit 32) (nat_lit 0x3200001100000000c2000010100000003200000110000000c20000002000000201201000000000004120010000000001c1200010000000003120000100000001812000001000000081111000000000004111010000000000d111001000000000111100010000000301102000000000018110110000000005811010100000000081101001000000060110100010000001811001100000000181100100100000020110002000000000c110001100000004811000101000000081100001100000018110000020000000b101101000000000310110010000000171011000100000002101011000000000d1010020000000002101001100000001710100101) ++ wordPoly (nat_lit 14) (nat_lit 0x622000000000000102101000000000004210010000000000c2100010000000004210000100000000c21000001000000012011000000000001201001000000000620020000000000082001010000000003200100100000000c2001000100000002200011000000000220000200)))))

private theorem key33559056_sum : mergeRows8 32 [poly366, poly367, poly368, poly3] = poly369 := by decide +kernel

private theorem key33559056_sign : coefficientCheck8 poly369 = true := by decide +kernel

private theorem key33559056 : checkKey 33559056 = true :=
  checkSlices key33559056_slice0 key33559056_slice1 key33559056_slice2 key33559056_slice3 key33559056_sum key33559056_sign

private def poly370 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1e001110000000009000110100000000300011001000000048001100010000001800101100000000060010101000000018001010010000002a00100200000000340010011000000030001001010000001e00100011000000240002100000000048000201000000003c000200100000006c00011100000000200001101000000030000110010000006c00010200000000a800010110000000600001010100000010000100200000003c0001001100000018000012000000001e00001110000000300000110100000012000010110000000c00000300000000360000021000000018000002010000000a000001200000003c000001110000000800000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x3610001100000000061000101000000030100010010000005a10000200000000461000011000000060100001010000000310000020000000301000001100000012021000000000002402010000000000120200100000000024020001000000001e020000100000006c01110000000000240110100000000054011001000000003401100010000000180110000100000024010200000000004801011000000000d8010101000000007801010010000000300101000100000054010011000000001c0100101000000018010010010000003c010002000000008401000110000000300100010100000012010000200000001e010000110000002400120000) ++ wordPoly (nat_lit 23) (nat_lit 0xc21000000000000062010000000000024200100000000002a200001000000000320000010000000182000000100000018120000000000003011100000000000901101000000000036110010000000008a110001000000003a1100001000000030110000010000004810110000000000061010100000000054101001000000000810100010000000301010000100000048100200000000004810011000000000d81001010000000050100100100000006010010001)))

private theorem key33559057_slice0 : cauchyMapAt8 33559057 c4Blocks d2c3Map = poly370 := (CompiledRows.c4Check 33559057).trans (by decide +kernel)

private def poly371 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1100001100000002f1000010100000011021000000000001102001000000000110200001000000017011100000000005301100100000000270110001000000017011000010000002f010110000000002f0101001000000017010011000000000f0100101000000017010010010000002b01000110000000010100002000000011010000110000002f0011010000000027001100100000000500101100000000010010101000000029001002000000002b001001100000002f001001010000001d001000110000000f000110100000001f00010110000000090000111000000005000010110000000d0000021000000002000001200000000b00000111) ++ wordPoly (nat_lit 15) (nat_lit 0x52010000000000005200001000000002f111000000000000511001000000000291100010000000005110000100000002f1011000000000005101010000000003b1010010000000007101000100000002f101000010000005f10010100000000051000110000000001100010100000002910000200))

private theorem key33559057_slice1 : cauchyMapAt8 33559057 P5Blocks negD2c2Map = poly371 := (CompiledRows.P5Check 33559057).trans (by decide +kernel)

private def poly372 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17110000100000002f101100000000002f101001000000002f100110000000002f100101000000003f1001001000000017100011000000000710001010000000171000020000000027100001100000001701110000000000170110100000000017011000100000002f010101000000000f01010010000000170100110000000007010010100000001f01000110000000070100002000000017001110000000002f00110100000000270011001000000007001010100000000f001001100000002f000111000000000f0001101000000017000102000000003f000101100000000f000100200000000f0000111000000007000002100000000700000120) ++ wordPoly (nat_lit 5) (nat_lit 0x172001000000000017200001000000002f1101000000000017110010000000001711000100))

private theorem key33559057_slice2 : cauchyMapAt8 33559057 l5Blocks negL5Map = poly372 := (CompiledRows.l5Check 33559057).trans (by decide +kernel)

private theorem key33559057_slice3 : cauchyMapAt8 33559057 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559057).trans (by decide +kernel)

private def poly373 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3801000110000000300100010100000008010000200000000c010000110000002400120000000000060011100000000030001101000000001f0011001000000048001100010000001200101100000000030010101000000018001010010000000700100110000000240002100000000048000201000000003c000200100000003c0001110000000030000110010000005400010200000000480001011000000060000101010000003c000100110000001800001200000000040000111000000030000011010000000c000010110000000c0000030000000020000002100000001800000201000000040000012000000030000001110000000800000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x48110001000000001c110000100000003011000001000000171011000000000017101001000000004810020000000000181001100000000048100101000000001010010010000000601001000100000018100011000000000310001010000000301000100100000018100002000000001c10000110000000301000010100000003100000200000003010000011000000240201000000000024020001000000000c020000100000003c011100000000000c011010000000000b0110001000000024010200000000001801011000000000a80101010000000038010100100000003001010001000000240100110000000004010010100000003c01000200) ++ wordPoly (nat_lit 8) (nat_lit 0xc210000000000000c200100000000000c2000010000000003200000100000001820000001000000181200000000000060110100000000001811001000)))

private theorem key33559057_sum : mergeRows8 32 [poly370, poly371, poly372, poly3] = poly373 := by decide +kernel

private theorem key33559057_sign : coefficientCheck8 poly373 = true := by decide +kernel

private theorem key33559057 : checkKey 33559057 = true :=
  checkSlices key33559057_slice0 key33559057_slice1 key33559057_slice2 key33559057_slice3 key33559057_sum key33559057_sign

private def poly374 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc200000000000001811000000000000181010000000000030100100000000001810001000000000301000010000000024100000100000000c0110000000000018010100000000000c010010000000001801000100000000180100001000000024001100000000000c0010100000000018001001000000001800100010000000180001100000000030000101000000003000010010000000180000110000000012000010100000000c0000020000000030000001100000000e00000020)

private theorem key33559058_slice0 : cauchyMapAt8 33559058 c4Blocks d2c3Map = poly374 := (CompiledRows.c4Check 33559058).trans (by decide +kernel)

private def poly375 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x171010000000000017100001000000000b011000000000000b010010000000000b010000100000001700100100000000170010001000000005000010100000000b00000110)

private theorem key33559058_slice1 : cauchyMapAt8 33559058 P5Blocks negD2c2Map = poly375 := (CompiledRows.P5Check 33559058).trans (by decide +kernel)

private theorem key33559058_slice2 : cauchyMapAt8 33559058 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33559058).trans (by decide +kernel)

private theorem key33559058_slice3 : cauchyMapAt8 33559058 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559058).trans (by decide +kernel)

private def poly376 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xc2000000000000018110000000000003010010000000000181000100000000018100001000000002410000010000000180101000000000018010001000000000c0100001000000024001100000000000c0010100000000018000110000000003000010100000000300001001000000018000011000000000c000010100000000c0000020000000024000001100000000e00000020)

private theorem key33559058_sum : mergeRows8 32 [poly374, poly375, poly3, poly3] = poly376 := by decide +kernel

private theorem key33559058_sign : coefficientCheck8 poly376 = true := by decide +kernel

private theorem key33559058 : checkKey 33559058 = true :=
  checkSlices key33559058_slice0 key33559058_slice1 key33559058_slice2 key33559058_slice3 key33559058_sum key33559058_sign

private def poly377 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240011000100000002001020000000000c00101100000000020010101000000012001010010000000400100200000000080010011000000012001001010000000c001000110000001200021000000000120002010000000012000200100000000c000120000000003000011100000000100001101000000024000110010000000c00010200000000200001011000000024000101010000000400010020000000180001001100000006000021000000000600002001000000060000120000000008000011100000001800001101000000080000101100000004000002100000000600000201000000020000012000000010000001110000000200000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e100001010000000210000020000000101000001100000004021000000000000c020100000000000a020010000000000602000100000000060200001000000006020000010000001e01110000000000120110100000000010011001000000000a0110001000000012011000010000001201020000000000300101100000000030010101000000001c0101001000000024010100010000000a0100200000000020010011000000000c010010100000001e01001001000000060100020000000014010001100000001801000101000000020100002000000014010000110000000c0012000000000018001110000000001e001101000000000c00110010) ++ wordPoly (nat_lit 30) (nat_lit 0x62100000000000004201000000000000c2001000000000006200010000000000a200001000000000420000010000000062000000100000006120000000000001011100000000000301101000000000020110010000000002011000100000000141100001000000018110000010000001e101100000000000c101010000000001410100100000000081010001000000012101000010000001210020000000000301001100000000030100101000000002010010010000000241001000100000006100020000000002010001100000000081000101000000018100010010000000a100002000000001410000110)))

private theorem key33559072_slice0 : cauchyMapAt8 33559072 c4Blocks d2c3Map = poly377 := (CompiledRows.c4Check 33559072).trans (by decide +kernel)

private def poly378 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7101010000000000d101001000000000710100010000000111010000100000017100101000000000710001100000000031000020000000011100001010000000302100000000000030200100000000003020000100000000b0111000000000003011010000000000f011001000000000301100010000000110110000100000017010110000000001701010010000000030100200000000007010011000000000301001010000000110100100100000007010001100000000b010000110000000b001101000000000b00110010000000070010110000000003001010100000000300100200000000070010011000000011001001010000000b00100011) ++ wordPoly (nat_lit 7) (nat_lit 0x32010000000000003200001000000000f111000000000000711001000000000071100010000000007110000100000000b10110000))

private theorem key33559072_slice1 : cauchyMapAt8 33559072 P5Blocks negD2c2Map = poly378 := (CompiledRows.P5Check 33559072).trans (by decide +kernel)

private def poly379 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7110000100000000b101100000000000b101001000000000f1001100000000007100101000000000f100100100000000710001100000000031000020000000007100001100000000302010000000000030200100000000003020000100000000b011100000000000b011010000000000b0110001000000007010110000000000f010101000000000701010010000000030100200000000007010011000000000701001010000000070100011000000003010000200000000b001110000000000b001101000000000b0011001000000003000120000000000f00011100000000070001101000000003000102000000000f000101100000000300010020) ++ wordPoly (nat_lit 5) (nat_lit 0x32001000000000003200001000000000f1101000000000007110010000000000711000100))

private theorem key33559072_slice2 : cauchyMapAt8 33559072 l5Blocks negL5Map = poly379 := (CompiledRows.l5Check 33559072).trans (by decide +kernel)

private theorem key33559072_slice3 : cauchyMapAt8 33559072 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559072).trans (by decide +kernel)

private def poly380 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8010000110000000c001200000000000c0011100000000006001101000000000b00110010000000240011000100000002001020000000000400101100000000010010101000000012001010010000001200021000000000120002010000000012000200100000000800012000000000200001110000000008000110100000002400011001000000080001020000000010000101100000002400010101000000180001001100000006000021000000000600002001000000060000120000000008000011100000001800001101000000080000101100000004000002100000000600000201000000020000012000000010000001110000000200000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x101001010000000010100100100000002410010001000000061000200000000010100011000000000810001010000000181000100100000002100002000000000c100001100000000c10000101000000021000002000000010100000110000000802010000000000020200100000000006020001000000000102000010000000060200000100000006011100000000000201101000000000050110001000000012010200000000001001011000000000200101010000000003010100100000002401010001000000020100200000000010010011000000000c010010010000000601000200000000040100011000000018010001010000000101000020) ++ wordPoly (nat_lit 17) (nat_lit 0x6210000000000000820010000000000062000100000000002200001000000000420000010000000062000000100000006120000000000002011010000000000101100100000000010110001000000000411000010000000181100000100000006101100000000000410101000000000051010010000000012100200000000002010011000)))

private theorem key33559072_sum : mergeRows8 32 [poly377, poly378, poly379, poly3] = poly380 := by decide +kernel

private theorem key33559072_sign : coefficientCheck8 poly380 = true := by decide +kernel

private theorem key33559072 : checkKey 33559072 = true :=
  checkSlices key33559072_slice0 key33559072_slice1 key33559072_slice2 key33559072_slice3 key33559072_sum key33559072_sign

private def poly381 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x62000000000000018110000000000001210100000000000241001000000000018100010000000001e100001000000001c100000100000000602000000000000120110000000000024010100000000001e01001000000000180100010000000026010000100000002400110000000000120010100000000012001001000000001800100010000000240001100000000024000101000000003000010010000000060000200000000018000011000000001a00001010000000060000020000000022000001100000000e00000020)

private theorem key33559073_slice0 : cauchyMapAt8 33559073 c4Blocks d2c3Map = poly381 := (CompiledRows.c4Check 33559073).trans (by decide +kernel)

private def poly382 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x111010000000000011100001000000001101100000000000110100100000000011010000100000001100100100000000170010001000000005000010100000000500000110)

private theorem key33559073_slice1 : cauchyMapAt8 33559073 P5Blocks negD2c2Map = poly382 := (CompiledRows.P5Check 33559073).trans (by decide +kernel)

private theorem key33559073_slice2 : cauchyMapAt8 33559073 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33559073).trans (by decide +kernel)

private theorem key33559073_slice3 : cauchyMapAt8 33559073 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559073).trans (by decide +kernel)

private def poly383 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x6200000000000001811000000000000241001000000000018100010000000000c100001000000001c10000010000000060200000000000024010100000000000c01001000000000180100010000000014010000100000002400110000000000120010100000000024000110000000002400010100000000300001001000000006000020000000001800001100000000140000101000000006000002000000001c000001100000000e00000020)

private theorem key33559073_sum : mergeRows8 32 [poly381, poly382, poly3, poly3] = poly383 := by decide +kernel

private theorem key33559073_sign : coefficientCheck8 poly383 = true := by decide +kernel

private theorem key33559073 : checkKey 33559073 = true :=
  checkSlices key33559073_slice0 key33559073_slice1 key33559073_slice2 key33559073_slice3 key33559073_sum key33559073_sign

private def poly384 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18100100020000001810000300000000481000020100000024100001020000000801120000000000280111010000000018011100010000001001100200000000180110010100000018010201000000003001010200000000300101010100000008010003000000001801000201000000020013000000000018001201000000000c0012000100000026001102000000003c001101010000000c00110002000000080010030000000018001002010000000c0010010200000008000301000000002400020200000000240002010100000018000103000000004800010201000000180001010200000002000004000000000c000003010000000c00000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x821100000000000182101000000000020210001000000000c2100000100000008201100000000000a2010010000000006201000010000001220020000000000342001010000000024200100010000001a200002000000002a200001010000000c200000020000001e11110000000000241110010000000012111000010000001211020000000000601101010000000024110100010000003011000200000000361100010100000010101200000000003a1011010000000024101100010000001e1010020000000030101001010000000c1010000200000008100300000000004810020100000000241002000100000064100102000000009010010101) ++ wordPoly (nat_lit 1) (nat_lit 0x231000000)))

private theorem key33559296_slice0 : cauchyMapAt8 33559296 c4Blocks d2c3Map = poly384 := (CompiledRows.c4Check 33559296).trans (by decide +kernel)

private def poly385 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x72010010000000005201000010000000b20010100000000052000020000000005200001010000000b111100000000001d11100100000000111110000100000017110101000000000b110002000000001111000101000000071012000000000021101101000000001710110001000000151010020000000023101001010000000b10100002000000171002010000000023100102000000002f10010101000000071000030000000017100002010000000b100001020000000f011101000000000f011002000000001701100101000000070012010000000011001102000000001700110101000000070010030000000017001002010000000b00100102) ++ wordPoly (nat_lit 3) (nat_lit 0x72110000000000007210001000000000520110000))

private theorem key33559296_slice1 : cauchyMapAt8 33559296 P5Blocks negD2c2Map = poly385 := (CompiledRows.P5Check 33559296).trans (by decide +kernel)

private def poly386 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x7210100000000000721000100000000032011000000000003201001000000000b200200000000001f2001010000000017200100010000000f2000020000000017200001010000000b111100000000000b1110010000000017110101000000000b1100020000000007101200000000001f1011010000000017101100010000000f101002000000001710100101000000171002010000000027100102000000002f10010101000000071000030000000017100002010000000f011101000000000f0101020000000007001201000000000f0011020000000017001101010000000b0002020000000007000103000000001700010201)

private theorem key33559296_slice2 : cauchyMapAt8 33559296 l5Blocks negL5Map = poly386 := (CompiledRows.l5Check 33559296).trans (by decide +kernel)

private theorem key33559296_slice3 : cauchyMapAt8 33559296 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559296).trans (by decide +kernel)

private def poly387 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8100300000000001810020100000000241002000100000018100102000000003010010101000000181001000200000008100003000000001810000201000000181000010200000008011200000000000801110100000000180111000100000018010201000000002001010200000000300101010100000008010003000000001801000201000000020013000000000008001201000000000c0012000100000004001102000000000c001101010000000c0011000200000008000301000000001800020200000000240002010100000010000103000000003000010201000000180001010200000002000004000000000c000003010000000c00000202) ++ wordPoly (nat_lit 23) (nat_lit 0x231000000000000102101000000000010210001000000000c2100000100000001201100000000000120100100000000062002000000000008200101000000000c2001000100000004200002000000000c200001010000000c20000002000000061111000000000005111001000000001211020000000000301101010000000024110100010000001811000200000000241100010100000007101101000000000b1011000100000007101002000000000b10100101))

private theorem key33559296_sum : mergeRows8 32 [poly384, poly385, poly386, poly3] = poly387 := by decide +kernel

private theorem key33559296_sign : coefficientCheck8 poly387 = true := by decide +kernel

private theorem key33559296 : checkKey 33559296 = true :=
  checkSlices key33559296_slice0 key33559296_slice1 key33559296_slice2 key33559296_slice3 key33559296_sum key33559296_sign

private def poly388 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x90100101000000001810010010000000301001000100000048100002000000001c1000011000000048100001010000000c1000001100000018011100000000001801100100000000080110001000000030010101000000001001010010000000180100020000000018010001100000000c001200000000003c001101000000000c001100100000001800110001000000180010020000000010001001100000001800100101000000060010001100000024000201000000000c000200100000004800010200000000300001011000000030000101010000000c000100110000000c00000300000000180000021000000018000002010000001200000111) ++ wordPoly (nat_lit 14) (nat_lit 0xc21000000000000062010000000000024200100000000002a2000010000000018200000010000001211100000000000241101000000000036110001000000000c1100001000000024101100000000003010100100000000041010001000000018101000010000002410020000))

private theorem key33559297_slice0 : cauchyMapAt8 33559297 c4Blocks d2c3Map = poly388 := (CompiledRows.c4Check 33559297).trans (by decide +kernel)

private def poly389 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x52010000000000005200001000000001111100000000000111100010000000017101100000000002310100100000000031010001000000017101000010000002f100101000000001710000200000000031000011000000017100001010000001701100100000000070110001000000007010001100000001700110100000000070011001000000017001002000000000b00100110000000170010010100000005001000110000000f0001011000000007000002100000000500000111)

private theorem key33559297_slice1 : cauchyMapAt8 33559297 P5Blocks negD2c2Map = poly389 := (CompiledRows.P5Check 33559297).trans (by decide +kernel)

private def poly390 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x17200100000000001720000100000000171011000000000017101001000000002f100101000000000f1001001000000017100002000000000f1000011000000017001101000000000700110010000000070010011000000017000102000000000f000101100000000700000210)

private theorem key33559297_slice2 : cauchyMapAt8 33559297 l5Blocks negL5Map = poly390 := (CompiledRows.l5Check 33559297).trans (by decide +kernel)

private theorem key33559297_slice3 : cauchyMapAt8 33559297 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559297).trans (by decide +kernel)

private def poly391 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24110001000000000c110000100000000b101100000000000b1010010000000024100200000000003010010100000000081001001000000030100100010000001810000200000000081000011000000030100001010000000c10000011000000180111000000000030010101000000001001010010000000180100020000000010010001100000000c001200000000000c0011010000000003001100100000001800110001000000030010011000000024000201000000000c000200100000003000010200000000100001011000000030000101010000000c000100110000000c00000300000000080000021000000018000002010000000c00000111) ++ wordPoly (nat_lit 5) (nat_lit 0xc210000000000000c200100000000000c2000010000000018200000010000002411010000))

private theorem key33559297_sum : mergeRows8 32 [poly388, poly389, poly390, poly3] = poly391 := by decide +kernel

private theorem key33559297_sign : coefficientCheck8 poly391 = true := by decide +kernel

private theorem key33559297 : checkKey 33559297 = true :=
  checkSlices key33559297_slice0 key33559297_slice1 key33559297_slice2 key33559297_slice3 key33559297_sum key33559297_sign

private def poly392 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xc200000000000000c10100000000000181001000000000024100001000000000c100000100000000c001100000000000c00100100000000060010001000000018000101000000000c000100100000000c0000020000000012000001100000000200000020)

private theorem key33559298_slice0 : cauchyMapAt8 33559298 c4Blocks d2c3Map = poly392 := (CompiledRows.c4Check 33559298).trans (by decide +kernel)

private def poly393 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb101000000000000b100001000000000b0010010000000005001000100000000500000110)

private theorem key33559298_slice1 : cauchyMapAt8 33559298 P5Blocks negD2c2Map = poly393 := (CompiledRows.P5Check 33559298).trans (by decide +kernel)

private theorem key33559298_slice2 : cauchyMapAt8 33559298 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33559298).trans (by decide +kernel)

private theorem key33559298_slice3 : cauchyMapAt8 33559298 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559298).trans (by decide +kernel)

private def poly394 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xc20000000000000181001000000000018100001000000000c100000100000000c0011000000000018000101000000000c000100100000000c000002000000000c000001100000000200000020)

private theorem key33559298_sum : mergeRows8 32 [poly392, poly393, poly3, poly3] = poly394 := by decide +kernel

private theorem key33559298_sign : coefficientCheck8 poly394 = true := by decide +kernel

private theorem key33559298 : checkKey 33559298 = true :=
  checkSlices key33559298_slice0 key33559298_slice1 key33559298_slice2 key33559298_slice3 key33559298_sum key33559298_sign

private def poly395 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xa010011000000000601001001000000060100020000000006010001100000000c010001010000000401000011000000080012000000000008001110000000001e001101000000000400110010000000180011000100000006001011000000000600101001000000080010020000000004001001100000001200100101000000040010001100000006000210000000001200020100000000060002001000000018000111000000000c00011001000000180001020000000010000101100000002400010101000000080001001100000006000012000000000c00001101000000020000030000000004000002100000000c000002010000000800000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x81110000000000018110100000000000a11001000000000161100010000000006110000100000000c110000010000001e1011000000000006101010000000001c10100100000000041010001000000012101000010000001210020000000000181001100000000048100101000000001010010010000000241001000100000016100011000000000c100010010000001a100002000000000e100001100000002a1000010100000008100000110000000a01110000000000040110100000000008011001000000000201100010000000060110000100000006010200000000000801011000000000180101010000000004010100100000000c01010001) ++ wordPoly (nat_lit 8) (nat_lit 0x23000000000000006210000000000000820100000000000182001000000000006200010000000001a2000010000000004200000100000000c20000001)))

private theorem key33559312_slice0 : cauchyMapAt8 33559312 c4Blocks d2c3Map = poly395 := (CompiledRows.c4Check 33559312).trans (by decide +kernel)

private def poly396 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x720100000000000072000010000000007111000000000000311001000000000031100010000000003110000100000000b10110000000000031010100000000015101001000000000310100010000000111010000100000017100101000000000310001100000000071000020000000011100001010000000301110000000000070110010000000005011000010000000701011000000000070101001000000003010011000000000501001001000000030100011000000003010000110000000b00110100000000030011001000000003001011000000000700100200000000030010011000000011001001010000000300100011)

private theorem key33559312_slice1 : cauchyMapAt8 33559312 P5Blocks negD2c2Map = poly396 := (CompiledRows.P5Check 33559312).trans (by decide +kernel)

private def poly397 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x720010000000000072000010000000007110100000000000311001000000000031100010000000003110000100000000b101100000000000b1010010000000007100110000000000f10010100000000071001001000000003100011000000000710000200000000031000011000000003011100000000000301101000000000030110001000000007010101000000000301001100000000030100011000000003001110000000000b001101000000000300110010000000070001110000000007000102000000000700010110)

private theorem key33559312_slice2 : cauchyMapAt8 33559312 l5Blocks negL5Map = poly397 := (CompiledRows.l5Check 33559312).trans (by decide +kernel)

private theorem key33559312_slice3 : cauchyMapAt8 33559312 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559312).trans (by decide +kernel)

private def poly398 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x20111000000000001011000100000000601020000000000100101010000000003010100100000000c010100010000000201001100000000060100020000000001010001100000000c01000101000000080012000000000004001110000000000600110100000000030011001000000018001100010000000200101100000000060010100100000006000210000000001200020100000000060002001000000010000111000000000c00011001000000100001020000000008000101100000002400010101000000080001001100000006000012000000000c00001101000000020000030000000004000002100000000c000002010000000800000111) ++ wordPoly (nat_lit 26) (nat_lit 0x2300000000000000621000000000000102001000000000006200010000000000a2000010000000004200000100000000c20000001000000101101000000000002110010000000000e1100010000000001110000100000000c11000001000000061011000000000002101010000000000510100100000000121002000000000010100110000000002010010100000000081001001000000024100100010000000e100011000000000c100010010000000a100002000000000a1000011000000018100001010000000810000011))

private theorem key33559312_sum : mergeRows8 32 [poly395, poly396, poly397, poly3] = poly398 := by decide +kernel

private theorem key33559312_sign : coefficientCheck8 poly398 = true := by decide +kernel

private theorem key33559312 : checkKey 33559312 = true :=
  checkSlices key33559312_slice0 key33559312_slice1 key33559312_slice2 key33559312_slice3 key33559312_sum key33559312_sign

private def poly399 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc200000000000000c11000000000000121010000000000024100100000000000c100010000000002a10000100000000141000001000000006011000000000000c0101000000000006010010000000000c010001000000000a010000100000001800110000000000060010100000000012001001000000000c001000100000000c00011000000000240001010000000018000100100000000c0000110000000006000010100000000c000002000000001a000001100000000400000020)

private theorem key33559313_slice0 : cauchyMapAt8 33559313 c4Blocks d2c3Map = poly399 := (CompiledRows.c4Check 33559313).trans (by decide +kernel)

private def poly400 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x1110100000000000111000010000000005011000000000000501001000000000050100001000000011001001000000000b0010001000000001000010100000000500000110)

private theorem key33559313_slice1 : cauchyMapAt8 33559313 P5Blocks negD2c2Map = poly400 := (CompiledRows.P5Check 33559313).trans (by decide +kernel)

private theorem key33559313_slice2 : cauchyMapAt8 33559313 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33559313).trans (by decide +kernel)

private theorem key33559313_slice3 : cauchyMapAt8 33559313 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559313).trans (by decide +kernel)

private def poly401 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xc200000000000000c1100000000000024100100000000000c10001000000000181000010000000014100000100000000c010100000000000c010001000000000401000010000000180011000000000006001010000000000c00011000000000240001010000000018000100100000000c0000110000000004000010100000000c0000020000000014000001100000000400000020)

private theorem key33559313_sum : mergeRows8 32 [poly399, poly400, poly3, poly3] = poly401 := by decide +kernel

private theorem key33559313_sign : coefficientCheck8 poly401 = true := by decide +kernel

private theorem key33559313 : checkKey 33559313 = true :=
  checkSlices key33559313_slice0 key33559313_slice1 key33559313_slice2 key33559313_slice3 key33559313_sum key33559313_sign

private def poly402 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x23000000000000004201000000000000c20010000000000102000010000000006200000010000000a101100000000000c101001000000000610100001000000061002000000000020100101000000000c100100010000001010000200000000121000010100000002001200000000000a0011010000000006001100010000000400100200000000060010010100000006000201000000000c000102000000000c0001010100000002000003000000000600000201)

private theorem key33559552_slice0 : cauchyMapAt8 33559552 c4Blocks d2c3Map = poly402 := (CompiledRows.c4Check 33559552).trans (by decide +kernel)

private def poly403 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x3201000000000000320000100000000031011000000000009101001000000000510100001000000071001010000000003100002000000000510000101000000030011010000000003001002000000000500100101)

private theorem key33559552_slice1 : cauchyMapAt8 33559552 P5Blocks negD2c2Map = poly403 := (CompiledRows.P5Check 33559552).trans (by decide +kernel)

private def poly404 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3200100000000000320000100000000031011000000000003101001000000000710010100000000031000020000000003001101000000000300010200)

private theorem key33559552_slice2 : cauchyMapAt8 33559552 l5Blocks negL5Map = poly404 := (CompiledRows.l5Check 33559552).trans (by decide +kernel)

private theorem key33559552_slice3 : cauchyMapAt8 33559552 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559552).trans (by decide +kernel)

private def poly405 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x23000000000000008200100000000000820000100000000062000000100000002101100000000000110100100000000061002000000000010100101000000000c1001000100000008100002000000000c10000101000000020012000000000002001101000000000600110001000000060002010000000008000102000000000c0001010100000002000003000000000600000201)

private theorem key33559552_sum : mergeRows8 32 [poly402, poly403, poly404, poly3] = poly405 := by decide +kernel

private theorem key33559552_sign : coefficientCheck8 poly405 = true := by decide +kernel

private theorem key33559552 : checkKey 33559552 = true :=
  checkSlices key33559552_slice0 key33559552_slice1 key33559552_slice2 key33559552_slice3 key33559552_sum key33559552_sign

private def poly406 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x62000000000000006101000000000000c10010000000000121000010000000004100000100000000600110000000000060010010000000002001000100000000c00010100000000040001001000000006000002000000000600000110)

private theorem key33559553_slice0 : cauchyMapAt8 33559553 c4Blocks d2c3Map = poly406 := (CompiledRows.c4Check 33559553).trans (by decide +kernel)

private def poly407 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5101000000000000510000100000000050010010000000001001000100000000100000110)

private theorem key33559553_slice1 : cauchyMapAt8 33559553 P5Blocks negD2c2Map = poly407 := (CompiledRows.P5Check 33559553).trans (by decide +kernel)

private theorem key33559553_slice2 : cauchyMapAt8 33559553 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33559553).trans (by decide +kernel)

private theorem key33559553_slice3 : cauchyMapAt8 33559553 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33559553).trans (by decide +kernel)

private def poly408 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x6200000000000000c100100000000000c10000100000000041000001000000006001100000000000c00010100000000040001001000000006000002000000000400000110)

private theorem key33559553_sum : mergeRows8 32 [poly406, poly407, poly3, poly3] = poly408 := by decide +kernel

private theorem key33559553_sign : coefficientCheck8 poly408 = true := by decide +kernel

private theorem key33559553 : checkKey 33559553 = true :=
  checkSlices key33559553_slice0 key33559553_slice1 key33559553_slice2 key33559553_slice3 key33559553_sum key33559553_sign

private def poly409 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2a012002010000001801200102000000300112020000000036011201010000003001110300000000900111020100000048011101020000000a011004000000003c011003010000003c011002020000000c01020300000000240102020100000006010104000000002401010301000000240101020200000006010004010000000c0100030200000006002202000000000600220101000000060021030000000012002102010000000c0021010200000002002004000000000c002003010000000c002002020000000600120300000000120012020100000004001104000000001800110301000000180011020200000006001004010000000c00100302) ++ (wordPoly (nat_lit 32) (nat_lit 0x24030101010000000c0300030000000024030002010000000c0300010200000006022200000000001a02210100000000120221000100000018022002000000002a022001010000000c0220000200000030021201000000001202120001000000640211020000000090021101010000001802110002000000260210030000000072021002010000003c021001020000002402020200000000240202010100000024020103000000006c020102010000002402010102000000060200040000000024020003010000002402000202000000100122010000000006012200010000001a012102000000002a012101010000000c012100020000000e01200300) ++ wordPoly (nat_lit 18) (nat_lit 0x20420000000000004041100000000000a04100100000000060410000100000006040101000000000604000200000000060400010100000006032100000000000e032001000000000c0320000100000006031200000000003003110100000000180311000100000026031002000000003c031001010000000c031000020000000c030201000000002403010200)))

private theorem key33562624_slice0 : cauchyMapAt8 33562624 c4Blocks d2c3Map = poly409 := (CompiledRows.c4Check 33562624).trans (by decide +kernel)

private def poly410 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x30410010000000001032001000000000f03110100000000110310020000000017031001010000000502210100000000030220020000000005022001010000000b0212010000000023021102000000002f02110101000000110210030000000035021002010000001702100102000000030122010000000005012102000000000501210101000000010120030000000005012002010000000b0112020000000011011201010000000f011103000000002f011102010000001701110102000000030110040000000017011003010000001701100202)

private theorem key33562624_slice1 : cauchyMapAt8 33562624 P5Blocks negD2c2Map = poly410 := (CompiledRows.P5Check 33562624).trans (by decide +kernel)

private def poly411 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x23022001010000000b022000020000000b0212010000000027021102000000002f021101010000000f021003000000002f0210020100000017021001020000000b020202000000000b02010300000000230201020100000001020004000000000b020003010000000b0200020200000003012201000000000f0121020000000017012101010000000b01200300000000230120020100000017012001020000000b011202000000000f011103000000002f01110201000000030110040000000017011003010000001701100202000000010022020000000003002103000000000b0021020100000001002004000000000b002003010000000b00200202) ++ wordPoly (nat_lit 16) (nat_lit 0x1042000000000000304100100000000010400020000000003032100000000000b032001000000000b032000010000000f031101000000000f0310020000000017031001010000000b0301020000000003030003000000000b0300020100000001022200000000000f022101000000000b022100010000001302200200))

private theorem key33562624_slice2 : cauchyMapAt8 33562624 l5Blocks negL5Map = poly411 := (CompiledRows.l5Check 33562624).trans (by decide +kernel)

private theorem key33562624_slice3 : cauchyMapAt8 33562624 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562624).trans (by decide +kernel)

private def poly412 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x801220100000000060122000100000004012102000000000c012101010000000c012100020000001801120200000000240112010100000010011103000000003001110201000000300111010200000002011004000000000c011003010000000c011002020000000c01020300000000240102020100000006010104000000002401010301000000240101020200000006010004010000000c0100030200000004002202000000000600220101000000020021030000000006002102010000000c002101020000000600120300000000120012020100000004001104000000001800110301000000180011020200000006001004010000000c00100302) ++ (wordPoly (nat_lit 32) (nat_lit 0x20321000000000006031200000000001003110100000000180311000100000004031002000000000c031001010000000c031000020000000c0302010000000018030102000000002403010101000000080300030000000018030002010000000c030001020000000402220000000000040221010000000006022100010000001802120100000000120212000100000018021102000000003002110101000000180211000200000004021003000000000c021002010000000c0210010200000018020202000000002402020101000000180201030000000048020102010000002402010102000000040200040000000018020003010000001802000202) ++ wordPoly (nat_lit 6) (nat_lit 0x40411000000000002041001000000000604100001000000060401010000000004040002000000000604000101)))

private theorem key33562624_sum : mergeRows8 32 [poly409, poly410, poly411, poly3] = poly412 := by decide +kernel

private theorem key33562624_sign : coefficientCheck8 poly412 = true := by decide +kernel

private theorem key33562624 : checkKey 33562624 = true :=
  checkSlices key33562624_slice0 key33562624_slice1 key33562624_slice2 key33562624_slice3 key33562624_sum key33562624_sign

private def poly413 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48010102100000004801010201000000360101011100000006010004000000001801000310000000180100030100000030010002110000000600220100000000020022001000000012002102000000000600210110000000180021010100000006002100110000000c00200300000000060020021000000018002002010000000c0020011100000012001202000000001200120110000000180011030000000020001102100000003000110201000000240011011100000006001004000000000c0010031000000018001003010000001e001002110000000c000202100000000c00010310000000120001021100000002000004100000000600000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e0210001100000024020201000000000c020200100000006c02010200000000480201011000000048020101010000001202010011000000240200030000000032020002100000004802000201000000300200011100000006012200000000002a01210100000000060121001000000018012100010000002a012002000000000e0120011000000030012001010000000c012000110000003601120100000000120112001000000090011102000000005001110110000000900111010100000024011100110000003c011003000000003a0110021000000078011002010000004e01100111000000240102020000000024010201100000002401010300) ++ wordPoly (nat_lit 25) (nat_lit 0x604100000000000060400010000000002040000100000000c0320000000000018031100000000003c031001000000000c03100010000000180310000100000024030101000000000c03010010000000240300020000000018030001100000001803000101000000060300001100000012022100000000002a0220010000000006022000100000001802200001000000120212000000000090021101000000002002110010000000300211000100000072021002000000003a021001100000007802100101)))

private theorem key33562625_slice0 : cauchyMapAt8 33562625 c4Blocks d2c3Map = poly413 := (CompiledRows.c4Check 33562625).trans (by decide +kernel)

private def poly414 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x21021001100000002f021001010000000b02100011000000170201011000000011020002100000000b020001110000000501210100000000010121001000000005012002000000000501200110000000110112010000000005011200100000002f0111020000000027011101100000002f011101010000000b01110011000000170110030000000021011002100000002f0110020100000023011001110000000b010201100000001701010210000000110101011100000007010003100000000b010002110000000100210110000000010020021000000005001201100000000f001102100000000b0011011100000007001003100000000b00100211) ++ wordPoly (nat_lit 8) (nat_lit 0x170310010000000007031000100000000703000110000000050220010000000001022000100000002f021101000000000f021100100000003502100200))

private theorem key33562625_slice1 : cauchyMapAt8 33562625 P5Blocks negD2c2Map = poly414 := (CompiledRows.P5Check 33562625).trans (by decide +kernel)

private def poly415 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f021001010000000b02100011000000230201020000000017020101100000000b02000300000000130200021000000017020002010000000b0200011100000017012101000000000701210010000000230120020000000007012001100000002f012001010000000b012000110000002f011102000000002f0111011000000017011003000000001f011002100000002f011002010000002301100111000000170101021000000007010003100000000b010002110000000b0021020000000007002101100000000b00200300000000030020021000000017002002010000000b002001110000000f0011021000000007001003100000000b00100211) ++ wordPoly (nat_lit 13) (nat_lit 0xb03200000000000170310010000000007031000100000000b0300020000000007030001100000000b022100000000002302200100000000030220001000000017022000010000002f021101000000000f021100100000002f021002000000001f02100110))

private theorem key33562625_slice2 : cauchyMapAt8 33562625 l5Blocks negL5Map = poly415 := (CompiledRows.l5Check 33562625).trans (by decide +kernel)

private def poly416 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x601100111)

private theorem key33562625_slice3 : cauchyMapAt8 33562625 P6m6N6Blocks W0Map = poly416 := (CompiledRows.P6m6N6Check 33562625).trans (by decide +kernel)

private def poly417 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18011002010000000c01100111000000240102020000000018010201100000002401010300000000180101021000000048010102010000002401010111000000060100040000000008010003100000001801000301000000180100021100000006002201000000000200220010000000060021020000000003002101100000001800210101000000060021001100000012001202000000000c0012011000000018001103000000003000110201000000180011011100000006001004000000000300100310000000180010030100000006001002110000000c000202100000000c00010310000000120001021100000002000004100000000600000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x1803000101000000060300001100000006022100000000001202120000000000300211010000000030021100010000000c0210020000000007021001100000001802100101000000060210001100000024020201000000000c02020010000000480201020000000018020101100000004802010101000000120201001100000018020003000000000c020002100000003002000201000000180200011100000006012200000000000c012101000000000301210010000000180121000100000024011201000000000c0112001000000030011102000000000701110110000000600111010100000018011100110000000c011003000000000701100210) ++ wordPoly (nat_lit 11) (nat_lit 0x6041000000000000604000100000000020400001000000018031100000000000c031001000000000303100010000000180310000100000024030101000000000c0301001000000018030002000000000803000110)))

private theorem key33562625_sum : mergeRows8 32 [poly413, poly414, poly415, poly416] = poly417 := by decide +kernel

private theorem key33562625_sign : coefficientCheck8 poly417 = true := by decide +kernel

private theorem key33562625 : checkKey 33562625 = true :=
  checkSlices key33562625_slice0 key33562625_slice1 key33562625_slice2 key33562625_slice3 key33562625_sum key33562625_sign

private def poly418 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2402000200000000300200011000000006020000200000000c0121000000000018012001000000000c01200010000000480111010000000024011100100000003c011002000000004e011001100000000a011000200000002401010200000000360101011000000006010100200000000c01000300000000300100021000000010010001200000000c0021010000000006002100100000000c002002000000000c0020011000000002002000200000001800110200000000240011011000000004001100200000000c001003000000001e001002100000000a001001200000001200010210000000060001012000000006000003100000000600000220) ++ wordPoly (nat_lit 9) (nat_lit 0xc031000000000000c0300010000000006030000100000000c0220000000000018021100000000003c021001000000001e0210001000000024020101000000001202010010))

private theorem key33562626_slice0 : cauchyMapAt8 33562626 c4Blocks d2c3Map = poly418 := (CompiledRows.c4Check 33562626).trans (by decide +kernel)

private def poly419 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x17021001000000000b021000100000000b0200011000000017011101000000000b0111001000000017011002000000002301100110000000030110002000000011010101100000000b0100021000000003010001200000000b001101100000000b001002100000000300100120)

private theorem key33562626_slice1 : cauchyMapAt8 33562626 P5Blocks negD2c2Map = poly419 := (CompiledRows.P5Check 33562626).trans (by decide +kernel)

private def poly420 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xb0220000000000017021001000000000b021000100000000b020002000000000b02000110000000010200002000000017012001000000000b012000100000001701100200000000230110011000000003011000200000000b0100021000000003010001200000000b002002000000000b0020011000000001002000200000000b0010021000000003001001200000000100000220)

private theorem key33562626_slice2 : cauchyMapAt8 33562626 l5Blocks negL5Map = poly420 := (CompiledRows.l5Check 33562626).trans (by decide +kernel)

private theorem key33562626_slice3 : cauchyMapAt8 33562626 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562626).trans (by decide +kernel)

private def poly421 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18021100000000000c021001000000000602100010000000240201010000000012020100100000001802000200000000180200011000000004020000200000000c01210000000000300111010000000018011100100000000c01100200000000060110011000000002011000200000002401010200000000240101011000000006010100200000000c01000300000000180100021000000008010001200000000c0021010000000006002100100000001800110200000000180011011000000004001100200000000c00100300000000060010021000000002001001200000001200010210000000060001012000000006000003100000000400000220) ++ wordPoly (nat_lit 3) (nat_lit 0xc031000000000000c030001000000000603000010))

private theorem key33562626_sum : mergeRows8 32 [poly418, poly419, poly420, poly3] = poly421 := by decide +kernel

private theorem key33562626_sign : coefficientCheck8 poly421 = true := by decide +kernel

private theorem key33562626 : checkKey 33562626 = true :=
  checkSlices key33562626_slice0 key33562626_slice1 key33562626_slice2 key33562626_slice3 key33562626_sum key33562626_sign

private def poly422 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc0012001100000018001112000000003c001111010000001800111002000000100011030000000010001102100000004800110201000000200011011100000030001101020000000c0011001200000008001013000000001e001012010000001800101102000000040010031000000018001003010000000c0010021100000024001002020000000c001001120000000c0002120000000024000211010000000c00020210000000180002011100000006000113000000002400011201000000240001110200000006000103100000001800010211000000120001011200000006000013010000000c0000120200000004000003110000000600000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x6c01010201000000600101011100000048010101020000001201010012000000100100130000000048010012010000003c010011020000000a010003100000001801000301000000240100021100000024010002020000001e0100011200000002002210000000000c002201000000000200220010000000060022000100000002002111000000001200210200000000020021011000000024002101010000000c0021000200000002002012000000000800200300000000010020021000000024002002010000000300200111000000180020010200000018001211000000001200121001000000120012020000000012001201100000002400120101) ++ (wordPoly (nat_lit 32) (nat_lit 0x18012000020000001e011210000000006001120100000000120112001000000036011200010000005c011111000000005401111001000000900111020000000038011101100000012001110101000000280111001100000048011100020000002e011012000000006001101101000000240110100200000028011003000000001201100210000000b4011002010000002401100111000000780110010200000012011000120000003c01021100000000240102100100000024010202000000002401020110000000480102010100000018010200110000004801011200000000b401011101000000240101100200000018010103000000003001010210) ++ (wordPoly (nat_lit 32) (nat_lit 0x18021000110000003c02100002000000180202100000000048020201000000000c020200100000002402020001000000720201110000000048020110010000006c020102000000003c02010110000000d8020101010000002402010011000000240201000200000032020012000000007202001101000000180200100200000018020003000000001a020002100000006c02000201000000340200011100000048020001020000000c0200001200000010012200000000000401211000000000340121010000000004012100100000002a0121000100000002012011000000002a01200200000000050120011000000054012001010000000301200011) ++ (wordPoly (nat_lit 32) (nat_lit 0xe03200000000000300311000000000014031010000000004c031001000000000a031000100000003c031000010000000c03020000000000180301100000000048030101000000000c030100100000002403010001000000260300110000000018030010010000002403000200000000140300011000000048030001010000000c030000110000000c030000020000001a02210000000000300220010000000001022000100000002a0220000100000030021200000000003402111000000000c8021101000000001c0211001000000090021100010000003c021011000000003c0210100100000072021002000000001a02100110000000e402100101) ++ wordPoly (nat_lit 6) (nat_lit 0xa04100000000000060401000000000004040010000000000c0400010000000002040000100000000604000001))))))

private theorem key33562640_slice0 : cauchyMapAt8 33562640 c4Blocks d2c3Map = poly422 := (CompiledRows.c4Check 33562640).trans (by decide +kernel)

private def poly423 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x23011001110000002f011001020000000b01100012000000170102110000000023010210010000001701020110000000170102001100000017010112000000004701011101000000230101100200000017010102100000002f01010111000000110101001200000003010013000000001701001201000000170100110200000003010003100000000f010002110000000b01000112000000030022001000000005002101100000000300210011000000010020021000000003002001110000000b001201100000000b001200110000000f001102100000001f001101110000000b0011001200000003001003100000000f001002110000000b00100112) ++ (wordPoly (nat_lit 32) (nat_lit 0x35020101100000002f02010011000000110200120000000035020011010000001702001002000000110200021000000023020001110000000b0200001200000003012200000000000b0121010000000005012100100000000501210001000000050120020000000001012001100000000b0120010100000003012000110000000b011210000000001701120100000000170112001000000011011200010000000f011111000000000b011110010000002f011102000000002f011101100000005f011101010000002701110011000000170111000200000007011012000000000b011011010000000f0110030000000011011002100000004701100201) ++ (wordPoly (nat_lit 32) (nat_lit 0x1032000000000000f031100000000000103101000000000230310010000000005031000100000001703100001000000170301100000000017030100100000001103001100000000170300100100000011030001100000000f0300001100000005022100000000000702200100000000010220001000000005022000010000000b021200000000000b0211100000000047021101000000001b021100100000002f0211000100000007021011000000000502101001000000350210020000000013021001100000006b02100101000000130210001100000017021000020000001702021000000000170202001000000035020111000000004702011001) ++ wordPoly (nat_lit 3) (nat_lit 0x30410000000000003040010000000000304000010))))

private theorem key33562640_slice1 : cauchyMapAt8 33562640 P5Blocks negD2c2Map = poly423 := (CompiledRows.P5Check 33562640).trans (by decide +kernel)

private def poly424 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17010201100000001701011200000000470101110100000017010102100000002f0101011100000003010013000000001701001201000000170100110200000003010003100000000f010002110000000b0100011200000003002201000000000b0021020000000004002101100000001700210101000000070020030000000004002002100000002300200201000000080020011100000017002001020000000b001211000000000b001201100000000f001112000000002f001111010000000f001102100000001f0011011100000003001013000000001700101201000000170010110200000003001003100000000f001002110000000b00100112) ++ (wordPoly (nat_lit 32) (nat_lit 0xb0200021000000023020002010000001702000111000000170200010200000003012200000000001f0121010000000004012100100000001701210001000000230120020000000008012001100000004701200101000000080120001100000017012000020000000b0112100000000017011201000000000b0112001000000037011111000000002f011110010000002f011102000000001f011101100000005f011101010000001f011100110000001b01101200000000470110110100000017011010020000000f011003000000000f0110021000000047011002010000001f011001110000002f011001020000000b011000120000001701021100) ++ (wordPoly (nat_lit 32) (nat_lit 0x1f031001000000000703100010000000170310000100000017030101000000000f030011000000000b03000200000000070300011000000017030001010000000f022100000000002702200100000000040220001000000023022000010000000b021200000000001f021110000000004f021101000000000f021100100000002f021100010000002b021011000000002f021010010000002f0210020000000017021001100000005f021001010000001702100011000000170210000200000017020201000000002f0201110000000023020102000000001702010110000000470201010100000013020012000000002f020011010000000702000300) ++ wordPoly (nat_lit 5) (nat_lit 0x30410000000000003040001000000000b032000000000000f031100000000000f03101000))))

private theorem key33562640_slice2 : cauchyMapAt8 33562640 l5Blocks negL5Map = poly424 := (CompiledRows.l5Check 33562640).trans (by decide +kernel)

private def poly425 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x601100012)

private theorem key33562640_slice3 : cauchyMapAt8 33562640 P6m6N6Blocks W0Map = poly425 := (CompiledRows.P6m6N6Check 33562640).trans (by decide +kernel)

private def poly426 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x12001202000000000500120110000000240012010100000008001112000000000c00111101000000180011100200000010001103000000000f0011021000000048001102010000001f0011011100000030001101020000000400101300000000060010120100000003001003100000001800100301000000130010021100000024001002020000000b001001120000000c0002120000000024000211010000000c00020210000000180002011100000006000113000000002400011201000000240001110200000006000103100000001800010211000000120001011200000006000013010000000c0000120200000004000003110000000600000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x24011002010000001f0110011100000018011001020000000c0102110000000024010202000000000b0102011000000048010201010000001801011200000000240101110100000018010103000000006c010102010000004801010102000000080100130000000018010012010000000c01001102000000020100031000000018010003010000000401000211000000240100020200000006010001120000000200221000000000080022010000000001002200100000000600220001000000020021110000000006002102000000000c0021010100000003002100110000000c0021000200000002002012000000000c001211000000001200121001) ++ (wordPoly (nat_lit 32) (nat_lit 0x90020101010000000b0201001100000024020100020000000c020012000000000c020011010000001002000300000000030200021000000048020002010000000702000111000000300200010200000008012200000000000401211000000000080121010000000002012100100000000c0121000100000002012011000000000601121000000000300112010000000011011200100000002401120001000000140111110000000018011110010000003001110200000000170111011000000060011101010000001f0111001100000030011100020000000a011012000000000c011011010000000c0110100200000008011003000000000f01100210) ++ (wordPoly (nat_lit 32) (nat_lit 0x80310010000000003031000100000000c031000010000000c0302000000000030030101000000000b030100100000002403010001000000040300110000000018030002000000000503000110000000300300010100000003030000110000000c0300000200000004022100000000001802120000000000080211100000000030021101000000000f021100100000003002110001000000080210110000000006021010010000000c021002000000001102100110000000180210010100000013021000110000000c0210000200000030020201000000000b0202001000000024020200010000000c0201110000000048020102000000001102010110) ++ wordPoly (nat_lit 7) (nat_lit 0x204100000000000060401000000000008040001000000000104000010000000060400000100000010031100000000000203101000)))))

private theorem key33562640_sum : mergeRows8 32 [poly422, poly423, poly424, poly425] = poly426 := by decide +kernel

private theorem key33562640_sign : coefficientCheck8 poly426 = true := by decide +kernel

private theorem key33562640 : checkKey 33562640 = true :=
  checkSlices key33562640_slice0 key33562640_slice1 key33562640_slice2 key33562640_slice3 key33562640_sum key33562640_sign

private def poly427 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600011010100000004001100200000003c001100110000001e001012000000001000101110000000300010110100000012001010110000001800100300000000300010021000000048001002010000005400100111000000080010002100000024000211000000000c0002101000000030000201100000000c0002002000000024000112000000002400011110000000480001110100000012000110110000003c00010210000000180001012000000048000101110000000c000100210000000600001300000000100000121000000018000012010000001e000011110000000c0000031000000008000002200000001e000002110000001000000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x6c01010200000000f00101011000000090010101010000001e010100200000005a0101001100000048010012000000003a010011100000007801001101000000240100101100000018010003000000006c01000210000000480100020100000018010001200000009c010001110000001401000021000000060022000000000024002101000000000600210010000000180021000100000024002002000000000800200110000000300020010100000001002000200000000c00200011000000120012100000000024001201000000001e001200100000003c001111000000000c00111010000000300011100100000048001102000000006000110110) ++ (wordPoly (nat_lit 32) (nat_lit 0x6c02010010000000480201000100000072020011000000001e0200101000000030020010010000006c02000200000000980200011000000090020001010000000e0200002000000048020000110000002a0121000000000054012001000000000a01200010000000300120000100000036011200000000005401111000000001200111010000000078011100100000009001110001000000600110110000000014011010100000004801101001000000b4011002000000009801100110000000f0011001010000007201100011000000240102100000000048010201000000003c01020010000000b40101110000000030010110100000004801011001) ++ wordPoly (nat_lit 16) (nat_lit 0x6040000000000003c03100000000000240301000000000018030010000000004803000100000000240300001000000018030000010000002a0220000000000090021100000000003c02101000000000e4021001000000005202100010000000780210000100000024020200000000004802011000000000d802010100))))

private theorem key33562641_slice0 : cauchyMapAt8 33562641 c4Blocks d2c3Map = poly427 := (CompiledRows.c4Check 33562641).trans (by decide +kernel)

private def poly428 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4701011100000000230101101000000047010110010000005f0101011000000005010100200000003501010011000000170100120000000021010011100000002f010011010000001d01001011000000270100021000000003010001200000002f010001110000000701000021000000050021001000000007002001100000000100200020000000110012001000000003001110100000003f00110110000000030011002000000023001100110000000300101110000000270010021000000003001001200000002f0010011100000007001000210000000b000210100000001700011110000000110001101100000007000012100000000b00001111) ++ (wordPoly (nat_lit 32) (nat_lit 0x170300001000000005022000000000002f0211000000000005021010000000006b0210010000000035021000100000002f0210000100000047020110000000004702010010000000350200110000000015020010100000002f0200100100000047020001100000000502000020000000230200001100000005012100000000000b01200100000000090120001000000011011200000000000b011110000000005f011101000000004f011100100000002f011100010000000b011011000000000701101010000000470110020000000067011001100000005f0110010100000005011000200000003b0110001100000023010210000000002301020010) ++ wordPoly (nat_lit 2) (nat_lit 0x17031000000000001703001000)))

private theorem key33562641_slice1 : cauchyMapAt8 33562641 P5Blocks negD2c2Map = poly428 := (CompiledRows.P5Check 33562641).trans (by decide +kernel)

private def poly429 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x170101002000000017010012000000001f010011100000002f010011010000000b01001011000000270100021000000017010001200000002f0100011100000007010000210000001700210100000000070021001000000023002002000000002f0020010100000004002000200000000b002000110000002f001111000000000f001110100000003f001101100000000f00110020000000170010120000000007001011100000002f001011010000000b0010101100000027001002100000002f0010011100000007001000210000001700011110000000170001012000000007000012100000000b0000111100000007000002200000000700000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x23022000000000002f021100000000002f021010000000005f0210010000000037021000100000002f02100001000000470201010000000017020100100000002f020011000000000f0200101000000023020002000000003f020001100000002f020001010000000b020000200000000b02000011000000170121000000000047012001000000002f012000010000002f011110000000005f011101000000004f0111001000000047011011000000000f011010100000002f0110100100000047011002000000005f011001100000005f0110010100000003011000200000003b01100011000000470101110000000017010110100000005f01010110) ++ wordPoly (nat_lit 3) (nat_lit 0x170310000000000017030001000000000703000010)))

private theorem key33562641_slice2 : cauchyMapAt8 33562641 l5Blocks negL5Map = poly429 := (CompiledRows.l5Check 33562641).trans (by decide +kernel)

private def poly430 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x6011000110000000601001011)

private theorem key33562641_slice3 : cauchyMapAt8 33562641 P6m6N6Blocks W0Map = poly430 := (CompiledRows.P6m6N6Check 33562641).trans (by decide +kernel)

private def poly431 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001111000000000700111010000000300011100100000048001102000000001f0011011000000060001101010000000f00110020000000180011001100000006001012000000000400101110000000060010101100000018001003000000001f00100210000000480010020100000003001001200000000b001001110000000700100021000000240002110000000030000201100000000c0002002000000024000112000000000b0001111000000048000111010000003c0001021000000048000101110000000c000100210000000600001300000000180000120100000006000011110000000c000003100000001e000002110000000800000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x60011100010000000c011011000000000301101010000000180110100100000024011002000000002f01100110000000300110010100000009011000200000004801020100000000180102001000000024010111000000000b010110100000006c0101020000000030010101100000009001010101000000240101001100000018010012000000000701001110000000180100110100000018010003000000001c01000210000000480100020100000003010001200000003c01000111000000040100002100000006002200000000000c0021010000000007002100100000001800210001000000120012100000000024001201000000000c00120010) ++ wordPoly (nat_lit 27) (nat_lit 0x6040000000000000c0310000000000024030100000000003003000100000000040300001000000018030000010000003002110000000000060210100000000018021001000000001b021000100000001802100001000000240202000000000090020101000000000c0201001000000048020100010000000c020011000000000702001010000000480200020000000010020001100000006002000101000000030200002000000018020000110000000c012100000000002401120000000000180111100000000060011101000000002701110010)))

private theorem key33562641_sum : mergeRows8 32 [poly427, poly428, poly429, poly430] = poly431 := by decide +kernel

private theorem key33562641_sign : coefficientCheck8 poly431 = true := by decide +kernel

private theorem key33562641 : checkKey 33562641 = true :=
  checkSlices key33562641_slice0 key33562641_slice1 key33562641_slice2 key33562641_slice3 key33562641_sum key33562641_sign

private def poly432 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2401101000000000780110010000000060011000100000002401011000000000480101010000000048010100100000003c01001100000000240100101000000024010002000000007e0100011000000024010000200000000c0021000000000018002001000000000c002000100000001800111000000000300011010000000030001100100000001800101100000000120010101000000024001002000000004800100110000000120010002000000024000111000000001200011010000000360001011000000012000100200000000c000012000000001e00001110000000040000102000000018000002100000001c000001200000000200000030) ++ wordPoly (nat_lit 8) (nat_lit 0xc030000000000003c021000000000002402010000000000180200100000000048020001000000003c0200001000000018012000000000004801110000))

private theorem key33562642_slice0 : cauchyMapAt8 33562642 c4Blocks d2c3Map = poly432 := (CompiledRows.c4Check 33562642).trans (by decide +kernel)

private def poly433 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x17021000000000001702001000000000170200001000000017011100000000002f011001000000002f011000100000002301011000000000230101001000000017010011000000001d0100101000000023010001100000000b01000020000000170011001000000023001001100000000b0010002000000011000110100000000b000011100000000300001020)

private theorem key33562642_slice1 : cauchyMapAt8 33562642 P5Blocks negD2c2Map = poly433 := (CompiledRows.P5Check 33562642).trans (by decide +kernel)

private def poly434 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x170210000000000017020001000000000b02000010000000170120000000000017011010000000002f011001000000002f0110001000000017010011000000000b0100101000000023010001100000000b0100002000000017002001000000000b0020001000000017001011000000000b0010101000000023001001100000000b001000200000000b000011100000000b00000120)

private theorem key33562642_slice2 : cauchyMapAt8 33562642 l5Blocks negL5Map = poly434 := (CompiledRows.l5Check 33562642).trans (by decide +kernel)

private theorem key33562642_slice3 : cauchyMapAt8 33562642 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562642).trans (by decide +kernel)

private def poly435 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0xc030000000000000c0210000000000024020100000000003002000100000000180200001000000030011100000000000c011010000000001801100100000000480101010000000024010100100000000c010011000000000501001010000000240100020000000036010001100000000c010000200000000c002100000000001800111000000000300011010000000018001100100000000600101010000000240010020000000005001000200000002400011100000000360001011000000012000100200000000c000012000000000600001110000000180000021000000010000001200000000200000030)

private theorem key33562642_sum : mergeRows8 32 [poly432, poly433, poly434, poly3] = poly435 := by decide +kernel

private theorem key33562642_sign : coefficientCheck8 poly435 = true := by decide +kernel

private theorem key33562642 : checkKey 33562642 = true :=
  checkSlices key33562642_slice0 key33562642_slice1 key33562642_slice2 key33562642_slice3 key33562642_sum key33562642_sign

private def poly436 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001000120000000c0002200000000018000211000000000c00021010000000240002100100000018000201100000001800020011000000120001210000000024000120010000001200011200000000180001111000000048000111010000002400011011000000240001100200000012000102100000000600010120000000300001011100000006000100210000001200010012000000060000220000000012000021010000000c0000200200000008000012100000001200001201000000100000111100000018000011020000000c0000101200000002000002200000000c0000021100000002000001210000000c000001120000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x4002011000000000c002002000000000300200110000000240020010100000003002000110000000c0020000200000018001210000000001200120100000000120012001000000012001200010000000400112000000000300011110000000008001110100000003c001110010000001800110200000000200011011000000048001101010000000400110020000000200011001100000018001100020000000200102100000000180010120000000001001011100000003c00101101000000030010101100000018001010020000000c0010021000000024001002010000000100100120000000180010011100000024001001020000000100100021) ++ (wordPoly (nat_lit 32) (nat_lit 0x2401020100000000240102001000000024010200010000002a0101200000000090010111000000002a01011010000000b401011001000000240101020000000060010101100000006c010101010000000601010020000000600101001100000024010100020000001a010021000000002a0100200100000030010012000000001801001110000000900100110100000024010010110000003c010010020000001e01000210000000240100020100000004010001200000004801000111000000240100010200000004010000210000001e0100001200000006002200000000000200211000000000120021010000000002002100100000001200210001) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c020100100000006c020100010000001802002000000000640200110000000016020010100000007202001001000000240200020000000034020001100000006c020001010000000402000020000000340200001100000024020000020000001a0121000000000002012010000000002a0120010000000005012000100000002a0120000100000030011200000000005c0111100000000090011101000000003801110010000000900111000100000002011020000000005c01101100000000010110101000000060011010010000003c011002000000002401100110000000b40110010100000024011000110000003c011000020000003c01021000) ++ wordPoly (nat_lit 16) (nat_lit 0x604000000000000260310000000000024030100000000002603001000000000240300010000000014030000100000002403000001000000180220000000000064021100000000003c0210100000000072021001000000001a021000100000007202100001000000240202000000000072020110000000006c02010100)))))

private theorem key33562656_slice0 : cauchyMapAt8 33562656 c4Blocks d2c3Map = poly436 := (CompiledRows.c4Check 33562656).trans (by decide +kernel)

private def poly437 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5010120000000002f01011100000000050101101000000047010110010000002f010101100000002f01010011000000050100210000000005010020010000000b0100120000000003010011100000002f0100110100000017010010020000000b0100021000000002010001200000001f0100011100000002010000210000000b0100001200000005002100100000000300200110000000020020002000000003002000110000000b0012001000000003001110100000001f001101100000001f00110011000000050010111000000003001010110000000b0010021000000002001001200000001f0010011100000002001000210000000b00100012) ++ (wordPoly (nat_lit 32) (nat_lit 0x35021001000000001302100010000000350210000100000035020110000000003502010010000000030200200000000023020011000000000102001010000000350200100100000023020001100000000202000020000000230200001100000005012100000000000501200100000000010120001000000005012000010000000b011200000000000f011110000000002f011101000000002f011100100000002f011100010000000f0110110000000001011010100000000b0110100100000017011002000000002301100110000000470110010100000004011000200000002301100011000000170110000200000017010210000000001701020010) ++ wordPoly (nat_lit 6) (nat_lit 0x110310000000000011030010000000001103000010000000030220000000000023021100000000000702101000)))

private theorem key33562656_slice1 : cauchyMapAt8 33562656 P5Blocks negD2c2Map = poly437 := (CompiledRows.P5Check 33562656).trans (by decide +kernel)

private def poly438 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f001110010000001f0011011000000008001100200000001f001100110000000b0010120000000004001011100000002f00101101000000080010101100000017001010020000000b0010021000000004001001200000001f0010011100000004001000210000000b001000120000000b0002200000000017000210100000000b000200200000000b00012100000000230001200100000017000111100000002f000110110000000b000101200000000b0001002100000001000022000000000b000021010000000b0000200200000003000012100000000f000011110000000b00001012000000010000022000000003000001210000000100000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x2f010111000000002f0101101000000047010110010000002f010101100000000b010100200000002f010100110000000f0100210000000023010020010000000b0100120000000017010011100000002f01001101000000270100101100000017010010020000000b0100021000000007010001200000001f0100011100000007010000210000000b0100001200000001002200000000000b0021010000000004002100100000000b002100010000000b0020020000000008002001100000002300200101000000010020002000000008002000110000000b002000020000000b001210000000000b001200100000001f001111000000000800111010) ++ (wordPoly (nat_lit 32) (nat_lit 0x23020100010000001302002000000000270200110000000017020010100000002f020010010000000b0200020000000017020001100000002302000101000000050200002000000017020000110000000b020000020000000f012100000000002301200100000000080120001000000023012000010000000b0112000000000037011110000000002f011101000000001f011100100000002f0111000100000037011011000000000801101010000000470110100100000017011002000000001f01100110000000470110010100000004011000200000001f011000110000001701100002000000170102100000000017010200100000002301012000) ++ wordPoly (nat_lit 17) (nat_lit 0x1040000000000000f031000000000000b030100000000000f030010000000000b0300010000000007030000100000000b03000001000000130220000000000027021100000000002b021010000000002f0210010000000017021000100000002f021000010000000b020200000000002f0201100000000023020101000000001702010010))))

private theorem key33562656_slice2 : cauchyMapAt8 33562656 l5Blocks negL5Map = poly438 := (CompiledRows.l5Check 33562656).trans (by decide +kernel)

private theorem key33562656_slice3 : cauchyMapAt8 33562656 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562656).trans (by decide +kernel)

private def poly439 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001011010000000b00100210000000240010020100000004001001200000002700100111000000240010010200000004001000210000000b0010001200000018000211000000000b00021010000000240002100100000018000201100000000b0002002000000018000200110000000600012100000000120001120000000048000111010000000b00011011000000240001100200000012000102100000000500010120000000300001011100000005000100210000001200010012000000040000220000000006000021010000000400001210000000120000120100000018000011020000000c0000021100000001000001210000000c00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x300100110100000003010010110000000c010010020000000601000210000000240100020100000001010001200000000801000111000000240100010200000001010000210000000601000012000000040022000000000002002110000000000600210100000000060021000100000004002011000000000c00121000000000120012010000000005001200100000001200120001000000040011200000000010001111000000000c001110100000000c0011100100000018001102000000001f0011011000000048001101010000000c001100200000001f00110011000000180011000200000002001021000000000c001012000000000300101110) ++ (wordPoly (nat_lit 32) (nat_lit 0x180200000200000004012100000000000201201000000000180112000000000014011110000000003001110100000000170111001000000030011100010000000201102000000000140110110000000004011010100000000c011010010000000c011002000000001f01100110000000240110010100000008011000200000001f011000110000000c011000020000000c0102100000000024010201000000000b01020010000000240102000100000030010111000000000b01011010000000240101100100000024010102000000006c0101010100000005010100200000002401010002000000040100210000000018010012000000000301001110) ++ wordPoly (nat_lit 24) (nat_lit 0x404000000000000040310000000000018030100000000000403001000000000180300010000000005030000100000001803000001000000180211000000000008021010000000000c0210010000000011021000100000000c0210000100000018020200000000000c02011000000000480201010000000011020100100000004802010001000000180200110000000003020010100000000c020010010000001802000200000000070200011000000048020001010000000702000011))))

private theorem key33562656_sum : mergeRows8 32 [poly436, poly437, poly438, poly3] = poly439 := by decide +kernel

private theorem key33562656_sign : coefficientCheck8 poly439 = true := by decide +kernel

private theorem key33562656 : checkKey 33562656 = true :=
  checkSlices key33562656_slice0 key33562656_slice1 key33562656_slice2 key33562656_slice3 key33562656_sum key33562656_sign

private def poly440 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400011001000000030001100010000003c001011000000000c00101010000000300010100100000024001002000000003c0010011000000048001001010000000100100020000000360010001100000024000210000000002400020010000000240001200000000048000111000000004800011010000000480001100100000054000101100000001e00010020000000360001001100000012000021000000000600002010000000180000200100000012000012000000003000001110000000300000110100000002000010200000003600001011000000180000021000000012000001200000002a0000011100000001000000300000001400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x6c0201000000000072020010000000006c02000100000000660200001000000048020000010000002a0120000000000090011100000000006001101000000000b4011001000000005e0110001000000078011000010000002401020000000000b4010110000000006c01010100000000a80101001000000048010100010000002a0100200000000090010011000000005e0100101000000078010010010000002401000200000000900100011000000048010001010000001c010000200000006c01000011000000120021000000000024002001000000000200200010000000180020000100000012001200000000003c001110000000004800110100) ++ wordPoly (nat_lit 2) (nat_lit 0x24030000000000007202100000)))

private theorem key33562657_slice0 : cauchyMapAt8 33562657 c4Blocks d2c3Map = poly440 := (CompiledRows.c4Check 33562657).trans (by decide +kernel)

private def poly441 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x35021000000000003502001000000000350200001000000005012000000000002f011100000000000b01101000000000470110010000000045011000100000002f011000010000004701011000000000470101001000000005010020000000002f0100110000000021010010100000002f0100100100000037010001100000000101000020000000230100001100000005002000100000002f001100100000000700101010000000370010011000000001001000200000002300100011000000170001101000000001000020100000000f0000111000000002000010200000000b00001011)

private theorem key33562657_slice1 : cauchyMapAt8 33562657 P5Blocks negD2c2Map = poly441 := (CompiledRows.P5Check 33562657).trans (by decide +kernel)

private def poly442 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f011000010000004701011000000000470101001000000023010020000000002f0100110000000047010010100000002f0100100100000037010001100000001f0100002000000023010000110000000b002100000000002300200100000000040020001000000017002000010000002f001110000000002f001100100000002f001011000000002f001010010000003700100110000000040010002000000023001000110000002300012000000000470001101000000023000100200000000b00002100000000030000201000000017000020010000001f000011100000000300001020000000230000101100000013000001200000000b00000021) ++ wordPoly (nat_lit 12) (nat_lit 0xb030000000000002f0210000000000023020100000000002f0200100000000023020001000000002b02000010000000170200000100000023012000000000002f01110000000000470110100000000047011001000000003f01100010))

private theorem key33562657_slice2 : cauchyMapAt8 33562657 l5Blocks negL5Map = poly442 := (CompiledRows.l5Check 33562657).trans (by decide +kernel)

private theorem key33562657_slice3 : cauchyMapAt8 33562657 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562657).trans (by decide +kernel)

private def poly443 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480100010100000005010000200000002401000011000000060021000000000012001200000000000c0011100000000048001101000000001f0011001000000030001100010000000c0010110000000004001010100000002400100200000000330010011000000048001001010000001100100011000000240002100000000024000200100000004800011100000000170001101000000048000110010000005400010110000000050001002000000036000100110000000600002100000000120000120000000030000011010000000600001011000000180000021000000001000001200000002a0000011100000001000000300000000800000021) ++ wordPoly (nat_lit 22) (nat_lit 0x18030000000000000c0210000000000048020100000000000c0200100000000048020001000000000402000010000000300200000100000030011100000000000c01101000000000240110010000000027011000100000001801100001000000240102000000000024010110000000006c010101000000001801010010000000480101000100000030010011000000000b01001010000000180100100100000024010002000000002001000110))

private theorem key33562657_sum : mergeRows8 32 [poly440, poly441, poly442, poly3] = poly443 := by decide +kernel

private theorem key33562657_sign : coefficientCheck8 poly443 = true := by decide +kernel

private theorem key33562657 : checkKey 33562657 = true :=
  checkSlices key33562657_slice0 key33562657_slice1 key33562657_slice2 key33562657_slice3 key33562657_sum key33562657_sign

private def poly444 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x24020000000000003c0110000000000024010100000000003c0100100000000024010001000000004e010000100000000c002000000000001800110000000000180010100000000024001001000000002a00100010000000240001100000000024000100100000000c0000200000000018000011000000002a000010100000001e000001100000001800000020)

private theorem key33562658_slice0 : cauchyMapAt8 33562658 c4Blocks d2c3Map = poly444 := (CompiledRows.c4Check 33562658).trans (by decide +kernel)

private def poly445 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17011000000000001701001000000000170100001000000017001000100000000b00001010)

private theorem key33562658_slice1 : cauchyMapAt8 33562658 P5Blocks negD2c2Map = poly445 := (CompiledRows.P5Check 33562658).trans (by decide +kernel)

private def poly446 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb020000000000001701100000000000170100100000000017010000100000000b00200000000000170010100000000017001000100000000b0000200000000017000010100000000b00000020)

private theorem key33562658_slice2 : cauchyMapAt8 33562658 l5Blocks negL5Map = poly446 := (CompiledRows.l5Check 33562658).trans (by decide +kernel)

private theorem key33562658_slice3 : cauchyMapAt8 33562658 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562658).trans (by decide +kernel)

private def poly447 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x18020000000000000c0110000000000024010100000000000c0100100000000024010001000000001e0100001000000018001100000000002400100100000000050010001000000024000110000000002400010010000000180000110000000006000010100000001e000001100000000c00000020)

private theorem key33562658_sum : mergeRows8 32 [poly444, poly445, poly446, poly3] = poly447 := by decide +kernel

private theorem key33562658_sign : coefficientCheck8 poly447 = true := by decide +kernel

private theorem key33562658 : checkKey 33562658 = true :=
  checkSlices key33562658_slice0 key33562658_slice1 key33562658_slice2 key33562658_slice3 key33562658_sum key33562658_sign

private def poly448 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x100011001000000018001100010000000200102000000000180010110000000001001010100000001e001010010000000c00100110000000180010010100000001001000200000000c001000110000000c001000020000000c000210000000000c0002001000000012000120000000001200011100000000180001101000000024000110010000001200010110000000060001002000000018000100110000000c000021000000000100002010000000120000200100000010000011100000001200001101000000010000102000000010000010110000000c0000100200000004000001200000000c0000011100000002000000210000000600000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x320200100000000018020001000000001a0200001000000024020000010000000e0120000000000030011100000000002e01101000000000280110010000000012011000100000003c011000010000000c0102000000000048010110000000001801010100000000300101001000000024010100010000001a010020000000003001001100000000180100101000000048010010010000001e010001100000001801000101000000040100002000000024010000110000000c0100000200000006002100000000000200201000000000080020010000000001002000100000000c00200001000000060012000000000018001110000000001000110100) ++ wordPoly (nat_lit 3) (nat_lit 0xc0300000000000026021000000000002402010000)))

private theorem key33562672_slice0 : cauchyMapAt8 33562672 c4Blocks d2c3Map = poly448 := (CompiledRows.c4Check 33562672).trans (by decide +kernel)

private def poly449 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x11021000000000001102001000000000110200001000000001012000000000000f0111000000000007011010000000000f01100100000000110110001000000017011000010000001701011000000000170101001000000005010020000000000b01001100000000030100101000000017010010010000000b0100011000000002010000200000000f0100001100000001002000100000000f0011001000000005001010100000000b0010011000000002001000200000000f00100011)

private theorem key33562672_slice1 : cauchyMapAt8 33562672 P5Blocks negD2c2Map = poly449 := (CompiledRows.P5Check 33562672).trans (by decide +kernel)

private def poly450 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf011000100000001701100001000000170101100000000017010100100000000f010020000000000b01001100000000170100101000000017010010010000000b0100011000000007010000200000000f010000110000000300210000000000070020010000000004002000100000000b002000010000000f001110000000000f001100100000000b00101100000000040010101000000017001010010000000b0010011000000004001000200000000f001000110000000b0001200000000017000110100000000b0001002000000003000021000000000b0000200100000007000011100000000f0000101100000003000001200000000300000021) ++ wordPoly (nat_lit 11) (nat_lit 0x3030000000000000f021000000000000b02010000000000130200100000000007020001000000000b020000100000000b020000010000000b012000000000000f011100000000001b011010000000000f01100100))

private theorem key33562672_slice2 : cauchyMapAt8 33562672 l5Blocks negL5Map = poly450 := (CompiledRows.l5Check 33562672).trans (by decide +kernel)

private theorem key33562672_slice3 : cauchyMapAt8 33562672 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562672).trans (by decide +kernel)

private def poly451 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600120000000000080011100000000010001101000000000f00110010000000180011000100000002001020000000000c00101100000000030010101000000006001010010000000b001001100000001800100101000000040010002000000013001000110000000c001000020000000c000210000000000c000200100000000600012000000000120001110000000024000110010000001200010110000000050001002000000018000100110000000800002100000000010000201000000006000020010000000800001110000000120000110100000001000010200000000c000010020000000c0000011100000001000000210000000600000012) ++ wordPoly (nat_lit 27) (nat_lit 0x803000000000000040210000000000018020100000000000c0200100000000010020001000000000302000010000000180200000100000010011100000000000a0110100000000008011001000000000f011000100000000c011000010000000c01020000000000180101100000000018010101000000002401010001000000040100200000000018010011000000000301001010000000180100100100000006010001100000001801000101000000010100002000000004010000110000000c0100000200000002002100000000000200201000))

private theorem key33562672_sum : mergeRows8 32 [poly448, poly449, poly450, poly3] = poly451 := by decide +kernel

private theorem key33562672_sign : coefficientCheck8 poly451 = true := by decide +kernel

private theorem key33562672 : checkKey 33562672 = true :=
  checkSlices key33562672_slice0 key33562672_slice1 key33562672_slice2 key33562672_slice3 key33562672_sum key33562672_sign

private def poly452 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x24020000000000003c011000000000002401010000000000480100100000000018010001000000003c0100001000000018010000010000000c0020000000000018001100000000001e0010100000000018001001000000001800100010000000180010000100000024000110000000002400010010000000120000200000000012000011000000002000001010000000180000100100000014000001100000000a000000200000001200000011)

private theorem key33562673_slice0 : cauchyMapAt8 33562673 c4Blocks d2c3Map = poly452 := (CompiledRows.c4Check 33562673).trans (by decide +kernel)

private def poly453 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17011000000000001701001000000000170100001000000017001000100000000700001010)

private theorem key33562673_slice1 : cauchyMapAt8 33562673 P5Blocks negD2c2Map = poly453 := (CompiledRows.P5Check 33562673).trans (by decide +kernel)

private theorem key33562673_slice2 : cauchyMapAt8 33562673 l5Blocks negL5Map = poly446 := (CompiledRows.l5Check 33562673).trans (by decide +kernel)

private theorem key33562673_slice3 : cauchyMapAt8 33562673 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562673).trans (by decide +kernel)

private def poly454 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18020000000000000c011000000000002401010000000000180100100000000018010001000000000c0100001000000018010000010000001800110000000000060010100000000018001001000000001700100010000000180010000100000024000110000000002400010010000000060000200000000012000011000000001800001001000000140000011000000001000000200000001200000011)

private theorem key33562673_sum : mergeRows8 32 [poly452, poly453, poly446, poly3] = poly454 := by decide +kernel

private theorem key33562673_sign : coefficientCheck8 poly454 = true := by decide +kernel

private theorem key33562673 : checkKey 33562673 = true :=
  checkSlices key33562673_slice0 key33562673_slice1 key33562673_slice2 key33562673_slice3 key33562673_sum key33562673_sign

private theorem batch137 : Checked [33562674] := checkedRun (by decide +kernel)

private def poly455 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x6020000000000000a01100000000000060101000000000010010010000000000a010000100000000601000001000000020020000000000004001100000000000800101000000000040010001000000006001000010000000600011000000000060001001000000006000020000000000800001010000000060000100100000002000000200000000400000011)

private theorem key33562688_slice0 : cauchyMapAt8 33562688 c4Blocks d2c3Map = poly455 := (CompiledRows.c4Check 33562688).trans (by decide +kernel)

private def poly456 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100000000000030100100000000003010000100000000300100010)

private theorem key33562688_slice1 : cauchyMapAt8 33562688 P5Blocks negD2c2Map = poly456 := (CompiledRows.P5Check 33562688).trans (by decide +kernel)

private def poly457 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x102000000000000030110000000000003010010000000000301000010000000010020000000000003001010000000000300100010000000010000200000000003000010100000000100000020)

private theorem key33562688_slice2 : cauchyMapAt8 33562688 l5Blocks negL5Map = poly457 := (CompiledRows.l5Check 33562688).trans (by decide +kernel)

private theorem key33562688_slice3 : cauchyMapAt8 33562688 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562688).trans (by decide +kernel)

private def poly458 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x402000000000000020110000000000006010100000000000801001000000000020100001000000006010000010000000400110000000000040010100000000003001000100000000600100001000000060001100000000006000100100000000400002000000000040000101000000006000010010000000400000011)

private theorem key33562688_sum : mergeRows8 32 [poly455, poly456, poly457, poly3] = poly458 := by decide +kernel

private theorem key33562688_sign : coefficientCheck8 poly458 = true := by decide +kernel

private theorem key33562688 : checkKey 33562688 = true :=
  checkSlices key33562688_slice0 key33562688_slice1 key33562688_slice2 key33562688_slice3 key33562688_sum key33562688_sign

private theorem batch139 : Checked [33562689] := checkedRun (by decide +kernel)

private def poly459 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7801100102000000480102020000000048010201010000004801010300000000d80101020100000048010101020000000c0100040000000048010003010000004801000202000000100022010000000006002200010000001a002102000000002a002101010000000c002100020000000e002003000000002a002002010000001800200102000000300012020000000036001201010000003000110300000000900011020100000048001101020000000a001004000000003c001003010000003c001002020000000c00020300000000240002020100000006000104000000002400010301000000240001020200000006000004010000000c00000302) ++ (wordPoly (nat_lit 32) (nat_lit 0x180310000100000018030101000000001803000200000000180300010100000012022100000000002a0220010000000024022000010000001202120000000000900211010000000048021100010000007202100200000000b402100101000000240210000200000024020201000000006c020102000000006c0201010100000024020003000000006c0200020100000024020001020000000c012200000000003401210100000000240121000100000030012002000000005401200101000000180120000200000060011201000000002401120001000000c801110200000001200111010100000030011100020000004c01100300000000e401100201) ++ (wordPoly (nat_lit 32) (nat_lit 0x3c1102010000000024110200010000007211010200000000b4110101010000002411010002000000261100030000000072110002010000003c1100010200000004102200000000000a10210100000000061021000100000004102002000000000610200101000000241012010000000012101200010000003c101102000000006010110101000000181011000200000016101003000000004210100201000000241010010200000018100202000000002410020101000000181001030000000048100102010000002410010102000000041000040000000018100003010000001810000202000000080320000000000010031100000000002803100100) ++ wordPoly (nat_lit 23) (nat_lit 0xa13100000000000061301000000000010130001000000000613000001000000061220000000000020121100000000003a1210010000000024121000010000000c1202000000000048120101000000002412010001000000321200020000000048120001010000000c1200000200000008112100000000000a1120010000000006112000010000001e1112000000000074111101000000004811110001000000481110020000000072111001010000001811100002))))

private theorem key33562880_slice0 : cauchyMapAt8 33562880 c4Blocks d2c3Map = poly459 := (CompiledRows.c4Check 33562880).trans (by decide +kernel)

private def poly460 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x471001020100000023100101020000000310000400000000171000030100000017100002020000000f0310010000000005022001000000002f02110100000000350210020000000047021001010000000b0121010000000007012002000000000b01200101000000170112010000000047011102000000005f0111010100000023011003000000006b011002010000002f01100102000000030022010000000005002102000000000500210101000000010020030000000005002002010000000b0012020000000011001201010000000f001103000000002f001102010000001700110102000000030010040000000017001003010000001700100202) ++ (wordPoly (nat_lit 32) (nat_lit 0x17120001010000000511210000000000051120010000000005112000010000000b1112000000000043111101000000002f111100010000002b111002000000004d111001010000001711100002000000171102010000000035110102000000004711010101000000111100030000000035110002010000001711000102000000031022000000000007102101000000000510210001000000031020020000000005102001010000001d1012010000000011101200010000002b10110200000000471011010100000017101100020000000d1010030000000029101002010000001710100102000000171002020000000023100201010000001710010300) ++ wordPoly (nat_lit 8) (nat_lit 0x313100000000000031300010000000001122000000000000f121100000000002112100100000000171210000100000017120101000000001112000200)))

private theorem key33562880_slice1 : cauchyMapAt8 33562880 P5Blocks negD2c2Map = poly460 := (CompiledRows.P5Check 33562880).trans (by decide +kernel)

private def poly461 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb02000300000000230200020100000003012200000000001f01210100000000170121000100000027012002000000004701200101000000170120000200000017011201000000004f011102000000005f011101010000001f011003000000005f011002010000002f0110010200000017010202000000001701010300000000470101020100000003010004000000001701000301000000170100020200000003002201000000000f0021020000000017002101010000000b00200300000000230020020100000017002001020000000b001202000000000f001103000000002f00110201000000030010040000000017001003010000001700100202) ++ (wordPoly (nat_lit 32) (nat_lit 0x1712000101000000031121000000000003112001000000000b111200000000003f111101000000002f111100010000002b111002000000004711100101000000171110000200000017110201000000002f1101020000000047110101010000000f110003000000002f11000201000000171100010200000003102101000000000b101201000000001f101102000000002f101101010000000f101003000000002f10100201000000171010010200000007032000000000000f0310010000000007030002000000000b02210000000000230220010000000023022000010000002f021101000000002f0210020000000047021001010000002302010200) ++ wordPoly (nat_lit 8) (nat_lit 0x313100000000000031300010000000003122000000000000f121100000000001f12100100000000171210000100000017120101000000001312000200)))

private theorem key33562880_slice2 : cauchyMapAt8 33562880 l5Blocks negL5Map = poly461 := (CompiledRows.l5Check 33562880).trans (by decide +kernel)

private def poly462 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0xc10100102)

private theorem key33562880_slice3 : cauchyMapAt8 33562880 P6m6N6Blocks W0Map = poly462 := (CompiledRows.P6m6N6Check 33562880).trans (by decide +kernel)

private def poly463 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3001110002000000080110030000000018011002010000001801100102000000300102020000000048010201010000003001010300000000900101020100000048010101020000000801000400000000300100030100000030010002020000000800220100000000060022000100000004002102000000000c002101010000000c002100020000001800120200000000240012010100000010001103000000003000110201000000300011010200000002001004000000000c001003010000000c001002020000000c00020300000000240002020100000006000104000000002400010301000000240001020200000006000004010000000c00000302) ++ (wordPoly (nat_lit 32) (nat_lit 0x11021010000000005101201000000000f1011020000000017101101010000000710100300000000171010020100000010031100000000000803100100000000180310000100000018030101000000001003000200000000180300010100000006022100000000001202120000000000300211010000000048021100010000000c0210020000000024021001010000002402100002000000240202010000000048020102000000006c02010101000000180200030000000048020002010000002402000102000000080122000000000008012101000000000c012100010000003001120100000000240112000100000030011102000000006001110101) ++ wordPoly (nat_lit 27) (nat_lit 0x21310000000000006130100000000000813000100000000061300000100000007121001000000000b121000010000000c12020000000000181201010000000024120100010000000c1200020000000018120001010000000c12000002000000011121000000000006111200000000000f1111010000000017111100010000000f11100200000000231110010100000017111000020000000c1102010000000024110200010000000c110102000000002411010101000000241101000200000004110003000000000c110002010000000c11000102)))

private theorem key33562880_sum : mergeRows8 32 [poly459, poly460, poly461, poly462] = poly463 := by decide +kernel

private theorem key33562880_sign : coefficientCheck8 poly463 = true := by decide +kernel

private theorem key33562880 : checkKey 33562880 = true :=
  checkSlices key33562880_slice0 key33562880_slice1 key33562880_slice2 key33562880_slice3 key33562880_sum key33562880_sign

private def poly464 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480100030000000064010002100000009001000201000000600100011100000006002200000000002a00210100000000060021001000000018002100010000002a002002000000000e0020011000000030002001010000000c002000110000003600120100000000120012001000000090001102000000005000110110000000900011010100000024001100110000003c001003000000003a0010021000000078001002010000004e001001110000002400020200000000240002011000000024000103000000004800010210000000480001020100000036000101110000000600000400000000180000031000000018000003010000003000000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x18031000000000001803000100000000080300001000000024022000000000004802110000000000b402100100000000240210001000000048021000010000006c0201010000000024020100100000006c02000200000000480200011000000048020001010000001202000011000000240121000000000054012001000000000c0120001000000030012000010000002401120000000001200111010000000040011100100000006001110001000000e4011002000000007401100110000000f0011001010000003c0110001100000048010201000000001801020010000000d801010200000000900101011000000090010101010000002401010011) ++ (wordPoly (nat_lit 32) (nat_lit 0x7211100100000000101110001000000030111000010000002411020000000000b4110101000000001e11010010000000481101000100000072110002000000002e1100011000000078110001010000001811000011000000061021000000000006102001000000000210200010000000121012000000000060101101000000000c1011001000000030101100010000004210100200000000141010011000000048101001010000000c1010001100000024100201000000000c1002001000000048100102000000002a100101100000004810010101000000121001001100000018100003000000001a1000021000000030100002010000001e10000111) ++ wordPoly (nat_lit 8) (nat_lit 0x6130000000000002412100000000000241201000000000048120001000000000c12000010000000181200000100000006112000000000004811110000))))

private theorem key33562881_slice0 : cauchyMapAt8 33562881 c4Blocks d2c3Map = poly464 := (CompiledRows.c4Check 33562881).trans (by decide +kernel)

private def poly465 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x170210001000000017020001100000000b0120010000000003012000100000005f011101000000001f011100100000006b0110020000000043011001100000005f0110010100000017011000110000002f01010110000000230100021000000017010001110000000500210100000000010021001000000005002002000000000500200110000000110012010000000005001200100000002f0011020000000027001101100000002f001101010000000b00110011000000170010030000000021001002100000002f0010020100000023001001110000000b000201100000001700010210000000110001011100000007000003100000000b00000211) ++ wordPoly (nat_lit 31) (nat_lit 0x1712100000000000171200010000000005112000000000002f111100000000004d1110010000000007111000100000002f111000010000004711010100000000351100020000000007110001100000002f110001010000000510210000000000051020010000000001102000100000001110120000000000471011010000000003101100100000002f1011000100000029101002000000000d101001100000002f101001010000000b101000110000002310020100000000471001020000000005100101100000004710010101000000171000030000000005100002100000002f100002010000000b100001110000004702100100))

private theorem key33562881_slice1 : cauchyMapAt8 33562881 P5Blocks negD2c2Map = poly465 := (CompiledRows.P5Check 33562881).trans (by decide +kernel)

private def poly466 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17020001100000001701210000000000470120010000000007012000100000002f012000010000005f011101000000001f011100100000005f011002000000003f011001100000005f01100101000000170110001100000047010102000000002f01010110000000170100030000000027010002100000002f01000201000000170100011100000017002101000000000700210010000000230020020000000007002001100000002f002001010000000b002000110000002f001102000000002f0011011000000017001003000000001f001002100000002f001002010000002300100111000000170001021000000007000003100000000b00000211) ++ wordPoly (nat_lit 26) (nat_lit 0x1712100000000000171200010000000007120000100000002f11110000000000471110010000000003111000100000002f11100001000000471101010000000017110100100000002f110002000000001b110001100000002f110001010000000b110000110000002f101101000000000f101100100000002f101002000000000b101001100000002f101001010000000b1010001100000017100101100000000f100002100000000b100001110000002302200000000000470210010000000017021000100000002302000200))

private theorem key33562881_slice2 : cauchyMapAt8 33562881 l5Blocks negL5Map = poly466 := (CompiledRows.l5Check 33562881).trans (by decide +kernel)

private def poly467 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x6101001010000000600100111)

private theorem key33562881_slice3 : cauchyMapAt8 33562881 P6m6N6Blocks W0Map = poly467 := (CompiledRows.P6m6N6Check 33562881).trans (by decide +kernel)

private def poly468 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x9001010200000000300101011000000090010101010000002401010011000000300100030000000018010002100000006001000201000000300100011100000006002200000000000c002101000000000300210010000000180021000100000024001201000000000c0012001000000030001102000000000700110110000000600011010100000018001100110000000c00100300000000070010021000000018001002010000000c001001110000002400020200000000180002011000000024000103000000001800010210000000480001020100000024000101110000000600000400000000080000031000000018000003010000001800000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x1710100200000000051010011000000011101001010000000b101000110000000c100200100000000c10010110000000121001001100000004100002100000000610000111000000180310000000000018030001000000000803000010000000480211000000000024021001000000000b0210001000000048021000010000006c02010100000000240201001000000048020002000000001802000110000000480200010100000012020000110000000c0121000000000024011200000000006001110100000000600111000100000018011002000000000f0110011000000030011001010000000c0110001100000048010201000000001801020010) ++ wordPoly (nat_lit 20) (nat_lit 0x6130000000000000b1210000000000024120100000000001812000100000000041200001000000018120000010000001711110000000000231110010000000004111000100000002f1110000100000024110200000000002411010100000000061101001000000048110100010000000c110002000000000a1100011000000018110001010000000c1100001100000017101101000000000710110010)))

private theorem key33562881_sum : mergeRows8 32 [poly464, poly465, poly466, poly467] = poly468 := by decide +kernel

private theorem key33562881_sign : coefficientCheck8 poly468 = true := by decide +kernel

private theorem key33562881 : checkKey 33562881 = true :=
  checkSlices key33562881_slice0 key33562881_slice1 key33562881_slice2 key33562881_slice3 key33562881_sum key33562881_sign

private def poly469 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc101000100000002410010100000000121001001000000018100002000000001e1000011000000002100000200000002402100000000000240200010000000012020000100000001801200000000000300111000000000078011001000000003c0110001000000048010101000000002401010010000000480100020000000060010001100000000c010000200000000c0021000000000018002001000000000c00200010000000480011010000000024001100100000003c001002000000004e001001100000000a001000200000002400010200000000360001011000000006000100200000000c0000030000000030000002100000001000000120) ++ wordPoly (nat_lit 7) (nat_lit 0xc12000000000000181110000000000024110100000000003c11000100000000181100001000000018101100000000002410100100))

private theorem key33562882_slice0 : cauchyMapAt8 33562882 c4Blocks d2c3Map = poly469 := (CompiledRows.c4Check 33562882).trans (by decide +kernel)

private def poly470 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x17111000000000001711000100000000171011000000000017101001000000000b10100010000000231001010000000017100002000000000b100001100000002f011001000000001701100010000000170100011000000017001101000000000b0011001000000017001002000000002300100110000000030010002000000011000101100000000b000002100000000300000120)

private theorem key33562882_slice1 : cauchyMapAt8 33562882 P5Blocks negD2c2Map = poly470 := (CompiledRows.P5Check 33562882).trans (by decide +kernel)

private def poly471 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x171110000000000017110001000000000b1100001000000017101001000000000b101000100000000b1000011000000017012000000000002f01100100000000170110001000000017010002000000001701000110000000030100002000000017002001000000000b002000100000001700100200000000230010011000000003001000200000000b000002100000000300000120)

private theorem key33562882_slice2 : cauchyMapAt8 33562882 l5Blocks negL5Map = poly471 := (CompiledRows.l5Check 33562882).trans (by decide +kernel)

private theorem key33562882_slice3 : cauchyMapAt8 33562882 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562882).trans (by decide +kernel)

private def poly472 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x171110000000000024110100000000000c110001000000000c110000100000000b101001000000000b10100010000000121001001000000006100001100000000210000020000000240210000000000024020001000000001202000010000000300111000000000018011001000000000c01100010000000480101010000000024010100100000003001000200000000300100011000000008010000200000000c00210000000000300011010000000018001100100000000c00100200000000060010011000000002001000200000002400010200000000240001011000000006000100200000000c0000030000000018000002100000000800000120) ++ wordPoly (nat_lit 1) (nat_lit 0xc12000000))

private theorem key33562882_sum : mergeRows8 32 [poly469, poly470, poly471, poly3] = poly472 := by decide +kernel

private theorem key33562882_sign : coefficientCheck8 poly472 = true := by decide +kernel

private theorem key33562882 : checkKey 33562882 = true :=
  checkSlices key33562882_slice0 key33562882_slice1 key33562882_slice2 key33562882_slice3 key33562882_sum key33562882_sign

private def poly473 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2200101200000000420010110100000018001010020000001e001003000000000c001002100000009000100201000000180010011100000060001001020000000c0010001200000030000211000000002400021001000000180002020000000024000201100000002400020101000000180002001100000036000112000000009000011101000000240001100200000012000103000000002a0001021000000048000102010000005400010111000000240001010200000012000100120000000c0000130000000036000012010000003000001102000000080000031000000012000003010000001c0000021100000018000002020000001800000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x24010100020000004a01001200000000a801001101000000240100100200000024010003000000002801000210000000a2010002010000005001000111000000600100010200000012010000120000000c0022000000000002002110000000002c00210100000000020021001000000024002100010000000400201100000000240020020000000005002001100000004e0020010100000003002000110000001800200002000000180012100000000042001201000000001200120010000000240012000100000040001111000000003c0011100100000070001102000000002c00110110000000d80011010100000020001100110000003000110002) ++ (wordPoly (nat_lit 32) (nat_lit 0x54020002000000003002000110000000a2020001010000001c0200001100000018020000020000002c012100000000000201201000000000540120010000000003012000100000004e0120000100000042011200000000004c0111100000000138011101000000002c01110010000000d8011100010000005e011011000000005a01101001000000b60110020000000026011001100000017401100101000000240110001100000060011000020000002401021000000000600102010000000018010200100000002401020001000000a8010111000000006c01011001000000a201010200000000660101011000000120010101010000003c01010011) ++ (wordPoly (nat_lit 32) (nat_lit 0x24100101100000006c10010101000000241001001100000024100100020000001a100012000000003c1000110100000018100010020000000c100003000000000e1000021000000036100002010000001c1000011100000024100001020000000c100000120000001e0310000000000012030100000000000c03001000000000240300010000000006030000100000001203000001000000240220000000000070021100000000003002101000000000b6021001000000001802100010000000900210000100000018020200000000003602011000000000a2020101000000001e02010010000000480201000100000058020011000000003602001001) ++ (wordPoly (nat_lit 32) (nat_lit 0xa8110101000000001e1101001000000090110100010000003c110011000000003c1100100100000058110002000000001a11000110000000a8110001010000001811000011000000301100000200000008102100000000000a10200100000000011020001000000006102000010000001e1012000000000010101110000000005c101101000000000c1011001000000048101100010000000a1010110000000006101010010000003610100200000000011010011000000066101001010000001810100002000000181002100000000024100201000000000c1002001000000024100200010000003c1001110000000048100110010000003610010200) ++ wordPoly (nat_lit 15) (nat_lit 0xc130000000000002e1210000000000036120100000000001a120010000000004a120001000000000e1200001000000036120000010000000c1120000000000058111100000000000c1110100000000076111001000000000211100010000000541110000100000030110200000000003c11011000))))))

private theorem key33562896_slice0 : cauchyMapAt8 33562896 c4Blocks d2c3Map = poly473 := (CompiledRows.c4Check 33562896).trans (by decide +kernel)

private def poly474 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17010200100000003501011100000000470101100100000035010101100000002f01010011000000110100120000000035010011010000001701001002000000110100021000000023010001110000000b010000120000000500210100000000050021001000000003002002000000000100200110000000050020010100000003002000110000000b001201000000000b0012001000000003001111000000001f0011020000000023001101100000002f001101010000001f00110011000000050010120000000005001011010000000b001003000000000f001002100000002f001002010000001f0010011100000017001001020000000b00100012) ++ (wordPoly (nat_lit 32) (nat_lit 0xb031000000000000b030010000000000b0300001000000003022000000000001f02110000000000030210100000000053021001000000000f021000100000002f021000010000002f020110000000002f0201001000000023020011000000002f0200100100000023020001100000001f0200001100000005012100000000000b01200100000000030120001000000005012000010000000b011200000000000b0111100000000067011101000000002b011100100000002f011100010000000d011011000000000501101001000000530110020000000023011001100000009b01100101000000230110001100000017011000020000001701021000) ++ (wordPoly (nat_lit 32) (nat_lit 0x7110011000000000511001001000000231100020000000001110001100000003511000101000000031100001100000005102100000000000510200100000000021020001000000005102000010000000b1012000000000003101110000000003b1011010000000003101100100000002f10110001000000071010110000000005101010010000001f10100200000000021010011000000041101001010000001710100002000000171002010000000005100111000000002f100102000000004710010101000000051000120000000005100011010000000b1000030000000002100002100000002f1000020100000004100001110000001710000102) ++ wordPoly (nat_lit 13) (nat_lit 0x1712100000000000051200100000000011120001000000000512000010000000031120000000000027111100000000000311101000000000431110010000000003111000100000003b11100001000000051101100000000035110101000000000511010010))))

private theorem key33562896_slice1 : cauchyMapAt8 33562896 P5Blocks negD2c2Map = poly474 := (CompiledRows.P5Check 33562896).trans (by decide +kernel)

private def poly475 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80020001100000017002000020000000b001210000000000b001201000000000b0012001000000027001111000000002f001110010000001f001102000000001f001101100000002f001101010000001f001100110000000f001012000000002f0010110100000017001010020000000b001003000000000b001002100000002f00100201000000170010011100000017001001020000000b00100012000000170002110000000017000201100000001700011200000000470001110100000017000102100000002f0001011100000003000013000000001700001201000000170000110200000003000003100000000f000002110000000b00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x47012000010000000b011200000000002f011110000000006f011101000000001f011100100000002f011100010000003b0110110000000047011010010000004b0110020000000023011001100000008f0110010100000027011000110000001701100002000000170102010000000047010111000000002f010102000000002f0101011000000047010101010000001b0100120000000047010011010000000b0100030000000013010002100000002f010002010000002701000111000000170100010200000003002200000000001b00210100000000040021001000000017002100010000001f0020020000000008002001100000004700200101) ++ (wordPoly (nat_lit 32) (nat_lit 0x810100110000000471010010100000008101000110000001710100002000000171002100000000017100200100000002f1001110000000047100110010000002f100101100000002f100100110000000f100012000000002f1000110100000017100010020000000f100002100000001f100001110000000b100000120000000b031000000000000b030001000000001f022000000000001f0211000000000023021010000000004b0210010000000013021000100000002f021000010000002f0201010000000023020011000000001b0200020000000013020001100000002f020001010000001b0121000000000047012001000000000801200010) ++ wordPoly (nat_lit 32) (nat_lit 0x313000000000000131210000000000017120100000000000f120010000000001b120001000000000712000010000000171200000100000007112000000000002f1111000000000007111010000000003f1110010000000003111000100000002f1110000100000017110200000000002f110110000000004711010100000000171101001000000047110100010000002b110011000000002f1100100100000023110002000000001b11000110000000471100010100000017110000110000001711000002000000031021000000000003102001000000000b1012000000000007101110000000002f101101000000002f101100010000002310100200))))

private theorem key33562896_slice2 : cauchyMapAt8 33562896 l5Blocks negL5Map = poly475 := (CompiledRows.l5Check 33562896).trans (by decide +kernel)

private theorem key33562896_slice3 : cauchyMapAt8 33562896 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562896).trans (by decide +kernel)

private def poly476 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30001100020000000c001012000000000c0010110100000006001003000000000f0010021000000030001002010000001f0010011100000030001001020000000b001000120000001800021100000000240002100100000018000202000000000c00020110000000240002010100000018000200110000001e000112000000004800011101000000240001100200000012000103000000001200010210000000480001020100000024000101110000002400010102000000120001001200000008000013000000001e000012010000001800001102000000040000031000000012000003010000000c0000021100000018000002020000000c00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x480102010000000024010200010000002a0101110000000024010110010000007201010200000000d8010101010000000c0101001100000024010100020000001c010012000000002a010011010000000c01001002000000180100030000000002010002100000007201000201000000040100011100000048010001020000000601000012000000080022000000000002002110000000000a002101000000000c0021000100000004002011000000000c001210000000002a001201000000000500120010000000240012000100000014001111000000000c001110010000003000110200000000170011011000000078001101010000001f00110011) ++ (wordPoly (nat_lit 32) (nat_lit 0x3002110000000000080210100000000016021001000000000b0210001000000030021000010000001802020000000000060201100000000072020101000000001102010010000000480201000100000010020011000000000602001001000000380200020000000007020001100000007202000101000000030200001100000018020000020000000a0121000000000002012010000000002a01120000000000100111100000000060011101000000001f01110010000000780111000100000014011011000000000c01101001000000160110020000000021011001100000004801100101000000270110001100000030011000020000000c01021000) ++ (wordPoly (nat_lit 32) (nat_lit 0x31100001100000018110000020000000110210000000000061012000000000004101110000000000f101101000000000810110010000000171011000100000002101011000000000d1010020000000008101001100000002310100101000000081010001100000017101000020000000c100201000000000b100200100000002410020001000000061001110000000006100102000000000b1001011000000024100101010000000b1001001100000024100100020000000410001200000000061000110100000006100002010000000c1000010200000006031000000000001203010000000000180300010000000005030000100000001203000001) ++ wordPoly (nat_lit 18) (nat_lit 0x81300000000000002121000000000001e1201000000000004120010000000001c120001000000001e120000010000000d1110010000000005111000100000001711100001000000181102000000000006110110000000002a11010100000000481101000100000008110011000000000611001001000000101100020000000003110001100000002a11000101)))))

private theorem key33562896_sum : mergeRows8 32 [poly473, poly474, poly475, poly3] = poly476 := by decide +kernel

private theorem key33562896_sign : coefficientCheck8 poly476 = true := by decide +kernel

private theorem key33562896 : checkKey 33562896 = true :=
  checkSlices key33562896_slice0 key33562896_slice1 key33562896_slice2 key33562896_slice3 key33562896_sum key33562896_sign

private def poly477 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3c00111000000000d8001101000000006000110010000000600011000100000042001011000000001000101010000000300010100100000090001002000000007600100110000000c00010010100000054001000110000002400021000000000240002010000000030000200100000009000011100000000240001101000000048000110010000004800010200000000c00001011000000048000101010000001800010020000000480001001100000036000012000000002c0000111000000060000011010000001e00001011000000120000030000000054000002100000003000000201000000120000012000000072000001110000001000000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x30100000110000001203000000000000900210000000000048020100000000003602001000000000a202000100000000540200001000000030020000010000004e01200000000000d8011100000000005a0110100000000174011001000000008201100010000000c00110000100000024010200000000006c010110000000012001010100000000a8010100100000004801010001000000a8010011000000002e010010100000004801001001000000a201000200000000ec01000110000000c0010001010000001601000020000000660100001100000024002100000000004e00200100000000080020001000000030002000010000002400120000) ++ wordPoly (nat_lit 24) (nat_lit 0x3612000000000000541110000000000090110100000000003c11001000000000a81100010000000038110000100000006011000001000000061020000000000048101100000000000610101000000000661010010000000010101000100000003010100001000000241002000000000048100110000000006c10010100000000421001001000000048100100010000003c1000110000000008100010100000003010001001000000361000020000000042100001100000004810000101)))

private theorem key33562897_slice0 : cauchyMapAt8 33562897 c4Blocks d2c3Map = poly477 := (CompiledRows.c4Check 33562897).trans (by decide +kernel)

private def poly478 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5012000000000002f0111000000000005011010000000009b011001000000005d011000100000002f011000010000004701011000000000470101001000000035010011000000001d010010100000002f01001001000000570100011000000005010000200000002301000011000000050020010000000007002000100000002f001101000000003f00110010000000050010110000000003001010100000002f0010020000000059001001100000002f0010010100000003001000200000002f001000110000001700011010000000170001011000000013000011100000000b000010110000000f0000021000000002000001200000000b00000111) ++ wordPoly (nat_lit 19) (nat_lit 0x3b1110000000000005110010000000003511000100000000051100001000000005102000000000002f101100000000000510101000000000411010010000000007101000100000002f101000010000004710010100000000051000110000000001100010100000002f1000020000000001100001100000002f100001010000002f021000000000002f020010000000002f02000010))

private theorem key33562897_slice1 : cauchyMapAt8 33562897 P5Blocks negD2c2Map = poly478 := (CompiledRows.P5Check 33562897).trans (by decide +kernel)

private def poly479 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x470100110000000017010010100000002f010002000000005f010001100000002f0100010100000013010000200000000b01000011000000170021000000000047002001000000002f002000010000002f001110000000002f001101000000003f001100100000002f0010110000000007001010100000002f001010010000002f001002000000004f001001100000002f001001010000002f001000110000004700011100000000170001101000000047000101100000001700010020000000170000120000000017000011100000002f000011010000000b000010110000001f00000210000000130000012000000023000001110000000700000021) ++ wordPoly (nat_lit 29) (nat_lit 0x17120000000000002f1110000000000047110100000000002f1100100000000047110001000000002b110000100000002f110000010000002f10110000000000471010010000000004101000100000002f10100001000000471001100000000047100100100000002f1000110000000003100010100000002f10001001000000371000011000000023100000110000002f021000000000002f020001000000000f0200001000000047012000000000002f0111000000000047011010000000008f011001000000005f011000100000002f0110000100000047010101000000001701010010))

private theorem key33562897_slice2 : cauchyMapAt8 33562897 l5Blocks negL5Map = poly479 := (CompiledRows.l5Check 33562897).trans (by decide +kernel)

private theorem key33562897_slice3 : cauchyMapAt8 33562897 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562897).trans (by decide +kernel)

private def poly480 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x36010000110000000c0021000000000024001200000000000c0011100000000078001101000000001f0011001000000060001100010000000c00101100000000040010101000000030001002000000003300100110000000600010010100000003001000200000000b0010001100000024000210000000002400020100000000300002001000000048000111000000000b00011010000000480001100100000048000102000000006000010110000000480001010100000048000100110000001e000012000000003000001101000000060000101100000012000003000000002400000210000000300000020100000042000001110000000800000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x5100100100000004810010001000000061000110000000002100010100000000610000200000000081000011000000018100001010000000c10000011000000120300000000000030021000000000004802010000000000060200100000000072020001000000001402000010000000300200000100000078011100000000000c0110100000000048011001000000003b01100010000000600110000100000024010200000000002401011000000000d801010100000000480101001000000048010100010000002a01001100000000070100101000000018010010010000007201000200000000340100011000000090010001010000000301000020) ++ wordPoly (nat_lit 13) (nat_lit 0x1e120000000000001711100000000000481101000000000006110010000000002a1100010000000006110000100000003011000001000000171011000000000023101001000000000c101000100000002f1010000100000024100200000000002410010100)))

private theorem key33562897_sum : mergeRows8 32 [poly477, poly478, poly479, poly3] = poly480 := by decide +kernel

private theorem key33562897_sign : coefficientCheck8 poly480 = true := by decide +kernel

private theorem key33562897 : checkKey 33562897 = true :=
  checkSlices key33562897_slice0 key33562897_slice1 key33562897_slice2 key33562897_slice3 key33562897_sum key33562897_sign

private def poly481 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x3011000000000000181010000000000024100100000000001810001000000000241000010000000024100000100000001802000000000000600110000000000024010100000000002401001000000000600100010000000054010000100000001800200000000000300011000000000018001010000000006000100100000000480010001000000024000110000000002400010100000000360001001000000030000011000000001e0000101000000018000002000000005a000001100000001c00000020)

private theorem key33562898_slice0 : cauchyMapAt8 33562898 c4Blocks d2c3Map = poly481 := (CompiledRows.c4Check 33562898).trans (by decide +kernel)

private def poly482 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x17101000000000001710000100000000170110000000000017010010000000001701000010000000170010010000000023001000100000000b000010100000000b00000110)

private theorem key33562898_slice1 : cauchyMapAt8 33562898 P5Blocks negD2c2Map = poly482 := (CompiledRows.P5Check 33562898).trans (by decide +kernel)

private def poly483 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x1711000000000000171010000000000017100010000000001710000010000000170110000000000017010001000000000b01000010000000170020000000000017001010000000001700100100000000230010001000000017000011000000000b0000101000000017000001100000000b00000020)

private theorem key33562898_slice2 : cauchyMapAt8 33562898 l5Blocks negL5Map = poly483 := (CompiledRows.l5Check 33562898).trans (by decide +kernel)

private theorem key33562898_slice3 : cauchyMapAt8 33562898 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562898).trans (by decide +kernel)

private def poly484 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x1811000000000000171010000000000024100100000000000c100001000000000c100000100000001802000000000000300110000000000024010100000000000c01001000000000480100010000000030010000100000003000110000000000300010010000000024000110000000002400010100000000360001001000000018000011000000000600001010000000180000020000000036000001100000001000000020)

private theorem key33562898_sum : mergeRows8 32 [poly481, poly482, poly483, poly3] = poly484 := by decide +kernel

private theorem key33562898_sign : coefficientCheck8 poly484 = true := by decide +kernel

private theorem key33562898 : checkKey 33562898 = true :=
  checkSlices key33562898_slice0 key33562898_slice1 key33562898_slice2 key33562898_slice3 key33562898_sum key33562898_sign

private def poly485 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1e0010020000000018001001100000006c0010010100000001001000200000001800100011000000240010000200000018000210000000000c000201000000001800020010000000120001200000000048000111000000001800011010000000480001100100000012000102000000003c000101100000002400010101000000060001002000000030000100110000000c00002100000000120000200100000018000012000000000c0000111000000048000011010000001000001011000000180000100200000010000002100000001200000201000000020000012000000028000001110000000c0000010200000002000000210000000c00000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x88011001000000002401100010000000900110000100000018010200000000006c010110000000006c01010100000000480101001000000048010100010000001a010020000000006e010011000000001c010010100000006c0100100100000024010002000000003e010001100000006c01000101000000060100002000000038010000110000001801000002000000120021000000000004002010000000001e00200100000000030020001000000024002000010000001200120000000000300011100000000050001101000000002000110010000000480011000100000002001020000000003a0010110000000001001010100000003c00101001) ++ (wordPoly (nat_lit 32) (nat_lit 0x3e1100010000000012110000100000003611000001000000061020000000000020101100000000000a101010000000002a1010010000000024101000010000000c1002000000000024100110000000002410010100000000181001001000000024100100010000002610001100000000031000101000000024100010010000000c1000020000000016100001100000002410000101000000011000002000000010100000110000000c100000020000000c03000000000000440210000000000036020100000000003e020010000000003c0200010000000022020000100000003602000001000000240120000000000070011100000000005201101000) ++ wordPoly (nat_lit 4) (nat_lit 0x18120000000000002e1110000000000036110100000000002611001000))))

private theorem key33562912_slice0 : cauchyMapAt8 33562912 c4Blocks d2c3Map = poly485 := (CompiledRows.c4Check 33562912).trans (by decide +kernel)

private def poly486 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb10000200000000021000011000000017100001010000001d021000000000001d020010000000001d0200001000000003012000000000001f0111000000000009011010000000003b011001000000001f011000100000002f011000010000002f010110000000002f0101001000000005010020000000001d0100110000000003010010100000002f010010010000001d0100011000000002010000200000001f01000011000000010020010000000003002000100000000f001101000000001f00110010000000050010110000000005001010100000000b001002000000001b00100110000000170010010100000002001000200000001f00100011) ++ wordPoly (nat_lit 12) (nat_lit 0x171110000000000005110010000000001111000100000000051100001000000001102000000000000f10110000000000051010100000000015101001000000000310100010000000171010000100000017100101000000000510001100))

private theorem key33562912_slice1 : cauchyMapAt8 33562912 P5Blocks negD2c2Map = poly486 := (CompiledRows.P5Check 33562912).trans (by decide +kernel)

private def poly487 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7010000200000000f010000110000000b002100000000001b00200100000000080020001000000023002000010000001f001110000000000f001101000000001f001100100000001b0010110000000004001010100000002f001010010000000b001002000000001700100110000000170010010100000004001000200000001f001000110000000b000120000000001700011100000000170001101000000017000101100000000b0001002000000003000021000000000b000020010000000700001200000000070000111000000017000011010000000f00001011000000070000021000000003000001200000000f000001110000000300000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x31010100000000017101001000000001710100001000000171001100000000017100100100000001310001100000000171000100100000013100001100000000f1000001100000003030000000000001b021000000000000b02010000000000130200100000000013020001000000000b020000100000000b020000010000001f012000000000001f01110000000000330110100000000037011001000000001f011000100000002f011000010000001701011000000000170101010000000017010100100000000f010020000000002301001100000000170100101000000017010010010000000b010002000000001b010001100000001701000101) ++ wordPoly (nat_lit 9) (nat_lit 0x71200000000000013111000000000001711010000000000131100100000000017110001000000000b11000010000000171100000100000003102000000000000f10110000)))

private theorem key33562912_slice2 : cauchyMapAt8 33562912 l5Blocks negL5Map = poly487 := (CompiledRows.l5Check 33562912).trans (by decide +kernel)

private theorem key33562912_slice3 : cauchyMapAt8 33562912 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562912).trans (by decide +kernel)

private def poly488 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3001010100000000c0010100100000006001002000000001b001001100000003c0010010100000004001000200000002700100011000000240010000200000018000210000000000c0002010000000018000200100000000600012000000000300001110000000048000110010000001200010200000000240001011000000024000101010000000500010020000000300001001100000008000021000000000600002001000000100000120000000004000011100000003000001101000000180000100200000008000002100000001200000201000000010000012000000018000001110000000c0000010200000001000000210000000c00000012) ++ (wordPoly (nat_lit 32) (nat_lit 0xa021000000000002a020100000000000c02001000000000280200010000000007020000100000002a020000010000003001110000000000140110100000000014011001000000001b011000100000003001100001000000180102000000000024010110000000005401010100000000480101000100000004010020000000002c01001100000000240100100100000018010002000000000401000110000000540100010100000008010000110000001801000002000000060021000000000004002010000000001200120000000000100011100000000030001101000000001f00110010000000480011000100000002001020000000001800101100) ++ wordPoly (nat_lit 21) (nat_lit 0x101200000000000002111000000000001e110100000000000c1100100000000014110001000000001e11000001000000031010010000000003101000100000000b101000010000000c100200000000000c100110000000000c1001010000000024100100010000000c1000110000000003100010100000000c1000100100000004100001100000000c1000010100000001100000200000000c100000020000000803000000)))

private theorem key33562912_sum : mergeRows8 32 [poly485, poly486, poly487, poly3] = poly488 := by decide +kernel

private theorem key33562912_sign : coefficientCheck8 poly488 = true := by decide +kernel

private theorem key33562912 : checkKey 33562912 = true :=
  checkSlices key33562912_slice0 key33562912_slice1 key33562912_slice2 key33562912_slice3 key33562912_sum key33562912_sign

private def poly489 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x361100000000000024101000000000002410010000000000241000100000000024100001000000001c1000001000000018100000010000003602000000000000900110000000000048010100000000006c010010000000006c0100010000000070010000100000003001000001000000240020000000000048001100000000003c001010000000006c001001000000003c001000100000004800100001000000480001100000000024000101000000005400010010000000120000200000000048000011000000003000001010000000300000100100000012000002000000005000000110000000180000010100000012000000200000002a00000011)

private theorem key33562913_slice0 : cauchyMapAt8 33562913 c4Blocks d2c3Map = poly489 := (CompiledRows.c4Check 33562913).trans (by decide +kernel)

private def poly490 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x171010000000000017100001000000002f011000000000002f010010000000002f01000010000000170010010000000037001000100000000f000010100000000700000110)

private theorem key33562913_slice1 : cauchyMapAt8 33562913 P5Blocks negD2c2Map = poly490 := (CompiledRows.P5Check 33562913).trans (by decide +kernel)

private def poly491 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x17110000000000001710100000000000171000100000000017100000100000000b020000000000002f01100000000000170100100000000017010001000000001f0100001000000023002000000000002f00101000000000170010010000000037001000100000000b0000200000000017000011000000001f0000101000000017000001100000001300000020)

private theorem key33562913_slice2 : cauchyMapAt8 33562913 l5Blocks negL5Map = poly491 := (CompiledRows.l5Check 33562913).trans (by decide +kernel)

private theorem key33562913_slice3 : cauchyMapAt8 33562913 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562913).trans (by decide +kernel)

private def poly492 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x1e110000000000000b1010000000000024100100000000000c100010000000000c10000100000000041000001000000018100000010000002a0200000000000030011000000000004801010000000000240100100000000054010001000000002001000010000000300100000100000048001100000000000c001010000000003c001001000000003300100010000000480010000100000048000110000000002400010100000000540001001000000006000020000000003000001100000000300000100100000012000002000000003000000110000000180000010100000001000000200000002a00000011)

private theorem key33562913_sum : mergeRows8 32 [poly489, poly490, poly491, poly3] = poly492 := by decide +kernel

private theorem key33562913_sign : coefficientCheck8 poly492 = true := by decide +kernel

private theorem key33562913 : checkKey 33562913 = true :=
  checkSlices key33562913_slice0 key33562913_slice1 key33562913_slice2 key33562913_slice3 key33562913_sum key33562913_sign

private theorem batch148 : Checked [33562914] := checkedRun (by decide +kernel)

private def poly493 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0xc110000000000000a1010000000000006100100000000000c100010000000000410000100000000081000001000000006100000010000000c020000000000001e01100000000000120101000000000024010010000000000c01000100000000160100001000000012010000010000000800200000000000100011000000000018001010000000000a001001000000000c0010001000000018001000010000001200011000000000060001010000000012000100100000000c000020000000000c00001100000000100000101000000012000010010000000800000110000000060000010100000004000000200000000c00000011)

private theorem key33562928_slice0 : cauchyMapAt8 33562928 c4Blocks d2c3Map = poly493 := (CompiledRows.c4Check 33562928).trans (by decide +kernel)

private def poly494 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x31010000000000003100001000000000b011000000000000b010010000000000b0100001000000003001001000000000b00100010)

private theorem key33562928_slice1 : cauchyMapAt8 33562928 P5Blocks negD2c2Map = poly494 := (CompiledRows.P5Check 33562928).trans (by decide +kernel)

private def poly495 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x31100000000000003101000000000000310001000000000031000001000000003020000000000000b0110000000000007010010000000000301000100000000070100001000000007002000000000000b0010100000000003001001000000000b0010001000000003000020000000000300001100000000070000101000000003000001100000000300000020)

private theorem key33562928_slice2 : cauchyMapAt8 33562928 l5Blocks negL5Map = poly495 := (CompiledRows.l5Check 33562928).trans (by decide +kernel)

private theorem key33562928_slice3 : cauchyMapAt8 33562928 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33562928).trans (by decide +kernel)

private def poly496 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x81100000000000002101000000000000610010000000000081000100000000004100000100000000610000001000000080200000000000006011000000000001201010000000000100100100000000008010001000000000201000010000000120100000100000010001100000000000c0010100000000002001001000000000b0010001000000018001000010000001200011000000000060001010000000012000100100000000800002000000000080000110000000008000010100000001200001001000000040000011000000006000001010000000c00000011)

private theorem key33562928_sum : mergeRows8 32 [poly493, poly494, poly495, poly3] = poly496 := by decide +kernel

private theorem key33562928_sign : coefficientCheck8 poly496 = true := by decide +kernel

private theorem key33562928 : checkKey 33562928 = true :=
  checkSlices key33562928_slice0 key33562928_slice1 key33562928_slice2 key33562928_slice3 key33562928_sum key33562928_sign

private theorem batch150 : Checked [33562929] := checkedRun (by decide +kernel)

private def poly497 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48011100010000007201100200000000b401100101000000240110000200000024010201000000006c010102000000006c0101010100000024010003000000006c01000201000000240100010200000006002200000000001a00210100000000120021000100000018002002000000002a002001010000000c0020000200000030001201000000001200120001000000640011020000000090001101010000001800110002000000260010030000000072001002010000003c001001020000002400020200000000240002010100000024000103000000006c000102010000002400010102000000060000040000000024000003010000002400000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x64110002000000009011000101000000181100000200000008102100000000000a1020010000000006102000010000001e10120000000000741011010000000048101100010000004810100200000000721010010100000018101000020000003c1002010000000024100200010000007210010200000000b4100101010000002410010002000000261000030000000072100002010000003c100001020000000c0220000000000018021100000000003c02100100000000240210000100000024020101000000002402000200000000240200010100000012012100000000002a01200100000000240120000100000012011200000000009001110100) ++ wordPoly (nat_lit 25) (nat_lit 0x622000000000000082110000000000012210100000000001a2100010000000012210000010000000c201100000000000a2010010000000006201000010000000c200200000000002a20010100000000242001000100000018200002000000002a200001010000000c200000020000001e121000000000001212010000000000301200010000000012120000010000000c11200000000000401111000000000074111001000000004811100001000000181102000000000090110101000000004811010001)))

private theorem key33563136_slice0 : cauchyMapAt8 33563136 c4Blocks d2c3Map = poly497 := (CompiledRows.c4Check 33563136).trans (by decide +kernel)

private def poly498 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f1101010000000023110002000000002f110001010000000510210000000000051020010000000005102000010000000b1012000000000043101101000000002f101100010000002b101002000000004d101001010000001710100002000000171002010000000035100102000000004710010101000000111000030000000035100002010000001710000102000000170210010000000005012001000000002f01110100000000350110020000000047011001010000000500210100000000030020020000000005002001010000000b0012010000000023001102000000002f00110101000000110010030000000035001002010000001700100102) ++ wordPoly (nat_lit 14) (nat_lit 0x52110000000000005210001000000000320110000000000052010010000000005201000010000000520010100000000032000020000000005200001010000000b121000000000000b1200010000000003112000000000001f1111000000000043111001000000002f11100001))

private theorem key33563136_slice1 : cauchyMapAt8 33563136 P5Blocks negD2c2Map = poly498 := (CompiledRows.P5Check 33563136).trans (by decide +kernel)

private def poly499 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f1000020100000017100001020000000b0220000000000017021001000000000b020002000000000b01210000000000230120010000000023012000010000002f011101000000002f01100200000000470110010100000023010102000000000b01000300000000230100020100000001002200000000000f002101000000000b00210001000000130020020000000023002001010000000b002000020000000b0012010000000027001102000000002f001101010000000f001003000000002f0010020100000017001001020000000b000202000000000b00010300000000230001020100000001000004000000000b000003010000000b00000202) ++ (wordPoly (nat_lit 32) (nat_lit 0xb210100000000000f210001000000000b21000001000000072011000000000003201001000000000b2002000000000023200101000000002320010001000000132000020000000023200001010000000b200000020000000b121000000000000b1200010000000007112000000000001f111100000000003f111001000000002f111000010000002f1101010000000027110002000000002f11000101000000031021000000000003102001000000000b101200000000003f101101000000002f101100010000002b101002000000004710100101000000171010000200000017100201000000002f1001020000000047100101010000000f10000300) ++ wordPoly (nat_lit 2) (nat_lit 0x1220000000000000321100000)))

private theorem key33563136_slice2 : cauchyMapAt8 33563136 l5Blocks negL5Map = poly499 := (CompiledRows.l5Check 33563136).trans (by decide +kernel)

private theorem key33563136_slice3 : cauchyMapAt8 33563136 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563136).trans (by decide +kernel)

private def poly500 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6012100000000001201120000000000300111010000000048011100010000000c0110020000000024011001010000002401100002000000240102010000000048010102000000006c010101010000001801000300000000480100020100000024010001020000000400220000000000040021010000000006002100010000001800120100000000120012000100000018001102000000003000110101000000180011000200000004001003000000000c001002010000000c0010010200000018000202000000002400020101000000180001030000000048000102010000002400010102000000040000040000000018000003010000001800000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x1212010000000000181200010000000012120000010000000f111001000000001711100001000000181102000000000030110101000000004811010001000000181100020000000030110001010000001811000002000000011021000000000006101200000000000f1011010000000017101100010000000f10100200000000231010010100000017101000020000000c1002010000000024100200010000000c100102000000002410010101000000241001000200000004100003000000000c100002010000000c1000010200000018021100000000000c021001000000002402100001000000240201010000000018020002000000002402000101) ++ wordPoly (nat_lit 6) (nat_lit 0x42200000000000001211000000000000621010000000000042100010000000006210000010000000612100000)))

private theorem key33563136_sum : mergeRows8 32 [poly497, poly498, poly499, poly3] = poly500 := by decide +kernel

private theorem key33563136_sign : coefficientCheck8 poly500 = true := by decide +kernel

private theorem key33563136 : checkKey 33563136 = true :=
  checkSlices key33563136_slice0 key33563136_slice1 key33563136_slice2 key33563136_slice3 key33563136_sum key33563136_sign

private def poly501 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4801110000000000b401100100000000240110001000000048011000010000006c0101010000000024010100100000006c0100020000000048010001100000004801000101000000120100001100000012002100000000002a0020010000000006002000100000001800200001000000120012000000000090001101000000002000110010000000300011000100000072001002000000003a0010011000000078001001010000001e0010001100000024000201000000000c000200100000006c000102000000004800010110000000480001010100000012000100110000002400000300000000320000021000000048000002010000003000000111) ++ wordPoly (nat_lit 29) (nat_lit 0x1221000000000000062010000000000024200100000000002a2000010000000002200000100000001820000001000000121200000000000048111000000000004811010000000000901100010000000018110000100000003011000001000000061020000000000048101100000000007210100100000000101010001000000030101000010000002410020000000000b4100101000000001e10010010000000481001000100000072100002000000002e1000011000000078100001010000001810000011000000240210000000000024020001000000000c020000100000002401200000))

private theorem key33563137_slice0 : cauchyMapAt8 33563137 c4Blocks d2c3Map = poly501 := (CompiledRows.c4Check 33563137).trans (by decide +kernel)

private def poly502 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x52010000000000005200001000000002f111000000000002f1100010000000005102000000000002f101100000000004d1010010000000007101000100000002f101000010000004710010100000000351000020000000007100001100000002f10000101000000470110010000000017011000100000001701000110000000050020010000000001002000100000002f001101000000000f00110010000000350010020000000021001001100000002f001001010000000b00100011000000170001011000000011000002100000000b00000111)

private theorem key33563137_slice1 : cauchyMapAt8 33563137 P5Blocks negD2c2Map = poly502 := (CompiledRows.P5Check 33563137).trans (by decide +kernel)

private def poly503 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf110000100000002f10110000000000471010010000000003101000100000002f10100001000000471001010000000017100100100000002f100002000000001b100001100000002f100001010000000b10000011000000230120000000000047011001000000001701100010000000230100020000000017010001100000000b002100000000002300200100000000030020001000000017002000010000002f001101000000000f001100100000002f001002000000001f001001100000002f001001010000000b00100011000000230001020000000017000101100000000b00000300000000130000021000000017000002010000000b00000111) ++ wordPoly (nat_lit 6) (nat_lit 0xb210000000000002320010000000000232000010000000017200000010000002f111000000000002f11000100))

private theorem key33563137_slice2 : cauchyMapAt8 33563137 l5Blocks negL5Map = poly503 := (CompiledRows.l5Check 33563137).trans (by decide +kernel)

private theorem key33563137_slice3 : cauchyMapAt8 33563137 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563137).trans (by decide +kernel)

private def poly504 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc10000011000000240210000000000024020001000000000c02000010000000480111000000000024011001000000000b0110001000000048011000010000006c010101000000002401010010000000480100020000000018010001100000004801000101000000120100001100000006002100000000001200120000000000300011010000000030001100010000000c0010020000000007001001100000001800100101000000060010001100000024000201000000000c00020010000000480001020000000018000101100000004800010101000000120001001100000018000003000000000c0000021000000030000002010000001800000111) ++ wordPoly (nat_lit 19) (nat_lit 0x62100000000000002200000100000001212000000000000171110000000000048110100000000003011000100000000081100001000000030110000010000001710110000000000231010010000000004101000100000002f1010000100000024100200000000002410010100000000061001001000000048100100010000000c100002000000000a100001100000001810000101))

private theorem key33563137_sum : mergeRows8 32 [poly501, poly502, poly503, poly3] = poly504 := by decide +kernel

private theorem key33563137_sign : coefficientCheck8 poly504 = true := by decide +kernel

private theorem key33563137 : checkKey 33563137 = true :=
  checkSlices key33563137_slice0 key33563137_slice1 key33563137_slice2 key33563137_slice3 key33563137_sum key33563137_sign

private def poly505 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc200000000000001811000000000000181010000000000024100100000000003c1000010000000018100000100000002401100000000000240100010000000012010000100000000c0020000000000018001100000000003c001001000000001e0010001000000024000101000000001200010010000000240000020000000030000001100000000600000020)

private theorem key33563138_slice0 : cauchyMapAt8 33563138 c4Blocks d2c3Map = poly505 := (CompiledRows.c4Check 33563138).trans (by decide +kernel)

private def poly506 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x1710100000000000171000010000000017001001000000000b001000100000000b00000110)

private theorem key33563138_slice1 : cauchyMapAt8 33563138 P5Blocks negD2c2Map = poly506 := (CompiledRows.P5Check 33563138).trans (by decide +kernel)

private def poly507 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb20000000000000171010000000000017100001000000000b100000100000000b0020000000000017001001000000000b001000100000000b000002000000000b000001100000000100000020)

private theorem key33563138_slice2 : cauchyMapAt8 33563138 l5Blocks negL5Map = poly507 := (CompiledRows.l5Check 33563138).trans (by decide +kernel)

private theorem key33563138_slice3 : cauchyMapAt8 33563138 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563138).trans (by decide +kernel)

private def poly508 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x1811000000000000171010000000000024100100000000000c100001000000000c1000001000000024011000000000002401000100000000120100001000000018001100000000000c00100100000000060010001000000024000101000000001200010010000000180000020000000018000001100000000400000020)

private theorem key33563138_sum : mergeRows8 32 [poly505, poly506, poly507, poly3] = poly508 := by decide +kernel

private theorem key33563138_sign : coefficientCheck8 poly508 = true := by decide +kernel

private theorem key33563138 : checkKey 33563138 = true :=
  checkSlices key33563138_slice0 key33563138_slice1 key33563138_slice2 key33563138_slice3 key33563138_sum key33563138_sign

private def poly509 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10020001000000024002000010000001200120000000000180011100000000070001101000000001000110010000000480011000100000022001011000000001e0010100100000044001002000000000c0010011000000090001001010000000c0010001100000024001000020000000c0002100000000018000201000000000c000200100000003600011100000000240001100100000036000102000000002a0001011000000048000101010000001800010011000000180000120000000036000011010000000c000010020000000c000003000000000e0000021000000036000002010000001c0000011100000018000001020000000600000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x3e1000020000000012100001100000006c10000101000000101000001100000018100000020000001e0210000000000012020100000000000c020010000000002402000100000000060200001000000012020000010000001e0120000000000050011100000000002401101000000000880110010000000012011000100000006c011000010000000c0102000000000024010110000000006c01010100000000180101001000000024010100010000003e0100110000000024010010010000003c0100020000000024010001100000006c0100010100000014010000110000000c01000002000000120021000000000002002010000000002400200100) ++ wordPoly (nat_lit 25) (nat_lit 0xc21000000000000082010000000000012200100000000001a200001000000000120000010000000122000000100000018120000000000004c11100000000000481101000000000026110010000000006e11000100000000161100001000000048110000010000000c1020000000000040101100000000000a1010100000000064101001000000004810100001000000181002000000000024100110000000006c100101000000001810010010000000481001000100000026100011000000002410001001)))

private theorem key33563152_slice0 : cauchyMapAt8 33563152 c4Blocks d2c3Map = poly509 := (CompiledRows.c4Check 33563152).trans (by decide +kernel)

private def poly510 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x371010010000000003101000100000002f101000010000002f1001010000000005100011000000001d1000020000000002100001100000002f100001010000000b021000000000000b020010000000000b0200001000000001012000000000000f0111000000000001011010000000003b011001000000000d011000100000001701100001000000170101100000000017010100100000001101001100000000170100100100000011010001100000000f01000011000000030020010000000001002000100000001f001101000000000f0011001000000005001011000000001d001002000000000f001001100000002f001001010000000f00100011) ++ wordPoly (nat_lit 9) (nat_lit 0x5201000000000000520000100000000231110000000000005110010000000001d11000100000000051100001000000003102000000000001f101100000000000510101000))

private theorem key33563152_slice1 : cauchyMapAt8 33563152 P5Blocks negD2c2Map = poly510 := (CompiledRows.P5Check 33563152).trans (by decide +kernel)

private def poly511 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf01110000000000170110100000000037011001000000000f0110001000000017011000010000001701010100000000170100110000000013010002000000000f0100011000000017010001010000000b002100000000001f00200100000000040020001000000023002000010000000f001110000000001f001101000000000f001100100000000f0010110000000017001010010000001b001002000000000b001001100000002f001001010000000f0010001100000017000111000000000b00010200000000170001011000000007000012000000001700001101000000030000030000000007000002100000000b000002010000000f00000111) ++ wordPoly (nat_lit 29) (nat_lit 0x32100000000000003201000000000000b200100000000000f200001000000000b2000000100000007120000000000001f111000000000001711010000000000131100100000000023110001000000000b11000010000000171100000100000007102000000000001f10110000000000031010100000000037101001000000002f10100001000000171001100000000017100101000000001710010010000000131000110000000017100010010000001310000200000000131000011000000017100001010000000f100000110000000b021000000000000b020001000000001b01200000))

private theorem key33563152_slice2 : cauchyMapAt8 33563152 l5Blocks negL5Map = poly511 := (CompiledRows.l5Check 33563152).trans (by decide +kernel)

private theorem key33563152_slice3 : cauchyMapAt8 33563152 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563152).trans (by decide +kernel)

private def poly512 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60021000000000002002010000000001200120000000000080011100000000030001101000000000f0011001000000048001100010000000c0010110000000006001010010000000a001002000000000f001001100000003000100101000000130010001100000024001000020000000c0002100000000018000201000000000c000200100000001e0001110000000024000110010000002a0001020000000012000101100000004800010101000000180001001100000010000012000000001e000011010000000c00001002000000080000030000000006000002100000002a000002010000000c0000011100000018000001020000000600000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x310100010000000171010000100000018100200000000000c10011000000000241001010000000048100100010000000c100011000000000c100010010000000c10000200000000241000010100000018100000020000000602100000000000120201000000000018020001000000000502000010000000120200000100000030011100000000000a0110100000000014011001000000000b011000100000003c011000010000000c010200000000000c010110000000005401010100000000240101000100000014010011000000000c0100100100000028010002000000000201000110000000540100010100000004010000110000000c01000002) ++ wordPoly (nat_lit 14) (nat_lit 0x821000000000000012010000000000006200100000000000420000100000000012000001000000006200000010000001012000000000000081110000000000030110100000000000c110010000000002c11000100000000041100001000000030110000010000000b10100100)))

private theorem key33563152_sum : mergeRows8 32 [poly509, poly510, poly511, poly3] = poly512 := by decide +kernel

private theorem key33563152_sign : coefficientCheck8 poly512 = true := by decide +kernel

private theorem key33563152 : checkKey 33563152 = true :=
  checkSlices key33563152_slice0 key33563152_slice1 key33563152_slice2 key33563152_slice3 key33563152_sum key33563152_sign

private def poly513 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x122000000000000048110000000000004810100000000000481001000000000024100010000000006c100001000000002810000010000000301000000100000012020000000000006c01100000000000240101000000000024010010000000006c010001000000003c010000100000001801000001000000240020000000000048001100000000001e00101000000000900010010000000030001000100000004800100001000000240001100000000048000101000000003c0001001000000036000011000000001000001010000000180000100100000036000002000000005400000110000000300000010100000008000000200000001e00000011)

private theorem key33563153_slice0 : cauchyMapAt8 33563153 c4Blocks d2c3Map = poly513 := (CompiledRows.c4Check 33563153).trans (by decide +kernel)

private def poly514 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x2f101000000000002f100001000000001701100000000000170100100000000017010000100000002f00100100000000270010001000000007000010100000000f00000110)

private theorem key33563153_slice1 : cauchyMapAt8 33563153 P5Blocks negD2c2Map = poly514 := (CompiledRows.P5Check 33563153).trans (by decide +kernel)

private def poly515 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xb2000000000000017110000000000002f10100000000000171000100000000017100001000000001f10000010000000170110000000000017010001000000000701000010000000230020000000000017001010000000002f001001000000002700100010000000170000110000000007000010100000000b000002000000001f000001100000000700000020)

private theorem key33563153_slice2 : cauchyMapAt8 33563153 l5Blocks negL5Map = poly515 := (CompiledRows.l5Check 33563153).trans (by decide +kernel)

private theorem key33563153_slice3 : cauchyMapAt8 33563153 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563153).trans (by decide +kernel)

private def poly516 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x6200000000000003011000000000000171010000000000048100100000000000c1000100000000024100001000000000810000010000000301000000100000012020000000000003c0110000000000024010100000000000c0100100000000054010001000000001c0100001000000018010000010000004800110000000000060010100000000030001001000000001f001000100000004800100001000000240001100000000048000101000000003c000100100000001e0000110000000018000010010000002a00000200000000240000011000000030000001010000001e00000011)

private theorem key33563153_sum : mergeRows8 32 [poly513, poly514, poly515, poly3] = poly516 := by decide +kernel

private theorem key33563153_sign : coefficientCheck8 poly516 = true := by decide +kernel

private theorem key33563153 : checkKey 33563153 = true :=
  checkSlices key33563153_slice0 key33563153_slice1 key33563153_slice2 key33563153_slice3 key33563153_sum key33563153_sign

private theorem batch156 : Checked [33563154] := checkedRun (by decide +kernel)

private def poly517 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18110000000000001e101000000000001210010000000000181000100000000018100001000000001010000010000000121000000100000006020000000000001e011000000000001201010000000000180100100000000018010001000000000e0100001000000012010000010000000c00200000000000180011000000000018001010000000001e001001000000000c001000100000002400100001000000120001100000000012000101000000001200010010000000060000200000000018000011000000000800001010000000120000100100000006000002000000001000000110000000120000010100000002000000200000000c00000011) ++ wordPoly (nat_lit 1) (nat_lit 0x620000000))

private theorem key33563168_slice0 : cauchyMapAt8 33563168 c4Blocks d2c3Map = poly517 := (CompiledRows.c4Check 33563168).trans (by decide +kernel)

private def poly518 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xb101000000000000b100001000000000b011000000000000b010010000000000b010000100000000b001001000000000b00100010)

private theorem key33563168_slice1 : cauchyMapAt8 33563168 P5Blocks negD2c2Map = poly518 := (CompiledRows.P5Check 33563168).trans (by decide +kernel)

private def poly519 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x12000000000000007110000000000000b1010000000000007100010000000000310000100000000071000001000000001020000000000000b011000000000000301001000000000070100010000000003010000100000000b002000000000000b001010000000000b001001000000000b00100010000000010000200000000007000011000000000300001010000000010000020000000007000001100000000100000020)

private theorem key33563168_slice2 : cauchyMapAt8 33563168 l5Blocks negL5Map = poly519 := (CompiledRows.l5Check 33563168).trans (by decide +kernel)

private theorem key33563168_slice3 : cauchyMapAt8 33563168 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563168).trans (by decide +kernel)

private def poly520 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x4200000000000001011000000000000061010000000000012100100000000001010001000000000081000010000000008100000100000001210000001000000040200000000000006011000000000001201010000000000080100100000000010010001000000000101000010000000120100000100000018001100000000000c0010100000000006001001000000000b00100010000000240010000100000012000110000000001200010100000000120001001000000004000020000000001000001100000000040000101000000012000010010000000400000200000000080000011000000012000001010000000c00000011)

private theorem key33563168_sum : mergeRows8 32 [poly517, poly518, poly519, poly3] = poly520 := by decide +kernel

private theorem key33563168_sign : coefficientCheck8 poly520 = true := by decide +kernel

private theorem key33563168 : checkKey 33563168 = true :=
  checkSlices key33563168_slice0 key33563168_slice1 key33563168_slice2 key33563168_slice3 key33563168_sum key33563168_sign

private theorem batch158 : Checked [33563169] := checkedRun (by decide +kernel)

private def poly521 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x61020000000000020101100000000003a1010010000000024101000010000000c1002000000000048100101000000002410010001000000321000020000000048100001010000000c10000002000000080120000000000010011100000000002801100100000000180110000100000018010101000000001801000200000000180100010100000006002100000000000e002001000000000c0020000100000006001200000000003000110100000000180011000100000026001002000000003c001001010000000c001000020000000c00020100000000240001020000000024000101010000000c0000030000000024000002010000000c00000102) ++ wordPoly (nat_lit 9) (nat_lit 0xc21000000000000082010000000000012200100000000001a2000010000000012200000010000001e11100000000000121101000000000030110001000000001211000001))

private theorem key33563392_slice0 : cauchyMapAt8 33563392 c4Blocks d2c3Map = poly521 := (CompiledRows.c4Check 33563392).trans (by decide +kernel)

private def poly522 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x52010000000000005200001000000000b111000000000000b1100010000000001102000000000000f10110000000000211010010000000017101000010000001710010100000000111000020000000017100001010000000f0110010000000001002001000000000f0011010000000011001002000000001700100101)

private theorem key33563392_slice1 : cauchyMapAt8 33563392 P5Blocks negD2c2Map = poly522 := (CompiledRows.P5Check 33563392).trans (by decide +kernel)

private def poly523 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x32100000000000003201000000000000b200100000000000f200001000000000b200000010000000b111000000000000b1100010000000003102000000000000f101100000000001f10100100000000171010000100000017100101000000001310000200000000171000010100000007012000000000000f01100100000000070100020000000003002100000000000b002001000000000b002000010000000f001101000000000f0010020000000017001001010000000b0001020000000003000003000000000b00000201)

private theorem key33563392_slice2 : cauchyMapAt8 33563392 l5Blocks negL5Map = poly523 := (CompiledRows.l5Check 33563392).trans (by decide +kernel)

private theorem key33563392_slice3 : cauchyMapAt8 33563392 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563392).trans (by decide +kernel)

private def poly524 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x620000001000000061110000000000012110100000000001811000100000000121100000100000007101001000000000b101000010000000c10020000000000181001010000000024100100010000000c1000020000000018100001010000000c10000002000000100111000000000008011001000000001801100001000000180101010000000010010002000000001801000101000000020021000000000006001200000000001000110100000000180011000100000004001002000000000c001001010000000c001000020000000c0002010000000018000102000000002400010101000000080000030000000018000002010000000c00000102) ++ wordPoly (nat_lit 4) (nat_lit 0x821000000000000012010000000000006200100000000000420000100))

private theorem key33563392_sum : mergeRows8 32 [poly521, poly522, poly523, poly3] = poly524 := by decide +kernel

private theorem key33563392_sign : coefficientCheck8 poly524 = true := by decide +kernel

private theorem key33563392 : checkKey 33563392 = true :=
  checkSlices key33563392_slice0 key33563392_slice1 key33563392_slice2 key33563392_slice3 key33563392_sum key33563392_sign

private def poly525 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x122000000000000012110000000000002410100000000000241001000000000048100001000000000c1000001000000018100000010000001801100000000000180100010000000008010000100000000c0020000000000018001100000000003c001001000000000c00100010000000180010000100000024000101000000000c000100100000002400000200000000180000011000000018000001010000000600000011)

private theorem key33563393_slice0 : cauchyMapAt8 33563393 c4Blocks d2c3Map = poly525 := (CompiledRows.c4Check 33563393).trans (by decide +kernel)

private def poly526 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17101000000000001710000100000000170010010000000007001000100000000700000110)

private theorem key33563393_slice1 : cauchyMapAt8 33563393 P5Blocks negD2c2Map = poly526 := (CompiledRows.P5Check 33563393).trans (by decide +kernel)

private def poly527 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xb200000000000001710100000000000171000010000000007100000100000000b00200000000000170010010000000007001000100000000b000002000000000700000110)

private theorem key33563393_slice2 : cauchyMapAt8 33563393 l5Blocks negL5Map = poly527 := (CompiledRows.l5Check 33563393).trans (by decide +kernel)

private theorem key33563393_slice3 : cauchyMapAt8 33563393 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563393).trans (by decide +kernel)

private def poly528 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x62000000000000012110000000000000b10100000000000241001000000000018100001000000000410000010000000181000000100000018011000000000001801000100000000080100001000000018001100000000000c001001000000000300100010000000180010000100000024000101000000000c000100100000001800000200000000080000011000000018000001010000000600000011)

private theorem key33563393_sum : mergeRows8 32 [poly525, poly526, poly527, poly3] = poly528 := by decide +kernel

private theorem key33563393_sign : coefficientCheck8 poly528 = true := by decide +kernel

private theorem key33563393 : checkKey 33563393 = true :=
  checkSlices key33563393_slice0 key33563393_slice1 key33563393_slice2 key33563393_slice3 key33563393_sum key33563393_sign

private theorem batch161 : Checked [33563394] := checkedRun (by decide +kernel)

private def poly529 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0xc200000000000000c110000000000001e1010000000000012100100000000000c100010000000002410000100000000081000001000000012100000010000000a01100000000000060101000000000004010010000000000c01000100000000020100001000000006010000010000000800200000000000100011000000000008001010000000001e00100100000000040010001000000018001000010000000600011000000000120001010000000006000100100000000c0000110000000006000010010000000c00000200000000080000011000000012000001010000000400000011)

private theorem key33563408_slice0 : cauchyMapAt8 33563408 c4Blocks d2c3Map = poly529 := (CompiledRows.c4Check 33563408).trans (by decide +kernel)

private def poly530 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xb101000000000000b100001000000000301100000000000030100100000000003010000100000000b001001000000000300100010)

private theorem key33563408_slice1 : cauchyMapAt8 33563408 P5Blocks negD2c2Map = poly530 := (CompiledRows.P5Check 33563408).trans (by decide +kernel)

private def poly531 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x32000000000000003110000000000000b1010000000000003100010000000000710000100000000031000001000000003011000000000000301000100000000070020000000000003001010000000000b001001000000000300100010000000030000110000000003000002000000000300000110)

private theorem key33563408_slice2 : cauchyMapAt8 33563408 l5Blocks negL5Map = poly531 := (CompiledRows.l5Check 33563408).trans (by decide +kernel)

private theorem key33563408_slice3 : cauchyMapAt8 33563408 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563408).trans (by decide +kernel)

private def poly532 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x82000000000000008110000000000000610100000000000121001000000000008100010000000001010000100000000041000001000000012100000010000000201100000000000060101000000000008010001000000000101000010000000060100000100000010001100000000000400101000000000060010010000000003001000100000001800100001000000060001100000000012000101000000000600010010000000080000110000000006000010010000000800000200000000040000011000000012000001010000000400000011)

private theorem key33563408_sum : mergeRows8 32 [poly529, poly530, poly531, poly3] = poly532 := by decide +kernel

private theorem key33563408_sign : coefficientCheck8 poly532 = true := by decide +kernel

private theorem key33563408 : checkKey 33563408 = true :=
  checkSlices key33563408_slice0 key33563408_slice1 key33563408_slice2 key33563408_slice3 key33563408_sum key33563408_sign

private theorem batch163 : Checked [33563409] := checkedRun (by decide +kernel)

private def poly533 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x6200000000000000a10100000000000061001000000000010100001000000000610000001000000020020000000000004001100000000000a001001000000000600100001000000060001010000000006000002000000000600000101)

private theorem key33563648_slice0 : cauchyMapAt8 33563648 c4Blocks d2c3Map = poly533 := (CompiledRows.c4Check 33563648).trans (by decide +kernel)

private def poly534 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31010000000000003100001000000000300100100)

private theorem key33563648_slice1 : cauchyMapAt8 33563648 P5Blocks negD2c2Map = poly534 := (CompiledRows.P5Check 33563648).trans (by decide +kernel)

private def poly535 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x12000000000000003101000000000000310000100000000010020000000000003001001000000000100000200)

private theorem key33563648_slice2 : cauchyMapAt8 33563648 l5Blocks negL5Map = poly535 := (CompiledRows.l5Check 33563648).trans (by decide +kernel)

private theorem key33563648_slice3 : cauchyMapAt8 33563648 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33563648).trans (by decide +kernel)

private def poly536 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x4200000000000000210100000000000061001000000000008100001000000000610000001000000040011000000000002001001000000000600100001000000060001010000000004000002000000000600000101)

private theorem key33563648_sum : mergeRows8 32 [poly533, poly534, poly535, poly3] = poly536 := by decide +kernel

private theorem key33563648_sign : coefficientCheck8 poly536 = true := by decide +kernel

private theorem key33563648 : checkKey 33563648 = true :=
  checkSlices key33563648_slice0 key33563648_slice1 key33563648_slice2 key33563648_slice3 key33563648_sum key33563648_sign

private theorem batch165 : Checked [33563649] := checkedRun (by decide +kernel)

private def poly537 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180201020000000018020101010000000c0200030000000024020002010000000c02000102000000020131000000000020012101000000000c012100010000001a012002000000002a012001010000000c01200002000000300111020000000036011101010000001801100300000000480110020100000024011001020000000801010300000000180101020100000002010004000000000c010003010000000c0100020200000002003101000000000c002102000000000c00210101000000060020030000000012002002010000000c002001020000000600110300000000120011020100000002001004000000000c001003010000000c00100202) ++ wordPoly (nat_lit 17) (nat_lit 0x20410000000000002040001000000000603200000000000060311000000000018031001000000000c0310000100000008030101000000000c030002000000000c030001010000000c022100000000001a02200100000000120220000100000030021101000000001202110001000000320210020000000048021001010000000c02100002))

private theorem key33566720_slice0 : cauchyMapAt8 33566720 c4Blocks d2c3Map = poly537 := (CompiledRows.c4Check 33566720).trans (by decide +kernel)

private def poly538 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x70310010000000005022001000000000b02110100000000110210020000000017021001010000000701210100000000050120020000000005012001010000000b011102000000001101110101000000070110030000000017011002010000000b01100102)

private theorem key33566720_slice1 : cauchyMapAt8 33566720 P5Blocks negD2c2Map = poly538 := (CompiledRows.P5Check 33566720).trans (by decide +kernel)

private def poly539 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x3032000000000000703100100000000030300020000000003022100000000000f022001000000000b022000010000000b0211010000000013021002000000001702100101000000070201020000000003020003000000000b0200020100000007012101000000000f0120020000000017012001010000000b0111020000000007011003000000001701100201000000030021020000000003002003000000000b00200201)

private theorem key33566720_slice2 : cauchyMapAt8 33566720 l5Blocks negL5Map = poly539 := (CompiledRows.l5Check 33566720).trans (by decide +kernel)

private theorem key33566720_slice3 : cauchyMapAt8 33566720 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566720).trans (by decide +kernel)

private def poly540 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10020102000000001802010101000000080200030000000018020002010000000c02000102000000020131000000000010012101000000000c0121000100000004012002000000000c012001010000000c01200002000000180111020000000024011101010000000801100300000000180110020100000018011001020000000801010300000000180101020100000002010004000000000c010003010000000c01000202000000020031010000000008002102000000000c00210101000000020020030000000006002002010000000c002001020000000600110300000000120011020100000002001004000000000c001003010000000c00100202) ++ wordPoly (nat_lit 17) (nat_lit 0x20410000000000002040001000000000203200000000000060311000000000008031001000000000c03100001000000080301010000000008030002000000000c03000101000000080221000000000004022001000000000602200001000000180211010000000012021100010000000c0210020000000018021001010000000c02100002))

private theorem key33566720_sum : mergeRows8 32 [poly537, poly538, poly539, poly3] = poly540 := by decide +kernel

private theorem key33566720_sign : coefficientCheck8 poly540 = true := by decide +kernel

private theorem key33566720 : checkKey 33566720 = true :=
  checkSlices key33566720_slice0 key33566720_slice1 key33566720_slice2 key33566720_slice3 key33566720_sum key33566720_sign

private def poly541 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6020000110000000c012100000000002a0120010000000006012000100000001801200001000000360111010000000012011100100000004801100200000000280110011000000048011001010000001201100011000000180101020000000018010101100000000c010003000000001801000210000000180100020100000012010001110000000c0021010000000004002100100000001200200200000000060020011000000018002001010000000600200011000000120011020000000012001101100000000c00100300000000100010021000000018001002010000001200100111000000080001021000000004000003100000000600000211) ++ wordPoly (nat_lit 13) (nat_lit 0xc031000000000000c0300010000000004030000100000001202200000000000120211000000000048021001000000001002100010000000180210000100000018020101000000000802010010000000240200020000000018020001100000001802000101))

private theorem key33566721_slice0 : cauchyMapAt8 33566721 c4Blocks d2c3Map = poly541 := (CompiledRows.c4Check 33566721).trans (by decide +kernel)

private def poly542 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x170210010000000007021000100000000702000110000000050120010000000001012000100000001101110100000000050111001000000017011002000000001301100110000000170110010100000005011000110000000701010110000000070100021000000005010001110000000100200110000000050011011000000007001002100000000500100111)

private theorem key33566721_slice1 : cauchyMapAt8 33566721 P5Blocks negD2c2Map = poly542 := (CompiledRows.P5Check 33566721).trans (by decide +kernel)

private def poly543 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xb02200000000000170210010000000007021000100000000b020002000000000702000110000000170120010000000007012000100000001701100200000000170110011000000007010002100000000b0020020000000007002001100000000700100210)

private theorem key33566721_slice2 : cauchyMapAt8 33566721 l5Blocks negL5Map = poly543 := (CompiledRows.l5Check 33566721).trans (by decide +kernel)

private theorem key33566721_slice3 : cauchyMapAt8 33566721 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566721).trans (by decide +kernel)

private def poly544 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180200010100000006020000110000000c012100000000000c012001000000000301200010000000180120000100000024011101000000000c011100100000001801100200000000030110011000000030011001010000000c01100011000000180101020000000010010101100000000c01000300000000080100021000000018010002010000000c010001110000000c002101000000000400210010000000060020020000000003002001100000001800200101000000060020001100000012001102000000000c001101100000000c0010030000000018001002010000000c00100111000000080001021000000004000003100000000600000211) ++ wordPoly (nat_lit 11) (nat_lit 0xc031000000000000c03000100000000040300001000000006022000000000001202110000000000180210010000000018021000010000001802010100000000080201001000000018020002000000000802000110))

private theorem key33566721_sum : mergeRows8 32 [poly541, poly542, poly543, poly3] = poly544 := by decide +kernel

private theorem key33566721_sign : coefficientCheck8 poly544 = true := by decide +kernel

private theorem key33566721 : checkKey 33566721 = true :=
  checkSlices key33566721_slice0 key33566721_slice1 key33566721_slice2 key33566721_slice3 key33566721_sum key33566721_sign

private def poly545 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc021000000000000c0200010000000006020000100000000c01200000000000240110010000000012011000100000000c01000200000000120100011000000002010000200000000c0020010000000006002000100000000c001002000000001200100110000000020010002000000006000002100000000200000120)

private theorem key33566722_slice0 : cauchyMapAt8 33566722 c4Blocks d2c3Map = poly545 := (CompiledRows.c4Check 33566722).trans (by decide +kernel)

private def poly546 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb01100100000000050110001000000005010001100000000500100110)

private theorem key33566722_slice1 : cauchyMapAt8 33566722 P5Blocks negD2c2Map = poly546 := (CompiledRows.P5Check 33566722).trans (by decide +kernel)

private theorem key33566722_slice2 : cauchyMapAt8 33566722 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33566722).trans (by decide +kernel)

private theorem key33566722_slice3 : cauchyMapAt8 33566722 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566722).trans (by decide +kernel)

private def poly547 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc021000000000000c0200010000000006020000100000000c0120000000000018011001000000000c011000100000000c010002000000000c0100011000000002010000200000000c0020010000000006002000100000000c001002000000000c00100110000000020010002000000006000002100000000200000120)

private theorem key33566722_sum : mergeRows8 32 [poly545, poly546, poly3, poly3] = poly547 := by decide +kernel

private theorem key33566722_sign : coefficientCheck8 poly547 = true := by decide +kernel

private theorem key33566722 : checkKey 33566722 = true :=
  checkSlices key33566722_slice0 key33566722_slice1 key33566722_slice2 key33566722_slice3 key33566722_sum key33566722_sign

private def poly548 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4002100100000000c0021000100000002002011000000001200200200000000020020011000000024002001010000000c00200002000000180011110000000012001110010000001200110200000000120011011000000024001101010000000c001100110000000c001012000000001e001011010000000c00101002000000080010030000000008001002100000002400100201000000100010011100000018001001020000000600100012000000080001120000000018000111010000000800010210000000100001011100000002000013000000000c000012010000000c00001102000000020000031000000008000002110000000600000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x340120010000000004012000100000002a012000010000001e011110000000006001110100000000120111001000000036011100010000002e011011000000002a0110100100000048011002000000001c0110011000000090011001010000001401100011000000240110000200000028010111000000001801011001000000180101020000000018010101100000003001010101000000100101001100000018010012000000003c010011010000000c01001002000000080100030000000010010002100000002401000201000000200100011100000018010001020000000601000012000000020031000000000004002110000000001800210100) ++ wordPoly (nat_lit 26) (nat_lit 0x204000000000000180310000000000008030100000000000803001000000000180300010000000004030000100000000c030000010000001a0220000000000030021100000000001a0210100000000064021001000000000e0210001000000048021000010000001002011000000000300201010000000008020100100000001802010001000000260200110000000018020010010000002402000200000000140200011000000048020001010000000c020000110000000c0200000200000020012100000000000401201000)))

private theorem key33566736_slice0 : cauchyMapAt8 33566736 c4Blocks d2c3Map = poly548 := (CompiledRows.c4Check 33566736).trans (by decide +kernel)

private def poly549 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb01200100000000050120001000000005012000010000000b0111100000000017011101000000001701110010000000110111000100000007011011000000000501101001000000170110020000000017011001100000002f0110010100000013011000110000000b011000020000000f0101110000000017010110010000000f010101100000000f01010011000000070100120000000017010011010000000b0100100200000007010002100000000f0100011100000005010000120000000700210010000000050020011000000003002000110000000b001101100000000b0011001100000007001002100000000f001001110000000500100012) ++ wordPoly (nat_lit 16) (nat_lit 0x7031000000000000703001000000000070300001000000005022000000000000b02110000000000050210100000000023021001000000000d0210001000000017021000010000000f020110000000000f020100100000001102001100000000170200100100000011020001100000000f020000110000000701210000))

private theorem key33566736_slice1 : cauchyMapAt8 33566736 P5Blocks negD2c2Map = poly549 := (CompiledRows.P5Check 33566736).trans (by decide +kernel)

private def poly550 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb020002000000000702000110000000170200010100000007012100000000001f01200100000000040120001000000017012000010000000b0111100000000017011101000000000b011100100000001b01101100000000170110100100000017011002000000000f011001100000002f011001010000000f011000110000000f010111000000000f010101100000000701001200000000170100110100000007010002100000000f0100011100000007002101000000000b00200200000000040020011000000017002001010000000b001111000000000b001101100000000700101200000000170010110100000007001002100000000f00100111) ++ wordPoly (nat_lit 10) (nat_lit 0x70310000000000007030001000000000f022000000000000b021100000000000f021010000000002702100100000000070210001000000017021000010000000f020101000000000f02001100))

private theorem key33566736_slice2 : cauchyMapAt8 33566736 l5Blocks negL5Map = poly550 := (CompiledRows.l5Check 33566736).trans (by decide +kernel)

private theorem key33566736_slice3 : cauchyMapAt8 33566736 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566736).trans (by decide +kernel)

private def poly551 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400211000000000100021010000000003002100100000000c00210001000000020020110000000006002002000000000c0020010100000003002000110000000c002000020000000c001111000000001200111001000000120011020000000005001101100000002400110101000000040010120000000006001011010000000c001010020000000800100300000000070010021000000024001002010000000f001001110000001800100102000000080001120000000018000111010000000800010210000000100001011100000002000013000000000c000012010000000c00001102000000020000031000000008000002110000000600000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x40200110000000018020002000000000502000110000000300200010100000003020000110000000c0200000200000010012100000000000401201000000000080120010000000002012000100000000c0120000100000006011110000000003001110100000000110111001000000024011100010000000a011011000000000c0110100100000018011002000000000b0110011000000030011001010000000f011000110000001801100002000000080101110000000018010102000000000701010110000000300101010100000008010012000000000c010011010000000801000300000000240100020100000018010001020000000200310000) ++ wordPoly (nat_lit 15) (nat_lit 0x20400000000000008031000000000000803010000000000100300010000000003030000100000000c03000001000000040220000000000018021100000000000402101000000000180210010000000007021000100000001802100001000000200201010000000007020100100000001802010001)))

private theorem key33566736_sum : mergeRows8 32 [poly548, poly549, poly550, poly3] = poly551 := by decide +kernel

private theorem key33566736_sign : coefficientCheck8 poly551 = true := by decide +kernel

private theorem key33566736 : checkKey 33566736 = true :=
  checkSlices key33566736_slice0 key33566736_slice1 key33566736_slice2 key33566736_slice3 key33566736_sum key33566736_sign

private def poly552 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2401000200000000500100011000000030010001010000000a010000200000001e010000110000000c00210000000000240020010000000006002000100000001800200001000000120011100000000024001101000000001e001100100000001e001011000000000600101010000000180010100100000024001002000000003000100110000000300010010100000002001000200000001e0010001100000018000111000000000800011010000000200001011000000008000100200000000c000012000000000c00001110000000180000110100000006000010110000001400000210000000080000012000000018000001110000000400000021) ++ wordPoly (nat_lit 19) (nat_lit 0xc030000000000004802100000000000180201000000000018020010000000004802000100000000240200001000000018020000010000002a0120000000000036011100000000002a0110100000000090011001000000003c0110001000000048011000010000001801011000000000300101010000000028010100100000003c0100110000000010010010100000001801001001))

private theorem key33566737_slice0 : cauchyMapAt8 33566737 c4Blocks d2c3Map = poly552 := (CompiledRows.c4Check 33566737).trans (by decide +kernel)

private def poly553 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x1702100000000000170200100000000017020000100000000501200000000000110111000000000005011010000000002f01100100000000270110001000000017011000010000001701011000000000170101001000000017010011000000000b0100101000000017010010010000001f01000110000000010100002000000011010000110000000500200010000000110011001000000001001010100000001f0010011000000001001000200000001100100011000000070001101000000007000011100000000500001011)

private theorem key33566737_slice1 : cauchyMapAt8 33566737 P5Blocks negD2c2Map = poly553 := (CompiledRows.P5Check 33566737).trans (by decide +kernel)

private def poly554 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x170210000000000017020001000000000702000010000000170120000000000017011010000000002f011001000000002701100010000000170100110000000007010010100000001f01000110000000070100002000000017002001000000000700200010000000170010110000000007001010100000001f00100110000000070010002000000007000011100000000700000120)

private theorem key33566737_slice2 : cauchyMapAt8 33566737 l5Blocks negL5Map = poly554 := (CompiledRows.l5Check 33566737).trans (by decide +kernel)

private theorem key33566737_slice3 : cauchyMapAt8 33566737 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566737).trans (by decide +kernel)

private def poly555 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300101010000000010010100100000000c0100110000000003010010100000002401000200000000100100011000000030010001010000000c010000110000000c002100000000000c0020010000000007002000100000001800200001000000120011100000000024001101000000000c0011001000000006001011000000000300101010000000180010100100000024001002000000000f00100110000000300010010100000007001000200000000c001000110000001800011100000000200001011000000008000100200000000c0000120000000003000011100000001800001101000000140000021000000018000001110000000400000021) ++ wordPoly (nat_lit 12) (nat_lit 0xc03000000000000180210000000000018020100000000003002000100000000040200001000000018020000010000000c0120000000000024011100000000000c01101000000000300110010000000013011000100000003001100001))

private theorem key33566737_sum : mergeRows8 32 [poly552, poly553, poly554, poly3] = poly555 := by decide +kernel

private theorem key33566737_sign : coefficientCheck8 poly555 = true := by decide +kernel

private theorem key33566737 : checkKey 33566737 = true :=
  checkSlices key33566737_slice0 key33566737_slice1 key33566737_slice2 key33566737_slice3 key33566737_sum key33566737_sign

private def poly556 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xc0200000000000024011000000000000c01001000000000180100010000000018010000100000000c002000000000000c00101000000000180010010000000018001000100000000c00001100000000060000101000000012000001100000000600000020)

private theorem key33566738_slice0 : cauchyMapAt8 33566738 c4Blocks d2c3Map = poly556 := (CompiledRows.c4Check 33566738).trans (by decide +kernel)

private theorem key33566738_slice1 : cauchyMapAt8 33566738 P5Blocks negD2c2Map = poly295 := (CompiledRows.P5Check 33566738).trans (by decide +kernel)

private theorem key33566738_slice2 : cauchyMapAt8 33566738 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33566738).trans (by decide +kernel)

private theorem key33566738_slice3 : cauchyMapAt8 33566738 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566738).trans (by decide +kernel)

private def poly557 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc02000000000000180110000000000018010001000000000c010000100000000c002000000000000c0010100000000018001001000000000c001000100000000c0000110000000012000001100000000600000020)

private theorem key33566738_sum : mergeRows8 32 [poly556, poly295, poly3, poly3] = poly557 := by decide +kernel

private theorem key33566738_sign : coefficientCheck8 poly557 = true := by decide +kernel

private theorem key33566738 : checkKey 33566738 = true :=
  checkSlices key33566738_slice0 key33566738_slice1 key33566738_slice2 key33566738_slice3 key33566738_sum key33566738_sign

private def poly558 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18001110000000001200110100000000120011001000000012001100010000000200102000000000180010110000000004001010100000001e001010010000000c0010020000000010001001100000002400100101000000020010002000000010001000110000000c0010000200000008000120000000001000011100000000080001101000000018000110010000001000010110000000100001001100000006000021000000000c000020010000000600001200000000080000111000000018000011010000000c000010110000000c0000100200000006000002100000000200000120000000100000011100000002000000210000000600000012) ++ wordPoly (nat_lit 32) (nat_lit 0xc030000000000003202100000000000180201000000000026020010000000002402000100000000140200001000000024020000010000001a0120000000000030011100000000002e0110100000000048011001000000001c01100010000000480110000100000028010110000000001801010100000000180101001000000018010100010000000e0100200000000030010011000000000e010010100000003c010010010000000c0100020000000020010001100000002401000101000000020100002000000020010000110000000c010000020000000c002100000000000200201000000000120020010000000002002000100000001200200001))

private theorem key33566752_slice0 : cauchyMapAt8 33566752 c4Blocks d2c3Map = poly558 := (CompiledRows.c4Check 33566752).trans (by decide +kernel)

private def poly559 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x11021000000000001102001000000000110200001000000005012000000000000b0111000000000007011010000000001701100100000000170110001000000017011000010000000f010110000000000f0101001000000001010020000000000f01001100000000010100101000000017010010010000000f010001100000000f0100001100000005002000100000000b0011001000000001001010100000000f001001100000000f00100011)

private theorem key33566752_slice1 : cauchyMapAt8 33566752 P5Blocks negD2c2Map = poly559 := (CompiledRows.P5Check 33566752).trans (by decide +kernel)

private def poly560 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf0110001000000017011000010000000f010110000000000f010100100000000b010020000000000f010011000000000f0100101000000017010010010000000f0100011000000003010000200000000f0100001100000003002100000000000b0020010000000004002000100000000b002000010000000b001110000000000b001100100000000f00101100000000040010101000000017001010010000000f0010011000000004001000200000000f0010001100000007000120000000000f00011010000000070001002000000003000021000000000b0000200100000007000011100000000f0000101100000003000001200000000300000021) ++ wordPoly (nat_lit 11) (nat_lit 0x303000000000000130210000000000007020100000000000f020010000000000b0200010000000007020000100000000b020000010000000f012000000000000b011100000000001b011010000000001701100100))

private theorem key33566752_slice2 : cauchyMapAt8 33566752 l5Blocks negL5Map = poly560 := (CompiledRows.l5Check 33566752).trans (by decide +kernel)

private theorem key33566752_slice3 : cauchyMapAt8 33566752 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566752).trans (by decide +kernel)

private def poly561 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60020010000000006002000010000000c0011100000000012001101000000000500110010000000120011000100000002001020000000000800101100000000060010101000000006001010010000000c001002000000000f00100110000000240010010100000006001000200000000f001000110000000c0010000200000010000111000000000700011010000000180001100100000010000101100000000700010020000000100001001100000002000021000000000600001200000000180000110100000003000010110000000c0000100200000006000002100000000100000120000000100000011100000001000000210000000600000012) ++ wordPoly (nat_lit 26) (nat_lit 0x8030000000000000c0210000000000010020100000000000402001000000000180200010000000005020000100000001802000001000000040120000000000018011100000000000a0110100000000018011001000000000b0110001000000018011000010000000801011000000000180101010000000007010100100000001801010001000000100100110000000003010010100000000c010010010000000c01000200000000240100010100000001010000200000000c0100000200000008002100000000000200201000))

private theorem key33566752_sum : mergeRows8 32 [poly558, poly559, poly560, poly3] = poly561 := by decide +kernel

private theorem key33566752_sign : coefficientCheck8 poly561 = true := by decide +kernel

private theorem key33566752 : checkKey 33566752 = true :=
  checkSlices key33566752_slice0 key33566752_slice1 key33566752_slice2 key33566752_slice3 key33566752_sum key33566752_sign

private def poly562 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x2402000000000000480110000000000018010100000000003c01001000000000240100010000000038010000100000001801000001000000120020000000000012001100000000001e00101000000000240010010000000020001000100000001800100001000000180001100000000018000100100000000c000020000000001800001100000000180000101000000018000010010000001c000001100000000a000000200000001200000011)

private theorem key33566753_slice0 : cauchyMapAt8 33566753 c4Blocks d2c3Map = poly562 := (CompiledRows.c4Check 33566753).trans (by decide +kernel)

private theorem key33566753_slice1 : cauchyMapAt8 33566753 P5Blocks negD2c2Map = poly453 := (CompiledRows.P5Check 33566753).trans (by decide +kernel)

private theorem key33566753_slice2 : cauchyMapAt8 33566753 l5Blocks negL5Map = poly446 := (CompiledRows.l5Check 33566753).trans (by decide +kernel)

private theorem key33566753_slice3 : cauchyMapAt8 33566753 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566753).trans (by decide +kernel)

private def poly563 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x1802000000000000180110000000000018010100000000000c0100100000000024010001000000000801000010000000180100000100000006002000000000001200110000000000060010100000000024001001000000000f001000100000001800100001000000180001100000000018000100100000001800001100000000070000101000000018000010010000001c0000011000000001000000200000001200000011)

private theorem key33566753_sum : mergeRows8 32 [poly562, poly453, poly446, poly3] = poly563 := by decide +kernel

private theorem key33566753_sign : coefficientCheck8 poly563 = true := by decide +kernel

private theorem key33566753 : checkKey 33566753 = true :=
  checkSlices key33566753_slice0 key33566753_slice1 key33566753_slice2 key33566753_slice3 key33566753_sum key33566753_sign

private theorem batch174 : Checked [33566754] := checkedRun (by decide +kernel)

private def poly564 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xc02000000000000180110000000000008010100000000001801001000000000080100010000000010010000100000000c01000001000000060020000000000006001100000000000c00101000000000080010010000000008001000100000000c00100001000000080001100000000008000100100000000600002000000000060000110000000008000010100000000c00001001000000060000011000000002000000200000000800000011)

private theorem key33566768_slice0 : cauchyMapAt8 33566768 c4Blocks d2c3Map = poly564 := (CompiledRows.c4Check 33566768).trans (by decide +kernel)

private def poly565 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x701100000000000070100100000000007010000100000000700100010)

private theorem key33566768_slice1 : cauchyMapAt8 33566768 P5Blocks negD2c2Map = poly565 := (CompiledRows.P5Check 33566768).trans (by decide +kernel)

private def poly566 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x302000000000000070110000000000007010010000000000701000010000000030020000000000007001010000000000700100010000000030000200000000007000010100000000300000020)

private theorem key33566768_slice2 : cauchyMapAt8 33566768 l5Blocks negL5Map = poly566 := (CompiledRows.l5Check 33566768).trans (by decide +kernel)

private theorem key33566768_slice3 : cauchyMapAt8 33566768 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566768).trans (by decide +kernel)

private def poly567 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x80200000000000008011000000000000801010000000000080100100000000008010001000000000c01000001000000020020000000000006001100000000000400101000000000080010010000000007001000100000000c0010000100000008000110000000000800010010000000020000200000000006000011000000000c00001001000000060000011000000001000000200000000800000011)

private theorem key33566768_sum : mergeRows8 32 [poly564, poly565, poly566, poly3] = poly567 := by decide +kernel

private theorem key33566768_sign : coefficientCheck8 poly567 = true := by decide +kernel

private theorem key33566768 : checkKey 33566768 = true :=
  checkSlices key33566768_slice0 key33566768_slice1 key33566768_slice2 key33566768_slice3 key33566768_sum key33566768_sign

private theorem batch176 : Checked [33566769, 33566784] := checkedRun (by decide +kernel)

private def poly568 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1802010100000000240200020000000024020001010000001801210000000000340120010000000024012000010000006001110100000000240111000100000064011002000000009001100101000000180110000200000030010102000000003001010101000000180100030000000048010002010000001801000102000000020031000000000020002101000000000c002100010000001a002002000000002a002001010000000c00200002000000300011020000000036001101010000001800100300000000480010020100000024001001020000000800010300000000180001020100000002000004000000000c000003010000000c00000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x1012100000000000081201000000000018120001000000000c1200000100000008112000000000001e111100000000003a1110010000000024111000010000002811010100000000181101000100000026110002000000003c110001010000000c1100000200000008102100000000000a102001000000000610200001000000241011010000000012101100010000001e1010020000000030101001010000000c1010000200000010100102000000001810010101000000081000030000000018100002010000000c10000102000000080310000000000008030001000000001202200000000000120211000000000048021001000000002402100001) ++ wordPoly (nat_lit 1) (nat_lit 0x213000000)))

private theorem key33566976_slice0 : cauchyMapAt8 33566976 c4Blocks d2c3Map = poly568 := (CompiledRows.c4Check 33566976).trans (by decide +kernel)

private def poly569 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb11110000000000211110010000000017111000010000000f11010100000000111100020000000017110001010000000710210000000000071020010000000005102000010000001d101101000000001110110001000000151010020000000023101001010000000b101000020000000f100102000000001710010101000000071000030000000017100002010000000b1000010200000017021001000000000b01200100000000170111010000000023011002000000002f011001010000000700210100000000050020020000000005002001010000000b001102000000001100110101000000070010030000000017001002010000000b00100102) ++ wordPoly (nat_lit 3) (nat_lit 0x71210000000000007120001000000000511200000))

private theorem key33566976_slice1 : cauchyMapAt8 33566976 P5Blocks negD2c2Map = poly569 := (CompiledRows.P5Check 33566976).trans (by decide +kernel)

private def poly570 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x712100000000000071200010000000003112000000000000b111100000000001f1110010000000017111000010000000f110101000000000f11000200000000171100010100000003102001000000000b101101000000000f1010020000000017101001010000000b0220000000000017021001000000000b0200020000000007012100000000001f012001000000001701200001000000170111010000000027011002000000002f011001010000000f010102000000000701000300000000170100020100000007002101000000000f0020020000000017002001010000000b0011020000000007001003000000001700100201)

private theorem key33566976_slice2 : cauchyMapAt8 33566976 l5Blocks negL5Map = poly570 := (CompiledRows.l5Check 33566976).trans (by decide +kernel)

private theorem key33566976_slice3 : cauchyMapAt8 33566976 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566976).trans (by decide +kernel)

private def poly571 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180201010000000018020002000000002402000101000000100121000000000008012001000000000c012000010000003001110100000000240111000100000018011002000000003001100101000000180110000200000020010102000000003001010101000000100100030000000030010002010000001801000102000000020031000000000010002101000000000c0021000100000004002002000000000c002001010000000c00200002000000180011020000000024001101010000000800100300000000180010020100000018001001020000000800010300000000180001020100000002000004000000000c000003010000000c00000202) ++ wordPoly (nat_lit 23) (nat_lit 0x213000000000000081201000000000008120001000000000c120000010000000111200000000000061111000000000007111001000000000b111000010000000811010100000000181101000100000004110002000000000c110001010000000c110000020000000110200100000000051011010000000007101002000000000b10100101000000080310000000000008030001000000000602200000000000120211000000000018021001000000002402100001))

private theorem key33566976_sum : mergeRows8 32 [poly568, poly569, poly570, poly3] = poly571 := by decide +kernel

private theorem key33566976_sign : coefficientCheck8 poly571 = true := by decide +kernel

private theorem key33566976 : checkKey 33566976 = true :=
  checkSlices key33566976_slice0 key33566976_slice1 key33566976_slice2 key33566976_slice3 key33566976_sum key33566976_sign

private def poly572 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18100001010000000610000011000000240210000000000024020001000000000c0200001000000024012000000000002401110000000000900110010000000020011000100000003001100001000000300101010000000010010100100000004801000200000000300100011000000030010001010000000c010000110000000c002100000000002a0020010000000006002000100000001800200001000000360011010000000012001100100000004800100200000000280010011000000048001001010000001200100011000000180001020000000018000101100000000c00000300000000180000021000000018000002010000001200000111) ++ wordPoly (nat_lit 15) (nat_lit 0xc12000000000000241110000000000018110100000000003c110001000000000a110000100000001811000001000000061020000000000012101100000000003010100100000000061010001000000018101000010000001810010100000000081001001000000018100002000000000e10000110))

private theorem key33566977_slice0 : cauchyMapAt8 33566977 c4Blocks d2c3Map = poly572 := (CompiledRows.c4Check 33566977).trans (by decide +kernel)

private def poly573 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x171110000000000017110001000000000510200000000000111011000000000023101001000000000110100010000000171010000100000017100101000000001710000200000000011000011000000017100001010000002f011001000000000f011000100000000f0100011000000005002001000000000100200010000000110011010000000005001100100000001700100200000000130010011000000017001001010000000500100011000000070001011000000007000002100000000500000111)

private theorem key33566977_slice1 : cauchyMapAt8 33566977 P5Blocks negD2c2Map = poly573 := (CompiledRows.P5Check 33566977).trans (by decide +kernel)

private def poly574 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x17111000000000001711000100000000071100001000000017101001000000000710100010000000071000011000000017012000000000002f011001000000000f0110001000000017010002000000000f0100011000000017002001000000000700200010000000170010020000000017001001100000000700000210)

private theorem key33566977_slice2 : cauchyMapAt8 33566977 l5Blocks negL5Map = poly574 := (CompiledRows.l5Check 33566977).trans (by decide +kernel)

private theorem key33566977_slice3 : cauchyMapAt8 33566977 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566977).trans (by decide +kernel)

private def poly575 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x81001001000000004100001100000000610000011000000240210000000000024020001000000000c020000100000000c01200000000000240111000000000030011001000000003001100001000000300101010000000010010100100000003001000200000000100100011000000030010001010000000c010000110000000c002100000000000c002001000000000300200010000000180020000100000024001101000000000c001100100000001800100200000000030010011000000030001001010000000c00100011000000180001020000000010000101100000000c00000300000000080000021000000018000002010000000c00000111) ++ wordPoly (nat_lit 8) (nat_lit 0xc120000000000000b1110000000000018110100000000000c11000100000000021100001000000018110000010000000b101001000000000310100010))

private theorem key33566977_sum : mergeRows8 32 [poly572, poly573, poly574, poly3] = poly575 := by decide +kernel

private theorem key33566977_sign : coefficientCheck8 poly575 = true := by decide +kernel

private theorem key33566977 : checkKey 33566977 = true :=
  checkSlices key33566977_slice0 key33566977_slice1 key33566977_slice2 key33566977_slice3 key33566977_sum key33566977_sign

private def poly576 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xc110000000000000c101000000000000c100001000000000610000010000000180110000000000018010001000000000c010000100000000c00200000000000240010010000000012001000100000000c0000020000000012000001100000000200000020)

private theorem key33566978_slice0 : cauchyMapAt8 33566978 c4Blocks d2c3Map = poly576 := (CompiledRows.c4Check 33566978).trans (by decide +kernel)

private theorem key33566978_slice1 : cauchyMapAt8 33566978 P5Blocks negD2c2Map = poly393 := (CompiledRows.P5Check 33566978).trans (by decide +kernel)

private theorem key33566978_slice2 : cauchyMapAt8 33566978 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 33566978).trans (by decide +kernel)

private theorem key33566978_slice3 : cauchyMapAt8 33566978 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566978).trans (by decide +kernel)

private def poly577 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc110000000000000610000010000000180110000000000018010001000000000c010000100000000c0020000000000018001001000000000c001000100000000c000002000000000c000001100000000200000020)

private theorem key33566978_sum : mergeRows8 32 [poly576, poly393, poly3, poly3] = poly577 := by decide +kernel

private theorem key33566978_sign : coefficientCheck8 poly577 = true := by decide +kernel

private theorem key33566978 : checkKey 33566978 = true :=
  checkSlices key33566978_slice0 key33566978_slice1 key33566978_slice2 key33566978_slice3 key33566978_sum key33566978_sign

private def poly578 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc01000002000000180021000000000002002010000000002c0020010000000002002000100000002400200001000000180011100000000042001101000000001200110010000000240011000100000020001011000000001e00101001000000380010020000000016001001100000006c0010010100000010001000110000001800100002000000200001110000000018000110010000001000010200000000180001011000000018000101010000001000010011000000120000120000000030000011010000000c0000100200000006000003000000000e0000021000000018000002010000001c000001110000000c000001020000000600000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x81001001000000018100100010000001410001100000000181000100100000012100002000000000c1000011000000024100001010000000c100000110000000c10000002000000060300000000000038021000000000001002010000000000120200100000000036020001000000000a0200001000000018020000010000002c01200000000000420111000000000026011010000000009c0110010000000016011000100000006c011000010000001801011000000000400101010000000010010100100000001801010001000000380100110000000024010010010000003601000200000000220100011000000060010001010000001401000011) ++ wordPoly (nat_lit 15) (nat_lit 0x12120000000000002c111000000000002011010000000000141100100000000038110001000000000a11000010000000301100000100000008102000000000001e1011000000000008101010000000002e101001000000000610100010000000241010000100000010100110000000001810010100)))

private theorem key33566992_slice0 : cauchyMapAt8 33566992 c4Blocks d2c3Map = poly578 := (CompiledRows.c4Check 33566992).trans (by decide +kernel)

private def poly579 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1101010000000001d10100100000000011010001000000017101000010000000f1001010000000001100011000000000f1000020000000017100001010000000f021000000000000f020010000000000f0200001000000005012000000000000b0111000000000005011010000000003301100100000000150110001000000017011000010000000f010110000000000f010100100000001101001100000000170100100100000011010001100000000f01000011000000050020010000000005002000100000000b001101000000000b0011001000000001001011000000000f00100200000000110010011000000017001001010000000f00100011) ++ wordPoly (nat_lit 6) (nat_lit 0x131110000000000001110010000000001111000100000000011100001000000005102000000000000b10110000))

private theorem key33566992_slice1 : cauchyMapAt8 33566992 P5Blocks negD2c2Map = poly579 := (CompiledRows.P5Check 33566992).trans (by decide +kernel)

private def poly580 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf021000000000000f020001000000001b012000000000000b01110000000000170110100000000037011001000000000f0110001000000017011000010000000f0101010000000017010011000000000f010002000000000f01000110000000170100010100000007002100000000001b00200100000000040020001000000017002000010000000b001110000000000b001101000000000b00110010000000130010110000000017001010010000000f001002000000000f0010011000000017001001010000000f001000110000000f000111000000000f000101100000000700001200000000170000110100000007000002100000000f00000111) ++ wordPoly (nat_lit 18) (nat_lit 0x71200000000000017111000000000000f110100000000000f1100100000000017110001000000000711000010000000171100000100000003102000000000000b101100000000000310101000000000171010010000000017101000010000000f100110000000000f100100100000000f1000110000000017100010010000000f100001100000000f10000011))

private theorem key33566992_slice2 : cauchyMapAt8 33566992 l5Blocks negL5Map = poly580 := (CompiledRows.l5Check 33566992).trans (by decide +kernel)

private theorem key33566992_slice3 : cauchyMapAt8 33566992 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566992).trans (by decide +kernel)

private def poly581 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4010000110000000c01000002000000100021000000000002002010000000000a002001000000000c002000010000000c001110000000002a00110100000000050011001000000024001100010000000a00101100000000060010100100000018001002000000000b001001100000003c001001010000000f0010001100000018001000020000001000011100000000180001100100000010000102000000000800010110000000180001010100000010000100110000000a0000120000000018000011010000000c000010020000000600000300000000060000021000000018000002010000000c000001110000000c000001020000000600000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x71010010000000004101000100000000b101000010000000810010100000000071001001000000018100100010000000210001100000000021000020000000003100001100000000c1000010100000003100000110000000c1000000200000006030000000000001802100000000000100201000000000002020010000000002602000100000000050200001000000018020000010000000a012000000000002a01110000000000080110100000000030011001000000000f011000100000003c011000010000000801011000000000300101010000000018010100010000000e010011000000000c0100100100000026010002000000004801000101) ++ wordPoly (nat_lit 8) (nat_lit 0xa12000000000000101101000000000002110010000000000e110001000000001811000001000000011020000000000006101100000000000210101000)))

private theorem key33566992_sum : mergeRows8 32 [poly578, poly579, poly580, poly3] = poly581 := by decide +kernel

private theorem key33566992_sign : coefficientCheck8 poly581 = true := by decide +kernel

private theorem key33566992 : checkKey 33566992 = true :=
  checkSlices key33566992_slice0 key33566992_slice1 key33566992_slice2 key33566992_slice3 key33566992_sum key33566992_sign

private def poly582 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x301100000000000024101000000000001810010000000000181000100000000024100001000000001610000010000000181000000100000018020000000000006c0110000000000018010100000000002401001000000000600100010000000038010000100000001801000001000000240020000000000024001100000000001e001010000000006c001001000000003000100010000000300010000100000018000110000000001800010100000000200001001000000030000011000000000c00001010000000180000100100000018000002000000004000000110000000180000010100000008000000200000001800000011)

private theorem key33566993_slice0 : cauchyMapAt8 33566993 c4Blocks d2c3Map = poly582 := (CompiledRows.c4Check 33566993).trans (by decide +kernel)

private def poly583 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x1710100000000000171000010000000017011000000000001701001000000000170100001000000017001001000000001f0010001000000007000010100000000700000110)

private theorem key33566993_slice1 : cauchyMapAt8 33566993 P5Blocks negD2c2Map = poly583 := (CompiledRows.P5Check 33566993).trans (by decide +kernel)

private def poly584 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x17110000000000001710100000000000171000100000000017100000100000001701100000000000170100010000000007010000100000001700200000000000170010100000000017001001000000001f001000100000001700001100000000070000101000000017000001100000000700000020)

private theorem key33566993_slice2 : cauchyMapAt8 33566993 l5Blocks negL5Map = poly584 := (CompiledRows.l5Check 33566993).trans (by decide +kernel)

private theorem key33566993_slice3 : cauchyMapAt8 33566993 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33566993).trans (by decide +kernel)

private def poly585 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x18110000000000000b1010000000000018100100000000000c100001000000000110000010000000181000000100000018020000000000003c0110000000000018010100000000000c010010000000004801000100000000180100001000000018010000010000000c00200000000000240011000000000006001010000000003c001001000000000f0010001000000030001000010000001800011000000000180001010000000020000100100000001800001100000000030000101000000018000010010000001800000200000000200000011000000018000001010000001800000011)

private theorem key33566993_sum : mergeRows8 32 [poly582, poly583, poly584, poly3] = poly585 := by decide +kernel

private theorem key33566993_sign : coefficientCheck8 poly585 = true := by decide +kernel

private theorem key33566993 : checkKey 33566993 = true :=
  checkSlices key33566993_slice0 key33566993_slice1 key33566993_slice2 key33566993_slice3 key33566993_sum key33566993_sign

private theorem batch182 : Checked [33566994] := checkedRun (by decide +kernel)

private def poly586 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x1211000000000000101010000000000008100100000000000c100010000000000c1000010000000008100000100000000c1000000100000012020000000000003801100000000000100101000000000024010010000000002401000100000000180100001000000018010000010000001200200000000000120011000000000018001010000000002800100100000000100010001000000024001000010000001000011000000000080001010000000010000100100000000600002000000000180000110000000008000010100000001800001001000000060000020000000014000001100000000c0000010100000002000000200000001000000011)

private theorem key33567008_slice0 : cauchyMapAt8 33567008 c4Blocks d2c3Map = poly586 := (CompiledRows.c4Check 33567008).trans (by decide +kernel)

private def poly587 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x71010000000000007100001000000000f011000000000000f010010000000000f0100001000000007001001000000000f00100010)

private theorem key33567008_slice1 : cauchyMapAt8 33567008 P5Blocks negD2c2Map = poly587 := (CompiledRows.P5Check 33567008).trans (by decide +kernel)

private def poly588 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x71100000000000007101000000000000710001000000000071000001000000003020000000000000f011000000000000701001000000000070100010000000007010000100000000b002000000000000f0010100000000007001001000000000f0010001000000003000020000000000700001100000000070000101000000007000001100000000300000020)

private theorem key33567008_slice2 : cauchyMapAt8 33567008 l5Blocks negL5Map = poly588 := (CompiledRows.l5Check 33567008).trans (by decide +kernel)

private theorem key33567008_slice3 : cauchyMapAt8 33567008 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33567008).trans (by decide +kernel)

private def poly589 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0xa110000000000000810010000000000041000100000000004100001000000000c100000010000000e02000000000000180110000000000010010100000000000c010010000000001c01000100000000180100000100000006002000000000001200110000000000080010100000000018001001000000000f00100010000000240010000100000010000110000000000800010100000000100001001000000002000020000000001000001100000000180000100100000006000002000000000c000001100000000c0000010100000001000000200000001000000011)

private theorem key33567008_sum : mergeRows8 32 [poly586, poly587, poly588, poly3] = poly589 := by decide +kernel

private theorem key33567008_sign : coefficientCheck8 poly589 = true := by decide +kernel

private theorem key33567008 : checkKey 33567008 = true :=
  checkSlices key33567008_slice0 key33567008_slice1 key33567008_slice2 key33567008_slice3 key33567008_sum key33567008_sign

private theorem batch184 : Checked [33567009, 33567024] := checkedRun (by decide +kernel)

private def poly590 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x181100000100000008102000000000001e101100000000003a1010010000000024101000010000002810010100000000181001000100000026100002000000003c100001010000000c100000020000000c021000000000000c0200010000000012012000000000001201110000000000480110010000000024011000010000001801010100000000240100020000000024010001010000000c002100000000001a00200100000000120020000100000030001101000000001200110001000000320010020000000048001001010000000c00100002000000180001020000000018000101010000000c0000030000000024000002010000000c00000102) ++ wordPoly (nat_lit 9) (nat_lit 0x621000000000000062010000000000008200100000000000e200001000000000c200000010000000612000000000000201110000000000010110100000000003011000100))

private theorem key33567232_slice0 : cauchyMapAt8 33567232 c4Blocks d2c3Map = poly590 := (CompiledRows.c4Check 33567232).trans (by decide +kernel)

private def poly591 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x12010000000000001200001000000000f111000000000000f1100010000000005102000000000000b10110000000000211010010000000017101000010000000f1001010000000011100002000000001710000101000000170110010000000005002001000000000b0011010000000011001002000000001700100101)

private theorem key33567232_slice1 : cauchyMapAt8 33567232 P5Blocks negD2c2Map = poly591 := (CompiledRows.P5Check 33567232).trans (by decide +kernel)

private def poly592 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x321000000000000032010000000000007200100000000000b200001000000000b200000010000000f111000000000000f1100010000000003102000000000000b101100000000001f1010010000000017101000010000000f100101000000000f1000020000000017100001010000000b0120000000000017011001000000000b0100020000000003002100000000000f002001000000000b002000010000000b0011010000000013001002000000001700100101000000070001020000000003000003000000000b00000201)

private theorem key33567232_slice2 : cauchyMapAt8 33567232 l5Blocks negL5Map = poly592 := (CompiledRows.l5Check 33567232).trans (by decide +kernel)

private theorem key33567232_slice3 : cauchyMapAt8 33567232 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33567232).trans (by decide +kernel)

private def poly593 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18110000010000000110200000000000061011000000000007101001000000000b101000010000000810010100000000181001000100000004100002000000000c100001010000000c100000020000000c021000000000000c020001000000000601200000000000120111000000000018011001000000002401100001000000180101010000000018010002000000002401000101000000080021000000000004002001000000000600200001000000180011010000000012001100010000000c0010020000000018001001010000000c0010000200000010000102000000001800010101000000080000030000000018000002010000000c00000102) ++ wordPoly (nat_lit 4) (nat_lit 0x221000000000000061200000000000010110100000000001011000100))

private theorem key33567232_sum : mergeRows8 32 [poly590, poly591, poly592, poly3] = poly593 := by decide +kernel

private theorem key33567232_sign : coefficientCheck8 poly593 = true := by decide +kernel

private theorem key33567232 : checkKey 33567232 = true :=
  checkSlices key33567232_slice0 key33567232_slice1 key33567232_slice2 key33567232_slice3 key33567232_sum key33567232_sign

private def poly594 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xc200000000000001811000000000000241010000000000018100100000000003c100001000000000a100000100000001810000001000000240110000000000024010001000000000c0100001000000012002000000000001200110000000000480010010000000010001000100000001800100001000000180001010000000008000100100000002400000200000000180000011000000018000001010000000600000011)

private theorem key33567233_slice0 : cauchyMapAt8 33567233 c4Blocks d2c3Map = poly594 := (CompiledRows.c4Check 33567233).trans (by decide +kernel)

private theorem key33567233_slice1 : cauchyMapAt8 33567233 P5Blocks negD2c2Map = poly526 := (CompiledRows.P5Check 33567233).trans (by decide +kernel)

private theorem key33567233_slice2 : cauchyMapAt8 33567233 l5Blocks negL5Map = poly527 := (CompiledRows.l5Check 33567233).trans (by decide +kernel)

private theorem key33567233_slice3 : cauchyMapAt8 33567233 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33567233).trans (by decide +kernel)

private def poly595 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x18110000000000000b1010000000000018100100000000000c1000010000000002100000100000001810000001000000240110000000000024010001000000000c010000100000000600200000000000120011000000000018001001000000001800100001000000180001010000000008000100100000001800000200000000080000011000000018000001010000000600000011)

private theorem key33567233_sum : mergeRows8 32 [poly594, poly526, poly527, poly3] = poly595 := by decide +kernel

private theorem key33567233_sign : coefficientCheck8 poly595 = true := by decide +kernel

private theorem key33567233 : checkKey 33567233 = true :=
  checkSlices key33567233_slice0 key33567233_slice1 key33567233_slice2 key33567233_slice3 key33567233_sum key33567233_sign

private theorem batch187 : Checked [33567234] := checkedRun (by decide +kernel)

private def poly596 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x6200000000000001811000000000000201010000000000010100100000000000c100010000000002410000100000000081000001000000018100000010000000602000000000000280110000000000008010100000000000c01001000000000240100010000000008010000100000000c01000001000000120020000000000012001100000000000c0010100000000038001001000000000800100010000000240010000100000008000110000000001000010100000000080001001000000012000011000000000c0000100100000012000002000000000e0000011000000018000001010000000800000011)

private theorem key33567248_slice0 : cauchyMapAt8 33567248 c4Blocks d2c3Map = poly596 := (CompiledRows.c4Check 33567248).trans (by decide +kernel)

private def poly597 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xf101000000000000f100001000000000701100000000000070100100000000007010000100000000f001001000000000700100010)

private theorem key33567248_slice1 : cauchyMapAt8 33567248 P5Blocks negD2c2Map = poly597 := (CompiledRows.P5Check 33567248).trans (by decide +kernel)

private def poly598 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x32000000000000007110000000000000f10100000000000071000100000000007100001000000000710000010000000070110000000000007010001000000000b0020000000000007001010000000000f001001000000000700100010000000070000110000000003000002000000000700000110)

private theorem key33567248_slice2 : cauchyMapAt8 33567248 l5Blocks negL5Map = poly598 := (CompiledRows.l5Check 33567248).trans (by decide +kernel)

private theorem key33567248_slice3 : cauchyMapAt8 33567248 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 33567248).trans (by decide +kernel)

private def poly599 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x2200000000000001011000000000000101001000000000004100010000000000c10000100000000181000000100000006020000000000001801100000000000080101000000000004010010000000001c010001000000000c010000010000000600200000000000120011000000000004001010000000001800100100000000070010001000000024001000010000000800011000000000100001010000000008000100100000000a000011000000000c000010010000000e00000200000000060000011000000018000001010000000800000011)

private theorem key33567248_sum : mergeRows8 32 [poly596, poly597, poly598, poly3] = poly599 := by decide +kernel

private theorem key33567248_sign : coefficientCheck8 poly599 = true := by decide +kernel

private theorem key33567248 : checkKey 33567248 = true :=
  checkSlices key33567248_slice0 key33567248_slice1 key33567248_slice2 key33567248_slice3 key33567248_sum key33567248_sign

private theorem batch189 : Checked [33567249] := checkedRun (by decide +kernel)

private theorem certified : Checked shard21 :=
  (both
 (both
 (both
 (both
 (both
 (both
 (both
 batch0
 batch1)
 (both
 (single key20971521)
 (both
 batch3
 (single key20971536))))
 (both
 (both
 (single key20971537)
 (both
 batch6
 (single key20971552)))
 (both
 (single key20971553)
 (both
 batch9
 (single key20975616)))))
 (both
 (both
 (both
 (single key20975617)
 (both
 batch12
 (single key20975632)))
 (both
 (single key20975633)
 (both
 batch15
 (single key20975648))))
 (both
 (both
 (single key20975649)
 (both
 batch18
 (single key20979712)))
 (both
 (single key20979713)
 (both
 batch21
 (single key20979728))))))
 (both
 (both
 (both
 (both
 (single key20979729)
 (both
 batch24
 (single key20979744)))
 (both
 batch26
 (both
 (single key20983824)
 batch28)))
 (both
 (both
 (single key21037057)
 (both
 batch30
 (single key21037072)))
 (both
 (single key21037073)
 (both
 batch33
 (single key21041152)))))
 (both
 (both
 (both
 (single key21041153)
 (both
 batch36
 (single key21041168)))
 (both
 (single key21041169)
 (both
 batch39
 batch40)))
 (both
 (both
 (single key21045264)
 (both
 batch42
 batch43))
 (both
 batch44
 (both
 batch45
 (single key33554432)))))))
 (both
 (both
 (both
 (both
 (both
 (single key33554433)
 (both
 (single key33554434)
 (single key33554448)))
 (both
 (single key33554449)
 (both
 (single key33554450)
 (single key33554464))))
 (both
 (both
 (single key33554465)
 (both
 (single key33554466)
 (single key33554480)))
 (both
 (single key33554481)
 (both
 (single key33554482)
 (single key33554496)))))
 (both
 (both
 (both
 (single key33554497)
 (both
 (single key33554688)
 (single key33554689)))
 (both
 (single key33554690)
 (both
 (single key33554704)
 (single key33554705))))
 (both
 (both
 (single key33554706)
 (both
 (single key33554720)
 (single key33554721)))
 (both
 (single key33554722)
 (both
 (single key33554736)
 (single key33554737))))))
 (both
 (both
 (both
 (both
 (single key33554944)
 (both
 (single key33554945)
 (single key33554946)))
 (both
 (single key33554960)
 (both
 (single key33554961)
 (single key33554962))))
 (both
 (both
 (single key33554976)
 (both
 (single key33554977)
 (single key33555200)))
 (both
 (single key33555201)
 (both
 (single key33555202)
 (single key33555216)))))
 (both
 (both
 (both
 (single key33555217)
 (both
 (single key33555456)
 batch85))
 (both
 (single key33558528)
 (both
 (single key33558529)
 (single key33558530))))
 (both
 (both
 (single key33558544)
 (both
 (single key33558545)
 (single key33558546)))
 (both
 (single key33558560)
 (both
 (single key33558561)
 (single key33558562))))))))
 (both
 (both
 (both
 (both
 (both
 (both
 (single key33558576)
 (single key33558577))
 (both
 (single key33558578)
 (both
 (single key33558592)
 (single key33558593))))
 (both
 (both
 (single key33558784)
 (both
 (single key33558785)
 (single key33558786)))
 (both
 (single key33558800)
 (both
 (single key33558801)
 (single key33558802)))))
 (both
 (both
 (both
 (single key33558816)
 (both
 (single key33558817)
 (single key33558818)))
 (both
 (single key33558832)
 (both
 (single key33558833)
 (single key33559040))))
 (both
 (both
 (single key33559041)
 (both
 (single key33559042)
 (single key33559056)))
 (both
 (single key33559057)
 (both
 (single key33559058)
 (single key33559072))))))
 (both
 (both
 (both
 (both
 (single key33559073)
 (both
 (single key33559296)
 (single key33559297)))
 (both
 (single key33559298)
 (both
 (single key33559312)
 (single key33559313))))
 (both
 (both
 (single key33559552)
 (both
 (single key33559553)
 (single key33562624)))
 (both
 (single key33562625)
 (both
 (single key33562626)
 (single key33562640)))))
 (both
 (both
 (both
 (single key33562641)
 (both
 (single key33562642)
 (single key33562656)))
 (both
 (single key33562657)
 (both
 (single key33562658)
 (single key33562672))))
 (both
 (both
 (single key33562673)
 (both
 batch137
 (single key33562688)))
 (both
 batch139
 (both
 (single key33562880)
 (single key33562881)))))))
 (both
 (both
 (both
 (both
 (both
 (single key33562882)
 (both
 (single key33562896)
 (single key33562897)))
 (both
 (single key33562898)
 (both
 (single key33562912)
 (single key33562913))))
 (both
 (both
 batch148
 (both
 (single key33562928)
 batch150))
 (both
 (single key33563136)
 (both
 (single key33563137)
 (single key33563138)))))
 (both
 (both
 (both
 (single key33563152)
 (both
 (single key33563153)
 batch156))
 (both
 (single key33563168)
 (both
 batch158
 (single key33563392))))
 (both
 (both
 (single key33563393)
 (both
 batch161
 (single key33563408)))
 (both
 batch163
 (both
 (single key33563648)
 batch165)))))
 (both
 (both
 (both
 (both
 (single key33566720)
 (both
 (single key33566721)
 (single key33566722)))
 (both
 (single key33566736)
 (both
 (single key33566737)
 (single key33566738))))
 (both
 (both
 (single key33566752)
 (both
 (single key33566753)
 batch174))
 (both
 (single key33566768)
 (both
 batch176
 (single key33566976)))))
 (both
 (both
 (both
 (single key33566977)
 (both
 (single key33566978)
 (single key33566992)))
 (both
 (single key33566993)
 (both
 batch182
 (single key33567008))))
 (both
 (both
 batch184
 (both
 (single key33567232)
 (single key33567233)))
 (both
 batch187
 (both
 (single key33567248)
 batch189))))))))

theorem shard21_all : (shard21.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := certified.valid

theorem shard21_coeff : ∀ k ∈ shard21, coefficientCheck8 (cauchySumMapAt8 k bandPairs) = true :=
  List.all_eq_true.mp shard21_all

#print axioms shard21_all

#print axioms shard21_coeff

end Conjectures.EnzymeCRNT.VassenaBandShard21
