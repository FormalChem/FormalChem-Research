import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandShard46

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

private def poly0 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x6c0100000000000036001000000000006c000100000000008400001000000000480000010000000088000000100000003000000001)

private theorem key304091169_slice0 : cauchyMapAt8 304091169 c4Blocks d2c3Map = poly0 := (CompiledRows.c4Check 304091169).trans (by decide +kernel)

private def poly1 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2f001000000000002f00000010)

private theorem key304091169_slice1 : cauchyMapAt8 304091169 P5Blocks negD2c2Map = poly1 := (CompiledRows.P5Check 304091169).trans (by decide +kernel)

private def poly2 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x170100000000000017000100000000002f000010000000002f00000010)

private theorem key304091169_slice2 : cauchyMapAt8 304091169 l5Blocks negL5Map = poly2 := (CompiledRows.l5Check 304091169).trans (by decide +kernel)

private def poly3 : Poly8 := wordPoly (nat_lit 0) (nat_lit 0x0)

private theorem key304091169_slice3 : cauchyMapAt8 304091169 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091169).trans (by decide +kernel)

private def poly4 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x5401000000000000060010000000000054000100000000005400001000000000480000010000000028000000100000003000000001)

private theorem key304091169_sum : mergeRows8 32 [poly0, poly1, poly2, poly3] = poly4 := by decide +kernel

private theorem key304091169_sign : coefficientCheck8 poly4 = true := by decide +kernel

private theorem key304091169 : checkKey 304091169 = true :=
  checkSlices key304091169_slice0 key304091169_slice1 key304091169_slice2 key304091169_slice3 key304091169_sum key304091169_sign

private theorem batch1 : Checked [304091170] := checkedRun (by decide +kernel)

private def poly5 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x2401000000000000120010000000000024000100000000003000001000000000100000010000000028000000100000001800000001)

private theorem key304091184_slice0 : cauchyMapAt8 304091184 c4Blocks d2c3Map = poly5 := (CompiledRows.c4Check 304091184).trans (by decide +kernel)

private def poly6 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xf001000000000000f00000010)

private theorem key304091184_slice1 : cauchyMapAt8 304091184 P5Blocks negD2c2Map = poly6 := (CompiledRows.P5Check 304091184).trans (by decide +kernel)

private def poly7 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70100000000000007000100000000000f000010000000000f00000010)

private theorem key304091184_slice2 : cauchyMapAt8 304091184 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 304091184).trans (by decide +kernel)

private theorem key304091184_slice3 : cauchyMapAt8 304091184 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091184).trans (by decide +kernel)

private def poly8 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1c0100000000000002001000000000001c000100000000002000001000000000100000010000000008000000100000001800000001)

private theorem key304091184_sum : mergeRows8 32 [poly5, poly6, poly7, poly3] = poly8 := by decide +kernel

private theorem key304091184_sign : coefficientCheck8 poly8 = true := by decide +kernel

private theorem key304091184 : checkKey 304091184 = true :=
  checkSlices key304091184_slice0 key304091184_slice1 key304091184_slice2 key304091184_slice3 key304091184_sum key304091184_sign

private theorem batch3 : Checked [304091185, 304091200] := checkedRun (by decide +kernel)

private def poly9 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x181100000100000018101100000000002c101001000000001e101000010000000c10020000000000581001010000000030100100010000003e100002000000005a100001010000000c100000020000000c0120000000000024011100000000005a01100100000000360110000100000048010101000000004801000200000000480100010100000008002100000000001200200100000000120020000100000010001200000000007c00110100000000480011000100000058001002000000009000100101000000180010000200000024000201000000007800010200000000780001010100000024000003000000006c000002010000001800000102) ++ wordPoly (nat_lit 3) (nat_lit 0x121110000000000014110100000000003411000100))

private theorem key304091392_slice0 : cauchyMapAt8 304091392 c4Blocks d2c3Map = poly9 := (CompiledRows.c4Check 304091392).trans (by decide +kernel)

private def poly10 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x3111000000000000f110001000000000710110000000000191010010000000011101000010000001f100101000000001d10000200000000291000010100000023011001000000002f001101000000003b001002000000005300100101)

private theorem key304091392_slice1 : cauchyMapAt8 304091392 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 304091392).trans (by decide +kernel)

private def poly11 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0xb111000000000000f110001000000000f101100000000001b1010010000000017101000010000001f10010100000000131000020000000017100001010000000b01200000000000230110010000000017010002000000000700210000000000130020010000000017002000010000002f001101000000001b001002000000002f00100101000000270001020000000007000003000000001700000201)

private theorem key304091392_slice2 : cauchyMapAt8 304091392 l5Blocks negL5Map = poly11 := (CompiledRows.l5Check 304091392).trans (by decide +kernel)

private theorem key304091392_slice3 : cauchyMapAt8 304091392 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091392).trans (by decide +kernel)

private def poly12 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x21110000000000014110100000000001411000100000000181100000100000009101001000000000b101000010000000c10020000000000181001010000000030100100010000000c1000020000000018100001010000000c100000020000002401110000000000120110010000000036011000010000004801010100000000300100020000000048010001010000000100200100000000050020000100000010001200000000001c0011010000000048001100010000000c0010010100000018001000020000002400020100000000500001020000000078000101010000001c0000030000000054000002010000001800000102)

private theorem key304091392_sum : mergeRows8 32 [poly9, poly10, poly11, poly3] = poly12 := by decide +kernel

private theorem key304091392_sign : coefficientCheck8 poly12 = true := by decide +kernel

private theorem key304091392 : checkKey 304091392 = true :=
  checkSlices key304091392_slice0 key304091392_slice1 key304091392_slice2 key304091392_slice3 key304091392_sum key304091392_sign

private def poly13 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18110000000000001e1010000000000030100100000000005a100001000000001210000010000000181000000100000036011000000000004801000100000000180100001000000012002000000000004800110000000000900010010000000020001000100000003000100001000000780001010000000028000100100000006c00000200000000540000011000000030000001010000000c00000011)

private theorem key304091393_slice0 : cauchyMapAt8 304091393 c4Blocks d2c3Map = poly13 := (CompiledRows.c4Check 304091393).trans (by decide +kernel)

private def poly14 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x1110100000000000291000010000000053001001000000001b001000100000001b00000110)

private theorem key304091393_slice1 : cauchyMapAt8 304091393 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 304091393).trans (by decide +kernel)

private def poly15 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x17101000000000001710000100000000071000001000000017002000000000002f001001000000000f0010001000000017000002000000000f00000110)

private theorem key304091393_slice2 : cauchyMapAt8 304091393 l5Blocks negL5Map = poly15 := (CompiledRows.l5Check 304091393).trans (by decide +kernel)

private theorem key304091393_slice3 : cauchyMapAt8 304091393 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091393).trans (by decide +kernel)

private def poly16 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18110000000000000b10100000000000301001000000000018100001000000000a100000100000001810000001000000360110000000000048010001000000001801000010000000050020000000000048001100000000000c001001000000000b001000100000003000100001000000780001010000000028000100100000005400000200000000280000011000000030000001010000000c00000011)

private theorem key304091393_sum : mergeRows8 32 [poly13, poly14, poly15, poly3] = poly16 := by decide +kernel

private theorem key304091393_sign : coefficientCheck8 poly16 = true := by decide +kernel

private theorem key304091393 : checkKey 304091393 = true :=
  checkSlices key304091393_slice0 key304091393_slice1 key304091393_slice2 key304091393_slice3 key304091393_sum key304091393_sign

private theorem batch6 : Checked [304091394] := checkedRun (by decide +kernel)

private def poly17 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x28110000000000002010100000000000441001000000000020100010000000005a1000010000000014100000100000004810000001000000420110000000000034010100000000001c010010000000006801000100000000140100001000000030010000010000000e002000000000005c001100000000002c00101000000000840010010000000018001000100000006c0010000100000018000200000000003000011000000000ac000101000000002400010010000000480001000100000054000011000000003c0000100100000050000002000000004000000110000000900000010100000028000000110000000c00000002)

private theorem key304091408_slice0 : cauchyMapAt8 304091408 c4Blocks d2c3Map = poly17 := (CompiledRows.c4Check 304091408).trans (by decide +kernel)

private def poly18 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x11101000000000001d10000100000000051000001000000013011000000000000f010010000000001f010000100000000200200000000000170011000000000053001001000000000100100010000000290010000100000017000110000000002f000100100000001d000001100000001b00000011)

private theorem key304091408_slice1 : cauchyMapAt8 304091408 P5Blocks negD2c2Map = poly18 := (CompiledRows.P5Check 304091408).trans (by decide +kernel)

private def poly19 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0xf110000000000000f101000000000001f1001000000000017100010000000001b100001000000001310000010000000171000000100000017011000000000001f010001000000000f002000000000001f0011000000000027001010000000002300100100000000230010001000000017001000010000002f0001010000000027000011000000000f0000020000000023000001100000001700000101)

private theorem key304091408_slice2 : cauchyMapAt8 304091408 l5Blocks negL5Map = poly19 := (CompiledRows.l5Check 304091408).trans (by decide +kernel)

private theorem key304091408_slice3 : cauchyMapAt8 304091408 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091408).trans (by decide +kernel)

private def poly20 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x1811000000000000011010000000000024100100000000000810001000000000201000010000000005100000100000003010000001000000160110000000000034010100000000000c0100100000000048010001000000000b010000100000003001000001000000240011000000000004001010000000000c001001000000000d001000100000002a00100001000000180002000000000018000110000000007c000101000000000b0001001000000048000100010000002c000011000000003c000010010000004000000200000000010000011000000078000001010000000c000000110000000c00000002)

private theorem key304091408_sum : mergeRows8 32 [poly17, poly18, poly19, poly3] = poly20 := by decide +kernel

private theorem key304091408_sign : coefficientCheck8 poly20 = true := by decide +kernel

private theorem key304091408 : checkKey 304091408 = true :=
  checkSlices key304091408_slice0 key304091408_slice1 key304091408_slice2 key304091408_slice3 key304091408_sum key304091408_sign

private def poly21 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x481000000000000030010000000000006c0010000000000048000100000000003c00001000000000900000010000000066000000100000001800000001)

private theorem key304091409_slice0 : cauchyMapAt8 304091409 c4Blocks d2c3Map = poly21 := (CompiledRows.c4Check 304091409).trans (by decide +kernel)

private def poly22 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x29001000000000002900000010)

private theorem key304091409_slice1 : cauchyMapAt8 304091409 P5Blocks negD2c2Map = poly22 := (CompiledRows.P5Check 304091409).trans (by decide +kernel)

private def poly23 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x1710000000000000170010000000000017000001000000000700000010)

private theorem key304091409_slice2 : cauchyMapAt8 304091409 l5Blocks negL5Map = poly23 := (CompiledRows.l5Check 304091409).trans (by decide +kernel)

private theorem key304091409_slice3 : cauchyMapAt8 304091409 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091409).trans (by decide +kernel)

private def poly24 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x301000000000000030010000000000002a0010000000000048000100000000003c00001000000000780000010000000034000000100000001800000001)

private theorem key304091409_sum : mergeRows8 32 [poly21, poly22, poly23, poly3] = poly24 := by decide +kernel

private theorem key304091409_sign : coefficientCheck8 poly24 = true := by decide +kernel

private theorem key304091409 : checkKey 304091409 = true :=
  checkSlices key304091409_slice0 key304091409_slice1 key304091409_slice2 key304091409_slice3 key304091409_sum key304091409_sign

private theorem batch9 : Checked [304091410] := checkedRun (by decide +kernel)

private def poly25 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1c1000000000000020010000000000002c001000000000003400010000000000340000100000000034000001000000002c000000100000002400000001)

private theorem key304091424_slice0 : cauchyMapAt8 304091424 c4Blocks d2c3Map = poly25 := (CompiledRows.c4Check 304091424).trans (by decide +kernel)

private def poly26 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x17001000000000001700000010)

private theorem key304091424_slice1 : cauchyMapAt8 304091424 P5Blocks negD2c2Map = poly26 := (CompiledRows.P5Check 304091424).trans (by decide +kernel)

private def poly27 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x7100000000000000701000000000000070010000000000007000100000000000f0000100000000007000001000000000f00000010)

private theorem key304091424_slice2 : cauchyMapAt8 304091424 l5Blocks negL5Map = poly27 := (CompiledRows.l5Check 304091424).trans (by decide +kernel)

private theorem key304091424_slice3 : cauchyMapAt8 304091424 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091424).trans (by decide +kernel)

private def poly28 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x141000000000000018010000000000000c001000000000002c0001000000000024000010000000002c0000010000000004000000100000002400000001)

private theorem key304091424_sum : mergeRows8 32 [poly25, poly26, poly27, poly3] = poly28 := by decide +kernel

private theorem key304091424_sign : coefficientCheck8 poly28 = true := by decide +kernel

private theorem key304091424 : checkKey 304091424 = true :=
  checkSlices key304091424_slice0 key304091424_slice1 key304091424_slice2 key304091424_slice3 key304091424_sum key304091424_sign

private theorem batch11 : Checked [304091425, 304091440] := checkedRun (by decide +kernel)

private def poly29 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x8200000000000001a101000000000001410010000000000341000010000000018100000010000000c0020000000000018001100000000003c001001000000002400100001000000240001010000000024000002000000002400000101)

private theorem key304091648_slice0 : cauchyMapAt8 304091648 c4Blocks d2c3Map = poly29 := (CompiledRows.c4Check 304091648).trans (by decide +kernel)

private def poly30 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x3101000000000000f100001000000001700100100)

private theorem key304091648_slice1 : cauchyMapAt8 304091648 P5Blocks negD2c2Map = poly30 := (CompiledRows.P5Check 304091648).trans (by decide +kernel)

private def poly31 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x3200000000000000f101000000000000f100001000000000b0020000000000017001001000000000b00000200)

private theorem key304091648_slice2 : cauchyMapAt8 304091648 l5Blocks negL5Map = poly31 := (CompiledRows.l5Check 304091648).trans (by decide +kernel)

private theorem key304091648_slice3 : cauchyMapAt8 304091648 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304091648).trans (by decide +kernel)

private def poly32 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x420000000000000061010000000000014100100000000001410000100000000181000000100000018001100000000000c001001000000002400100001000000240001010000000018000002000000002400000101)

private theorem key304091648_sum : mergeRows8 32 [poly29, poly30, poly31, poly3] = poly32 := by decide +kernel

private theorem key304091648_sign : coefficientCheck8 poly32 = true := by decide +kernel

private theorem key304091648 : checkKey 304091648 = true :=
  checkSlices key304091648_slice0 key304091648_slice1 key304091648_slice2 key304091648_slice3 key304091648_sum key304091648_sign

private theorem batch13 : Checked [304091649, 304091664, 304091665, 304091680] := checkedRun (by decide +kernel)

private def poly33 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xc0210000000000012020001000000000e0120000000000014011100000000005801100100000000300110000100000024010101000000003c010002000000003c01000101000000080021000000000018002001000000001200200001000000340011010000000018001100010000003e001002000000005a001001010000000c0010000200000024000102000000002400010101000000120000030000000036000002010000000c00000102)

private theorem key304095232_slice0 : cauchyMapAt8 304095232 c4Blocks d2c3Map = poly33 := (CompiledRows.c4Check 304095232).trans (by decide +kernel)

private def poly34 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x1f0110010000000005002001000000000f001101000000001d001002000000002900100101)

private theorem key304095232_slice1 : cauchyMapAt8 304095232 P5Blocks negD2c2Map = poly34 := (CompiledRows.P5Check 304095232).trans (by decide +kernel)

private def poly35 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xb012000000000001f01100100000000130100020000000003002100000000000f002001000000000b002000010000000f00110100000000130010020000000017001001010000000b0001020000000003000003000000000b00000201)

private theorem key304095232_slice2 : cauchyMapAt8 304095232 l5Blocks negL5Map = poly35 := (CompiledRows.l5Check 304095232).trans (by decide +kernel)

private theorem key304095232_slice3 : cauchyMapAt8 304095232 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095232).trans (by decide +kernel)

private def poly36 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xc0210000000000012020001000000000201200000000000140111000000000018011001000000003001100001000000240101010000000028010002000000003c01000101000000040021000000000002002001000000000600200001000000140011010000000018001100010000000c0010020000000018001001010000000c00100002000000180001020000000024000101010000000e000003000000002a000002010000000c00000102)

private theorem key304095232_sum : mergeRows8 32 [poly33, poly34, poly35, poly3] = poly36 := by decide +kernel

private theorem key304095232_sign : coefficientCheck8 poly36 = true := by decide +kernel

private theorem key304095232 : checkKey 304095232 = true :=
  checkSlices key304095232_slice0 key304095232_slice1 key304095232_slice2 key304095232_slice3 key304095232_sum key304095232_sign

private def poly37 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x30011000000000003c010001000000001401000010000000120020000000000018001100000000005a001001000000001600100010000000180010000100000024000101000000000c0001001000000036000002000000002a0000011000000018000001010000000600000011)

private theorem key304095233_slice0 : cauchyMapAt8 304095233 c4Blocks d2c3Map = poly37 := (CompiledRows.c4Check 304095233).trans (by decide +kernel)

private def poly38 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x29001001000000000d001000100000000d00000110)

private theorem key304095233_slice1 : cauchyMapAt8 304095233 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 304095233).trans (by decide +kernel)

private def poly39 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb00200000000000170010010000000007001000100000000b000002000000000700000110)

private theorem key304095233_slice2 : cauchyMapAt8 304095233 l5Blocks negL5Map = poly39 := (CompiledRows.l5Check 304095233).trans (by decide +kernel)

private theorem key304095233_slice3 : cauchyMapAt8 304095233 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095233).trans (by decide +kernel)

private def poly40 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x30011000000000003c010001000000001401000010000000060020000000000018001100000000001800100100000000180010000100000024000101000000000c000100100000002a00000200000000140000011000000018000001010000000600000011)

private theorem key304095233_sum : mergeRows8 32 [poly37, poly38, poly39, poly3] = poly40 := by decide +kernel

private theorem key304095233_sign : coefficientCheck8 poly40 = true := by decide +kernel

private theorem key304095233 : checkKey 304095233 = true :=
  checkSlices key304095233_slice0 key304095233_slice1 key304095233_slice2 key304095233_slice3 key304095233_sum key304095233_sign

private theorem batch16 : Checked [304095234] := checkedRun (by decide +kernel)

private def poly41 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x1202000000000000580110000000000024010100000000001c01001000000000780100010000000014010000100000003c010000010000001800200000000000340011000000000020001010000000007c0010010000000014001000100000005a00100001000000100001100000000048000101000000000c00010010000000240001000100000032000011000000002400001001000000360000020000000026000001100000006c0000010100000018000000110000000c00000002)

private theorem key304095248_slice0 : cauchyMapAt8 304095248 c4Blocks d2c3Map = poly41 := (CompiledRows.c4Check 304095248).trans (by decide +kernel)

private def poly42 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x1f011000000000000f01001000000000270100001000000005002000000000000f001100000000003b001001000000000d001000100000002900100001000000070001100000000017000100100000001d000001100000001b00000011)

private theorem key304095248_slice1 : cauchyMapAt8 304095248 P5Blocks negD2c2Map = poly42 := (CompiledRows.P5Check 304095248).trans (by decide +kernel)

private def poly43 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x1f0110000000000027010001000000000f002000000000000f001100000000001700101000000000270010010000000013001000100000001700100001000000170001010000000017000011000000000b0000020000000013000001100000001700000101)

private theorem key304095248_slice2 : cauchyMapAt8 304095248 l5Blocks negL5Map = poly43 := (CompiledRows.l5Check 304095248).trans (by decide +kernel)

private theorem key304095248_slice3 : cauchyMapAt8 304095248 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095248).trans (by decide +kernel)

private def poly44 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x1202000000000000180110000000000024010100000000000c01001000000000500100010000000013010000100000003c0100000100000002002000000000001400110000000000080010100000000018001001000000000d001000100000001800100001000000080001100000000030000101000000000b0001001000000024000100010000001a0000110000000024000010010000002a000002000000000b00000110000000540000010100000003000000110000000c00000002)

private theorem key304095248_sum : mergeRows8 32 [poly41, poly42, poly43, poly3] = poly44 := by decide +kernel

private theorem key304095248_sign : coefficientCheck8 poly44 = true := by decide +kernel

private theorem key304095248 : checkKey 304095248 = true :=
  checkSlices key304095248_slice0 key304095248_slice1 key304095248_slice2 key304095248_slice3 key304095248_sum key304095248_sign

private def poly45 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3c010000000000005a00100000000000240001000000000024000010000000006c0000010000000042000000100000001800000001)

private theorem key304095249_slice0 : cauchyMapAt8 304095249 c4Blocks d2c3Map = poly45 := (CompiledRows.c4Check 304095249).trans (by decide +kernel)

private theorem key304095249_slice1 : cauchyMapAt8 304095249 P5Blocks negD2c2Map = poly22 := (CompiledRows.P5Check 304095249).trans (by decide +kernel)

private def poly46 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x170010000000000017000001000000000700000010)

private theorem key304095249_slice2 : cauchyMapAt8 304095249 l5Blocks negL5Map = poly46 := (CompiledRows.l5Check 304095249).trans (by decide +kernel)

private theorem key304095249_slice3 : cauchyMapAt8 304095249 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095249).trans (by decide +kernel)

private def poly47 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3c01000000000000180010000000000024000100000000002400001000000000540000010000000010000000100000001800000001)

private theorem key304095249_sum : mergeRows8 32 [poly45, poly22, poly46, poly3] = poly47 := by decide +kernel

private theorem key304095249_sign : coefficientCheck8 poly47 = true := by decide +kernel

private theorem key304095249 : checkKey 304095249 = true :=
  checkSlices key304095249_slice0 key304095249_slice1 key304095249_slice2 key304095249_slice3 key304095249_sum key304095249_sign

private theorem batch19 : Checked [304095250] := checkedRun (by decide +kernel)

private def poly48 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3c010000000000003e0010000000000024000100000000003200001000000000360000010000000026000000100000003600000001)

private theorem key304095264_slice0 : cauchyMapAt8 304095264 c4Blocks d2c3Map = poly48 := (CompiledRows.c4Check 304095264).trans (by decide +kernel)

private def poly49 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1d001000000000001d00000010)

private theorem key304095264_slice1 : cauchyMapAt8 304095264 P5Blocks negD2c2Map = poly49 := (CompiledRows.P5Check 304095264).trans (by decide +kernel)

private def poly50 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x130100000000000013001000000000000b0001000000000017000010000000000b0000010000000013000000100000000b00000001)

private theorem key304095264_slice2 : cauchyMapAt8 304095264 l5Blocks negL5Map = poly50 := (CompiledRows.l5Check 304095264).trans (by decide +kernel)

private theorem key304095264_slice3 : cauchyMapAt8 304095264 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095264).trans (by decide +kernel)

private def poly51 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x28010000000000000c0010000000000018000100000000001a000010000000002a000001000000000b000000100000002a00000001)

private theorem key304095264_sum : mergeRows8 32 [poly48, poly49, poly50, poly3] = poly51 := by decide +kernel

private theorem key304095264_sign : coefficientCheck8 poly51 = true := by decide +kernel

private theorem key304095264 : checkKey 304095264 = true :=
  checkSlices key304095264_slice0 key304095264_slice1 key304095264_slice2 key304095264_slice3 key304095264_sum key304095264_sign

private theorem batch21 : Checked [304095265, 304095280] := checkedRun (by decide +kernel)

private def poly52 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xa1100000000000018101000000000000c100100000000002c1000010000000018100000010000001e01100000000000240100010000000016002000000000001a001100000000006a001001000000003c0010000100000024000101000000003c000002000000003c00000101)

private theorem key304095488_slice0 : cauchyMapAt8 304095488 c4Blocks d2c3Map = poly52 := (CompiledRows.c4Check 304095488).trans (by decide +kernel)

private def poly53 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x7101000000000000f100001000000002700100100)

private theorem key304095488_slice1 : cauchyMapAt8 304095488 P5Blocks negD2c2Map = poly53 := (CompiledRows.P5Check 304095488).trans (by decide +kernel)

private def poly54 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xf101000000000000f10000100000000130020000000000027001001000000001300000200)

private theorem key304095488_slice2 : cauchyMapAt8 304095488 l5Blocks negL5Map = poly54 := (CompiledRows.l5Check 304095488).trans (by decide +kernel)

private theorem key304095488_slice3 : cauchyMapAt8 304095488 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095488).trans (by decide +kernel)

private def poly55 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xa110000000000000c100100000000000c1000010000000018100000010000001e01100000000000240100010000000002002000000000001a001100000000001a001001000000003c00100001000000240001010000000028000002000000003c00000101)

private theorem key304095488_sum : mergeRows8 32 [poly52, poly53, poly54, poly3] = poly55 := by decide +kernel

private theorem key304095488_sign : coefficientCheck8 poly55 = true := by decide +kernel

private theorem key304095488 : checkKey 304095488 = true :=
  checkSlices key304095488_slice0 key304095488_slice1 key304095488_slice2 key304095488_slice3 key304095488_sum key304095488_sign

private theorem batch23 : Checked [304095489] := checkedRun (by decide +kernel)

private def poly56 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x22100000000000001a010000000000004e0010000000000018000100000000001200001000000000560000010000000012000000100000002400000001)

private theorem key304095504_slice0 : cauchyMapAt8 304095504 c4Blocks d2c3Map = poly56 := (CompiledRows.c4Check 304095504).trans (by decide +kernel)

private theorem key304095504_slice1 : cauchyMapAt8 304095504 P5Blocks negD2c2Map = poly26 := (CompiledRows.P5Check 304095504).trans (by decide +kernel)

private def poly57 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf1000000000000017001000000000001700000100)

private theorem key304095504_slice2 : cauchyMapAt8 304095504 l5Blocks negL5Map = poly57 := (CompiledRows.l5Check 304095504).trans (by decide +kernel)

private theorem key304095504_slice3 : cauchyMapAt8 304095504 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304095504).trans (by decide +kernel)

private def poly58 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x12100000000000001a010000000000001e00100000000000180001000000000012000010000000003e0000010000000005000000100000002400000001)

private theorem key304095504_sum : mergeRows8 32 [poly56, poly26, poly57, poly3] = poly58 := by decide +kernel

private theorem key304095504_sign : coefficientCheck8 poly58 = true := by decide +kernel

private theorem key304095504 : checkKey 304095504 = true :=
  checkSlices key304095504_slice0 key304095504_slice1 key304095504_slice2 key304095504_slice3 key304095504_sum key304095504_sign

private theorem batch25 : Checked [304095505, 304095520, 304095744, 304095760, 304099328] := checkedRun (by decide +kernel)

private theorem batch26 : Checked [304099329] := checkedRun (by decide +kernel)

private def poly59 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc010000000000001a001000000000000400001000000000180000010000000004000000100000000c00000001)

private theorem key304099344_slice0 : cauchyMapAt8 304099344 c4Blocks d2c3Map = poly59 := (CompiledRows.c4Check 304099344).trans (by decide +kernel)

private def poly60 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000010)

private theorem key304099344_slice1 : cauchyMapAt8 304099344 P5Blocks negD2c2Map = poly60 := (CompiledRows.P5Check 304099344).trans (by decide +kernel)

private def poly61 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000100)

private theorem key304099344_slice2 : cauchyMapAt8 304099344 l5Blocks negL5Map = poly61 := (CompiledRows.l5Check 304099344).trans (by decide +kernel)

private theorem key304099344_slice3 : cauchyMapAt8 304099344 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304099344).trans (by decide +kernel)

private def poly62 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc010000000000000a001000000000000400001000000000100000010000000003000000100000000c00000001)

private theorem key304099344_sum : mergeRows8 32 [poly59, poly60, poly61, poly3] = poly62 := by decide +kernel

private theorem key304099344_sign : coefficientCheck8 poly62 = true := by decide +kernel

private theorem key304099344 : checkKey 304099344 = true :=
  checkSlices key304099344_slice0 key304099344_slice1 key304099344_slice2 key304099344_slice3 key304099344_sum key304099344_sign

private theorem batch28 : Checked [304099345, 304099360, 304099584, 304099600] := checkedRun (by decide +kernel)

private def poly63 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18020101000000000c0201000100000006020002000000000c0200010100000028010201000000001401020001000000300101020000000060010101010000000c01010002000000040100030000000014010002010000000c0100010200000008000301000000000400030001000000180002020000000030000201010000000600020002000000080001030000000028000102010000001800010102)

private theorem key304152576_slice0 : cauchyMapAt8 304152576 c4Blocks d2c3Map = poly63 := (CompiledRows.c4Check 304152576).trans (by decide +kernel)

private theorem key304152576_slice1 : cauchyMapAt8 304152576 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 304152576).trans (by decide +kernel)

private def poly64 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7010102000000000f0101010100000003000202000000000700020101)

private theorem key304152576_slice2 : cauchyMapAt8 304152576 l5Blocks negL5Map = poly64 := (CompiledRows.l5Check 304152576).trans (by decide +kernel)

private theorem key304152576_slice3 : cauchyMapAt8 304152576 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152576).trans (by decide +kernel)

private def poly65 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18020101000000000c0201000100000006020002000000000c0200010100000028010201000000001401020001000000280101020000000050010101010000000c01010002000000040100030000000014010002010000000c0100010200000008000301000000000400030001000000140002020000000028000201010000000600020002000000080001030000000028000102010000001800010102)

private theorem key304152576_sum : mergeRows8 32 [poly63, poly3, poly64, poly3] = poly65 := by decide +kernel

private theorem key304152576_sign : coefficientCheck8 poly65 = true := by decide +kernel

private theorem key304152576 : checkKey 304152576 = true :=
  checkSlices key304152576_slice0 key304152576_slice1 key304152576_slice2 key304152576_slice3 key304152576_sum key304152576_sign

private def poly66 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xc020100000000000c020001000000000602000010000000140102000000000060010101000000002401010010000000180101000100000014010002000000002e0100011000000018010001010000000a010000110000000400030000000000300002010000000012000200100000000c00020001000000280001020000000044000101100000003000010101000000140001001100000018000002100000001800000111)

private theorem key304152577_slice0 : cauchyMapAt8 304152577 c4Blocks d2c3Map = poly66 := (CompiledRows.c4Check 304152577).trans (by decide +kernel)

private def poly67 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x5020000100000001b010100100000000d0100011000000005010000110000000d000200100000001b000101100000000b00010011)

private theorem key304152577_slice1 : cauchyMapAt8 304152577 P5Blocks negD2c2Map = poly67 := (CompiledRows.P5Check 304152577).trans (by decide +kernel)

private def poly68 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf01010100000000070100011000000007000201000000000f00010110)

private theorem key304152577_slice2 : cauchyMapAt8 304152577 l5Blocks negL5Map = poly68 := (CompiledRows.l5Check 304152577).trans (by decide +kernel)

private theorem key304152577_slice3 : cauchyMapAt8 304152577 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152577).trans (by decide +kernel)

private def poly69 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0xc020100000000000c02000100000000140102000000000050010101000000000801010010000000180101000100000014010002000000001801000110000000180100010100000004010000110000000400030000000000280002010000000004000200100000000c00020001000000280001020000000018000101100000003000010101000000080001001100000018000002100000001800000111)

private theorem key304152577_sum : mergeRows8 32 [poly66, poly67, poly68, poly3] = poly69 := by decide +kernel

private theorem key304152577_sign : coefficientCheck8 poly69 = true := by decide +kernel

private theorem key304152577 : checkKey 304152577 = true :=
  checkSlices key304152577_slice0 key304152577_slice1 key304152577_slice2 key304152577_slice3 key304152577_sum key304152577_sign

private theorem batch31 : Checked [304152578] := checkedRun (by decide +kernel)

private def poly70 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc020000100000000c0200000100000028010200000000003c010110000000006001010100000000300101001000000060010100010000002e0100110000000030010010010000000c010002000000002601000110000000280100010100000026010000110000000c0100000200000008000300000000001e0002100000000030000201000000001800020010000000300002000100000044000111000000004800011001000000180001020000000034000101100000005000010101000000340001001100000018000100020000000c00001200000000300000110100000012000010020000000c0000021000000024000001110000000c00000012) ++ wordPoly (nat_lit 3) (nat_lit 0x18020100000000000c020010000000000c02000100))

private theorem key304152592_slice0 : cauchyMapAt8 304152592 c4Blocks d2c3Map = poly70 := (CompiledRows.c4Check 304152592).trans (by decide +kernel)

private def poly71 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb020010000000000b02000010000000370101100000000037010100100000000d0100110000000013010010010000000d010001100000000d010000110000001b000210000000001b000200100000001b0001110000000027000110010000001b000101100000001b00010011)

private theorem key304152592_slice1 : cauchyMapAt8 304152592 P5Blocks negD2c2Map = poly71 := (CompiledRows.P5Check 304152592).trans (by decide +kernel)

private def poly72 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf010101000000000f010100010000000701001100000000070100100100000007010001100000000701000011000000070002010000000007000200010000000f000111000000000f000110010000000f000101100000000f00010011)

private theorem key304152592_slice2 : cauchyMapAt8 304152592 l5Blocks negL5Map = poly72 := (CompiledRows.l5Check 304152592).trans (by decide +kernel)

private theorem key304152592_slice3 : cauchyMapAt8 304152592 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152592).trans (by decide +kernel)

private def poly73 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc020001000000000c0200000100000028010200000000000401011000000000500101010000000007010100100000005001010001000000180100110000000014010010010000000c010002000000001001000110000000280100010100000010010000110000000c010000020000000800030000000000020002100000000028000201000000000300020010000000280002000100000018000111000000001000011001000000180001020000000008000101100000005000010101000000080001001100000018000100020000000c00001200000000300000110100000012000010020000000c0000021000000024000001110000000c00000012) ++ wordPoly (nat_lit 1) (nat_lit 0x1802010000))

private theorem key304152592_sum : mergeRows8 32 [poly70, poly71, poly72, poly3] = poly73 := by decide +kernel

private theorem key304152592_sign : coefficientCheck8 poly73 = true := by decide +kernel

private theorem key304152592 : checkKey 304152592 = true :=
  checkSlices key304152592_slice0 key304152592_slice1 key304152592_slice2 key304152592_slice3 key304152592_sum key304152592_sign

private def poly74 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc02000000000000600101000000000030010010000000002801000100000000540100001000000018010000010000003000020000000000480001100000000050000101000000007800010010000000300001000100000030000011000000001e000010100000002400001001000000540000011000000018000000200000003000000011)

private theorem key304152593_slice0 : cauchyMapAt8 304152593 c4Blocks d2c3Map = poly74 := (CompiledRows.c4Check 304152593).trans (by decide +kernel)

private def poly75 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x13010010000000001b01000010000000270001100000000037000100100000001100001010)

private theorem key304152593_slice1 : cauchyMapAt8 304152593 P5Blocks negD2c2Map = poly75 := (CompiledRows.P5Check 304152593).trans (by decide +kernel)

private def poly76 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xf0101000000000007010010000000000f0100001000000007000200000000000f000110000000001f0001001000000017000010100000001700000020)

private theorem key304152593_slice2 : cauchyMapAt8 304152593 l5Blocks negL5Map = poly76 := (CompiledRows.l5Check 304152593).trans (by decide +kernel)

private theorem key304152593_slice3 : cauchyMapAt8 304152593 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152593).trans (by decide +kernel)

private def poly77 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc02000000000000500101000000000014010010000000002801000100000000280100001000000018010000010000002800020000000000100001100000000050000101000000002000010010000000300001000100000030000011000000000b00001010000000240000100100000054000001100000003000000011)

private theorem key304152593_sum : mergeRows8 32 [poly74, poly75, poly76, poly3] = poly77 := by decide +kernel

private theorem key304152593_sign : coefficientCheck8 poly77 = true := by decide +kernel

private theorem key304152593 : checkKey 304152593 = true :=
  checkSlices key304152593_slice0 key304152593_slice1 key304152593_slice2 key304152593_slice3 key304152593_sum key304152593_sign

private theorem batch34 : Checked [304152594] := checkedRun (by decide +kernel)

private def poly78 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x60200000000000030010100000000002e010010000000000c0100010000000026010000100000001401000001000000180002000000000044000110000000001800010100000000340001001000000028000100010000001200002000000000180000110000000018000010100000003000001001000000180000011000000006000000200000002400000011)

private theorem key304152608_slice0 : cauchyMapAt8 304152608 c4Blocks d2c3Map = poly78 := (CompiledRows.c4Check 304152608).trans (by decide +kernel)

private def poly79 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xd010010000000000d010000100000001b000110000000001b00010010)

private theorem key304152608_slice1 : cauchyMapAt8 304152608 P5Blocks negD2c2Map = poly79 := (CompiledRows.P5Check 304152608).trans (by decide +kernel)

private def poly80 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7010100000000000701001000000000070100001000000003000200000000000f000110000000000f000100100000000b0000200000000017000010100000000b00000020)

private theorem key304152608_slice2 : cauchyMapAt8 304152608 l5Blocks negL5Map = poly80 := (CompiledRows.l5Check 304152608).trans (by decide +kernel)

private theorem key304152608_slice3 : cauchyMapAt8 304152608 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152608).trans (by decide +kernel)

private def poly81 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x602000000000000280101000000000018010010000000000c010001000000001001000010000000140100000100000014000200000000001800011000000000180001010000000008000100100000002800010001000000060000200000000018000011000000003000001001000000180000011000000005000000200000002400000011)

private theorem key304152608_sum : mergeRows8 32 [poly78, poly79, poly80, poly3] = poly81 := by decide +kernel

private theorem key304152608_sign : coefficientCheck8 poly81 = true := by decide +kernel

private theorem key304152608 : checkKey 304152608 = true :=
  checkSlices key304152608_slice0 key304152608_slice1 key304152608_slice2 key304152608_slice3 key304152608_sum key304152608_sign

private theorem batch36 : Checked [304152609, 304152624] := checkedRun (by decide +kernel)

private def poly82 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x181101000000000014110001000000000a11000001000000181002000000000044100101000000002e1001000100000012100002000000002410000101000000061000000200000012011100000000000c011001000000000601100001000000300101010000000018010100010000000c0100020000000018010001010000000c00120000000000280011010000000020001100010000000c001002000000001800100101000000060010000200000028000201000000001400020001000000300001020000000060000101010000000c00010002000000040000030000000014000002010000000c00000102)

private theorem key304152832_slice0 : cauchyMapAt8 304152832 c4Blocks d2c3Map = poly82 := (CompiledRows.c4Check 304152832).trans (by decide +kernel)

private def poly83 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb1100010000000005110000010000001b100101000000000d100100010000000d100002000000001b1000010100000005100000020000000b0110010000000005011000010000000f0011010000000007001100010000000d001002000000001b001001010000000500100002)

private theorem key304152832_slice1 : cauchyMapAt8 304152832 P5Blocks negD2c2Map = poly83 := (CompiledRows.P5Check 304152832).trans (by decide +kernel)

private def poly84 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xf1001010000000007100100010000000f00110100000000070011000100000007000102000000000f00010101)

private theorem key304152832_slice2 : cauchyMapAt8 304152832 l5Blocks negL5Map = poly84 := (CompiledRows.l5Check 304152832).trans (by decide +kernel)

private theorem key304152832_slice3 : cauchyMapAt8 304152832 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152832).trans (by decide +kernel)

private def poly85 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x181101000000000008110001000000000411000001000000181002000000000018100101000000001810010001000000041000020000000008100001010000001201110000000000300101010000000018010100010000000c0100020000000018010001010000000c00120000000000080011010000000010001100010000000100100200000000030010010100000028000201000000001400020001000000280001020000000050000101010000000c00010002000000040000030000000014000002010000000c00000102)

private theorem key304152832_sum : mergeRows8 32 [poly82, poly83, poly84, poly3] = poly85 := by decide +kernel

private theorem key304152832_sign : coefficientCheck8 poly85 = true := by decide +kernel

private theorem key304152832 : checkKey 304152832 = true :=
  checkSlices key304152832_slice0 key304152832_slice1 key304152832_slice2 key304152832_slice3 key304152832_sum key304152832_sign

private def poly86 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x8110000000000002a100100000000001e1000010000000010100000100000000c100000010000000601100000000000180101000000000018010001000000000c01000010000000200011000000000018001001000000000a001000100000000c00100001000000140002000000000060000101000000002400010010000000180001000100000014000002000000002e0000011000000018000001010000000a00000011)

private theorem key304152833_slice0 : cauchyMapAt8 304152833 c4Blocks d2c3Map = poly86 := (CompiledRows.c4Check 304152833).trans (by decide +kernel)

private def poly87 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x1310000100000000051000000100000005011000000000000b0100001000000007001100000000001b0010010000000005001000100000000b001000010000001b000100100000000d000001100000000500000011)

private theorem key304152833_slice1 : cauchyMapAt8 304152833 P5Blocks negD2c2Map = poly87 := (CompiledRows.P5Check 304152833).trans (by decide +kernel)

private def poly88 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7100100000000000710000010000000070011000000000007001000100000000f000101000000000700000110)

private theorem key304152833_slice2 : cauchyMapAt8 304152833 l5Blocks negL5Map = poly88 := (CompiledRows.l5Check 304152833).trans (by decide +kernel)

private theorem key304152833_slice3 : cauchyMapAt8 304152833 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152833).trans (by decide +kernel)

private def poly89 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x81100000000000022100100000000000a10000100000000081000001000000006100000010000001801010000000000180100010000000010001100000000000300100100000000030010001000000014000200000000005000010100000000080001001000000018000100010000001400000200000000180000011000000018000001010000000400000011)

private theorem key304152833_sum : mergeRows8 32 [poly86, poly87, poly88, poly3] = poly89 := by decide +kernel

private theorem key304152833_sign : coefficientCheck8 poly89 = true := by decide +kernel

private theorem key304152833 : checkKey 304152833 = true :=
  checkSlices key304152833_slice0 key304152833_slice1 key304152833_slice2 key304152833_slice3 key304152833_sum key304152833_sign

private theorem batch39 : Checked [304152834] := checkedRun (by decide +kernel)

private def poly90 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x101100000000000036100100000000001a100010000000001a1000010000000014100000100000001c100000010000000c011000000000002001010000000000140100100000000010010001000000001401000010000000100100000100000022001100000000000e0010100000000014001001000000000800100010000000160010000100000018000200000000002e00011000000000400001010000000028000100100000003c000100010000002400001100000000280000100100000008000002000000002000000110000000180000010100000020000000110000000600000002)

private theorem key304152848_slice0 : cauchyMapAt8 304152848 c4Blocks d2c3Map = poly90 := (CompiledRows.c4Check 304152848).trans (by decide +kernel)

private def poly91 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xd1000010000000007100000010000000b010010000000000b010000100000000d0010010000000007001000010000001b000110000000001b00010010)

private theorem key304152848_slice1 : cauchyMapAt8 304152848 P5Blocks negD2c2Map = poly91 := (CompiledRows.P5Check 304152848).trans (by decide +kernel)

private def poly92 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf100100000000000f100010000000000f100000100000000f001100000000000f001010000000000f00100010000000070001010000000007000100010000000700001100000000070000100100000007000001100000000700000011)

private theorem key304152848_slice2 : cauchyMapAt8 304152848 l5Blocks negL5Map = poly92 := (CompiledRows.l5Check 304152848).trans (by decide +kernel)

private theorem key304152848_slice3 : cauchyMapAt8 304152848 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152848).trans (by decide +kernel)

private def poly93 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x101100000000000026100100000000000a100010000000000c10000100000000041000001000000014100000010000000c011000000000002001010000000000080100100000000010010001000000000801000010000000100100000100000012001100000000000100101000000000060010010000000007001000100000000e001000010000001800020000000000120001100000000038000101000000000c0001001000000034000100010000001c00001100000000200000100100000008000002000000001800000110000000180000010100000018000000110000000600000002)

private theorem key304152848_sum : mergeRows8 32 [poly90, poly91, poly92, poly3] = poly93 := by decide +kernel

private theorem key304152848_sign : coefficientCheck8 poly93 = true := by decide +kernel

private theorem key304152848 : checkKey 304152848 = true :=
  checkSlices key304152848_slice0 key304152848_slice1 key304152848_slice2 key304152848_slice3 key304152848_sum key304152848_sign

private def poly94 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1610000000000000100100000000000016001000000000003c000100000000002800001000000000180000010000000040000000100000000c00000001)

private theorem key304152849_slice0 : cauchyMapAt8 304152849 c4Blocks d2c3Map = poly94 := (CompiledRows.c4Check 304152849).trans (by decide +kernel)

private theorem key304152849_slice1 : cauchyMapAt8 304152849 P5Blocks negD2c2Map = poly60 := (CompiledRows.P5Check 304152849).trans (by decide +kernel)

private def poly95 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70001000000000007000010000000000700000010)

private theorem key304152849_slice2 : cauchyMapAt8 304152849 l5Blocks negL5Map = poly95 := (CompiledRows.l5Check 304152849).trans (by decide +kernel)

private theorem key304152849_slice3 : cauchyMapAt8 304152849 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304152849).trans (by decide +kernel)

private def poly96 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x161000000000000010010000000000000e0010000000000034000100000000002000001000000000180000010000000030000000100000000c00000001)

private theorem key304152849_sum : mergeRows8 32 [poly94, poly60, poly95, poly3] = poly96 := by decide +kernel

private theorem key304152849_sign : coefficientCheck8 poly96 = true := by decide +kernel

private theorem key304152849 : checkKey 304152849 = true :=
  checkSlices key304152849_slice0 key304152849_slice1 key304152849_slice2 key304152849_slice3 key304152849_sum key304152849_sign

private theorem batch42 : Checked [304152850, 304152864, 304152865] := checkedRun (by decide +kernel)

private def poly97 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x6200000000000000610100000000000181001000000000014100001000000000a1000000100000012001100000000000c00100100000000060010000100000018000101000000000c0001000100000006000002000000000c00000101)

private theorem key304153088_slice0 : cauchyMapAt8 304153088 c4Blocks d2c3Map = poly97 := (CompiledRows.c4Check 304153088).trans (by decide +kernel)

private def poly98 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb1000010000000005100000010000000b001001000000000500100001)

private theorem key304153088_slice1 : cauchyMapAt8 304153088 P5Blocks negD2c2Map = poly98 := (CompiledRows.P5Check 304153088).trans (by decide +kernel)

private theorem key304153088_slice2 : cauchyMapAt8 304153088 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 304153088).trans (by decide +kernel)

private theorem key304153088_slice3 : cauchyMapAt8 304153088 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304153088).trans (by decide +kernel)

private def poly99 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x6200000000000000610100000000000181001000000000008100001000000000410000001000000120011000000000018000101000000000c0001000100000006000002000000000c00000101)

private theorem key304153088_sum : mergeRows8 32 [poly97, poly98, poly3, poly3] = poly99 := by decide +kernel

private theorem key304153088_sign : coefficientCheck8 poly99 = true := by decide +kernel

private theorem key304153088 : checkKey 304153088 = true :=
  checkSlices key304153088_slice0 key304153088_slice1 key304153088_slice2 key304153088_slice3 key304153088_sum key304153088_sign

private theorem batch44 : Checked [304153089, 304153104, 304153105] := checkedRun (by decide +kernel)

private def poly100 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x120210000000000018020001000000000c0200000100000030011100000000004801100100000000300110000100000050010101000000002801010001000000300100020000000060010001010000000c010000020000000c0012000000000044001101000000002e001100010000001e001002000000003c001001010000000c0010000200000018000201000000000c00020001000000300001020000000060000101010000000c00010002000000080000030000000028000002010000001800000102)

private theorem key304156672_slice0 : cauchyMapAt8 304156672 c4Blocks d2c3Map = poly100 := (CompiledRows.c4Check 304156672).trans (by decide +kernel)

private def poly101 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x270110010000000013011000010000001b001101000000000d001100010000001b0010020000000037001001010000000b00100002)

private theorem key304156672_slice1 : cauchyMapAt8 304156672 P5Blocks negD2c2Map = poly101 := (CompiledRows.P5Check 304156672).trans (by decide +kernel)

private def poly102 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xf01100100000000070110000100000007010002000000000f010001010000000f00110100000000070011000100000007000102000000000f00010101)

private theorem key304156672_slice2 : cauchyMapAt8 304156672 l5Blocks negL5Map = poly102 := (CompiledRows.l5Check 304156672).trans (by decide +kernel)

private theorem key304156672_slice3 : cauchyMapAt8 304156672 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156672).trans (by decide +kernel)

private def poly103 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x120210000000000018020001000000000c0200000100000030011100000000001001100100000000140110000100000050010101000000002801010001000000280100020000000050010001010000000c010000020000000c00120000000000180011010000000018001100010000000200100200000000040010010100000018000201000000000c00020001000000280001020000000050000101010000000c00010002000000080000030000000028000002010000001800000102)

private theorem key304156672_sum : mergeRows8 32 [poly100, poly101, poly102, poly3] = poly103 := by decide +kernel

private theorem key304156672_sign : coefficientCheck8 poly103 = true := by decide +kernel

private theorem key304156672 : checkKey 304156672 = true :=
  checkSlices key304156672_slice0 key304156672_slice1 key304156672_slice2 key304156672_slice3 key304156672_sum key304156672_sign

private def poly104 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc02000000000000300110000000000028010100000000006001000100000000240100001000000018010000010000002e001100000000003c001001000000001a0010001000000018001000010000000c000200000000006000010100000000240001001000000018000100010000002800000200000000440000011000000030000001010000001400000011)

private theorem key304156673_slice0 : cauchyMapAt8 304156673 c4Blocks d2c3Map = poly104 := (CompiledRows.c4Check 304156673).trans (by decide +kernel)

private def poly105 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x13011000000000001b010000100000000d001100000000003700100100000000110010001000000017001000010000001b000100100000001b000001100000000b00000011)

private theorem key304156673_slice1 : cauchyMapAt8 304156673 P5Blocks negD2c2Map = poly105 := (CompiledRows.P5Check 304156673).trans (by decide +kernel)

private def poly106 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7011000000000000f0100010000000007001100000000000f001000100000000f000101000000000f00000110)

private theorem key304156673_slice2 : cauchyMapAt8 304156673 l5Blocks negL5Map = poly106 := (CompiledRows.l5Check 304156673).trans (by decide +kernel)

private theorem key304156673_slice3 : cauchyMapAt8 304156673 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156673).trans (by decide +kernel)

private def poly107 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc02000000000000140110000000000028010100000000005001000100000000080100001000000018010000010000001800110000000000040010010000000007001000100000000c000200000000005000010100000000080001001000000018000100010000002800000200000000180000011000000030000001010000000800000011)

private theorem key304156673_sum : mergeRows8 32 [poly104, poly105, poly106, poly3] = poly107 := by decide +kernel

private theorem key304156673_sign : coefficientCheck8 poly107 = true := by decide +kernel

private theorem key304156673 : checkKey 304156673 = true :=
  checkSlices key304156673_slice0 key304156673_slice1 key304156673_slice2 key304156673_slice3 key304156673_sum key304156673_sign

private theorem batch47 : Checked [304156674] := checkedRun (by decide +kernel)

private def poly108 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x1802000000000000480110000000000050010100000000003601001000000000600100010000000030010000100000006001000001000000440011000000000028001010000000003c001001000000001c001000100000003c00100001000000180002000000000036000110000000006000010100000000300001001000000060000100010000003c00001100000000440000100100000018000002000000003400000110000000500000010100000034000000110000001800000002)

private theorem key304156688_slice0 : cauchyMapAt8 304156688 c4Blocks d2c3Map = poly108 := (CompiledRows.c4Check 304156688).trans (by decide +kernel)

private def poly109 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x27011000000000001b0100100000000037010000100000001b0011000000000037001001000000000b0010001000000037001000010000001b0001100000000037000100100000001b000001100000001b00000011)

private theorem key304156688_slice1 : cauchyMapAt8 304156688 P5Blocks negD2c2Map = poly109 := (CompiledRows.P5Check 304156688).trans (by decide +kernel)

private def poly110 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf011000000000000f010001000000000f010000010000000f001100000000001f001010000000001f001000100000000f000101000000000f000100010000000f000011000000000f000010010000000f000001100000000f00000011)

private theorem key304156688_slice2 : cauchyMapAt8 304156688 l5Blocks negL5Map = poly110 := (CompiledRows.l5Check 304156688).trans (by decide +kernel)

private theorem key304156688_slice3 : cauchyMapAt8 304156688 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156688).trans (by decide +kernel)

private def poly111 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x1802000000000000100110000000000050010100000000001a010010000000005001000100000000070100001000000050010000010000001800110000000000080010100000000004001001000000000f00100010000000040010000100000018000200000000001a000110000000005000010100000000070001001000000050000100010000002c00001100000000340000100100000018000002000000000800000110000000500000010100000008000000110000001800000002)

private theorem key304156688_sum : mergeRows8 32 [poly108, poly109, poly110, poly3] = poly111 := by decide +kernel

private theorem key304156688_sign : coefficientCheck8 poly111 = true := by decide +kernel

private theorem key304156688 : checkKey 304156688 = true :=
  checkSlices key304156688_slice0 key304156688_slice1 key304156688_slice2 key304156688_slice3 key304156688_sum key304156688_sign

private def poly112 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x60010000000000003c0010000000000060000100000000004400001000000000500000010000000078000000100000003000000001)

private theorem key304156689_slice0 : cauchyMapAt8 304156689 c4Blocks d2c3Map = poly112 := (CompiledRows.c4Check 304156689).trans (by decide +kernel)

private def poly113 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x37001000000000003700000010)

private theorem key304156689_slice1 : cauchyMapAt8 304156689 P5Blocks negD2c2Map = poly113 := (CompiledRows.P5Check 304156689).trans (by decide +kernel)

private def poly114 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf010000000000000f000100000000000f000010000000001f00000010)

private theorem key304156689_slice2 : cauchyMapAt8 304156689 l5Blocks negL5Map = poly114 := (CompiledRows.l5Check 304156689).trans (by decide +kernel)

private theorem key304156689_slice3 : cauchyMapAt8 304156689 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156689).trans (by decide +kernel)

private def poly115 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x5001000000000000040010000000000050000100000000003400001000000000500000010000000020000000100000003000000001)

private theorem key304156689_sum : mergeRows8 32 [poly112, poly113, poly114, poly3] = poly115 := by decide +kernel

private theorem key304156689_sign : coefficientCheck8 poly115 = true := by decide +kernel

private theorem key304156689 : checkKey 304156689 = true :=
  checkSlices key304156689_slice0 key304156689_slice1 key304156689_slice2 key304156689_slice3 key304156689_sum key304156689_sign

private theorem batch50 : Checked [304156690] := checkedRun (by decide +kernel)

private def poly116 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x30010000000000001e0010000000000030000100000000003c00001000000000180000010000000034000000100000002800000001)

private theorem key304156704_slice0 : cauchyMapAt8 304156704 c4Blocks d2c3Map = poly116 := (CompiledRows.c4Check 304156704).trans (by decide +kernel)

private def poly117 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1b001000000000001b00000010)

private theorem key304156704_slice1 : cauchyMapAt8 304156704 P5Blocks negD2c2Map = poly117 := (CompiledRows.P5Check 304156704).trans (by decide +kernel)

private theorem key304156704_slice2 : cauchyMapAt8 304156704 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 304156704).trans (by decide +kernel)

private theorem key304156704_slice3 : cauchyMapAt8 304156704 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156704).trans (by decide +kernel)

private def poly118 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x2801000000000000020010000000000028000100000000002c00001000000000180000010000000008000000100000002800000001)

private theorem key304156704_sum : mergeRows8 32 [poly116, poly117, poly7, poly3] = poly118 := by decide +kernel

private theorem key304156704_sign : coefficientCheck8 poly118 = true := by decide +kernel

private theorem key304156704 : checkKey 304156704 = true :=
  checkSlices key304156704_slice0 key304156704_slice1 key304156704_slice2 key304156704_slice3 key304156704_sum key304156704_sign

private theorem batch52 : Checked [304156705, 304156720] := checkedRun (by decide +kernel)

private def poly119 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x18110000000000001e10100000000000301001000000000044100001000000002e10000001000000360110000000000030010001000000001801000001000000120020000000000048001100000000007000100100000000500010000100000050000101000000002800010001000000300000020000000060000001010000000c00000002)

private theorem key304156928_slice0 : cauchyMapAt8 304156928 c4Blocks d2c3Map = poly119 := (CompiledRows.c4Check 304156928).trans (by decide +kernel)

private def poly120 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x11101000000000001b100001000000000d1000000100000037001001000000001b00100001)

private theorem key304156928_slice1 : cauchyMapAt8 304156928 P5Blocks negD2c2Map = poly120 := (CompiledRows.P5Check 304156928).trans (by decide +kernel)

private def poly121 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x17101000000000000f10000100000000071000000100000017002000000000001f001001000000000f0010000100000007000002000000000f00000101)

private theorem key304156928_slice2 : cauchyMapAt8 304156928 l5Blocks negL5Map = poly121 := (CompiledRows.l5Check 304156928).trans (by decide +kernel)

private theorem key304156928_slice3 : cauchyMapAt8 304156928 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156928).trans (by decide +kernel)

private def poly122 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x18110000000000000b10100000000000301001000000000018100001000000001810000001000000360110000000000030010001000000001801000001000000050020000000000048001100000000001800100100000000240010000100000050000101000000002800010001000000280000020000000050000001010000000c00000002)

private theorem key304156928_sum : mergeRows8 32 [poly119, poly120, poly121, poly3] = poly122 := by decide +kernel

private theorem key304156928_sign : coefficientCheck8 poly122 = true := by decide +kernel

private theorem key304156928 : checkKey 304156928 = true :=
  checkSlices key304156928_slice0 key304156928_slice1 key304156928_slice2 key304156928_slice3 key304156928_sum key304156928_sign

private def poly123 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x2a10000000000000180100000000000050001000000000002800010000000000600000010000000024000000100000001800000001)

private theorem key304156929_slice0 : cauchyMapAt8 304156929 c4Blocks d2c3Map = poly123 := (CompiledRows.c4Check 304156929).trans (by decide +kernel)

private theorem key304156929_slice1 : cauchyMapAt8 304156929 P5Blocks negD2c2Map = poly117 := (CompiledRows.P5Check 304156929).trans (by decide +kernel)

private def poly124 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x7100000000000000f001000000000000f00000100)

private theorem key304156929_slice2 : cauchyMapAt8 304156929 l5Blocks negL5Map = poly124 := (CompiledRows.l5Check 304156929).trans (by decide +kernel)

private theorem key304156929_slice3 : cauchyMapAt8 304156929 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156929).trans (by decide +kernel)

private def poly125 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x2210000000000000180100000000000024001000000000002800010000000000500000010000000008000000100000001800000001)

private theorem key304156929_sum : mergeRows8 32 [poly123, poly117, poly124, poly3] = poly125 := by decide +kernel

private theorem key304156929_sign : coefficientCheck8 poly125 = true := by decide +kernel

private theorem key304156929 : checkKey 304156929 = true :=
  checkSlices key304156929_slice0 key304156929_slice1 key304156929_slice2 key304156929_slice3 key304156929_sum key304156929_sign

private theorem batch55 : Checked [304156930] := checkedRun (by decide +kernel)

private def poly126 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x36100000000000002001000000000000540010000000000030000100000000002800001000000000400000010000000028000000100000003c00000001)

private theorem key304156944_slice0 : cauchyMapAt8 304156944 c4Blocks d2c3Map = poly126 := (CompiledRows.c4Check 304156944).trans (by decide +kernel)

private theorem key304156944_slice1 : cauchyMapAt8 304156944 P5Blocks negD2c2Map = poly117 := (CompiledRows.P5Check 304156944).trans (by decide +kernel)

private def poly127 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf100000000000000f0010000000000007000001000000000700000001)

private theorem key304156944_slice2 : cauchyMapAt8 304156944 l5Blocks negL5Map = poly127 := (CompiledRows.l5Check 304156944).trans (by decide +kernel)

private theorem key304156944_slice3 : cauchyMapAt8 304156944 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304156944).trans (by decide +kernel)

private def poly128 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x2610000000000000200100000000000028001000000000003000010000000000280000100000000038000001000000000c000000100000003400000001)

private theorem key304156944_sum : mergeRows8 32 [poly126, poly117, poly127, poly3] = poly128 := by decide +kernel

private theorem key304156944_sign : coefficientCheck8 poly128 = true := by decide +kernel

private theorem key304156944 : checkKey 304156944 = true :=
  checkSlices key304156944_slice0 key304156944_slice1 key304156944_slice2 key304156944_slice3 key304156944_sum key304156944_sign

private theorem batch57 : Checked [304156945, 304156960, 304157184, 304157185, 304157200] := checkedRun (by decide +kernel)

private def poly129 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x3001100000000000280100010000000014010000010000001200200000000000180011000000000044001001000000002e0010000100000018000101000000000c00010001000000180000020000000030000001010000000600000002)

private theorem key304160768_slice0 : cauchyMapAt8 304160768 c4Blocks d2c3Map = poly129 := (CompiledRows.c4Check 304160768).trans (by decide +kernel)

private def poly130 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1b001001000000000d00100001)

private theorem key304160768_slice1 : cauchyMapAt8 304160768 P5Blocks negD2c2Map = poly130 := (CompiledRows.P5Check 304160768).trans (by decide +kernel)

private def poly131 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb002000000000000f00100100000000070010000100000003000002000000000700000101)

private theorem key304160768_slice2 : cauchyMapAt8 304160768 l5Blocks negL5Map = poly131 := (CompiledRows.l5Check 304160768).trans (by decide +kernel)

private theorem key304160768_slice3 : cauchyMapAt8 304160768 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304160768).trans (by decide +kernel)

private def poly132 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x300110000000000028010001000000001401000001000000060020000000000018001100000000001800100100000000180010000100000018000101000000000c00010001000000140000020000000028000001010000000600000002)

private theorem key304160768_sum : mergeRows8 32 [poly129, poly130, poly131, poly3] = poly132 := by decide +kernel

private theorem key304160768_sign : coefficientCheck8 poly132 = true := by decide +kernel

private theorem key304160768 : checkKey 304160768 = true :=
  checkSlices key304160768_slice0 key304160768_slice1 key304160768_slice2 key304160768_slice3 key304160768_sum key304160768_sign

private theorem batch59 : Checked [304160769, 304160770] := checkedRun (by decide +kernel)

private def poly133 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x2801000000000000440010000000000018000100000000001800001000000000300000010000000018000000100000003000000001)

private theorem key304160784_slice0 : cauchyMapAt8 304160784 c4Blocks d2c3Map = poly133 := (CompiledRows.c4Check 304160784).trans (by decide +kernel)

private theorem key304160784_slice1 : cauchyMapAt8 304160784 P5Blocks negD2c2Map = poly117 := (CompiledRows.P5Check 304160784).trans (by decide +kernel)

private def poly134 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf0010000000000007000001000000000700000001)

private theorem key304160784_slice2 : cauchyMapAt8 304160784 l5Blocks negL5Map = poly134 := (CompiledRows.l5Check 304160784).trans (by decide +kernel)

private theorem key304160784_slice3 : cauchyMapAt8 304160784 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 304160784).trans (by decide +kernel)

private def poly135 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x2801000000000000180010000000000018000100000000001800001000000000280000010000000003000000100000002800000001)

private theorem key304160784_sum : mergeRows8 32 [poly133, poly117, poly134, poly3] = poly135 := by decide +kernel

private theorem key304160784_sign : coefficientCheck8 poly135 = true := by decide +kernel

private theorem key304160784 : checkKey 304160784 = true :=
  checkSlices key304160784_slice0 key304160784_slice1 key304160784_slice2 key304160784_slice3 key304160784_sum key304160784_sign

private theorem batch61 : Checked [304160785, 304160800, 304161024, 304161025, 304161040] := checkedRun (by decide +kernel)

private theorem batch62 : Checked [304164864, 304164865, 304164880, 304218112, 304218113] := checkedRun (by decide +kernel)

private theorem batch63 : Checked [304218114, 304218128, 304218129, 304218144, 304218368] := checkedRun (by decide +kernel)

private theorem batch64 : Checked [304218369, 304218370, 304218384, 304218385, 304222208] := checkedRun (by decide +kernel)

private theorem batch65 : Checked [304222209, 304222210, 304222224, 304222225, 304222240] := checkedRun (by decide +kernel)

private theorem batch66 : Checked [304222464, 304222465, 304222480, 304226304, 304226305] := checkedRun (by decide +kernel)

private theorem batch67 : Checked [304226320, 305135616, 305135617] := checkedRun (by decide +kernel)

private def poly136 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x6010200000000000801011000000000180101010000000004010100100000000c010100010000000a010011000000000601001001000000060100020000000006010001100000000c01000101000000040100001100000002000300000000000800021000000000180002010000000004000200100000000c000200010000001e0001110000000012000110010000001200010200000000120001011000000024000101010000000c000100110000000800001200000000180000110100000008000002100000001000000111)

private theorem key305135632_slice0 : cauchyMapAt8 305135632 c4Blocks d2c3Map = poly136 := (CompiledRows.c4Check 305135632).trans (by decide +kernel)

private def poly137 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x70101100000000007010100100000000301001100000000050100100100000003010001100000000301000011000000070002100000000007000200100000000b0001110000000011000110010000000b000101100000000b00010011)

private theorem key305135632_slice1 : cauchyMapAt8 305135632 P5Blocks negD2c2Map = poly137 := (CompiledRows.P5Check 305135632).trans (by decide +kernel)

private def poly138 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7010101000000000301001100000000030100011000000007000201000000000b000111000000000b00010110)

private theorem key305135632_slice2 : cauchyMapAt8 305135632 l5Blocks negL5Map = poly138 := (CompiledRows.l5Check 305135632).trans (by decide +kernel)

private theorem key305135632_slice3 : cauchyMapAt8 305135632 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305135632).trans (by decide +kernel)

private def poly139 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x601020000000000100101010000000003010100100000000c010100010000000201001100000000060100020000000001010001100000000c010001010000000200030000000000100002010000000003000200100000000c0002000100000006000111000000001200010200000000050001011000000024000101010000000800001200000000180000110100000008000002100000001000000111)

private theorem key305135632_sum : mergeRows8 32 [poly136, poly137, poly138, poly3] = poly139 := by decide +kernel

private theorem key305135632_sign : coefficientCheck8 poly139 = true := by decide +kernel

private theorem key305135632 : checkKey 305135632 = true :=
  checkSlices key305135632_slice0 key305135632_slice1 key305135632_slice2 key305135632_slice3 key305135632_sum key305135632_sign

private def poly140 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xc0101000000000006010010000000000c010001000000000a010000100000000c00020000000000120001100000000024000101000000001e000100100000001800001100000000080000101000000020000001100000000800000020)

private theorem key305135633_slice0 : cauchyMapAt8 305135633 c4Blocks d2c3Map = poly140 := (CompiledRows.c4Check 305135633).trans (by decide +kernel)

private def poly141 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5010010000000000501000010000000110001100000000011000100100000000700001010)

private theorem key305135633_slice1 : cauchyMapAt8 305135633 P5Blocks negD2c2Map = poly141 := (CompiledRows.P5Check 305135633).trans (by decide +kernel)

private theorem key305135633_slice2 : cauchyMapAt8 305135633 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 305135633).trans (by decide +kernel)

private theorem key305135633_slice3 : cauchyMapAt8 305135633 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305135633).trans (by decide +kernel)

private def poly142 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xc010100000000000c0100010000000004010000100000000c0002000000000024000101000000000c00010010000000180000110000000020000001100000000800000020)

private theorem key305135633_sum : mergeRows8 32 [poly140, poly141, poly3, poly3] = poly142 := by decide +kernel

private theorem key305135633_sign : coefficientCheck8 poly142 = true := by decide +kernel

private theorem key305135633 : checkKey 305135633 = true :=
  checkSlices key305135633_slice0 key305135633_slice1 key305135633_slice2 key305135633_slice3 key305135633_sum key305135633_sign

private def poly143 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc010100000000000a010010000000000601000100000000060100001000000006010000010000000c000200000000001e00011000000000120001010000000012000100100000001200010001000000080000200000000010000011000000000800001010000000180000100100000010000001100000001000000011)

private theorem key305135648_slice0 : cauchyMapAt8 305135648 c4Blocks d2c3Map = poly143 := (CompiledRows.c4Check 305135648).trans (by decide +kernel)

private def poly144 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x30100100000000003010000100000000b000110000000000b00010010)

private theorem key305135648_slice1 : cauchyMapAt8 305135648 P5Blocks negD2c2Map = poly144 := (CompiledRows.P5Check 305135648).trans (by decide +kernel)

private def poly145 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x3010100000000000301001000000000030100001000000003000200000000000b000110000000000b0001001000000007000020000000000f000010100000000700000020)

private theorem key305135648_slice2 : cauchyMapAt8 305135648 l5Blocks negL5Map = poly145 := (CompiledRows.l5Check 305135648).trans (by decide +kernel)

private theorem key305135648_slice3 : cauchyMapAt8 305135648 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305135648).trans (by decide +kernel)

private def poly146 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x801010000000000020100100000000006010001000000000101000010000000060100000100000008000200000000000600011000000000120001010000000005000100100000001200010001000000100000110000000007000010100000001800001001000000100000011000000007000000200000001000000011)

private theorem key305135648_sum : mergeRows8 32 [poly143, poly144, poly145, poly3] = poly146 := by decide +kernel

private theorem key305135648_sign : coefficientCheck8 poly146 = true := by decide +kernel

private theorem key305135648 : checkKey 305135648 = true :=
  checkSlices key305135648_slice0 key305135648_slice1 key305135648_slice2 key305135648_slice3 key305135648_sum key305135648_sign

private theorem batch71 : Checked [305135649, 305135664] := checkedRun (by decide +kernel)

private def poly147 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x2100200000000000a1001010000000006100100010000000410000200000000061000010100000002001200000000000a0011010000000006001100010000000400100200000000060010010100000006000201000000000c000102000000000c0001010100000002000003000000000600000201)

private theorem key305135872_slice0 : cauchyMapAt8 305135872 c4Blocks d2c3Map = poly147 := (CompiledRows.c4Check 305135872).trans (by decide +kernel)

private def poly148 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31001010000000003100002000000000510000101000000030011010000000003001002000000000500100101)

private theorem key305135872_slice1 : cauchyMapAt8 305135872 P5Blocks negD2c2Map = poly148 := (CompiledRows.P5Check 305135872).trans (by decide +kernel)

private def poly149 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31001010000000003001101000000000300010200)

private theorem key305135872_slice2 : cauchyMapAt8 305135872 l5Blocks negL5Map = poly149 := (CompiledRows.l5Check 305135872).trans (by decide +kernel)

private theorem key305135872_slice3 : cauchyMapAt8 305135872 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305135872).trans (by decide +kernel)

private def poly150 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x21002000000000002100101000000000610010001000000020012000000000002001101000000000600110001000000060002010000000008000102000000000c0001010100000002000003000000000600000201)

private theorem key305135872_sum : mergeRows8 32 [poly147, poly148, poly149, poly3] = poly150 := by decide +kernel

private theorem key305135872_sign : coefficientCheck8 poly150 = true := by decide +kernel

private theorem key305135872 : checkKey 305135872 = true :=
  checkSlices key305135872_slice0 key305135872_slice1 key305135872_slice2 key305135872_slice3 key305135872_sum key305135872_sign

private theorem batch73 : Checked [305135873] := checkedRun (by decide +kernel)

private def poly151 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x81001000000000004100010000000000610000100000000021000001000000006100000010000000800110000000000040010100000000006001001000000000200100010000000060010000100000004000200000000000600011000000000100001010000000004000100100000000600010001000000080000110000000006000010010000000400000200000000060000011000000006000001010000000400000011)

private theorem key305135888_slice0 : cauchyMapAt8 305135888 c4Blocks d2c3Map = poly151 := (CompiledRows.c4Check 305135888).trans (by decide +kernel)

private def poly152 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000030010010000000003000110000000000300010010)

private theorem key305135888_slice1 : cauchyMapAt8 305135888 P5Blocks negD2c2Map = poly152 := (CompiledRows.P5Check 305135888).trans (by decide +kernel)

private def poly153 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x31001000000000003100010000000000310000010000000030011000000000003001010000000000300100010000000030001010000000003000011000000000300000110)

private theorem key305135888_slice2 : cauchyMapAt8 305135888 l5Blocks negL5Map = poly153 := (CompiledRows.l5Check 305135888).trans (by decide +kernel)

private theorem key305135888_slice3 : cauchyMapAt8 305135888 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305135888).trans (by decide +kernel)

private def poly154 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x4100100000000000210000100000000011000001000000006100000010000000400110000000000020010010000000001001000100000000600100001000000040002000000000002000110000000000c000101000000000600010001000000040000110000000006000010010000000400000200000000020000011000000006000001010000000400000011)

private theorem key305135888_sum : mergeRows8 32 [poly151, poly152, poly153, poly3] = poly154 := by decide +kernel

private theorem key305135888_sign : coefficientCheck8 poly154 = true := by decide +kernel

private theorem key305135888 : checkKey 305135888 = true :=
  checkSlices key305135888_slice0 key305135888_slice1 key305135888_slice2 key305135888_slice3 key305135888_sum key305135888_sign

private theorem batch75 : Checked [305135889, 305135904] := checkedRun (by decide +kernel)

private def poly155 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x4011100000000000a0110010000000006011000010000000c010101000000000c010002000000000c01000101000000020012000000000014001101000000000c001100010000000c00100200000000120010010100000006000201000000001800010200000000180001010100000006000003000000001200000201)

private theorem key305139712_slice0 : cauchyMapAt8 305139712 c4Blocks d2c3Map = poly155 := (CompiledRows.c4Check 305139712).trans (by decide +kernel)

private def poly156 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x30110010000000007001101000000000b001002000000001100100101)

private theorem key305139712_slice1 : cauchyMapAt8 305139712 P5Blocks negD2c2Map = poly156 := (CompiledRows.P5Check 305139712).trans (by decide +kernel)

private def poly157 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100100000000030100020000000007001101000000000700010200)

private theorem key305139712_slice2 : cauchyMapAt8 305139712 l5Blocks negL5Map = poly157 := (CompiledRows.l5Check 305139712).trans (by decide +kernel)

private theorem key305139712_slice3 : cauchyMapAt8 305139712 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305139712).trans (by decide +kernel)

private def poly158 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x401110000000000020110010000000006011000010000000c0101010000000008010002000000000c01000101000000020012000000000004001101000000000c0011000100000006000201000000001000010200000000180001010100000006000003000000001200000201)

private theorem key305139712_sum : mergeRows8 32 [poly155, poly156, poly157, poly3] = poly158 := by decide +kernel

private theorem key305139712_sign : coefficientCheck8 poly158 = true := by decide +kernel

private theorem key305139712 : checkKey 305139712 = true :=
  checkSlices key305139712_slice0 key305139712_slice1 key305139712_slice2 key305139712_slice3 key305139712_sum key305139712_sign

private theorem batch77 : Checked [305139713] := checkedRun (by decide +kernel)

private def poly159 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xa011000000000000c010100000000000601001000000000180100010000000004010000100000000c0100000100000014001100000000000c0010100000000018001001000000000600100010000000120010000100000006000200000000000c00011000000000300001010000000008000100100000001800010001000000180000110000000012000010010000001200000200000000120000011000000024000001010000000c00000011)

private theorem key305139728_slice0 : cauchyMapAt8 305139728 c4Blocks d2c3Map = poly159 := (CompiledRows.c4Check 305139728).trans (by decide +kernel)

private def poly160 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3011000000000000301001000000000070100001000000007001100000000001700100100000000110010000100000007000110000000000f000100100000000b000001100000000b00000011)

private theorem key305139728_slice1 : cauchyMapAt8 305139728 P5Blocks negD2c2Map = poly160 := (CompiledRows.P5Check 305139728).trans (by decide +kernel)

private def poly161 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x301100000000000070100010000000007001100000000000b001010000000000b001000100000000f000101000000000b000011000000000b00000110)

private theorem key305139728_slice2 : cauchyMapAt8 305139728 l5Blocks negL5Map = poly161 := (CompiledRows.l5Check 305139728).trans (by decide +kernel)

private theorem key305139728_slice3 : cauchyMapAt8 305139728 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305139728).trans (by decide +kernel)

private def poly162 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x2011000000000000c010100000000000201001000000000100100010000000003010000100000000c0100000100000004001100000000000500100010000000060002000000000004000110000000002000010100000000070001001000000018000100010000000c000011000000001200001001000000120000020000000005000001100000002400000101)

private theorem key305139728_sum : mergeRows8 32 [poly159, poly160, poly161, poly3] = poly162 := by decide +kernel

private theorem key305139728_sign : coefficientCheck8 poly162 = true := by decide +kernel

private theorem key305139728 : checkKey 305139728 = true :=
  checkSlices key305139728_slice0 key305139728_slice1 key305139728_slice2 key305139728_slice3 key305139728_sum key305139728_sign

private theorem batch79 : Checked [305139729] := checkedRun (by decide +kernel)

private def poly163 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xc010000000000000c0010000000000018000100000000001800001000000000120000010000000012000000100000001200000001)

private theorem key305139744_slice0 : cauchyMapAt8 305139744 c4Blocks d2c3Map = poly163 := (CompiledRows.c4Check 305139744).trans (by decide +kernel)

private def poly164 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb001000000000000b00000010)

private theorem key305139744_slice1 : cauchyMapAt8 305139744 P5Blocks negD2c2Map = poly164 := (CompiledRows.P5Check 305139744).trans (by decide +kernel)

private def poly165 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x30100000000000007000100000000000b000010000000000b00000010)

private theorem key305139744_slice2 : cauchyMapAt8 305139744 l5Blocks negL5Map = poly165 := (CompiledRows.l5Check 305139744).trans (by decide +kernel)

private theorem key305139744_slice3 : cauchyMapAt8 305139744 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305139744).trans (by decide +kernel)

private def poly166 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x80100000000000010000100000000000c00001000000000120000010000000005000000100000001200000001)

private theorem key305139744_sum : mergeRows8 32 [poly163, poly164, poly165, poly3] = poly166 := by decide +kernel

private theorem key305139744_sign : coefficientCheck8 poly166 = true := by decide +kernel

private theorem key305139744 : checkKey 305139744 = true :=
  checkSlices key305139744_slice0 key305139744_slice1 key305139744_slice2 key305139744_slice3 key305139744_sum key305139744_sign

private theorem batch81 : Checked [305139745, 305139760] := checkedRun (by decide +kernel)

private def poly167 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x41010000000000004100100000000000a1000010000000006100000010000000400200000000000080011000000000014001001000000000c001000010000000c000101000000000c000002000000000c00000101)

private theorem key305139968_slice0 : cauchyMapAt8 305139968 c4Blocks d2c3Map = poly167 := (CompiledRows.c4Check 305139968).trans (by decide +kernel)

private def poly168 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3100001000000000700100100)

private theorem key305139968_slice1 : cauchyMapAt8 305139968 P5Blocks negD2c2Map = poly168 := (CompiledRows.P5Check 305139968).trans (by decide +kernel)

private def poly169 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3101000000000000310000100000000030020000000000007001001000000000300000200)

private theorem key305139968_slice2 : cauchyMapAt8 305139968 l5Blocks negL5Map = poly169 := (CompiledRows.l5Check 305139968).trans (by decide +kernel)

private theorem key305139968_slice3 : cauchyMapAt8 305139968 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305139968).trans (by decide +kernel)

private def poly170 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x41001000000000002100001000000000610000001000000080011000000000004001001000000000c001000010000000c0001010000000008000002000000000c00000101)

private theorem key305139968_sum : mergeRows8 32 [poly167, poly168, poly169, poly3] = poly170 := by decide +kernel

private theorem key305139968_sign : coefficientCheck8 poly170 = true := by decide +kernel

private theorem key305139968 : checkKey 305139968 = true :=
  checkSlices key305139968_slice0 key305139968_slice1 key305139968_slice2 key305139968_slice3 key305139968_sum key305139968_sign

private theorem batch83 : Checked [305139969, 305139984, 305139985, 305140000, 305143808] := checkedRun (by decide +kernel)

private theorem batch84 : Checked [305143809] := checkedRun (by decide +kernel)

private def poly171 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x601000000000000140010000000000006000100000000000400001000000000180000010000000004000000100000000c00000001)

private theorem key305143824_slice0 : cauchyMapAt8 305143824 c4Blocks d2c3Map = poly171 := (CompiledRows.c4Check 305143824).trans (by decide +kernel)

private theorem key305143824_slice1 : cauchyMapAt8 305143824 P5Blocks negD2c2Map = poly60 := (CompiledRows.P5Check 305143824).trans (by decide +kernel)

private theorem key305143824_slice2 : cauchyMapAt8 305143824 l5Blocks negL5Map = poly61 := (CompiledRows.l5Check 305143824).trans (by decide +kernel)

private theorem key305143824_slice3 : cauchyMapAt8 305143824 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 305143824).trans (by decide +kernel)

private def poly172 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x601000000000000040010000000000006000100000000000400001000000000100000010000000003000000100000000c00000001)

private theorem key305143824_sum : mergeRows8 32 [poly171, poly60, poly61, poly3] = poly172 := by decide +kernel

private theorem key305143824_sign : coefficientCheck8 poly172 = true := by decide +kernel

private theorem key305143824 : checkKey 305143824 = true :=
  checkSlices key305143824_slice0 key305143824_slice1 key305143824_slice2 key305143824_slice3 key305143824_sum key305143824_sign

private theorem batch86 : Checked [305143825, 305143840, 305144064, 305144080, 305147904] := checkedRun (by decide +kernel)

private theorem batch87 : Checked [305147920, 305201152, 305201153, 305201168, 305201169] := checkedRun (by decide +kernel)

private theorem batch88 : Checked [305201184, 305201408, 305201409, 305201424, 305201425] := checkedRun (by decide +kernel)

private theorem batch89 : Checked [305205248, 305205249, 305205264, 305205265, 305205280] := checkedRun (by decide +kernel)

private theorem batch90 : Checked [305205504, 305205505, 305205520, 305209344, 305209345] := checkedRun (by decide +kernel)

private theorem batch91 : Checked [305209360] := checkedRun (by decide +kernel)

private def poly173 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x40401010000000002040002000000000c030201000000001803010200000000100301010100000004030003000000000803000201000000080203010000000024020202000000001802020101000000180201030000000030020102010000000202000400000000080200030100000008010302000000000c01020300000000180102020100000004010104000000001001010301)

private theorem key318767104_slice0 : cauchyMapAt8 318767104 c4Blocks d2c3Map = poly173 := (CompiledRows.c4Check 318767104).trans (by decide +kernel)

private theorem key318767104_slice1 : cauchyMapAt8 318767104 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 318767104).trans (by decide +kernel)

private def poly174 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7030102000000000b0202020000000007020103000000000f02010201)

private theorem key318767104_slice2 : cauchyMapAt8 318767104 l5Blocks negL5Map = poly174 := (CompiledRows.l5Check 318767104).trans (by decide +kernel)

private theorem key318767104_slice3 : cauchyMapAt8 318767104 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767104).trans (by decide +kernel)

private def poly175 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x40401010000000002040002000000000c030201000000001003010200000000100301010100000004030003000000000803000201000000080203010000000018020202000000001802020101000000100201030000000020020102010000000202000400000000080200030100000008010302000000000c01020300000000180102020100000004010104000000001001010301)

private theorem key318767104_sum : mergeRows8 32 [poly173, poly3, poly174, poly3] = poly175 := by decide +kernel

private theorem key318767104_sign : coefficientCheck8 poly175 = true := by decide +kernel

private theorem key318767104 : checkKey 318767104 = true :=
  checkSlices key318767104_slice0 key318767104_slice1 key318767104_slice2 key318767104_slice3 key318767104_sum key318767104_sign

private def poly176 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x10030101000000000403010010000000080300020000000006030001100000001802020100000000060202001000000030020102000000002002010110000000080200030000000010020002100000001801020200000000120102011000000010010103000000002001010210000000060100031000000006000202100000000400010310)

private theorem key318767105_slice0 : cauchyMapAt8 318767105 c4Blocks d2c3Map = poly176 := (CompiledRows.c4Check 318767105).trans (by decide +kernel)

private def poly177 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10300011000000007020101100000000302000210000000050102011000000007010102100000000101000310)

private theorem key318767105_slice1 : cauchyMapAt8 318767105 P5Blocks negD2c2Map = poly177 := (CompiledRows.P5Check 318767105).trans (by decide +kernel)

private def poly178 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf02010200000000070201011000000003020002100000000701010210)

private theorem key318767105_slice2 : cauchyMapAt8 318767105 l5Blocks negL5Map = poly178 := (CompiledRows.l5Check 318767105).trans (by decide +kernel)

private theorem key318767105_slice3 : cauchyMapAt8 318767105 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767105).trans (by decide +kernel)

private def poly179 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x100301010000000004030100100000000803000200000000040300011000000018020201000000000602020010000000200201020000000010020101100000000802000300000000080200021000000018010202000000000c0102011000000010010103000000001001010210000000040100031000000006000202100000000400010310)

private theorem key318767105_sum : mergeRows8 32 [poly176, poly177, poly178, poly3] = poly179 := by decide +kernel

private theorem key318767105_sign : coefficientCheck8 poly179 = true := by decide +kernel

private theorem key318767105 : checkKey 318767105 = true :=
  checkSlices key318767105_slice0 key318767105_slice1 key318767105_slice2 key318767105_slice3 key318767105_sum key318767105_sign

private def poly180 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x120200021000000018020002010000001e020001110000000801031000000000100103010000000008010300100000003c0102110000000018010210010000002401020200000000300102011000000030010201010000001201020011000000300101120000000050010111010000001001010300000000240101021000000030010102010000003c010101110000000601001300000000180100120100000006010003100000001201000211000000080003110000000008000301100000000c0002120000000018000211010000000c0002021000000012000201110000000400011300000000100001120100000004000103100000000c00010211) ++ wordPoly (nat_lit 29) (nat_lit 0x4040100000000000204001000000000040400010000000002040000100000000c03020000000000100301100000000030030101000000000c030100100000001003010001000000140300110000000008030010010000000c03000200000000100300011000000010030001010000000603000011000000080203000000000018020210000000004802020100000000120202001000000018020200010000004c0201110000000020020110010000004802010200000000340201011000000060020101010000001802010011000000180200120000000028020011010000000802000300))

private theorem key318767120_slice0 : cauchyMapAt8 318767120 c4Blocks d2c3Map = poly180 := (CompiledRows.c4Check 318767120).trans (by decide +kernel)

private def poly181 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x10400100000000001040000100000000f030110000000000f0301001000000007030011000000000703001001000000070300011000000005030000110000001702021000000000170202001000000023020111000000001f020110010000002302010110000000170201001100000007020012000000000f0200110100000007020002100000000b020001110000000701031000000000070103001000000017010211000000001701021001000000170102011000000011010200110000000f010112000000001f010111010000000f0101021000000017010101110000000101001300000000070100120100000001010003100000000501000211)

private theorem key318767120_slice1 : cauchyMapAt8 318767120 P5Blocks negD2c2Map = poly181 := (CompiledRows.P5Check 318767120).trans (by decide +kernel)

private def poly182 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xf030101000000000703001100000000070300011000000017020201000000001f02011100000000170201020000000017020101100000001f0201010100000007020012000000000f0200110100000007020002100000000b02000111000000170102110000000017010201100000000f010112000000001f010111010000000f010102100000001701010111)

private theorem key318767120_slice2 : cauchyMapAt8 318767120 l5Blocks negL5Map = poly182 := (CompiledRows.l5Check 318767120).trans (by decide +kernel)

private theorem key318767120_slice3 : cauchyMapAt8 318767120 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767120).trans (by decide +kernel)

private def poly183 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x702010110000000400201010100000008020012000000000802001101000000080200030000000002020002100000001802000201000000060200011100000010010301000000000c0102110000000024010202000000003001020101000000100101120000000010010111010000001001010300000000040101021000000030010102010000000c010101110000000401001300000000100100120100000004010003100000000c01000211000000080003110000000008000301100000000c0002120000000018000211010000000c0002021000000012000201110000000400011300000000100001120100000004000103100000000c00010211) ++ wordPoly (nat_lit 15) (nat_lit 0x40401000000000004040001000000000c0302000000000020030101000000000303010010000000100301000100000004030011000000000c030002000000001003000101000000080203000000000030020201000000000502020010000000180202000100000008020111000000003002010200))

private theorem key318767120_sum : mergeRows8 32 [poly180, poly181, poly182, poly3] = poly183 := by decide +kernel

private theorem key318767120_sign : coefficientCheck8 poly183 = true := by decide +kernel

private theorem key318767120 : checkKey 318767120 = true :=
  checkSlices key318767120_slice0 key318767120_slice1 key318767120_slice2 key318767120_slice3 key318767120_sum key318767120_sign

private def poly184 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc03000010000000180202000000000020020110000000006002010100000000380201001000000028020011000000000c0200101000000018020002000000003e020001100000000a020000200000001801021000000000300102010000000024010200100000005001011100000000180101101000000030010102000000007c01010110000000140101002000000018010012000000001a0100111000000024010002100000001401000120000000180002110000000006000210100000001e000201100000000600020020000000100001120000000014000111100000001800010210000000100001012000000006000012100000000400000220) ++ wordPoly (nat_lit 3) (nat_lit 0x100301000000000008030010000000001003000100))

private theorem key318767121_slice0 : cauchyMapAt8 318767121 c4Blocks d2c3Map = poly184 := (CompiledRows.c4Check 318767121).trans (by decide +kernel)

private def poly185 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x70300100000000007030000100000001f020110000000001f020100100000000f02001100000000090200101000000013020001100000000302000020000000170102100000000017010200100000001f0101110000000013010110100000002701010110000000070101002000000007010012000000000b010011100000000b010002100000000301000120000000050002101000000007000111100000000100001210)

private theorem key318767121_slice1 : cauchyMapAt8 318767121 P5Blocks negD2c2Map = poly185 := (CompiledRows.P5Check 318767121).trans (by decide +kernel)

private def poly186 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1f0201010000000007020100100000000f020011000000000302001010000000130200011000000003020000200000001f010111000000000701011010000000270101011000000007010100200000000b01001110000000070100012000000007000111100000000700010120)

private theorem key318767121_slice2 : cauchyMapAt8 318767121 l5Blocks negL5Map = poly186 := (CompiledRows.l5Check 318767121).trans (by decide +kernel)

private def poly187 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2020010100000000401011010)

private theorem key318767121_slice3 : cauchyMapAt8 318767121 P6m6N6Blocks W0Map = poly187 := (CompiledRows.P6m6N6Check 318767121).trans (by decide +kernel)

private def poly188 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x100301000000000010030001000000000403000010000000180202000000000040020101000000001002010010000000080200110000000018020002000000001602000110000000020200002000000030010201000000000c01020010000000100101110000000030010102000000002c010101100000000401010020000000100100120000000002010011100000001801000210000000080100012000000018000211000000001e000201100000000600020020000000100001120000000004000111100000001800010210000000080001012000000004000012100000000400000220)

private theorem key318767121_sum : mergeRows8 32 [poly184, poly185, poly186, poly187] = poly188 := by decide +kernel

private theorem key318767121_sign : coefficientCheck8 poly188 = true := by decide +kernel

private theorem key318767121 : checkKey 318767121 = true :=
  checkSlices key318767121_slice0 key318767121_slice1 key318767121_slice2 key318767121_slice3 key318767121_sum key318767121_sign

private def poly189 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1001001110000000300100110100000018010010110000001201000210000000020100012000000024010001110000000801000021000000080003100000000008000300100000000c000220000000001800021100000000120002101000000018000210010000001800020110000000060002002000000012000200110000000c0001210000000010000120010000000c000112000000001000011110000000200001110100000018000110110000000c000102100000000400010120000000180001011100000008000100210000000200002200000000080000210100000004000012100000000c0000111100000002000002200000000400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x80300000100000024020200000000004c020110000000004802010100000000340201001000000030020100010000000e020020000000003002001100000000120200101000000028020010010000000c020002000000002402000110000000180200010100000004020000200000001e0200001100000008010300000000003c010210000000002401020100000000300102001000000018010200010000001c0101200000000060010111000000002401011010000000500101100100000018010102000000004801010110000000300101010100000008010100200000003c010100110000000e0100210000000010010020010000001201001200) ++ wordPoly (nat_lit 5) (nat_lit 0x204000000000000180301000000000014030010000000000c030001000000001003000010)))

private theorem key318767136_slice0 : cauchyMapAt8 318767136 c4Blocks d2c3Map = poly189 := (CompiledRows.c4Check 318767136).trans (by decide +kernel)

private def poly190 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x70300100000000007030000100000002302011000000000230201001000000001020020000000000f020011000000000f020010010000000f0200011000000002020000200000000b020000110000001701021000000000170102001000000003010120000000001f010111000000001f010110010000001f0101011000000004010100200000001701010011000000010100210000000005010012000000000f01001101000000050100021000000002010001200000000b01000111)

private theorem key318767136_slice1 : cauchyMapAt8 318767136 P5Blocks negD2c2Map = poly190 := (CompiledRows.P5Check 318767136).trans (by decide +kernel)

private def poly191 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf020100010000000b020020000000000f0200110000000013020010100000000f020010010000000f0200011000000007020000200000000b020000110000001701021000000000170102001000000017010120000000001f0101110000000027010110100000001f010110010000001f010101100000000f01010020000000170101001100000007010021000000000f010020010000000f010011100000001701001011000000070100012000000007010000210000000b0002200000000017000210100000000b0002002000000007000121000000000f000120010000000f00011110000000170001101100000007000101200000000700010021) ++ wordPoly (nat_lit 7) (nat_lit 0x703010000000000070300100000000007030000100000000b020200000000001f0201100000000017020101000000001702010010))

private theorem key318767136_slice2 : cauchyMapAt8 318767136 l5Blocks negL5Map = poly191 := (CompiledRows.l5Check 318767136).trans (by decide +kernel)

private theorem key318767136_slice3 : cauchyMapAt8 318767136 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767136).trans (by decide +kernel)

private def poly192 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x100101100100000018010102000000000801010110000000300101010100000003010100200000000c0101001100000004010021000000000c0100120000000020010011010000000c01000210000000030100012000000018010001110000000800031000000000080003001000000018000211000000000500021010000000180002100100000018000201100000000500020020000000120002001100000004000121000000000c0001120000000020000111010000000c00010210000000030001012000000018000101110000000200002200000000080000210100000004000012100000000c0000111100000002000002200000000400000121) ++ wordPoly (nat_lit 24) (nat_lit 0x204000000000000100301000000000004030010000000000c030001000000000803000001000000180202000000000008020110000000003002010100000000070201001000000020020100010000001002001100000000010200101000000008020010010000000c02000200000000040200011000000018020001010000000102000020000000060200001100000008010300000000000c010210000000002401020100000000180102000100000020010111000000000301011010))

private theorem key318767136_sum : mergeRows8 32 [poly189, poly190, poly191, poly3] = poly192 := by decide +kernel

private theorem key318767136_sign : coefficientCheck8 poly192 = true := by decide +kernel

private theorem key318767136 : checkKey 318767136 = true :=
  checkSlices key318767136_slice0 key318767136_slice1 key318767136_slice2 key318767136_slice3 key318767136_sum key318767136_sign

private def poly193 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x8030000000000003002010000000000280200100000000018020001000000002e020000100000001801020000000000500101100000000030010101000000005c0101001000000010010020000000003001001100000000320100101000000036010001100000001c0100002000000018000210000000001800020010000000100001200000000020000111000000002c000110100000002400010110000000180001002000000008000021000000000400002010000000180000111000000006000010200000000c000001200000000200000030)

private theorem key318767137_slice0 : cauchyMapAt8 318767137 c4Blocks d2c3Map = poly193 := (CompiledRows.c4Check 318767137).trans (by decide +kernel)

private def poly194 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xf020010000000000f020000100000001f010110000000001f010100100000000f010011000000000b010010100000001101000110000000030100002000000007000110100000000300001110)

private theorem key318767137_slice1 : cauchyMapAt8 318767137 P5Blocks negD2c2Map = poly194 := (CompiledRows.P5Check 318767137).trans (by decide +kernel)

private def poly195 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xf020100000000000f020010000000000f020000100000001f010110000000001f010100100000000f0100200000000023010010100000000f010000200000000f000120000000001f000110100000000f0001002000000003000020100000000300001020)

private theorem key318767137_slice2 : cauchyMapAt8 318767137 l5Blocks negL5Map = poly195 := (CompiledRows.l5Check 318767137).trans (by decide +kernel)

private theorem key318767137_slice3 : cauchyMapAt8 318767137 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767137).trans (by decide +kernel)

private def poly196 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8030000000000002002010000000000080200100000000018020001000000000e020000100000001801020000000000100101100000000030010101000000001c0101001000000020010011000000000201001010000000240100011000000008010000200000001800021000000000180002001000000020000111000000000400011010000000240001011000000008000100200000000800002100000000140000111000000002000010200000000c000001200000000200000030)

private theorem key318767137_sum : mergeRows8 32 [poly193, poly194, poly195, poly3] = poly196 := by decide +kernel

private theorem key318767137_sign : coefficientCheck8 poly196 = true := by decide +kernel

private theorem key318767137 : checkKey 318767137 = true :=
  checkSlices key318767137_slice0 key318767137_slice1 key318767137_slice2 key318767137_slice3 key318767137_sum key318767137_sign

private def poly197 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x120200001000000008020000010000000c0102000000000030010110000000001001010100000000240101001000000010010100010000000e010020000000001201001100000000100100101000000018010010010000001201000110000000020100002000000012010000110000000c000210000000000c000200100000000c000120000000000c00011100000000100001101000000010000110010000000c0001011000000004000100200000000c00010011000000040000210000000001000020100000000800002001000000080000111000000003000010200000000c00001011000000040000012000000001000000300000000400000021) ++ wordPoly (nat_lit 4) (nat_lit 0x403000000000000180201000000000018020010000000000802000100))

private theorem key318767152_slice0 : cauchyMapAt8 318767152 c4Blocks d2c3Map = poly197 := (CompiledRows.c4Check 318767152).trans (by decide +kernel)

private def poly198 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x70200100000000007020000100000000f010110000000000f01010010000000010100200000000005010011000000000701001001000000050100011000000002010000200000000501000011)

private theorem key318767152_slice1 : cauchyMapAt8 318767152 P5Blocks negD2c2Map = poly198 := (CompiledRows.P5Check 318767152).trans (by decide +kernel)

private def poly199 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x702010000000000070200100000000007020000100000000f010110000000000f0101001000000007010020000000000f01001010000000070100002000000007000120000000000f000110100000000700010020)

private theorem key318767152_slice2 : cauchyMapAt8 318767152 l5Blocks negL5Map = poly199 := (CompiledRows.l5Check 318767152).trans (by decide +kernel)

private theorem key318767152_slice3 : cauchyMapAt8 318767152 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767152).trans (by decide +kernel)

private def poly200 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8020010000000000802000100000000020200001000000008020000010000000c01020000000000100101100000000010010101000000000401010010000000100101000100000004010020000000000c0100110000000010010010010000000c0100011000000003010000200000000c010000110000000c000210000000000c0002001000000004000120000000000c0001110000000010000110010000000c0001011000000003000100200000000c00010011000000040000210000000001000020100000000800002001000000080000111000000003000010200000000c00001011000000040000012000000001000000300000000400000021) ++ wordPoly (nat_lit 2) (nat_lit 0x4030000000000001002010000))

private theorem key318767152_sum : mergeRows8 32 [poly197, poly198, poly199, poly3] = poly200 := by decide +kernel

private theorem key318767152_sign : coefficientCheck8 poly200 = true := by decide +kernel

private theorem key318767152 : checkKey 318767152 = true :=
  checkSlices key318767152_slice0 key318767152_slice1 key318767152_slice2 key318767152_slice3 key318767152_sum key318767152_sign

private def poly201 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x80200000000000010010100000000001801001000000000180100001000000010000110000000001000010010000000080000200000000012000010100000000800000020)

private theorem key318767153_slice0 : cauchyMapAt8 318767153 c4Blocks d2c3Map = poly201 := (CompiledRows.c4Check 318767153).trans (by decide +kernel)

private def poly202 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70100100000000007010000100000000100001010)

private theorem key318767153_slice1 : cauchyMapAt8 318767153 P5Blocks negD2c2Map = poly202 := (CompiledRows.P5Check 318767153).trans (by decide +kernel)

private theorem key318767153_slice2 : cauchyMapAt8 318767153 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767153).trans (by decide +kernel)

private theorem key318767153_slice3 : cauchyMapAt8 318767153 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767153).trans (by decide +kernel)

private def poly203 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x80200000000000010010100000000001001001000000000100100001000000010000110000000001000010010000000080000200000000010000010100000000800000020)

private theorem key318767153_sum : mergeRows8 32 [poly201, poly202, poly3, poly3] = poly203 := by decide +kernel

private theorem key318767153_sign : coefficientCheck8 poly203 = true := by decide +kernel

private theorem key318767153 : checkKey 318767153 = true :=
  checkSlices key318767153_slice0 key318767153_slice1 key318767153_slice2 key318767153_slice3 key318767153_sum key318767153_sign

private theorem batch100 : Checked [318767168] := checkedRun (by decide +kernel)

private def poly204 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x802110001000000060210020000000008021001010000002402020100000000480201020000000030020101010000000c020003000000001802000201000000020113000000000010011201000000000801120001000000140111020000000018011101010000000401100300000000080110020100000010010301000000004801020200000000300102010100000030010103000000006001010201000000040100040000000010010003010000000200130100000000060012020000000008001201010000000400110300000000080011020100000008000302000000000c00020300000000180002020100000004000104000000001000010301) ++ wordPoly (nat_lit 27) (nat_lit 0x41301000000000006130001000000000c12020000000000301201010000000010120100010000001812000200000000181200010100000008110300000000003c1102010000000018110200010000004c110102000000005011010101000000141100030000000028110002010000000810030100000000181002020000000018100201010000001010010300000000201001020100000002100004000000000810000301000000020311000000000002031001000000001003010100000000080300020000000004021200000000001002110100))

private theorem key318767360_slice0 : cauchyMapAt8 318767360 c4Blocks d2c3Map = poly204 := (CompiledRows.c4Check 318767360).trans (by decide +kernel)

private def poly205 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x1130001000000000f1201010000000007120002000000000712000101000000171102010000000023110102000000001f1101010100000007110003000000000f110002010000000710030100000000171002020000000017100201010000000f100103000000001f10010201000000011000040000000007100003010000000103100100000000070211010000000007021002000000000702100101000000070112010000000011011102000000000f0111010100000007011003000000000f0110020100000001001301000000000700120200000000070012010100000007001103000000000f0011020100000001001004000000000700100301)

private theorem key318767360_slice1 : cauchyMapAt8 318767360 P5Blocks negD2c2Map = poly205 := (CompiledRows.P5Check 318767360).trans (by decide +kernel)

private def poly206 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0xf12010100000000071200020000000017110201000000001f110102000000001f1101010100000007110003000000000f1100020100000007021101000000001702010200000000070112010000000007011102000000000f0111010100000017010202000000000f010103000000001f01010201)

private theorem key318767360_slice2 : cauchyMapAt8 318767360 l5Blocks negL5Map = poly206 := (CompiledRows.l5Check 318767360).trans (by decide +kernel)

private theorem key318767360_slice3 : cauchyMapAt8 318767360 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767360).trans (by decide +kernel)

private def poly207 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8030002000000000402120000000000080211000100000001021002000000002402020100000000300201020000000030020101010000000c02000300000000180200020100000002011300000000000801120001000000050111020000000007011101010000000301100300000000070110020100000010010301000000003001020200000000300102010100000020010103000000004001010201000000040100040000000010010003010000000100120200000000030011030000000007001102010000000100100400000000070010030100000008000302000000000c00020300000000180002020100000004000104000000001000010301) ++ wordPoly (nat_lit 16) (nat_lit 0x41301000000000004130001000000000c12020000000000101201010000000010120100010000000812000200000000101200010100000008110300000000000c110201000000001811020001000000081101020000000010110101010000000411000300000000081100020100000002031100000000001003010100))

private theorem key318767360_sum : mergeRows8 32 [poly204, poly205, poly206, poly3] = poly207 := by decide +kernel

private theorem key318767360_sign : coefficientCheck8 poly207 = true := by decide +kernel

private theorem key318767360 : checkKey 318767360 = true :=
  checkSlices key318767360_slice0 key318767360_slice1 key318767360_slice2 key318767360_slice3 key318767360_sum key318767360_sign

private def poly208 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2010010200000000141001011000000008100003000000000a1000021000000008021100000000000802100100000000020210001000000030020101000000000c02010010000000180200020000000012020001100000000801120000000000180111010000000006011100100000000801100200000000060110011000000030010201000000000c0102001000000060010102000000004001010110000000100100030000000020010002100000000800120100000000020012001000000008001102000000000600110110000000020010021000000018000202000000001200020110000000100001030000000020000102100000000600000310) ++ wordPoly (nat_lit 10) (nat_lit 0x1012010000000000181200010000000004120000100000001811020000000000501101010000000010110100100000002811000200000000141100011000000018100201000000000610020010))

private theorem key318767361_slice0 : cauchyMapAt8 318767361 c4Blocks d2c3Map = poly208 := (CompiledRows.c4Check 318767361).trans (by decide +kernel)

private def poly209 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x7120001000000001f110101000000000f11000200000000031100011000000017100201000000001f100102000000000710010110000000071000030000000003100002100000000702100100000000010210001000000005020001100000000f0111010000000003011100100000000f0110020000000007011001100000000f010101100000000701000210000000070012010000000001001200100000000f00110200000000070011011000000007001003000000000500100210000000050002011000000007000102100000000100000310)

private theorem key318767361_slice1 : cauchyMapAt8 318767361 P5Blocks negD2c2Map = poly209 := (CompiledRows.P5Check 318767361).trans (by decide +kernel)

private def poly210 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1f1101010000000007110100100000000f110002000000000711000110000000071001011000000003100002100000000f01110100000000030111001000000003011001100000001f010102000000000f01010110000000070100021000000003001101100000000700010210)

private theorem key318767361_slice2 : cauchyMapAt8 318767361 l5Blocks negL5Map = poly210 := (CompiledRows.l5Check 318767361).trans (by decide +kernel)

private def poly211 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2011001100000000200110110)

private theorem key318767361_slice3 : cauchyMapAt8 318767361 P6m6N6Blocks W0Map = poly211 := (CompiledRows.P6m6N6Check 318767361).trans (by decide +kernel)

private def poly212 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1011010100000000081101001000000008110002000000000811000110000000061002001000000004100101100000000210000210000000080211000000000030020101000000000c0201001000000018020002000000000c020001100000000801120000000000070111010000000001011100100000000701100200000000030110011000000030010201000000000c010200100000004001010200000000200101011000000010010003000000001001000210000000070011020000000003001101100000000700100300000000030010021000000018000202000000000c00020110000000100001030000000010000102100000000400000310) ++ wordPoly (nat_lit 4) (nat_lit 0x1012010000000000101200010000000004120000100000001811020000))

private theorem key318767361_sum : mergeRows8 32 [poly208, poly209, poly210, poly211] = poly212 := by decide +kernel

private theorem key318767361_sign : coefficientCheck8 poly212 = true := by decide +kernel

private theorem key318767361 : checkKey 318767361 = true :=
  checkSlices key318767361_slice0 key318767361_slice1 key318767361_slice2 key318767361_slice3 key318767361_sum key318767361_sign

private def poly213 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xa00120100000000040012001000000008001200010000000a0011110000000008001110010000000a0011020000000006001101100000001000110101000000060011001100000004001012000000000800101101000000040010021000000006001001110000000800031000000000080003010000000008000300100000003000021100000000180002100100000018000202000000002a0002011000000018000201010000001200020011000000240001120000000040000111010000000c000103000000001c00010210000000200001020100000030000101110000000400001300000000100000120100000004000003100000000c00000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x20020001010000000c020000110000000e011200000000000c011110000000002201110100000000060111001000000018011100010000000a0110110000000008011010010000000a011002000000000601100110000000100110010100000006011000110000000801030000000000240102100000000060010201000000001e010200100000001801020001000000700101110000000030010110010000006c01010200000000500101011000000080010101010000002401010011000000200100120000000038010011010000000c01000300000000180100021000000020010002010000002a0100011100000002001300000000000600121000) ++ (wordPoly (nat_lit 32) (nat_lit 0x18100200010000002810011100000000201001100100000024100102000000001c10010110000000301001010100000018100100110000000e10001200000000181000110100000006100003000000000a100002100000001010000201000000121000011100000002031000000000000c0301000000000006030010000000000c0300010000000006030000100000000e0211000000000006021010000000000a0210010000000004021000100000000802100001000000180202000000000024020110000000006c020101000000001c0201001000000020020100010000002c0200110000000010020010010000001c020002000000002402000110) ++ wordPoly (nat_lit 21) (nat_lit 0x41300000000000024120100000000000e1200100000000020120001000000000a12000010000000101200000100000030110200000000002811011000000000701101010000000018110100100000004011010001000000201100110000000018110010010000002c110002000000001211000110000000381100010100000012110000110000000810030000000000181002100000000024100201000000001210020010))))

private theorem key318767376_slice0 : cauchyMapAt8 318767376 c4Blocks d2c3Map = poly213 := (CompiledRows.c4Check 318767376).trans (by decide +kernel)

private def poly214 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x50300001000000007021001000000001f020110000000001f020100100000000f020011000000000f020010010000000f020001100000000b02000011000000110111010000000001011011000000000f0110020000000002011001100000000f011001010000001701021000000000170102001000000023010111000000001f010110010000002301010110000000170101001100000007010012000000000f0100110100000007010002100000000b01000111000000070012010000000001001111000000000f0011020000000002001101100000000f001101010000000100101200000000050010030000000002001002100000000f00100201) ++ wordPoly (nat_lit 19) (nat_lit 0x1120010000000000712000100000000011200001000000003110110000000002311010100000000031101001000000003110011000000000f110002000000000f11000101000000171002010000000003100111000000001f1001020000000004100101100000001f100101010000000110001200000000051000030000000002100002100000000f100002010000000503001000))

private theorem key318767376_slice1 : cauchyMapAt8 318767376 P5Blocks negD2c2Map = poly214 := (CompiledRows.P5Check 318767376).trans (by decide +kernel)

private def poly215 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf020011000000000f0200011000000007011200000000000f011110000000000f011101000000000b011100100000000f0111000100000007011011000000000f0110100100000007011001100000000b0110001100000017010201000000002f010111000000001f0101020000000027010101100000001f0101010100000007010012000000000f0100110100000007010002100000000b010001110000000700121000000000070012001000000007001111000000000f0011100100000007001101100000000b00110011000000170002110000000017000201100000000f000112000000001f000111010000000f000102100000001700010111) ++ wordPoly (nat_lit 29) (nat_lit 0xf1201000000000007120010000000000712000100000000071200001000000017110200000000001f110110000000002f1101010000000017110100100000001f1101000100000017110011000000000f110010010000000f1100020000000013110001100000000f110001010000000b11000011000000171002100000000017100200100000001f100111000000001f100110010000001f10010110000000171001001100000007100012000000000f1000110100000007100002100000000b100001110000000702110000000000070210100000000007021000100000001f02010100))

private theorem key318767376_slice2 : cauchyMapAt8 318767376 l5Blocks negL5Map = poly215 := (CompiledRows.l5Check 318767376).trans (by decide +kernel)

private theorem key318767376_slice3 : cauchyMapAt8 318767376 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767376).trans (by decide +kernel)

private def poly216 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10012100000000002001201000000000300120010000000080012000100000007001110010000000500110200000000050011001100000002001012000000000800101101000000050010030000000006001002100000000f001002010000000600100111000000080003100000000008000301000000000800030010000000180002110000000018000210010000001800020200000000120002011000000018000201010000001200020011000000140001120000000020000111010000000c000103000000000c00010210000000200001020100000018000101110000000400001300000000100000120100000004000003100000000c00000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x4c02010100000000030201001000000020020100010000000c020011000000001c0200020000000004020001100000002002000101000000060112000000000003011110000000000501110010000000080111000100000007011010010000000501100200000000050110001100000008010300000000000c010210000000004801020100000000060102001000000018010200010000001c0101110000000010010110010000004c01010200000000040101011000000060010101010000000c01010011000000100100120000000018010011010000000c010003000000000801000210000000200100020100000012010001110000000200130000) ++ (wordPoly (nat_lit 32) (nat_lit 0x181102000000000004110110000000001c1101010000000003110100100000002011010001000000041100110000000008110010010000000c1100020000000001110001100000001811000101000000061100001100000008100300000000000c1002010000000005100200100000001810020001000000041001110000000004100102000000001010010101000000041000120000000008100011010000000410000210000000061000011100000002031000000000000c030100000000000c030001000000000602110000000000010210100000000002021001000000000302100010000000080210000100000018020200000000000402011000) ++ wordPoly (nat_lit 5) (nat_lit 0x4130000000000001412010000000000041200100000000010120001000000001012000001))))

private theorem key318767376_sum : mergeRows8 32 [poly213, poly214, poly215, poly3] = poly216 := by decide +kernel

private theorem key318767376_sign : coefficientCheck8 poly216 = true := by decide +kernel

private theorem key318767376 : checkKey 318767376 = true :=
  checkSlices key318767376_slice0 key318767376_slice1 key318767376_slice2 key318767376_slice3 key318767376_sum key318767376_sign

private def poly217 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80110100000000010011001000000000c01100010000000180102000000000030010110000000008001010100000000500101001000000038010011000000001201001010000000200100020000000056010001100000000e010000200000000800120000000000080011100000000010001101000000000c00110010000000080010110000000002001010100000000a001001100000000200100020000000180002100000000018000201000000001e000200100000004000011100000000140001101000000020000102000000005c0001011000000010000100200000001000001200000000140000111000000018000002100000000e00000120) ++ wordPoly (nat_lit 20) (nat_lit 0x10120000000000004011010000000000181100100000000038110001000000002011000010000000181002000000000020100110000000003010010100000000281001001000000018100011000000000610001010000000101000020000000020100001100000000410000020000000080210000000000020020100000000001002001000000000200200010000000018020000100000001801110000))

private theorem key318767377_slice0 : cauchyMapAt8 318767377 c4Blocks d2c3Map = poly217 := (CompiledRows.c4Check 318767377).trans (by decide +kernel)

private def poly218 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xf110001000000001f100101000000000f1000020000000003100001100000000f020010000000000f020000100000000f0110010000000003011000100000001f010110000000001f010100100000000f010011000000000b01001010000000170100011000000003010000200000000f0011010000000003001100100000000f0010020000000007001001100000000700011010000000070001011000000003000011100000000300000210)

private theorem key318767377_slice1 : cauchyMapAt8 318767377 P5Blocks negD2c2Map = poly218 := (CompiledRows.P5Check 318767377).trans (by decide +kernel)

private def poly219 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x1f110100000000000f110010000000000f110001000000000f110000100000001f100110000000001f100100100000000f1000110000000003100010100000000f100001100000000f011100000000000f011010000000000f011000100000001f0101010000000007010100100000000f010011000000000301001010000000130100011000000003010000200000000f001110000000000f0011001000000003001010100000001f0001110000000007000110100000001f00010110000000070001002000000007000011100000000300000120)

private theorem key318767377_slice2 : cauchyMapAt8 318767377 l5Blocks negL5Map = poly219 := (CompiledRows.l5Check 318767377).trans (by decide +kernel)

private def poly220 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x201001010)

private theorem key318767377_slice3 : cauchyMapAt8 318767377 P6m6N6Blocks W0Map = poly220 := (CompiledRows.P6m6N6Check 318767377).trans (by decide +kernel)

private def poly221 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8011100000000000701101000000000070110001000000018010200000000001001011000000000600101010000000028010100100000001801001100000000040100101000000020010002000000002a010001100000000601000020000000080012000000000007001110000000000700110010000000080010110000000001001010100000000f0010020000000002001001100000000200100020000000180002100000000018000201000000001e00020010000000200001110000000004000110100000002000010200000000340001011000000008000100200000001000001200000000080000111000000014000002100000000a00000120) ++ wordPoly (nat_lit 16) (nat_lit 0x10120000000000002011010000000000081100100000000018110001000000001011000010000000181002000000000010100101000000000810010010000000081000110000000002100010100000000c1000011000000004100000200000000802100000000000200201000000000020020001000000000802000010))

private theorem key318767377_sum : mergeRows8 32 [poly217, poly218, poly219, poly220] = poly221 := by decide +kernel

private theorem key318767377_sign : coefficientCheck8 poly221 = true := by decide +kernel

private theorem key318767377 : checkKey 318767377 = true :=
  checkSlices key318767377_slice0 key318767377_slice1 key318767377_slice2 key318767377_slice3 key318767377_sum key318767377_sign

private def poly222 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400120000000000080011100000000008001101000000000400110010000000080011000100000006001011000000000100101010000000080010100100000006001001100000000100100020000000060010001100000018000210000000000c0002010000000018000200100000000c000120000000003000011100000000100001101000000020000110010000000c000102000000002800010110000000100001010100000004000100200000001800010011000000040000210000000008000020010000000800001200000000040000111000000010000011010000000c0000101100000008000002100000000c000001110000000400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x101000100100000006100002000000000e10000110000000081000010100000003100000200000000c100000110000000403000000000000040210000000000024020100000000001e0200100000000014020001000000001a0200001000000008020000010000000e011100000000000801101000000000080110010000000004011000100000000801100001000000180102000000000048010110000000004801010100000000380101001000000020010100010000000e010020000000002e01001100000000140100101000000020010010010000000c010002000000002601000110000000100100010100000006010000200000001801000011) ++ wordPoly (nat_lit 13) (nat_lit 0x812000000000000241101000000000012110010000000001c110001000000000a1100001000000010110000010000000c10020000000000181001100000000018100101000000001010010010000000101001000100000012100011000000000310001010)))

private theorem key318767392_slice0 : cauchyMapAt8 318767392 c4Blocks d2c3Map = poly222 := (CompiledRows.c4Check 318767392).trans (by decide +kernel)

private def poly223 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x111001000000000071100010000000001110000100000000f1001010000000001100011000000000510000200000000021000011000000007100001010000000d020010000000000d0200001000000007011001000000001f010110000000001f0101001000000001010020000000000d010011000000000f010010010000000d0100011000000002010000200000000b0100001100000007001101000000000100101100000000050010020000000002001001100000000700100101)

private theorem key318767392_slice1 : cauchyMapAt8 318767392 P5Blocks negD2c2Map = poly223 := (CompiledRows.P5Check 318767392).trans (by decide +kernel)

private def poly224 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0xf110100000000000711001000000000071100010000000007110000100000000f100110000000000f10010010000000071000110000000007100001100000000702010000000000070200100000000007020000100000000701110000000000070110100000000007011000100000000f010110000000000f010101000000000f01010010000000070100200000000007010011000000000f01001010000000070100011000000007010000200000000700111000000000070011001000000007000120000000000f000111000000000f000110100000000f000101100000000700010020)

private theorem key318767392_slice2 : cauchyMapAt8 318767392 l5Blocks negL5Map = poly224 := (CompiledRows.l5Check 318767392).trans (by decide +kernel)

private theorem key318767392_slice3 : cauchyMapAt8 318767392 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767392).trans (by decide +kernel)

private def poly225 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010000110000000400120000000000030011001000000008001100010000000400101100000000010010101000000008001010010000000500100200000000080010011000000007001001010000000100100020000000060010001100000018000210000000000c0002010000000018000200100000000400012000000000200001110000000020000110010000000c000102000000001800010110000000100001010100000003000100200000001800010011000000040000210000000008000020010000000800001200000000040000111000000010000011010000000c0000101100000008000002100000000c000001110000000400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0xc10020000000000081001100000000008100101000000001010010001000000081000110000000003100010100000001010001001000000081000011000000003100000200000000c10000011000000040300000000000004021000000000001c0201000000000008020010000000001402000100000000040200001000000008020000010000000601110000000000030110001000000008011000010000001801020000000000180101100000000038010101000000000801010010000000200101000100000004010020000000001801001100000000040100101000000010010010010000000c0100020000000010010001100000001001000101) ++ wordPoly (nat_lit 5) (nat_lit 0x812000000000000141101000000000008110010000000000c110001000000001011000001)))

private theorem key318767392_sum : mergeRows8 32 [poly222, poly223, poly224, poly3] = poly225 := by decide +kernel

private theorem key318767392_sign : coefficientCheck8 poly225 = true := by decide +kernel

private theorem key318767392 : checkKey 318767392 = true :=
  checkSlices key318767392_slice0 key318767392_slice1 key318767392_slice2 key318767392_slice3 key318767392_sum key318767392_sign

private def poly226 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x1011000000000000101001000000000010100010000000000810000100000000101000001000000008020000000000000801100000000000200101000000000020010010000000001001000100000000240100001000000008001100000000000800101000000000080010001000000020000110000000001000010100000000240001001000000008000020000000001000001100000000180000101000000012000001100000000c00000020)

private theorem key318767393_slice0 : cauchyMapAt8 318767393 c4Blocks d2c3Map = poly226 := (CompiledRows.c4Check 318767393).trans (by decide +kernel)

private def poly227 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x7100001000000000f010010000000000f010000100000000700100100000000010010001000000003000010100000000100000110)

private theorem key318767393_slice1 : cauchyMapAt8 318767393 P5Blocks negD2c2Map = poly227 := (CompiledRows.P5Check 318767393).trans (by decide +kernel)

private theorem key318767393_slice2 : cauchyMapAt8 318767393 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767393).trans (by decide +kernel)

private theorem key318767393_slice3 : cauchyMapAt8 318767393 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767393).trans (by decide +kernel)

private def poly228 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x1011000000000000101001000000000010100010000000001010000010000000080200000000000008011000000000002001010000000000100100100000000010010001000000001401000010000000080011000000000008001010000000000700100100000000060010001000000020000110000000001000010100000000240001001000000008000020000000001000001100000000140000101000000010000001100000000c00000020)

private theorem key318767393_sum : mergeRows8 32 [poly226, poly227, poly3, poly3] = poly228 := by decide +kernel

private theorem key318767393_sign : coefficientCheck8 poly228 = true := by decide +kernel

private theorem key318767393 : checkKey 318767393 = true :=
  checkSlices key318767393_slice0 key318767393_slice1 key318767393_slice2 key318767393_slice3 key318767393_sum key318767393_sign

private def poly229 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x4110000000000000410010000000000041000100000000002100001000000000410000010000000040200000000000002011000000000000c010100000000000e0100100000000004010001000000000e010000100000000200110000000000020010100000000002001000100000000c0001100000000004000101000000000c0001001000000004000020000000000400001100000000080000101000000004000001100000000400000020)

private theorem key318767408_slice0 : cauchyMapAt8 318767408 c4Blocks d2c3Map = poly229 := (CompiledRows.c4Check 318767408).trans (by decide +kernel)

private def poly230 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x110000100000000050100100000000005010000100000000100100100)

private theorem key318767408_slice1 : cauchyMapAt8 318767408 P5Blocks negD2c2Map = poly230 := (CompiledRows.P5Check 318767408).trans (by decide +kernel)

private theorem key318767408_slice2 : cauchyMapAt8 318767408 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767408).trans (by decide +kernel)

private theorem key318767408_slice3 : cauchyMapAt8 318767408 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767408).trans (by decide +kernel)

private def poly231 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x411000000000000041001000000000004100010000000000410000010000000040200000000000002011000000000000c0101000000000008010010000000000401000100000000080100001000000002001100000000000200101000000000010010010000000002001000100000000c0001100000000004000101000000000c0001001000000004000020000000000400001100000000080000101000000004000001100000000400000020)

private theorem key318767408_sum : mergeRows8 32 [poly229, poly230, poly3, poly3] = poly231 := by decide +kernel

private theorem key318767408_sign : coefficientCheck8 poly231 = true := by decide +kernel

private theorem key318767408 : checkKey 318767408 = true :=
  checkSlices key318767408_slice0 key318767408_slice1 key318767408_slice2 key318767408_slice3 key318767408_sum key318767408_sign

private def poly232 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4c100102000000005010010101000000141000030000000028100002010000000602110000000000060210010000000018020101000000000c020002000000000801120000000000200111010000000010011100010000000c0110020000000010011001010000002401020100000000480101020000000030010101010000000c01000300000000180100020100000002001300000000001000120100000000080012000100000014001102000000001800110101000000040010030000000008001002010000000800030100000000240002020000000018000201010000001800010300000000300001020100000002000004000000000800000301) ++ wordPoly (nat_lit 28) (nat_lit 0x2220000000000000c210100000000000e2100010000000008210000010000000c200200000000001c2001010000000010200100010000000e20000200000000102000010100000002121000000000000c12010000000000121200010000000008111100000000000a1110010000000008111000010000001811020000000000601101010000000020110100010000003011000200000000301100010100000006101200000000000e1011010000000008101100010000000810100200000000081010010100000008100300000000003c100201000000001810020001))

private theorem key318767616_slice0 : cauchyMapAt8 318767616 c4Blocks d2c3Map = poly232 := (CompiledRows.c4Check 318767616).trans (by decide +kernel)

private def poly233 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x12100010000000003200101000000000120000200000000051200010000000001111001000000001f110101000000000f110002000000000f1100010100000001101101000000000110100200000000171002010000000023100102000000001f1001010100000007100003000000000f1000020100000005021001000000000f011101000000000f011002000000000f01100101000000070012010000000011001102000000000f0011010100000007001003000000000f00100201)

private theorem key318767616_slice1 : cauchyMapAt8 318767616 P5Blocks negD2c2Map = poly233 := (CompiledRows.P5Check 318767616).trans (by decide +kernel)

private def poly234 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x72101000000000007210001000000000b2002000000000017200101000000000f200100010000000b200002000000000f20000101000000071111000000000007111001000000001f110101000000000f1100020000000007101200000000000f101101000000000f1011000100000007101002000000000f1010010100000017100201000000001f100102000000001f1001010100000007100003000000000f100002010000000f011101000000001701010200000000070012010000000007001102000000000f001101010000000b0002020000000007000103000000000f00010201)

private theorem key318767616_slice2 : cauchyMapAt8 318767616 l5Blocks negL5Map = poly234 := (CompiledRows.l5Check 318767616).trans (by decide +kernel)

private theorem key318767616_slice3 : cauchyMapAt8 318767616 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767616).trans (by decide +kernel)

private def poly235 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x71010010100000008100300000000000c1002010000000018100200010000000810010200000000101001010100000004100003000000000810000201000000060211000000000018020101000000000c020002000000000801120000000000100111000100000003011002000000002401020100000000300101020000000030010101010000000c0100030000000018010002010000000200130000000000080012000100000005001102000000000700110101000000030010030000000007001002010000000800030100000000180002020000000018000201010000001000010300000000200001020100000002000004000000000800000301) ++ wordPoly (nat_lit 17) (nat_lit 0x22200000000000004210100000000000421000100000000082100000100000002121000000000000c120100000000000c120001000000000811100001000000181102000000000020110101000000002011010001000000101100020000000020110001010000000110120000000000031011010000000007101100010000000110100200))

private theorem key318767616_sum : mergeRows8 32 [poly232, poly233, poly234, poly3] = poly235 := by decide +kernel

private theorem key318767616_sign : coefficientCheck8 poly235 = true := by decide +kernel

private theorem key318767616 : checkKey 318767616 = true :=
  checkSlices key318767616_slice0 key318767616_slice1 key318767616_slice2 key318767616_slice3 key318767616_sum key318767616_sign

private def poly236 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1020000100000000022000001000000008111000000000002011010000000000301100010000000008110000100000000810110000000000081010010000000002101000100000001810020000000000501001010000000010100100100000002810000200000000141000011000000010011100000000001001100100000000040110001000000030010101000000000c010100100000001801000200000000120100011000000008001200000000001800110100000000060011001000000008001002000000000600100110000000180002010000000006000200100000003000010200000000200001011000000008000003000000001000000210) ++ wordPoly (nat_lit 2) (nat_lit 0x8210000000000001020010000))

private theorem key318767617_slice0 : cauchyMapAt8 318767617 c4Blocks d2c3Map = poly236 := (CompiledRows.c4Check 318767617).trans (by decide +kernel)

private def poly237 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xf110001000000001f100101000000000f1000020000000003100001100000000f01100100000000030110001000000005010001100000000f0011010000000003001100100000000f00100200000000070010011000000007000101100000000300000210)

private theorem key318767617_slice1 : cauchyMapAt8 318767617 P5Blocks negD2c2Map = poly237 := (CompiledRows.P5Check 318767617).trans (by decide +kernel)

private def poly238 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xf200100000000000f200001000000000f101100000000000f101001000000001f1001010000000007100100100000000f1000020000000007100001100000000f00110100000000030011001000000003001001100000000f0001020000000007000101100000000300000210)

private theorem key318767617_slice2 : cauchyMapAt8 318767617 l5Blocks negL5Map = poly238 := (CompiledRows.l5Check 318767617).trans (by decide +kernel)

private def poly239 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x200100110)

private theorem key318767617_slice3 : cauchyMapAt8 318767617 P6m6N6Blocks W0Map = poly239 := (CompiledRows.P6m6N6Check 318767617).trans (by decide +kernel)

private def poly240 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x8210000000000000220000010000000081110000000000020110100000000002011000100000000081100001000000007101100000000000710100100000000021010001000000018100200000000001010010100000000081001001000000008100002000000000810000110000000100111000000000030010101000000000c0101001000000018010002000000000c0100011000000008001200000000000700110100000000010011001000000007001002000000000300100110000000180002010000000006000200100000002000010200000000100001011000000008000003000000000800000210)

private theorem key318767617_sum : mergeRows8 32 [poly236, poly237, poly238, poly239] = poly240 := by decide +kernel

private theorem key318767617_sign : coefficientCheck8 poly240 = true := by decide +kernel

private theorem key318767617 : checkKey 318767617 = true :=
  checkSlices key318767617_slice0 key318767617_slice1 key318767617_slice2 key318767617_slice3 key318767617_sum key318767617_sign

private def poly241 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1c0100110000000008010010010000001401000200000000180100011000000010010001010000000601000011000000080012000000000008001110000000001800110100000000040011001000000010001100010000000600101100000000080010100100000006001002000000000400100110000000080010010100000006001000110000000c0002100000000018000201000000000c000200100000002400011100000000100001100100000024000102000000001c0001011000000020000101010000000c00010011000000080000120000000010000011010000000400000300000000060000021000000008000002010000000c00000111) ++ (wordPoly (nat_lit 32) (nat_lit 0xe11000010000000101100000100000008101100000000000a101001000000000110100010000000081010000100000018100200000000001810011000000000481001010000000010100100100000002010010001000000121000110000000010100010010000001e100002000000000a1000011000000020100001010000000c1000001100000004021000000000000c0201000000000006020010000000000c020001000000000602000010000000140111000000000008011010000000000e01100100000000060110001000000008011000010000000c010200000000001801011000000000480101010000000014010100100000001001010001) ++ wordPoly (nat_lit 10) (nat_lit 0x4210000000000000c200100000000000e200001000000000120000010000000082000000100000008120000000000000411100000000000301101000000000012110010000000002e11000100)))

private theorem key318767632_slice0 : cauchyMapAt8 318767632 c4Blocks d2c3Map = poly241 := (CompiledRows.c4Check 318767632).trans (by decide +kernel)

private def poly242 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x12000010000000001110010000000000d11000100000000011100001000000001101001000000001f1001010000000001100011000000000d1000020000000002100001100000000f10000101000000050200100000000005020000100000000d011001000000000f010110000000000f0101001000000007010011000000000701001001000000070100011000000005010000110000000f0011010000000001001011000000000d0010020000000002001001100000000f00100101)

private theorem key318767632_slice1 : cauchyMapAt8 318767632 P5Blocks negD2c2Map = poly242 := (CompiledRows.P5Check 318767632).trans (by decide +kernel)

private def poly243 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x72001000000000007200001000000000f11010000000000071100100000000007110001000000000711000010000000071011000000000007101001000000000f100110000000000f100101000000000f100100100000000710001100000000071000020000000007100001100000000701110000000000070110100000000007011000100000000f01010100000000070100110000000007010001100000000700111000000000070011010000000007001100100000000f0001110000000007000102000000000f00010110)

private theorem key318767632_slice2 : cauchyMapAt8 318767632 l5Blocks negL5Map = poly243 := (CompiledRows.l5Check 318767632).trans (by decide +kernel)

private theorem key318767632_slice3 : cauchyMapAt8 318767632 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767632).trans (by decide +kernel)

private def poly244 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8010110000000003801010100000000040101001000000010010100010000000c010011000000001401000200000000080100011000000010010001010000000800120000000000030011001000000010001100010000000400101100000000080010100100000007001002000000000600100110000000070010010100000006001000110000000c0002100000000018000201000000000c00020010000000140001110000000010000110010000001c000102000000000c0001011000000020000101010000000c00010011000000080000120000000010000011010000000400000300000000060000021000000008000002010000000c00000111) ++ wordPoly (nat_lit 31) (nat_lit 0x42100000000000004200100000000000420000100000000012000001000000008200000010000000812000000000000041110000000000020110100000000000811001000000000181100010000000004110000100000001011000001000000011010001000000008101000010000001810020000000000081001100000000018100101000000002010010001000000081000110000000010100010010000000810000200000000041000011000000010100001010000000c1000001100000004021000000000000c020100000000000c020001000000000c01110000000000010110001000000008011000010000000c01020000))

private theorem key318767632_sum : mergeRows8 32 [poly241, poly242, poly243, poly3] = poly244 := by decide +kernel

private theorem key318767632_sign : coefficientCheck8 poly244 = true := by decide +kernel

private theorem key318767632 : checkKey 318767632 = true :=
  checkSlices key318767632_slice0 key318767632_slice1 key318767632_slice2 key318767632_slice3 key318767632_sum key318767632_sign

private def poly245 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x82000000000000010110000000000000810100000000000201001000000000010100010000000002010000100000000141000001000000008011000000000001001010000000000080100100000000010010001000000000c010000100000001000110000000000080010100000000008001001000000000a0010001000000010000110000000002000010100000000180001001000000010000011000000000600001010000000080000020000000018000001100000000400000020)

private theorem key318767633_slice0 : cauchyMapAt8 318767633 c4Blocks d2c3Map = poly245 := (CompiledRows.c4Check 318767633).trans (by decide +kernel)

private def poly246 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xf10000100000000070100100000000007010000100000000f00100100000000030010001000000001000010100000000300000110)

private theorem key318767633_slice1 : cauchyMapAt8 318767633 P5Blocks negD2c2Map = poly246 := (CompiledRows.P5Check 318767633).trans (by decide +kernel)

private theorem key318767633_slice2 : cauchyMapAt8 318767633 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767633).trans (by decide +kernel)

private theorem key318767633_slice3 : cauchyMapAt8 318767633 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767633).trans (by decide +kernel)

private def poly247 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x8200000000000001011000000000000081010000000000020100100000000001010001000000000101000010000000014100000100000000801100000000000100101000000000010010001000000000401000010000000100011000000000008001010000000000700100100000000060010001000000010000110000000002000010100000000180001001000000010000011000000000400001010000000080000020000000014000001100000000400000020)

private theorem key318767633_sum : mergeRows8 32 [poly245, poly246, poly3, poly3] = poly247 := by decide +kernel

private theorem key318767633_sign : coefficientCheck8 poly247 = true := by decide +kernel

private theorem key318767633 : checkKey 318767633 = true :=
  checkSlices key318767633_slice0 key318767633_slice1 key318767633_slice2 key318767633_slice3 key318767633_sum key318767633_sign

private def poly248 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x220000000000000081100000000000002101000000000000c1001000000000008100010000000000a100001000000000810000010000000020200000000000004011000000000000c010100000000000a0100100000000008010001000000000a0100001000000006001100000000000400101000000000020010010000000004001000100000000c000110000000000c000101000000000c00010010000000020000200000000008000011000000000400001010000000020000020000000008000001100000000200000020)

private theorem key318767648_slice0 : cauchyMapAt8 318767648 c4Blocks d2c3Map = poly248 := (CompiledRows.c4Check 318767648).trans (by decide +kernel)

private def poly249 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x510000100000000050100100000000005010000100000000500100100)

private theorem key318767648_slice1 : cauchyMapAt8 318767648 P5Blocks negD2c2Map = poly249 := (CompiledRows.P5Check 318767648).trans (by decide +kernel)

private theorem key318767648_slice2 : cauchyMapAt8 318767648 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767648).trans (by decide +kernel)

private theorem key318767648_slice3 : cauchyMapAt8 318767648 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767648).trans (by decide +kernel)

private def poly250 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x220000000000000081100000000000002101000000000000c10010000000000081000100000000004100001000000000810000010000000020200000000000004011000000000000c0101000000000004010010000000000801000100000000040100001000000006001100000000000400101000000000030010010000000004001000100000000c000110000000000c000101000000000c00010010000000020000200000000008000011000000000400001010000000020000020000000008000001100000000200000020)

private theorem key318767648_sum : mergeRows8 32 [poly248, poly249, poly3, poly3] = poly250 := by decide +kernel

private theorem key318767648_sign : coefficientCheck8 poly250 = true := by decide +kernel

private theorem key318767648 : checkKey 318767648 = true :=
  checkSlices key318767648_slice0 key318767648_slice1 key318767648_slice2 key318767648_slice3 key318767648_sum key318767648_sign

private def poly251 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x4210000000000000c200100000000000e20000100000000082000000100000004111000000000000c11010000000000121100010000000008101100000000000a1010010000000008101000010000000c1002000000000030100101000000001010010001000000181000020000000018100001010000000601110000000000060110010000000010010101000000000801000200000000040012000000000010001101000000000800110001000000060010020000000008001001010000000c000201000000001800010200000000100001010100000004000003000000000800000201)

private theorem key318767872_slice0 : cauchyMapAt8 318767872 c4Blocks d2c3Map = poly251 := (CompiledRows.c4Check 318767872).trans (by decide +kernel)

private def poly252 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x120000100000000051100010000000001101001000000000f10010100000000071000020000000007100001010000000501100100000000070011010000000007001002000000000700100101)

private theorem key318767872_slice1 : cauchyMapAt8 318767872 P5Blocks negD2c2Map = poly252 := (CompiledRows.P5Check 318767872).trans (by decide +kernel)

private def poly253 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7200100000000000720000100000000071011000000000007101001000000000f10010100000000071000020000000007001101000000000700010200)

private theorem key318767872_slice2 : cauchyMapAt8 318767872 l5Blocks negL5Map = poly253 := (CompiledRows.l5Check 318767872).trans (by decide +kernel)

private theorem key318767872_slice3 : cauchyMapAt8 318767872 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767872).trans (by decide +kernel)

private def poly254 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x42100000000000004200100000000000420000100000000082000000100000004111000000000000c110100000000000c1100010000000008101000010000000c1002000000000010100101000000001010010001000000081000020000000010100001010000000601110000000000100101010000000008010002000000000400120000000000080011000100000001001002000000000c000201000000001000010200000000100001010100000004000003000000000800000201)

private theorem key318767872_sum : mergeRows8 32 [poly251, poly252, poly253, poly3] = poly254 := by decide +kernel

private theorem key318767872_sign : coefficientCheck8 poly254 = true := by decide +kernel

private theorem key318767872 : checkKey 318767872 = true :=
  checkSlices key318767872_slice0 key318767872_slice1 key318767872_slice2 key318767872_slice3 key318767872_sum key318767872_sign

private def poly255 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x82000000000000008101000000000001010010000000000181000010000000004100000100000000800110000000000080010010000000002001000100000001000010100000000040001001000000008000002000000000600000110)

private theorem key318767873_slice0 : cauchyMapAt8 318767873 c4Blocks d2c3Map = poly255 := (CompiledRows.c4Check 318767873).trans (by decide +kernel)

private def poly256 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000100000000070010010000000001001000100000000100000110)

private theorem key318767873_slice1 : cauchyMapAt8 318767873 P5Blocks negD2c2Map = poly256 := (CompiledRows.P5Check 318767873).trans (by decide +kernel)

private theorem key318767873_slice2 : cauchyMapAt8 318767873 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767873).trans (by decide +kernel)

private theorem key318767873_slice3 : cauchyMapAt8 318767873 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767873).trans (by decide +kernel)

private def poly257 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x820000000000000081010000000000010100100000000001010000100000000041000001000000008001100000000001000010100000000040001001000000008000002000000000400000110)

private theorem key318767873_sum : mergeRows8 32 [poly255, poly256, poly3, poly3] = poly257 := by decide +kernel

private theorem key318767873_sign : coefficientCheck8 poly257 = true := by decide +kernel

private theorem key318767873 : checkKey 318767873 = true :=
  checkSlices key318767873_slice0 key318767873_slice1 key318767873_slice2 key318767873_slice3 key318767873_sum key318767873_sign

private def poly258 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x420000000000000041100000000000004101000000000000c1001000000000004100010000000000e10000100000000041000001000000002011000000000000401010000000000020100100000000004010001000000000201000010000000060011000000000002001010000000000400100100000000020010001000000004000110000000000c000101000000000400010010000000040000110000000004000002000000000400000110)

private theorem key318767888_slice0 : cauchyMapAt8 318767888 c4Blocks d2c3Map = poly258 := (CompiledRows.c4Check 318767888).trans (by decide +kernel)

private def poly259 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x510000100000000010100100000000001010000100000000500100100)

private theorem key318767888_slice1 : cauchyMapAt8 318767888 P5Blocks negD2c2Map = poly259 := (CompiledRows.P5Check 318767888).trans (by decide +kernel)

private theorem key318767888_slice2 : cauchyMapAt8 318767888 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318767888).trans (by decide +kernel)

private theorem key318767888_slice3 : cauchyMapAt8 318767888 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318767888).trans (by decide +kernel)

private def poly260 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x420000000000000041100000000000004101000000000000c10010000000000041000100000000008100001000000000410000010000000020110000000000004010100000000000401000100000000060011000000000002001010000000000100100100000000020010001000000004000110000000000c000101000000000400010010000000040000110000000004000002000000000400000110)

private theorem key318767888_sum : mergeRows8 32 [poly258, poly259, poly3, poly3] = poly260 := by decide +kernel

private theorem key318767888_sign : coefficientCheck8 poly260 = true := by decide +kernel

private theorem key318767888 : checkKey 318767888 = true :=
  checkSlices key318767888_slice0 key318767888_slice1 key318767888_slice2 key318767888_slice3 key318767888_sum key318767888_sign

private theorem batch116 : Checked [318768128] := checkedRun (by decide +kernel)

private def poly261 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4040001000000000803110000000000140310010000000008031000010000001803010100000000180300020000000010030001010000000602120000000000300211010000000010021100010000002602100200000000280210010100000018020201000000004802010200000000300201010100000018020003000000003002000201000000120112010000000030011102000000003001110101000000140110030000000028011002010000001801020200000000180101030000000030010102010000000401000400000000100100030100000006001202000000000800110300000000100011020100000002001004000000000800100301) ++ wordPoly (nat_lit 1) (nat_lit 0x204100000))

private theorem key318771200_slice0 : cauchyMapAt8 318771200 c4Blocks d2c3Map = poly261 := (CompiledRows.c4Check 318771200).trans (by decide +kernel)

private def poly262 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7031001000000000f0211010000000011021002000000000f0210010100000005011201000000000f011102000000000f0111010100000007011003000000000f01100201)

private theorem key318771200_slice1 : cauchyMapAt8 318771200 P5Blocks negD2c2Map = poly262 := (CompiledRows.P5Check 318771200).trans (by decide +kernel)

private def poly263 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x70310010000000007030002000000000f021101000000000f021002000000000f02100101000000170201020000000007020003000000000f020002010000000f0111020000000007011003000000000f01100201)

private theorem key318771200_slice2 : cauchyMapAt8 318771200 l5Blocks negL5Map = poly263 := (CompiledRows.l5Check 318771200).trans (by decide +kernel)

private theorem key318771200_slice3 : cauchyMapAt8 318771200 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771200).trans (by decide +kernel)

private def poly264 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x40400010000000008031100000000000403100100000000080310000100000018030101000000001003000200000000100300010100000006021200000000001002110100000000100211000100000004021002000000000802100101000000180202010000000030020102000000003002010101000000100200030000000020020002010000000c0112010000000010011102000000002001110101000000040110030000000008011002010000001801020200000000180101030000000030010102010000000401000400000000100100030100000006001202000000000800110300000000100011020100000002001004000000000800100301) ++ wordPoly (nat_lit 1) (nat_lit 0x204100000))

private theorem key318771200_sum : mergeRows8 32 [poly261, poly262, poly263, poly3] = poly264 := by decide +kernel

private theorem key318771200_sign : coefficientCheck8 poly264 = true := by decide +kernel

private theorem key318771200 : checkKey 318771200 = true :=
  checkSlices key318771200_slice0 key318771200_slice1 key318771200_slice2 key318771200_slice3 key318771200_sum key318771200_sign

private def poly265 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x80310000000000010030001000000000403000010000000100211000000000028021001000000000a0210001000000030020101000000000c020100100000003002000200000000200200011000000030011101000000000c0111001000000028011002000000001a01100110000000300101020000000024010101100000001001000300000000200100021000000010001102000000000c0011011000000008001003000000000a001002100000000c000102100000000400000310)

private theorem key318771201_slice0 : cauchyMapAt8 318771201 c4Blocks d2c3Map = poly265 := (CompiledRows.c4Check 318771201).trans (by decide +kernel)

private def poly266 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xf02100100000000030210001000000007020001100000000f0111010000000003011100100000000f011002000000000b011001100000000b01010110000000070100021000000003001101100000000300100210)

private theorem key318771201_slice1 : cauchyMapAt8 318771201 P5Blocks negD2c2Map = poly266 := (CompiledRows.P5Check 318771201).trans (by decide +kernel)

private def poly267 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xf0210010000000003021000100000000f0200020000000007020001100000000f011002000000000b0110011000000007010002100000000300100210)

private theorem key318771201_slice2 : cauchyMapAt8 318771201 l5Blocks negL5Map = poly267 := (CompiledRows.l5Check 318771201).trans (by decide +kernel)

private def poly268 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x201100110)

private theorem key318771201_slice3 : cauchyMapAt8 318771201 P6m6N6Blocks W0Map = poly268 := (CompiledRows.P6m6N6Check 318771201).trans (by decide +kernel)

private def poly269 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8031000000000001003000100000000040300001000000010021100000000000802100100000000020210001000000030020101000000000c02010010000000200200020000000010020001100000002001110100000000080111001000000008011002000000000401100110000000300101020000000018010101100000001001000300000000100100021000000010001102000000000800110110000000080010030000000002001002100000000c000102100000000400000310)

private theorem key318771201_sum : mergeRows8 32 [poly265, poly266, poly267, poly268] = poly269 := by decide +kernel

private theorem key318771201_sign : coefficientCheck8 poly269 = true := by decide +kernel

private theorem key318771201 : checkKey 318771201 = true :=
  checkSlices key318771201_slice0 key318771201_slice1 key318771201_slice2 key318771201_slice3 key318771201_sum key318771201_sign

private def poly270 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2401010011000000300100120000000050010011010000001001000300000000240100021000000030010002010000003c0100011100000006001210000000000c001201000000000600120010000000140011110000000010001110010000001800110200000000100011011000000020001101010000000c001100110000000a0010120000000010001011010000000800100300000000060010021000000018001002010000000c001001110000001800021100000000180002011000000018000112000000003000011101000000180001021000000024000101110000000400001300000000100000120100000004000003100000000c00000211) ++ (wordPoly (nat_lit 32) (nat_lit 0xc021000100000002802100001000000180202000000000030020110000000009002010100000000240201001000000030020100010000004c020011000000002002001001000000480200020000000034020001100000006002000101000000180200001100000012011200000000001c01111000000000600111010000000014011100100000003001110001000000200110110000000018011010010000003c0110020000000012011001100000005001100101000000120110001100000018010210000000003001020100000000180102001000000078010111000000003001011001000000480101020000000060010101100000006001010101) ++ wordPoly (nat_lit 10) (nat_lit 0x40400000000000014031000000000001803010000000000100300100000000030030001000000000c030000100000001003000001000000300211000000000014021010000000004c02100100)))

private theorem key318771216_slice0 : cauchyMapAt8 318771216 c4Blocks d2c3Map = poly270 := (CompiledRows.c4Check 318771216).trans (by decide +kernel)

private def poly271 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf021000010000002f020110000000002f0201001000000023020011000000001f0200100100000023020001100000001702000011000000050112000000000003011110000000001f0111010000000013011100100000000f011100010000000301101100000000170110020000000011011001100000001f011001010000000b01100011000000170102100000000017010200100000002f010111000000002f010110010000002f0101011000000023010100110000000f010012000000001f010011010000000f01000210000000170100011100000005001200100000000f001101100000000b0011001100000007001002100000000b00100111) ++ wordPoly (nat_lit 7) (nat_lit 0x7031000000000000f030010000000000f030000100000000f02110000000000010210100000000023021001000000000902100010))

private theorem key318771216_slice1 : cauchyMapAt8 318771216 P5Blocks negD2c2Map = poly271 := (CompiledRows.P5Check 318771216).trans (by decide +kernel)

private def poly272 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf030001000000000f021100000000000f021010000000001f021001000000000b021000100000000f021000010000002f020101000000001f02001100000000170200020000000017020001100000001f020001010000000f011110000000001f011101000000000f0111001000000017011011000000000f0110100100000017011002000000000f011001100000001f011001010000000b011000110000002f010111000000002f010101100000000f010012000000001f010011010000000f0100021000000017010001110000000f001111000000000f0011011000000007001012000000000f0010110100000007001002100000000b00100111) ++ wordPoly (nat_lit 1) (nat_lit 0x703100000))

private theorem key318771216_slice2 : cauchyMapAt8 318771216 l5Blocks negL5Map = poly272 := (CompiledRows.l5Check 318771216).trans (by decide +kernel)

private def poly273 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x8011100100000000601100011)

private theorem key318771216_slice3 : cauchyMapAt8 318771216 P6m6N6Blocks W0Map = poly273 := (CompiledRows.P6m6N6Check 318771216).trans (by decide +kernel)

private def poly274 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3001020100000000180101110000000048010102000000006001010101000000100100120000000010010011010000001001000300000000040100021000000030010002010000000c0100011100000006001210000000000c001201000000000400111100000000100011100100000018001102000000000f00110110000000200011010100000002001012000000000800100300000000090010021000000018001002010000000b001001110000001800021100000000180002011000000018000112000000003000011101000000180001021000000024000101110000000400001300000000100000120100000004000003100000000c00000211) ++ wordPoly (nat_lit 29) (nat_lit 0x4040000000000000403100000000000180301000000000020030001000000000303000010000000100300000100000010021100000000000202101000000000080210010000000009021000100000000802100001000000180202000000000060020101000000000b02010010000000300201000100000008020011000000003002000200000000070200011000000040020001010000000c011200000000000801111000000000200111010000000007011100100000002001110001000000040110110000000008011010010000000c011002000000000f011001100000001001100101))

private theorem key318771216_sum : mergeRows8 32 [poly270, poly271, poly272, poly273] = poly274 := by decide +kernel

private theorem key318771216_sign : coefficientCheck8 poly274 = true := by decide +kernel

private theorem key318771216 : checkKey 318771216 = true :=
  checkSlices key318771216_slice0 key318771216_slice1 key318771216_slice2 key318771216_slice3 key318771216_sum key318771216_sign

private def poly275 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30020100000000002002001000000000600200010000000038020000100000003001110000000000180110100000000050011001000000002c011000100000003001011000000000600101010000000048010100100000005001001100000000180100101000000030010002000000007c0100011000000014010000200000001000111000000000200011010000000018001100100000001000101100000000060010101000000018001002000000002000100110000000040010002000000030000111000000000c000110100000003c000101100000000c000100200000001000001200000000140000111000000018000002100000001000000120) ++ wordPoly (nat_lit 2) (nat_lit 0x10030000000000002802100000))

private theorem key318771217_slice0 : cauchyMapAt8 318771217 c4Blocks d2c3Map = poly275 := (CompiledRows.c4Check 318771217).trans (by decide +kernel)

private def poly276 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xf021000000000001f020010000000001f020000100000000f011100000000001f0110010000000017011000100000002f010110000000002f010100100000001f010011000000001301001010000000270100011000000007010000200000000f00110010000000130010011000000003001000200000000b000110100000000700001110)

private theorem key318771217_slice1 : cauchyMapAt8 318771217 P5Blocks negD2c2Map = poly276 := (CompiledRows.P5Check 318771217).trans (by decide +kernel)

private def poly277 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xf021000000000001f0200010000000007020000100000000f011010000000001f0110010000000017011000100000001f010011000000000701001010000000270100011000000007010000200000000f0010110000000003001010100000001300100110000000030010002000000007000011100000000700000120)

private theorem key318771217_slice2 : cauchyMapAt8 318771217 l5Blocks negL5Map = poly277 := (CompiledRows.l5Check 318771217).trans (by decide +kernel)

private def poly278 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2011000100000000401001010)

private theorem key318771217_slice3 : cauchyMapAt8 318771217 P6m6N6Blocks W0Map = poly278 := (CompiledRows.P6m6N6Check 318771217).trans (by decide +kernel)

private def poly279 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x10030000000000000802100000000000300201000000000040020001000000001002000010000000200111000000000008011010000000001001100100000000010110001000000060010101000000001801010010000000100100110000000030010002000000002c010001100000000401000020000000100011100000000020001101000000000800110010000000020010101000000018001002000000000700100110000000030010002000000030000111000000003c000101100000000c000100200000001000001200000000040000111000000018000002100000000800000120)

private theorem key318771217_sum : mergeRows8 32 [poly275, poly276, poly277, poly278] = poly279 := by decide +kernel

private theorem key318771217_sign : coefficientCheck8 poly279 = true := by decide +kernel

private theorem key318771217 : checkKey 318771217 = true :=
  checkSlices key318771217_slice0 key318771217_slice1 key318771217_slice2 key318771217_slice3 key318771217_sum key318771217_sign

private def poly280 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60012000000000014001110000000001800110100000000100011001000000010001100010000001400101100000000010010101000000010001010010000000c001002000000000c00100110000000180010010100000001001000200000000c0010001100000018000210000000001800020010000000180001200000000030000111000000002400011010000000300001100100000030000101100000000c0001002000000024000100110000000c0000210000000010000020010000000c000012000000001000001110000000200000110100000018000010110000000c00000210000000040000012000000018000001110000000800000021) ++ wordPoly (nat_lit 26) (nat_lit 0x1803000000000000260210000000000048020100000000004c02001000000000480200010000000034020000100000003002000001000000300111000000000020011010000000003c0110010000000012011000100000002801100001000000180102000000000078010110000000004801010100000000600101001000000030010100010000001c0100200000000060010011000000002401001010000000500100100100000018010002000000004801000110000000300100010100000008010000200000003c01000011))

private theorem key318771232_slice0 : cauchyMapAt8 318771232 c4Blocks d2c3Map = poly280 := (CompiledRows.c4Check 318771232).trans (by decide +kernel)

private def poly281 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x1102100000000000230200100000000023020000100000000f011100000000000301101000000000170110010000000011011000100000000f011000010000002f010110000000002f0101001000000003010020000000001f010011000000001f010010010000001f01000110000000040100002000000017010000110000000f0011001000000001001010100000000f0010011000000002001000200000000b00100011)

private theorem key318771232_slice1 : cauchyMapAt8 318771232 P5Blocks negD2c2Map = poly281 := (CompiledRows.P5Check 318771232).trans (by decide +kernel)

private def poly282 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf020000010000000f01110000000000170110100000000017011001000000000f011000100000000f011000010000002f010110000000002f0101001000000017010020000000001f0100110000000027010010100000001f010010010000001f010001100000000f0100002000000017010000110000000f001110000000000f001100100000000f0010110000000004001010100000000f001010010000000f0010011000000004001000200000000b0010001100000017000120000000002f00011010000000170001002000000007000021000000000f000020010000000f00001110000000170000101100000007000001200000000700000021) ++ wordPoly (nat_lit 6) (nat_lit 0x7030000000000000f0210000000000017020100000000001f0200100000000017020001000000001702000010))

private theorem key318771232_slice2 : cauchyMapAt8 318771232 l5Blocks negL5Map = poly282 := (CompiledRows.l5Check 318771232).trans (by decide +kernel)

private theorem key318771232_slice3 : cauchyMapAt8 318771232 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771232).trans (by decide +kernel)

private def poly283 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x301001010000000100100100100000018010002000000000801000110000000300100010100000003010000200000000c010000110000000600120000000000040011100000000018001101000000000f00110010000000100011000100000004001011000000000c001002000000001300100110000000180010010100000004001000200000000b001000110000001800021000000000180002001000000030000111000000000b00011010000000300001100100000030000101100000000b00010020000000240001001100000004000021000000000c0000120000000020000011010000000c0000021000000003000001200000001800000111) ++ wordPoly (nat_lit 17) (nat_lit 0x1003000000000000040210000000000030020100000000000802001000000000300200010000000007020000100000002002000001000000100111000000000004011010000000000c011001000000000f01100010000000080110000100000018010200000000001801011000000000480101010000000030010100010000002001001100))

private theorem key318771232_sum : mergeRows8 32 [poly280, poly281, poly282, poly3] = poly283 := by decide +kernel

private theorem key318771232_sign : coefficientCheck8 poly283 = true := by decide +kernel

private theorem key318771232 : checkKey 318771232 = true :=
  checkSlices key318771232_slice0 key318771232_slice1 key318771232_slice2 key318771232_slice3 key318771232_sum key318771232_sign

private def poly284 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x300200000000000028011000000000003001010000000000500100100000000030010001000000005c01000010000000100011000000000010001010000000001800100100000000160010001000000030000110000000003000010010000000100000200000000020000011000000002c0000101000000024000001100000001800000020)

private theorem key318771233_slice0 : cauchyMapAt8 318771233 c4Blocks d2c3Map = poly284 := (CompiledRows.c4Check 318771233).trans (by decide +kernel)

private def poly285 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xf011000000000001f010010000000001f010000100000000f001000100000000700001010)

private theorem key318771233_slice1 : cauchyMapAt8 318771233 P5Blocks negD2c2Map = poly285 := (CompiledRows.P5Check 318771233).trans (by decide +kernel)

private def poly286 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xf020000000000000f011000000000001f010010000000001f010000100000000f001010000000000f001000100000000f000020000000001f000010100000000f00000020)

private theorem key318771233_slice2 : cauchyMapAt8 318771233 l5Blocks negL5Map = poly286 := (CompiledRows.l5Check 318771233).trans (by decide +kernel)

private theorem key318771233_slice3 : cauchyMapAt8 318771233 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771233).trans (by decide +kernel)

private def poly287 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x200200000000000008011000000000003001010000000000100100100000000030010001000000001c01000010000000100011000000000018001001000000000900100010000000300001100000000030000100100000002000001100000000040000101000000024000001100000000800000020)

private theorem key318771233_sum : mergeRows8 32 [poly284, poly285, poly286, poly3] = poly287 := by decide +kernel

private theorem key318771233_sign : coefficientCheck8 poly287 = true := by decide +kernel

private theorem key318771233 : checkKey 318771233 = true :=
  checkSlices key318771233_slice0 key318771233_slice1 key318771233_slice2 key318771233_slice3 key318771233_sum key318771233_sign

private def poly288 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x180200000000000014011000000000001801010000000000300100100000000010010001000000002401000010000000100100000100000008001100000000000a00101000000000080010010000000006001000100000000800100001000000180001100000000018000100100000000c000020000000000c00001100000000100000101000000010000010010000000c0000011000000004000000200000000c00000011)

private theorem key318771248_slice0 : cauchyMapAt8 318771248 c4Blocks d2c3Map = poly288 := (CompiledRows.c4Check 318771248).trans (by decide +kernel)

private def poly289 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7011000000000000f010010000000000f010000100000000700100010)

private theorem key318771248_slice1 : cauchyMapAt8 318771248 P5Blocks negD2c2Map = poly289 := (CompiledRows.P5Check 318771248).trans (by decide +kernel)

private def poly290 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x70200000000000007011000000000000f010010000000000f010000100000000700101000000000070010001000000007000020000000000f000010100000000700000020)

private theorem key318771248_slice2 : cauchyMapAt8 318771248 l5Blocks negL5Map = poly290 := (CompiledRows.l5Check 318771248).trans (by decide +kernel)

private theorem key318771248_slice3 : cauchyMapAt8 318771248 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771248).trans (by decide +kernel)

private def poly291 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x1002000000000000040110000000000018010100000000001001001000000000100100010000000004010000100000001001000001000000080011000000000002001010000000000800100100000000090010001000000008001000010000001800011000000000180001001000000004000020000000000c0000110000000010000010010000000c0000011000000003000000200000000c00000011)

private theorem key318771248_sum : mergeRows8 32 [poly288, poly289, poly290, poly3] = poly291 := by decide +kernel

private theorem key318771248_sign : coefficientCheck8 poly291 = true := by decide +kernel

private theorem key318771248 : checkKey 318771248 = true :=
  checkSlices key318771248_slice0 key318771248_slice1 key318771248_slice2 key318771248_slice3 key318771248_sum key318771248_sign

private theorem batch124 : Checked [318771249, 318771264] := checkedRun (by decide +kernel)

private def poly292 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x200210000100000048020101000000004802000200000000300200010100000008012100000000000e012001000000000801200001000000120112000000000080011101000000003001110001000000600110020000000068011001010000003001020100000000900101020000000060010101010000003001000300000000600100020100000002002200000000000a0021010000000008002100010000000800200200000000080020010100000018001201000000003c0011020000000040001101010000001800100300000000300010020100000018000202000000001800010300000000300001020100000004000004000000001000000301) ++ wordPoly (nat_lit 28) (nat_lit 0x4130000000000000c121000000000001812010000000000301200010000000010120000010000001811110000000000261110010000000010111000010000001811020000000000781101010000000030110100010000004c11000200000000501100010100000006101200000000002010110100000000101011000100000016101002000000001810100101000000181002010000000030100102000000003010010101000000101000030000000020100002010000000a031000000000001003000100000000060220000000000020021100000000004c02100100))

private theorem key318771456_slice0 : cauchyMapAt8 318771456 c4Blocks d2c3Map = poly292 := (CompiledRows.c4Check 318771456).trans (by decide +kernel)

private def poly293 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x7121000000000000f120001000000000f1111000000000019111001000000000f111000010000002f1101010000000023110002000000001f11000101000000051012000000000017101101000000000f101100010000000d101002000000000f1010010100000017100201000000002f100102000000002f100101010000000f100003000000001f100002010000001f0210010000000001012001000000002f0111010000000035011002000000002f01100101000000010021010000000001002002000000000b001201000000001f001102000000001f001101010000000f001003000000001f00100201)

private theorem key318771456_slice1 : cauchyMapAt8 318771456 P5Blocks negD2c2Map = poly293 := (CompiledRows.P5Check 318771456).trans (by decide +kernel)

private def poly294 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x7121000000000000f120001000000000f1111000000000017111001000000000f111000010000002f110101000000001f110002000000001f110001010000000f101101000000000f101002000000000f1010010100000007022000000000001f02100100000000170200020000000007012100000000000f012001000000000f012000010000002f0111010000000027011002000000002f011001010000002f010102000000000f010003000000001f01000201000000070021010000000007002002000000000f002001010000000f0011020000000007001003000000000f00100201)

private theorem key318771456_slice2 : cauchyMapAt8 318771456 l5Blocks negL5Map = poly294 := (CompiledRows.l5Check 318771456).trans (by decide +kernel)

private def poly295 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x8101101000000000810100101)

private theorem key318771456_slice3 : cauchyMapAt8 318771456 P6m6N6Blocks W0Map = poly295 := (CompiledRows.P6m6N6Check 318771456).trans (by decide +kernel)

private def poly296 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1003000100000000010220000000000020021100000000000c02100100000000200210000100000048020101000000003002000200000000300200010100000003012001000000000701200001000000120112000000000020011101000000003001110001000000020110020000000008011001010000003001020100000000600101020000000060010101010000002001000300000000400100020100000002002200000000000800210001000000010020020000000007002001010000000c001201000000000c00110200000000200011010100000018000202000000001800010300000000300001020100000004000004000000001000000301) ++ wordPoly (nat_lit 15) (nat_lit 0x413000000000000031210000000000018120100000000001012000100000000101200000100000007111100000000000b111001000000000f111000010000001811020000000000181101010000000030110100010000000811000200000000101100010100000007101002000000000a03100000))

private theorem key318771456_sum : mergeRows8 32 [poly292, poly293, poly294, poly295] = poly296 := by decide +kernel

private theorem key318771456_sign : coefficientCheck8 poly296 = true := by decide +kernel

private theorem key318771456 : checkKey 318771456 = true :=
  checkSlices key318771456_slice0 key318771456_slice1 key318771456_slice2 key318771456_slice3 key318771456_sum key318771456_sign

private def poly297 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30110100000000005011000100000000101100001000000010101100000000001810100100000000041010001000000030100101000000000c1001001000000020100002000000001410000110000000200210000000000030020001000000000c020000100000000801200000000000300111000000000068011001000000001a01100010000000600101010000000018010100100000006001000200000000400100011000000008002100000000000800200100000000020020001000000040001101000000001000110010000000300010020000000020001001100000003000010200000000240001011000000010000003000000002000000210) ++ wordPoly (nat_lit 2) (nat_lit 0x10120000000000001011100000))

private theorem key318771457_slice0 : cauchyMapAt8 318771457 c4Blocks d2c3Map = poly297 := (CompiledRows.c4Check 318771457).trans (by decide +kernel)

private def poly298 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xf111000000000001f110001000000000f101100000000000f1010010000000003101000100000002f100101000000001f1000020000000007100001100000002f011001000000000b011000100000000f010001100000001f0011010000000007001100100000001f0010020000000013001001100000000b000101100000000700000210)

private theorem key318771457_slice1 : cauchyMapAt8 318771457 P5Blocks negD2c2Map = poly298 := (CompiledRows.P5Check 318771457).trans (by decide +kernel)

private def poly299 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xf111000000000001f1100010000000007110000100000000f10100100000000031010001000000007100001100000000f012000000000002f011001000000000b011000100000001f010002000000000f010001100000000f0020010000000003002000100000000f001002000000000f001001100000000700000210)

private theorem key318771457_slice2 : cauchyMapAt8 318771457 l5Blocks negL5Map = poly299 := (CompiledRows.l5Check 318771457).trans (by decide +kernel)

private def poly300 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2101001000000000400100110)

private theorem key318771457_slice3 : cauchyMapAt8 318771457 P6m6N6Blocks W0Map = poly300 := (CompiledRows.P6m6N6Check 318771457).trans (by decide +kernel)

private def poly301 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x10120000000000000f11100000000000301101000000000010110001000000000811000010000000051010010000000003101000100000000c100100100000000410000110000000200210000000000030020001000000000c0200001000000007012000000000003001110000000000080110010000000002011000100000006001010100000000180101001000000040010002000000002001000110000000080021000000000007002001000000000100200010000000200011010000000008001100100000003000010200000000180001011000000010000003000000001000000210)

private theorem key318771457_sum : mergeRows8 32 [poly297, poly298, poly299, poly300] = poly301 := by decide +kernel

private theorem key318771457_sign : coefficientCheck8 poly301 = true := by decide +kernel

private theorem key318771457 : checkKey 318771457 = true :=
  checkSlices key318771457_slice0 key318771457_slice1 key318771457_slice2 key318771457_slice3 key318771457_sum key318771457_sign

private def poly302 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8001000101000000240100001100000008002100000000000e0020010000000001002000100000000800200001000000120012000000000020001110000000005c0011010000000018001100100000003000110001000000200010110000000018001010010000003a00100200000000120010011000000050001001010000001200100011000000180002100000000018000201000000001800020010000000600001110000000030000110010000003000010200000000540001011000000030000101010000002400010011000000240000120000000040000011010000000c000003000000001c0000021000000020000002010000003000000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x30100110000000004810010100000000241001001000000030100100010000002810001100000000201000100100000024100002000000001c10000110000000301000010100000018100000110000000c030000000000003e02100000000000300201000000000024020010000000006c020001000000001c0200001000000020020000010000000c0120000000000064011100000000002a011010000000009e011001000000001801100010000000580110000100000018010200000000004801011000000000c0010101000000003c010100100000003001010001000000700100110000000030010010010000006c010002000000005001000110) ++ wordPoly (nat_lit 12) (nat_lit 0x24120000000000001c111000000000006011010000000000281100100000000070110001000000001811000010000000401100000100000018101100000000000210101000000000221010010000000010101000010000001810020000)))

private theorem key318771472_slice0 : cauchyMapAt8 318771472 c4Blocks d2c3Map = poly302 := (CompiledRows.c4Check 318771472).trans (by decide +kernel)

private def poly303 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3110000100000000f10110000000000011010100000000015101001000000000f101000010000002f1001010000000003100011000000001f1000020000000004100001100000001f100001010000000f021000000000001f020010000000001f020000100000000f011100000000000101101000000000450110010000000011011000100000000f011000010000002f010110000000002f0101001000000023010011000000001f010010010000002301000110000000170100001100000001002001000000001f001101000000000f0011001000000003001011000000001f001002000000000d001001100000001f001001010000000b00100011) ++ wordPoly (nat_lit 3) (nat_lit 0x131110000000000003110010000000002311000100))

private theorem key318771472_slice1 : cauchyMapAt8 318771472 P5Blocks negD2c2Map = poly303 := (CompiledRows.P5Check 318771472).trans (by decide +kernel)

private def poly304 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17021000000000001f020001000000000f012000000000001f0111000000000027011010000000003f011001000000001f011000100000001f011000010000002f010101000000002f010011000000001f0100020000000027010001100000001f0100010100000007002100000000000f0020010000000004002000100000000f002000010000001f001110000000000f001101000000001f0011001000000017001011000000001f001010010000000f0010020000000013001001100000000f0010010100000017001000110000002f000111000000002f000101100000000f000012000000001f000011010000000f000002100000001700000111) ++ wordPoly (nat_lit 17) (nat_lit 0xf120000000000000f111000000000002f110100000000001f110010000000002f1100010000000017110000100000001f110000010000000f10110000000000171010010000000004101000100000000f101000010000002f100110000000002f100100100000001f100011000000001f100010010000001f100001100000001710000011))

private theorem key318771472_slice2 : cauchyMapAt8 318771472 l5Blocks negL5Map = poly304 := (CompiledRows.l5Check 318771472).trans (by decide +kernel)

private theorem key318771472_slice3 : cauchyMapAt8 318771472 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771472).trans (by decide +kernel)

private def poly305 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4c01000200000000040100011000000060010001010000000c0100001100000003002001000000000200200010000000070020000100000012001200000000002c0011010000000017001100100000003000110001000000040010110000000007001010010000000a001002000000000f0010011000000020001001010000001100100011000000180002100000000018000201000000001800020010000000300001110000000030000110010000003000010200000000240001011000000030000101010000002400010011000000140000120000000020000011010000000c000003000000000c0000021000000020000002010000001800000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x311000010000000201100000100000007101100000000000b1010010000000004101000100000000f10100001000000181002000000000018100101000000000b1001001000000030100100010000000410001100000000041000020000000010100001010000000c030000000000001602100000000000300201000000000004020010000000004c0200010000000003020000100000002002000001000000030120000000000034011100000000001801100100000000190110001000000028011000010000001801020000000000180101100000000090010101000000000c0101001000000030010100010000001c010011000000001001001001) ++ wordPoly (nat_lit 5) (nat_lit 0x14120000000000000711100000000000301101000000000004110010000000001c11000100)))

private theorem key318771472_sum : mergeRows8 32 [poly302, poly303, poly304, poly3] = poly305 := by decide +kernel

private theorem key318771472_sign : coefficientCheck8 poly305 = true := by decide +kernel

private theorem key318771472 : checkKey 318771472 = true :=
  checkSlices key318771472_slice0 key318771472_slice1 key318771472_slice2 key318771472_slice3 key318771472_sum key318771472_sign

private def poly306 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x40110000000000001010100000000000301001000000000020100010000000003010000100000000281000001000000020020000000000005801100000000000300101000000000030010010000000008001000100000000500100001000000008002000000000003000110000000000180010100000000050001001000000002c00100010000000300001100000000030000101000000003c000100100000004000001100000000140000101000000020000002000000005c000001100000001000000020)

private theorem key318771473_slice0 : cauchyMapAt8 318771473 c4Blocks d2c3Map = poly306 := (CompiledRows.c4Check 318771473).trans (by decide +kernel)

private def poly307 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xf101000000000001f100001000000000f011000000000001f010010000000001f010000100000001f00100100000000170010001000000007000010100000000700000110)

private theorem key318771473_slice1 : cauchyMapAt8 318771473 P5Blocks negD2c2Map = poly307 := (CompiledRows.P5Check 318771473).trans (by decide +kernel)

private def poly308 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x1f110000000000000f101000000000001f100010000000001f100000100000001f011000000000001f0100010000000007010000100000000f002000000000001f001010000000000f0010010000000023001000100000001f0000110000000007000010100000001f000001100000000700000020)

private theorem key318771473_slice2 : cauchyMapAt8 318771473 l5Blocks negL5Map = poly308 := (CompiledRows.l5Check 318771473).trans (by decide +kernel)

private theorem key318771473_slice3 : cauchyMapAt8 318771473 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771473).trans (by decide +kernel)

private def poly309 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x20110000000000000f1010000000000030100100000000001010000100000000081000001000000020020000000000002801100000000000300101000000000010010010000000006001000100000000280100001000000007002000000000003000110000000000070010100000000020001001000000000f00100010000000300001100000000030000101000000003c0001001000000020000011000000000400001010000000200000020000000034000001100000000800000020)

private theorem key318771473_sum : mergeRows8 32 [poly306, poly307, poly308, poly3] = poly309 := by decide +kernel

private theorem key318771473_sign : coefficientCheck8 poly309 = true := by decide +kernel

private theorem key318771473 : checkKey 318771473 = true :=
  checkSlices key318771473_slice0 key318771473_slice1 key318771473_slice2 key318771473_slice3 key318771473_sum key318771473_sign

private def poly310 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x24110000000000000c101000000000001810010000000000181000100000000018100001000000001010000010000000101000000100000024020000000000003e0110000000000030010100000000004801001000000000480100010000000038010000100000002001000001000000060020000000000020001100000000001c001010000000002c00100100000000100010001000000020001000010000003000011000000000180001010000000030000100100000000c000020000000003000001100000000100000101000000020000010010000000c000002000000002800000110000000100000010100000004000000200000001800000011)

private theorem key318771488_slice0 : cauchyMapAt8 318771488 c4Blocks d2c3Map = poly310 := (CompiledRows.c4Check 318771488).trans (by decide +kernel)

private def poly311 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x7101000000000000f100001000000000f011000000000001f010010000000001f010000100000000f001001000000000f00100010)

private theorem key318771488_slice1 : cauchyMapAt8 318771488 P5Blocks negD2c2Map = poly311 := (CompiledRows.P5Check 318771488).trans (by decide +kernel)

private def poly312 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xf1100000000000007101000000000000f100010000000000f10000010000000070200000000000017011000000000000f010010000000000f010001000000000f01000010000000070020000000000017001010000000000700100100000000170010001000000007000020000000000f000011000000000f000010100000000f000001100000000700000020)

private theorem key318771488_slice2 : cauchyMapAt8 318771488 l5Blocks negL5Map = poly312 := (CompiledRows.l5Check 318771488).trans (by decide +kernel)

private theorem key318771488_slice3 : cauchyMapAt8 318771488 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771488).trans (by decide +kernel)

private def poly313 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x1411000000000000031010000000000018100100000000000810001000000000081000010000000010100000010000001c020000000000001601100000000000300101000000000018010010000000003801000100000000080100001000000020010000010000000100200000000000200011000000000004001010000000001400100100000000170010001000000020001000010000003000011000000000180001010000000030000100100000000400002000000000200000110000000020000010010000000c000002000000001800000110000000100000010100000003000000200000001800000011)

private theorem key318771488_sum : mergeRows8 32 [poly310, poly311, poly312, poly3] = poly313 := by decide +kernel

private theorem key318771488_sign : coefficientCheck8 poly313 = true := by decide +kernel

private theorem key318771488 : checkKey 318771488 = true :=
  checkSlices key318771488_slice0 key318771488_slice1 key318771488_slice2 key318771488_slice3 key318771488_sum key318771488_sign

private theorem batch130 : Checked [318771489, 318771504] := checkedRun (by decide +kernel)

private def poly314 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x601100010000000020110000010000002410110000000000341010010000000018101000010000001810020000000000781001010000000030100100010000004c100002000000005010000101000000120210000000000018020001000000000c0120000000000028011100000000005c01100100000000280110000100000048010101000000004801000200000000300100010100000008002100000000000e0020010000000008002000010000000c00120000000000500011010000000020001100010000003a00100200000000400010010100000018000201000000004800010200000000300001010100000018000003000000003000000201) ++ wordPoly (nat_lit 8) (nat_lit 0xc21000000000000022010000000000018200100000000001c2000010000000010200000010000000c1200000000000020111000000000003011010000))

private theorem key318771712_slice0 : cauchyMapAt8 318771712 c4Blocks d2c3Map = poly314 := (CompiledRows.c4Check 318771712).trans (by decide +kernel)

private def poly315 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x12010000000000003200001000000000f111000000000001f110001000000000f101100000000001b101001000000000f101000010000002f1001010000000023100002000000001f10000101000000270110010000000001002001000000001f0011010000000023001002000000001f00100101)

private theorem key318771712_slice1 : cauchyMapAt8 318771712 P5Blocks negD2c2Map = poly315 := (CompiledRows.P5Check 318771712).trans (by decide +kernel)

private def poly316 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x721000000000000172001000000000017200001000000000f2000000100000017111000000000001f110001000000001f1011000000000027101001000000001f101000010000002f100101000000001f100002000000001f100001010000000f012000000000002701100100000000170100020000000007002100000000000f002001000000000f002000010000001f0011010000000017001002000000001f00100101000000170001020000000007000003000000000f00000201)

private theorem key318771712_slice2 : cauchyMapAt8 318771712 l5Blocks negL5Map = poly316 := (CompiledRows.l5Check 318771712).trans (by decide +kernel)

private theorem key318771712_slice3 : cauchyMapAt8 318771712 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771712).trans (by decide +kernel)

private def poly317 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7111000000000003011010000000000201100010000000020110000010000000b101100000000000f1010010000000017101000010000001810020000000000181001010000000030100100010000000810000200000000101000010100000012021000000000001802000100000000030120000000000028011100000000000c011001000000002801100001000000480101010000000030010002000000003001000101000000030020010000000007002000010000000c0012000000000010001101000000002000110001000000010010020000000018000201000000003000010200000000300001010100000010000003000000002000000201) ++ wordPoly (nat_lit 2) (nat_lit 0x4210000000000000c12000000))

private theorem key318771712_sum : mergeRows8 32 [poly314, poly315, poly316, poly3] = poly317 := by decide +kernel

private theorem key318771712_sign : coefficientCheck8 poly317 = true := by decide +kernel

private theorem key318771712 : checkKey 318771712 = true :=
  checkSlices key318771712_slice0 key318771712_slice1 key318771712_slice2 key318771712_slice3 key318771712_sum key318771712_sign

private def poly318 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x102000000000000020110000000000001810100000000000301001000000000050100001000000001010000010000000280110000000000030010001000000000c01000010000000080020000000000020001100000000004000100100000000100010001000000030000101000000000c0001001000000030000002000000002000000110)

private theorem key318771713_slice0 : cauchyMapAt8 318771713 c4Blocks d2c3Map = poly318 := (CompiledRows.c4Check 318771713).trans (by decide +kernel)

private def poly319 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xf101000000000001f100001000000001f0010010000000007001000100000000700000110)

private theorem key318771713_slice1 : cauchyMapAt8 318771713 P5Blocks negD2c2Map = poly319 := (CompiledRows.P5Check 318771713).trans (by decide +kernel)

private def poly320 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xf200000000000001f101000000000001f1000010000000007100000100000000f002000000000001f0010010000000007001000100000000f000002000000000700000110)

private theorem key318771713_slice2 : cauchyMapAt8 318771713 l5Blocks negL5Map = poly320 := (CompiledRows.l5Check 318771713).trans (by decide +kernel)

private theorem key318771713_slice3 : cauchyMapAt8 318771713 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771713).trans (by decide +kernel)

private def poly321 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x20110000000000001710100000000000301001000000000010100001000000000810000010000000280110000000000030010001000000000c010000100000000700200000000000200011000000000030000101000000000c0001001000000020000002000000001000000110)

private theorem key318771713_sum : mergeRows8 32 [poly318, poly319, poly320, poly3] = poly321 := by decide +kernel

private theorem key318771713_sign : coefficientCheck8 poly321 = true := by decide +kernel

private theorem key318771713 : checkKey 318771713 = true :=
  checkSlices key318771713_slice0 key318771713_slice1 key318771713_slice2 key318771713_slice3 key318771713_sum key318771713_sign

private def poly322 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0xc2000000000000030110000000000002010100000000000301001000000000018100010000000004810000100000000101000001000000020100000010000000c020000000000003801100000000000180101000000000018010010000000004801000100000000140100001000000010010000010000000c002000000000002800110000000000120010100000000048001001000000000a0010001000000028001000010000001800011000000000300001010000000018000100100000002400001100000000100000100100000024000002000000001c0000011000000020000001010000000c00000011)

private theorem key318771728_slice0 : cauchyMapAt8 318771728 c4Blocks d2c3Map = poly322 := (CompiledRows.c4Check 318771728).trans (by decide +kernel)

private def poly323 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xf101000000000001f1000010000000007011000000000000f010010000000000f010000100000001f001001000000000700100010)

private theorem key318771728_slice1 : cauchyMapAt8 318771728 P5Blocks negD2c2Map = poly323 := (CompiledRows.P5Check 318771728).trans (by decide +kernel)

private def poly324 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x7200000000000000f1100000000000017101000000000000f100010000000000f100001000000000f100000100000000f011000000000000f010001000000000f002000000000000f0010100000000017001001000000000f001000100000000f0000110000000007000002000000000f00000110)

private theorem key318771728_slice2 : cauchyMapAt8 318771728 l5Blocks negL5Map = poly324 := (CompiledRows.l5Check 318771728).trans (by decide +kernel)

private theorem key318771728_slice3 : cauchyMapAt8 318771728 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771728).trans (by decide +kernel)

private def poly325 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x4200000000000002011000000000000071010000000000030100100000000000810001000000000181000010000000020100000010000000c0200000000000020011000000000001801010000000000080100100000000038010001000000000401000010000000100100000100000003002000000000002800110000000000020010100000000010001001000000000d001000100000002800100001000000180001100000000030000101000000001800010010000000140000110000000010000010010000001c000002000000000c0000011000000020000001010000000c00000011)

private theorem key318771728_sum : mergeRows8 32 [poly322, poly323, poly324, poly3] = poly325 := by decide +kernel

private theorem key318771728_sign : coefficientCheck8 poly325 = true := by decide +kernel

private theorem key318771728 : checkKey 318771728 = true :=
  checkSlices key318771728_slice0 key318771728_slice1 key318771728_slice2 key318771728_slice3 key318771728_sum key318771728_sign

private theorem batch134 : Checked [318771729, 318771744] := checkedRun (by decide +kernel)

private def poly326 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0xc200000000000000c1100000000000014101000000000001810010000000000301000010000000010100000010000000e0110000000000010010001000000000600200000000000100011000000000024001001000000001000100001000000180001010000000018000002000000001000000101)

private theorem key318771968_slice0 : cauchyMapAt8 318771968 c4Blocks d2c3Map = poly326 := (CompiledRows.c4Check 318771968).trans (by decide +kernel)

private def poly327 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x7101000000000000f100001000000000f00100100)

private theorem key318771968_slice1 : cauchyMapAt8 318771968 P5Blocks negD2c2Map = poly327 := (CompiledRows.P5Check 318771968).trans (by decide +kernel)

private def poly328 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7200000000000000f101000000000000f1000010000000007002000000000000f001001000000000700000200)

private theorem key318771968_slice2 : cauchyMapAt8 318771968 l5Blocks negL5Map = poly328 := (CompiledRows.l5Check 318771968).trans (by decide +kernel)

private theorem key318771968_slice3 : cauchyMapAt8 318771968 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318771968).trans (by decide +kernel)

private def poly329 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x4200000000000000c1100000000000003101000000000001810010000000000101000010000000010100000010000000e0110000000000010010001000000000100200000000000100011000000000004001001000000001000100001000000180001010000000010000002000000001000000101)

private theorem key318771968_sum : mergeRows8 32 [poly326, poly327, poly328, poly3] = poly329 := by decide +kernel

private theorem key318771968_sign : coefficientCheck8 poly329 = true := by decide +kernel

private theorem key318771968 : checkKey 318771968 = true :=
  checkSlices key318771968_slice0 key318771968_slice1 key318771968_slice2 key318771968_slice3 key318771968_sum key318771968_sign

private theorem batch136 : Checked [318771969, 318771984, 318772224] := checkedRun (by decide +kernel)

private def poly330 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8031000000000000c0300010000000006022000000000000c021100000000003002100100000000100210000100000018020101000000002402000200000000180200010100000004012100000000000e01200100000000080120000100000024011101000000003001100200000000300110010100000018010102000000000c0100030000000018010002010000000400210100000000060020020000000008002001010000000c0011020000000008001003000000001000100201)

private theorem key318775296_slice0 : cauchyMapAt8 318775296 c4Blocks d2c3Map = poly330 := (CompiledRows.c4Check 318775296).trans (by decide +kernel)

private def poly331 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xf0210010000000001012001000000000b011101000000000f011002000000000f01100101)

private theorem key318775296_slice1 : cauchyMapAt8 318775296 P5Blocks negD2c2Map = poly331 := (CompiledRows.P5Check 318775296).trans (by decide +kernel)

private def poly332 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x3022000000000000f021001000000000b0200020000000007012001000000000f011002000000000300200200)

private theorem key318775296_slice2 : cauchyMapAt8 318775296 l5Blocks negL5Map = poly332 := (CompiledRows.l5Check 318775296).trans (by decide +kernel)

private theorem key318775296_slice3 : cauchyMapAt8 318775296 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775296).trans (by decide +kernel)

private def poly333 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8031000000000000c0300010000000002022000000000000c021100000000001002100100000000100210000100000018020101000000001802000200000000180200010100000004012100000000000401200100000000080120000100000018011101000000001001100200000000200110010100000018010102000000000c0100030000000018010002010000000400210100000000020020020000000008002001010000000c0011020000000008001003000000001000100201)

private theorem key318775296_sum : mergeRows8 32 [poly330, poly331, poly332, poly3] = poly333 := by decide +kernel

private theorem key318775296_sign : coefficientCheck8 poly333 = true := by decide +kernel

private theorem key318775296 : checkKey 318775296 = true :=
  checkSlices key318775296_slice0 key318775296_slice1 key318775296_slice2 key318775296_slice3 key318775296_sum key318775296_sign

private def poly334 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x100210000000000018020001000000000602000010000000080120000000000030011001000000000c01100010000000180100020000000012010001100000000800200100000000020020001000000010001002000000000c001001100000000600000210)

private theorem key318775297_slice0 : cauchyMapAt8 318775297 c4Blocks d2c3Map = poly334 := (CompiledRows.c4Check 318775297).trans (by decide +kernel)

private def poly335 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf01100100000000030110001000000005010001100000000300100110)

private theorem key318775297_slice1 : cauchyMapAt8 318775297 P5Blocks negD2c2Map = poly335 := (CompiledRows.P5Check 318775297).trans (by decide +kernel)

private theorem key318775297_slice2 : cauchyMapAt8 318775297 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318775297).trans (by decide +kernel)

private theorem key318775297_slice3 : cauchyMapAt8 318775297 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775297).trans (by decide +kernel)

private def poly336 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x10021000000000001802000100000000060200001000000008012000000000002001100100000000080110001000000018010002000000000c0100011000000008002001000000000200200010000000100010020000000008001001100000000600000210)

private theorem key318775297_sum : mergeRows8 32 [poly334, poly335, poly3, poly3] = poly336 := by decide +kernel

private theorem key318775297_sign : coefficientCheck8 poly336 = true := by decide +kernel

private theorem key318775297 : checkKey 318775297 = true :=
  checkSlices key318775297_slice0 key318775297_slice1 key318775297_slice2 key318775297_slice3 key318775297_sum key318775297_sign

private def poly337 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24011100000000001c011010000000006001100100000000140110001000000030011000010000001801011000000000300101010000000018010100100000003c010011000000001801001001000000240100020000000030010001100000003001000101000000120100001100000004002100000000000c0020010000000008002000010000000c0011100000000018001101000000000c00110010000000140010110000000010001010010000001800100200000000100010011000000020001001010000000c00100011000000180001110000000018000101100000000c0000120000000018000011010000000c000002100000001200000111) ++ wordPoly (nat_lit 8) (nat_lit 0xc030000000000003002100000000000180201000000000018020010000000004802000100000000120200001000000018020000010000000e01200000))

private theorem key318775312_slice0 : cauchyMapAt8 318775312 c4Blocks d2c3Map = poly337 := (CompiledRows.c4Check 318775312).trans (by decide +kernel)

private def poly338 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0xf021000000000001702001000000000170200001000000001012000000000000b0111000000000003011010000000001f0110010000000013011000100000000f0110000100000017010110000000001701010010000000170100110000000017010010010000001701000110000000110100001100000001002000100000000b001100100000000f001001100000000b00100011)

private theorem key318775312_slice1 : cauchyMapAt8 318775312 P5Blocks negD2c2Map = poly338 := (CompiledRows.P5Check 318775312).trans (by decide +kernel)

private def poly339 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xf02100000000000170200010000000007012000000000000f011010000000001f011001000000000f011000100000001701001100000000170100011000000007002001000000000f001011000000000f00100110)

private theorem key318775312_slice2 : cauchyMapAt8 318775312 l5Blocks negL5Map = poly339 := (CompiledRows.l5Check 318775312).trans (by decide +kernel)

private theorem key318775312_slice3 : cauchyMapAt8 318775312 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775312).trans (by decide +kernel)

private def poly340 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1002100000000000180201000000000030020001000000000502000010000000180200000100000004012000000000001801110000000000080110100000000020011001000000000f01100010000000200110000100000030010101000000000c010011000000002401000200000000300100010100000004002100000000000400200100000000010020001000000008002000010000000c0011100000000018001101000000000400101100000000100010100100000018001002000000000f001001100000002000100101000000180001110000000018000101100000000c0000120000000018000011010000000c000002100000001200000111) ++ wordPoly (nat_lit 1) (nat_lit 0xc03000000))

private theorem key318775312_sum : mergeRows8 32 [poly337, poly338, poly339, poly3] = poly340 := by decide +kernel

private theorem key318775312_sign : coefficientCheck8 poly340 = true := by decide +kernel

private theorem key318775312 : checkKey 318775312 = true :=
  checkSlices key318775312_slice0 key318775312_slice1 key318775312_slice2 key318775312_slice3 key318775312_sum key318775312_sign

private def poly341 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x180200000000000030011000000000001801001000000000300100010000000024010000100000000800200000000000100010100000000020001001000000001800100010000000180000110000000006000010100000001e000001100000000600000020)

private theorem key318775313_slice0 : cauchyMapAt8 318775313 c4Blocks d2c3Map = poly341 := (CompiledRows.c4Check 318775313).trans (by decide +kernel)

private def poly342 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xf01100000000000170100100000000017010000100000000f001000100000000500001010)

private theorem key318775313_slice1 : cauchyMapAt8 318775313 P5Blocks negD2c2Map = poly342 := (CompiledRows.P5Check 318775313).trans (by decide +kernel)

private theorem key318775313_slice2 : cauchyMapAt8 318775313 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318775313).trans (by decide +kernel)

private theorem key318775313_slice3 : cauchyMapAt8 318775313 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775313).trans (by decide +kernel)

private def poly343 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x1802000000000000200110000000000030010001000000000c01000010000000080020000000000010001010000000002000100100000000080010001000000018000011000000001e000001100000000600000020)

private theorem key318775313_sum : mergeRows8 32 [poly341, poly342, poly3, poly3] = poly343 := by decide +kernel

private theorem key318775313_sign : coefficientCheck8 poly343 = true := by decide +kernel

private theorem key318775313 : checkKey 318775313 = true :=
  checkSlices key318775313_slice0 key318775313_slice1 key318775313_slice2 key318775313_slice3 key318775313_sum key318775313_sign

private def poly344 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x2402000000000000300110000000000018010100000000003c0100100000000024010001000000003001000010000000180100000100000006002000000000000c001100000000001400101000000000180010010000000010001000100000001000100001000000180001100000000018000100100000000c00002000000000180000110000000012000010100000001800001001000000180000011000000006000000200000001200000011)

private theorem key318775328_slice0 : cauchyMapAt8 318775328 c4Blocks d2c3Map = poly344 := (CompiledRows.c4Check 318775328).trans (by decide +kernel)

private def poly345 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf01100000000000170100100000000017010000100000000f00100010)

private theorem key318775328_slice1 : cauchyMapAt8 318775328 P5Blocks negD2c2Map = poly345 := (CompiledRows.P5Check 318775328).trans (by decide +kernel)

private def poly346 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb020000000000000f011000000000001701001000000000170100001000000003002000000000000f001010000000000f001000100000000b0000200000000017000010100000000b00000020)

private theorem key318775328_slice2 : cauchyMapAt8 318775328 l5Blocks negL5Map = poly346 := (CompiledRows.l5Check 318775328).trans (by decide +kernel)

private theorem key318775328_slice3 : cauchyMapAt8 318775328 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775328).trans (by decide +kernel)

private def poly347 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x1802000000000000100110000000000018010100000000000c010010000000002401000100000000180100000100000002002000000000000c00110000000000040010100000000018001001000000000f00100010000000100010000100000018000110000000001800010010000000180000110000000005000010100000001800001001000000180000011000000005000000200000001200000011)

private theorem key318775328_sum : mergeRows8 32 [poly344, poly345, poly346, poly3] = poly347 := by decide +kernel

private theorem key318775328_sign : coefficientCheck8 poly347 = true := by decide +kernel

private theorem key318775328 : checkKey 318775328 = true :=
  checkSlices key318775328_slice0 key318775328_slice1 key318775328_slice2 key318775328_slice3 key318775328_sum key318775328_sign

private theorem batch142 : Checked [318775329, 318775344] := checkedRun (by decide +kernel)

private def poly348 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0xc12000000000000181110000000000018110100000000003c11000100000000181100000100000002102000000000000c10110000000000201010010000000010101000010000001810010100000000181000020000000018100001010000001c02100000000000240200010000000014012000000000001e01110000000000700110010000000028011000010000003001010100000000480100020000000030010001010000000800210000000000180020010000000010002000010000002a001101000000003600100200000000380010010100000018000102000000000c000003000000001800000201)

private theorem key318775552_slice0 : cauchyMapAt8 318775552 c4Blocks d2c3Map = poly348 := (CompiledRows.c4Check 318775552).trans (by decide +kernel)

private def poly349 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xf11100000000000171100010000000001102000000000000b1011000000000017101001000000000f1010000100000017100101000000001710000200000000171000010100000027011001000000000300200100000000110011010000000017001002000000001700100101)

private theorem key318775552_slice1 : cauchyMapAt8 318775552 P5Blocks negD2c2Map = poly349 := (CompiledRows.P5Check 318775552).trans (by decide +kernel)

private def poly350 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xf1110000000000017110001000000000f101001000000000f01200000000000270110010000000017010002000000000f002001000000000f00100200)

private theorem key318775552_slice2 : cauchyMapAt8 318775552 l5Blocks negL5Map = poly350 := (CompiledRows.l5Check 318775552).trans (by decide +kernel)

private theorem key318775552_slice3 : cauchyMapAt8 318775552 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775552).trans (by decide +kernel)

private def poly351 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc12000000000000071110000000000018110100000000000c11000100000000181100000100000007101001000000001c02100000000000240200010000000004012000000000001e011100000000002001100100000000280110000100000030010101000000003001000200000000300100010100000008002100000000000400200100000000100020000100000018001101000000000e00100200000000200010010100000018000102000000000c000003000000001800000201)

private theorem key318775552_sum : mergeRows8 32 [poly348, poly349, poly350, poly3] = poly351 := by decide +kernel

private theorem key318775552_sign : coefficientCheck8 poly351 = true := by decide +kernel

private theorem key318775552 : checkKey 318775552 = true :=
  checkSlices key318775552_slice0 key318775552_slice1 key318775552_slice2 key318775552_slice3 key318775552_sum key318775552_sign

private def poly352 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x1811000000000000101010000000000018100001000000000610000010000000280110000000000030010001000000000c01000010000000100020000000000038001001000000000e0010001000000018000002000000001200000110)

private theorem key318775553_slice0 : cauchyMapAt8 318775553 c4Blocks d2c3Map = poly352 := (CompiledRows.c4Check 318775553).trans (by decide +kernel)

private def poly353 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xf101000000000001710000100000000170010010000000005001000100000000500000110)

private theorem key318775553_slice1 : cauchyMapAt8 318775553 P5Blocks negD2c2Map = poly353 := (CompiledRows.P5Check 318775553).trans (by decide +kernel)

private theorem key318775553_slice2 : cauchyMapAt8 318775553 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 318775553).trans (by decide +kernel)

private theorem key318775553_slice3 : cauchyMapAt8 318775553 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 318775553).trans (by decide +kernel)

private def poly354 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x18110000000000000610000010000000280110000000000030010001000000000c0100001000000010002000000000002000100100000000080010001000000018000002000000000c00000110)

private theorem key318775553_sum : mergeRows8 32 [poly352, poly353, poly3, poly3] = poly354 := by decide +kernel

private theorem key318775553_sign : coefficientCheck8 poly354 = true := by decide +kernel

private theorem key318775553 : checkKey 318775553 = true :=
  checkSlices key318775553_slice0 key318775553_slice1 key318775553_slice2 key318775553_slice3 key318775553_sum key318775553_sign

private theorem certified : Checked shard46 :=
  (both
 (both
 (both
 (both
 (both
 (both
 (both
 (single key304091169)
 batch1)
 (both
 (single key304091184)
 batch3))
 (both
 (both
 (single key304091392)
 (single key304091393))
 (both
 batch6
 (both
 (single key304091408)
 (single key304091409)))))
 (both
 (both
 (both
 batch9
 (single key304091424))
 (both
 batch11
 (single key304091648)))
 (both
 (both
 batch13
 (single key304095232))
 (both
 (single key304095233)
 (both
 batch16
 (single key304095248))))))
 (both
 (both
 (both
 (both
 (single key304095249)
 batch19)
 (both
 (single key304095264)
 batch21))
 (both
 (both
 (single key304095488)
 batch23)
 (both
 (single key304095504)
 (both
 batch25
 batch26))))
 (both
 (both
 (both
 (single key304099344)
 batch28)
 (both
 (single key304152576)
 (single key304152577)))
 (both
 (both
 batch31
 (single key304152592))
 (both
 (single key304152593)
 (both
 batch34
 (single key304152608)))))))
 (both
 (both
 (both
 (both
 (both
 batch36
 (single key304152832))
 (both
 (single key304152833)
 batch39))
 (both
 (both
 (single key304152848)
 (single key304152849))
 (both
 batch42
 (both
 (single key304153088)
 batch44))))
 (both
 (both
 (both
 (single key304156672)
 (single key304156673))
 (both
 batch47
 (single key304156688)))
 (both
 (both
 (single key304156689)
 batch50)
 (both
 (single key304156704)
 (both
 batch52
 (single key304156928))))))
 (both
 (both
 (both
 (both
 (single key304156929)
 batch55)
 (both
 (single key304156944)
 batch57))
 (both
 (both
 (single key304160768)
 batch59)
 (both
 (single key304160784)
 (both
 batch61
 batch62))))
 (both
 (both
 (both
 batch63
 batch64)
 (both
 batch65
 batch66))
 (both
 (both
 batch67
 (single key305135632))
 (both
 (single key305135633)
 (both
 (single key305135648)
 batch71)))))))
 (both
 (both
 (both
 (both
 (both
 (both
 (single key305135872)
 batch73)
 (both
 (single key305135888)
 batch75))
 (both
 (both
 (single key305139712)
 batch77)
 (both
 (single key305139728)
 (both
 batch79
 (single key305139744)))))
 (both
 (both
 (both
 batch81
 (single key305139968))
 (both
 batch83
 batch84))
 (both
 (both
 (single key305143824)
 batch86)
 (both
 batch87
 (both
 batch88
 batch89)))))
 (both
 (both
 (both
 (both
 batch90
 batch91)
 (both
 (single key318767104)
 (single key318767105)))
 (both
 (both
 (single key318767120)
 (single key318767121))
 (both
 (single key318767136)
 (both
 (single key318767137)
 (single key318767152)))))
 (both
 (both
 (both
 (single key318767153)
 batch100)
 (both
 (single key318767360)
 (single key318767361)))
 (both
 (both
 (single key318767376)
 (single key318767377))
 (both
 (single key318767392)
 (both
 (single key318767393)
 (single key318767408)))))))
 (both
 (both
 (both
 (both
 (both
 (single key318767616)
 (single key318767617))
 (both
 (single key318767632)
 (single key318767633)))
 (both
 (both
 (single key318767648)
 (single key318767872))
 (both
 (single key318767873)
 (both
 (single key318767888)
 batch116))))
 (both
 (both
 (both
 (single key318771200)
 (single key318771201))
 (both
 (single key318771216)
 (single key318771217)))
 (both
 (both
 (single key318771232)
 (single key318771233))
 (both
 (single key318771248)
 (both
 batch124
 (single key318771456))))))
 (both
 (both
 (both
 (both
 (single key318771457)
 (single key318771472))
 (both
 (single key318771473)
 (single key318771488)))
 (both
 (both
 batch130
 (single key318771712))
 (both
 (single key318771713)
 (both
 (single key318771728)
 batch134))))
 (both
 (both
 (both
 (single key318771968)
 batch136)
 (both
 (single key318775296)
 (both
 (single key318775297)
 (single key318775312))))
 (both
 (both
 (single key318775313)
 (single key318775328))
 (both
 batch142
 (both
 (single key318775552)
 (single key318775553)))))))))

theorem shard46_all : (shard46.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := certified.valid

theorem shard46_coeff : ∀ k ∈ shard46, coefficientCheck8 (cauchySumMapAt8 k bandPairs) = true :=
  List.all_eq_true.mp shard46_all

#print axioms shard46_all

#print axioms shard46_coeff

end Conjectures.EnzymeCRNT.VassenaBandShard46
