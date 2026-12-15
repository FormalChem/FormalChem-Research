import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandShard43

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

private theorem batch0 : Checked [288358689] := checkedRun (by decide +kernel)

private def poly0 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0xc0111010000000008011100010000000a01100200000000140110010100000006011000020000000c010102000000001801010101000000040100030000000018010002010000000c0100010200000006001201000000000400120001000000140011020000000028001101010000000c0011000200000006001003000000001800100201000000120010010200000006000202000000000c000201010000000800010300000000300001020100000018000101020000000c000003010000001200000202)

private theorem key288362496_slice0 : cauchyMapAt8 288362496 c4Blocks d2c3Map = poly0 := (CompiledRows.c4Check 288362496).trans (by decide +kernel)

private def poly1 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30111010000000003011002000000000701100101000000010012010000000007001102000000000f00110101000000050010030000000017001002010000001100100102)

private theorem key288362496_slice1 : cauchyMapAt8 288362496 P5Blocks negD2c2Map = poly1 := (CompiledRows.P5Check 288362496).trans (by decide +kernel)

private def poly2 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x3011002000000000701100101000000070100020100000007001102000000000f001101010000000f00010201)

private theorem key288362496_slice2 : cauchyMapAt8 288362496 l5Blocks negL5Map = poly2 := (CompiledRows.l5Check 288362496).trans (by decide +kernel)

private def poly3 : Poly8 := wordPoly (nat_lit 0) (nat_lit 0x0)

private theorem key288362496_slice3 : cauchyMapAt8 288362496 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362496).trans (by decide +kernel)

private def poly4 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x80111010000000008011100010000000201100200000000040110010100000006011000020000000c010102000000001801010101000000040100030000000010010002010000000c0100010200000004001201000000000400120001000000040011020000000008001101010000000c0011000200000006000202000000000c000201010000000800010300000000200001020100000018000101020000000c000003010000001200000202)

private theorem key288362496_sum : mergeRows8 32 [poly0, poly1, poly2, poly3] = poly4 := by decide +kernel

private theorem key288362496_sign : coefficientCheck8 poly4 = true := by decide +kernel

private theorem key288362496 : checkKey 288362496 = true :=
  checkSlices key288362496_slice0 key288362496_slice1 key288362496_slice2 key288362496_slice3 key288362496_sum key288362496_sign

private def poly5 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x801110000000000140110010000000004011000100000000c0110000100000018010101000000000c01010010000000180100020000000014010001100000001801000101000000080100001100000004001200000000002800110100000000080011001000000018001100010000001800100200000000120010011000000024001001010000000c001000110000000c00020100000000060002001000000030000102000000002800010110000000300001010100000010000100110000000c000003000000001e0000021000000024000002010000002400000111)

private theorem key288362497_slice0 : cauchyMapAt8 288362497 c4Blocks d2c3Map = poly5 := (CompiledRows.c4Check 288362497).trans (by decide +kernel)

private def poly6 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x701100100000000030110001000000007010001100000000f00110100000000070011001000000017001002000000000b0010011000000023001001010000000b001000110000000f000101100000000b000002100000000b00000111)

private theorem key288362497_slice1 : cauchyMapAt8 288362497 P5Blocks negD2c2Map = poly6 := (CompiledRows.P5Check 288362497).trans (by decide +kernel)

private def poly7 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x7011001000000000301100010000000070100020000000007010001100000000f0011010000000007001100100000000b001001100000000f000102000000000f000101100000000b00000210)

private theorem key288362497_slice2 : cauchyMapAt8 288362497 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 288362497).trans (by decide +kernel)

private theorem key288362497_slice3 : cauchyMapAt8 288362497 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362497).trans (by decide +kernel)

private def poly8 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x801110000000000040110010000000003011000100000000c0110000100000018010101000000000c010100100000001001000200000000040100011000000018010001010000000801000011000000040012000000000008001101000000000700110010000000180011000100000005001001100000000c00020100000000060002001000000020000102000000000800010110000000300001010100000010000100110000000c00000300000000060000021000000024000002010000001800000111)

private theorem key288362497_sum : mergeRows8 32 [poly5, poly6, poly7, poly3] = poly8 := by decide +kernel

private theorem key288362497_sign : coefficientCheck8 poly8 = true := by decide +kernel

private theorem key288362497 : checkKey 288362497 = true :=
  checkSlices key288362497_slice0 key288362497_slice1 key288362497_slice2 key288362497_slice3 key288362497_sum key288362497_sign

private theorem batch3 : Checked [288362498] := checkedRun (by decide +kernel)

private def poly9 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4010000110000000c0100000200000006001200000000000c00111000000000280011010000000004001100100000002800110001000000120010110000000018001010010000001200100200000000060010011000000030001001010000000600100011000000120010000200000004000210000000000c000201000000000c000200010000001c000111000000001800011001000000180001020000000008000101100000006000010101000000080001001100000018000100020000000c000012000000003000001101000000120000100200000006000002100000002400000201000000120000011100000024000001020000000600000012) ++ wordPoly (nat_lit 13) (nat_lit 0xc0111000000000006011010000000001401100100000000020110001000000014011000010000000801011000000000180101010000000018010100010000000e010011000000000c010010010000000c0100020000000004010001100000003001000101))

private theorem key288362512_slice0 : cauchyMapAt8 288362512 c4Blocks d2c3Map = poly9 := (CompiledRows.c4Check 288362512).trans (by decide +kernel)

private def poly10 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x3011100000000000701100100000000070110000100000007010110000000000b01010010000000030100110000000007010010010000000701000110000000070100001100000001001200000000000f001101000000000f0011000100000011001002000000002f0010010100000011001000020000000300021000000000050002001000000007000111000000000f000110010000000f000101100000000f0001001100000005000002100000000b000001110000000500000012)

private theorem key288362512_slice1 : cauchyMapAt8 288362512 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 288362512).trans (by decide +kernel)

private def poly11 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x3011010000000000701100100000000070110000100000003010011000000000f0100010100000007001110000000000f001101000000000f001100010000000b0010110000000017001010010000000b001001100000000b0010001100000007000111000000001f0001010100000017000011010000000b00000111)

private theorem key288362512_slice2 : cauchyMapAt8 288362512 l5Blocks negL5Map = poly11 := (CompiledRows.l5Check 288362512).trans (by decide +kernel)

private theorem key288362512_slice3 : cauchyMapAt8 288362512 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362512).trans (by decide +kernel)

private def poly12 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1801010001000000060100110000000004010010010000000c010002000000000301000110000000200100010100000003010000110000000c01000002000000040012000000000004001110000000000800110100000000040011001000000008001100010000000600101100000000050010011000000005001000110000000c0002010000000005000200100000000c000200010000000c000111000000000800011001000000180001020000000007000101100000004000010101000000070001001100000018000100020000000c0000120000000018000011010000001200001002000000240000020100000005000001110000002400000102) ++ wordPoly (nat_lit 7) (nat_lit 0x801110000000000020110100000000004011001000000000201100010000000040110000100000018010101000000000b01010010))

private theorem key288362512_sum : mergeRows8 32 [poly9, poly10, poly11, poly3] = poly12 := by decide +kernel

private theorem key288362512_sign : coefficientCheck8 poly12 = true := by decide +kernel

private theorem key288362512 : checkKey 288362512 = true :=
  checkSlices key288362512_slice0 key288362512_slice1 key288362512_slice2 key288362512_slice3 key288362512_sum key288362512_sign

private def poly13 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x140110000000000018010100000000000c01001000000000300100010000000018010000100000001801000001000000280011000000000018001010000000003000100100000000180010001000000024001000010000000c00020000000000180001100000000060000101000000003000010010000000300001000100000030000011000000000c00001010000000240000100100000024000002000000004e00000110000000480000010100000006000000200000003000000011)

private theorem key288362513_slice0 : cauchyMapAt8 288362513 c4Blocks d2c3Map = poly13 := (CompiledRows.c4Check 288362513).trans (by decide +kernel)

private def poly14 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x70110000000000007010010000000000f010000100000000f001100000000002f001001000000000b0010001000000023001000010000000f000110000000001f000100100000000b0000101000000023000001100000001700000011)

private theorem key288362513_slice1 : cauchyMapAt8 288362513 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 288362513).trans (by decide +kernel)

private def poly15 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x7011000000000000f0100010000000007010000100000000f00110000000000170010100000000017001000100000001f000101000000000f0001001000000017000011000000000b0000101000000023000001100000000b00000020)

private theorem key288362513_slice2 : cauchyMapAt8 288362513 l5Blocks negL5Map = poly15 := (CompiledRows.l5Check 288362513).trans (by decide +kernel)

private theorem key288362513_slice3 : cauchyMapAt8 288362513 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362513).trans (by decide +kernel)

private def poly16 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x401100000000000180101000000000004010010000000002001000100000000180100000100000008001100000000000b001000100000000c0002000000000008000110000000004000010100000000300001000100000018000011000000000b00001010000000240000100100000024000002000000000600000110000000480000010100000005000000200000001800000011)

private theorem key288362513_sum : mergeRows8 32 [poly13, poly14, poly15, poly3] = poly16 := by decide +kernel

private theorem key288362513_sign : coefficientCheck8 poly16 = true := by decide +kernel

private theorem key288362513 : checkKey 288362513 = true :=
  checkSlices key288362513_slice0 key288362513_slice1 key288362513_slice2 key288362513_slice3 key288362513_sum key288362513_sign

private theorem batch6 : Checked [288362514] := checkedRun (by decide +kernel)

private def poly17 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xa011000000000000c010100000000000e010010000000000c01000100000000040100001000000018010000010000001400110000000000120010100000000012001001000000000600100010000000180010000100000006000200000000001c0001100000000018000101000000000800010010000000300001000100000006000020000000001800001100000000060000101000000030000010010000000c00000110000000240000010100000012000000110000001200000002)

private theorem key288362528_slice0 : cauchyMapAt8 288362528 c4Blocks d2c3Map = poly17 := (CompiledRows.c4Check 288362528).trans (by decide +kernel)

private def poly18 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3011000000000000301001000000000070100001000000007001100000000001100100100000000170010000100000007000110000000000f000100100000000b000001100000000b00000011)

private theorem key288362528_slice1 : cauchyMapAt8 288362528 P5Blocks negD2c2Map = poly18 := (CompiledRows.P5Check 288362528).trans (by decide +kernel)

private def poly19 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3011000000000000301001000000000070100000100000007001100000000000b001010000000000b0010001000000007000110000000000f0001000100000017000010010000000b00000011)

private theorem key288362528_slice2 : cauchyMapAt8 288362528 l5Blocks negL5Map = poly19 := (CompiledRows.l5Check 288362528).trans (by decide +kernel)

private theorem key288362528_slice3 : cauchyMapAt8 288362528 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362528).trans (by decide +kernel)

private def poly20 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x2011000000000000c0101000000000006010010000000000c010001000000000301000010000000100100000100000004001100000000000600101000000000050010001000000006000200000000000c000110000000001800010100000000070001001000000020000100010000000600002000000000180000110000000006000010100000001800001001000000240000010100000005000000110000001200000002)

private theorem key288362528_sum : mergeRows8 32 [poly17, poly18, poly19, poly3] = poly20 := by decide +kernel

private theorem key288362528_sign : coefficientCheck8 poly20 = true := by decide +kernel

private theorem key288362528 : checkKey 288362528 = true :=
  checkSlices key288362528_slice0 key288362528_slice1 key288362528_slice2 key288362528_slice3 key288362528_sum key288362528_sign

private def poly21 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1801000000000000180010000000000030000100000000003000001000000000240000010000000030000000100000002400000001)

private theorem key288362529_slice0 : cauchyMapAt8 288362529 c4Blocks d2c3Map = poly21 := (CompiledRows.c4Check 288362529).trans (by decide +kernel)

private def poly22 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x17001000000000001700000010)

private theorem key288362529_slice1 : cauchyMapAt8 288362529 P5Blocks negD2c2Map = poly22 := (CompiledRows.P5Check 288362529).trans (by decide +kernel)

private def poly23 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7010000000000000f0001000000000017000010000000001700000010)

private theorem key288362529_slice2 : cauchyMapAt8 288362529 l5Blocks negL5Map = poly23 := (CompiledRows.l5Check 288362529).trans (by decide +kernel)

private theorem key288362529_slice3 : cauchyMapAt8 288362529 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362529).trans (by decide +kernel)

private def poly24 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x10010000000000002000010000000000180000100000000024000001000000002400000001)

private theorem key288362529_sum : mergeRows8 32 [poly21, poly22, poly23, poly3] = poly24 := by decide +kernel

private theorem key288362529_sign : coefficientCheck8 poly24 = true := by decide +kernel

private theorem key288362529 : checkKey 288362529 = true :=
  checkSlices key288362529_slice0 key288362529_slice1 key288362529_slice2 key288362529_slice3 key288362529_sum key288362529_sign

private theorem batch9 : Checked [288362530, 288362544, 288362545] := checkedRun (by decide +kernel)

private def poly25 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x410110000000000081010010000000008101000010000000c1001010000000008100100010000000a100002000000001410000101000000061000000200000004002100000000000800200100000000080020000100000018001101000000001000110001000000140010020000000028001001010000000c001000020000000c000102000000001800010101000000040000030000000018000002010000000c00000102)

private theorem key288362752_slice0 : cauchyMapAt8 288362752 c4Blocks d2c3Map = poly25 := (CompiledRows.c4Check 288362752).trans (by decide +kernel)

private def poly26 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31001010000000003100002000000000710000101000000070011010000000007001002000000000f00100101)

private theorem key288362752_slice1 : cauchyMapAt8 288362752 P5Blocks negD2c2Map = poly26 := (CompiledRows.P5Check 288362752).trans (by decide +kernel)

private def poly27 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7101001000000000710100001000000031000020000000007100001010000000700200100000000070020000100000007001002000000000f001001010000000700000201)

private theorem key288362752_slice2 : cauchyMapAt8 288362752 l5Blocks negL5Map = poly27 := (CompiledRows.l5Check 288362752).trans (by decide +kernel)

private theorem key288362752_slice3 : cauchyMapAt8 288362752 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362752).trans (by decide +kernel)

private def poly28 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x41011000000000008100101000000000810010001000000021000020000000004100001010000000610000002000000040021000000000010001101000000001000110001000000040010020000000008001001010000000c001000020000000c000102000000001800010101000000040000030000000010000002010000000c00000102)

private theorem key288362752_sum : mergeRows8 32 [poly25, poly26, poly27, poly3] = poly28 := by decide +kernel

private theorem key288362752_sign : coefficientCheck8 poly28 = true := by decide +kernel

private theorem key288362752 : checkKey 288362752 = true :=
  checkSlices key288362752_slice0 key288362752_slice1 key288362752_slice2 key288362752_slice3 key288362752_sum key288362752_sign

private def poly29 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x8101000000000000810010000000000141000010000000004100000100000000c100000010000000800200000000000100011000000000028001001000000000800100010000000180010000100000018000101000000000c000100100000001800000200000000140000011000000018000001010000000800000011)

private theorem key288362753_slice0 : cauchyMapAt8 288362753 c4Blocks d2c3Map = poly29 := (CompiledRows.c4Check 288362753).trans (by decide +kernel)

private def poly30 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7100001000000000f0010010000000007001000100000000700000110)

private theorem key288362753_slice1 : cauchyMapAt8 288362753 P5Blocks negD2c2Map = poly30 := (CompiledRows.P5Check 288362753).trans (by decide +kernel)

private def poly31 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7101000000000000710000100000000031000001000000007002000000000000f00100100000000070010001000000007000002000000000700000110)

private theorem key288362753_slice2 : cauchyMapAt8 288362753 l5Blocks negL5Map = poly31 := (CompiledRows.l5Check 288362753).trans (by decide +kernel)

private theorem key288362753_slice3 : cauchyMapAt8 288362753 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362753).trans (by decide +kernel)

private def poly32 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x81001000000000004100001000000000c10000001000000100011000000000008001001000000000700100010000000180010000100000018000101000000000c000100100000001000000200000000040000011000000018000001010000000800000011)

private theorem key288362753_sum : mergeRows8 32 [poly29, poly30, poly31, poly3] = poly32 := by decide +kernel

private theorem key288362753_sign : coefficientCheck8 poly32 = true := by decide +kernel

private theorem key288362753 : checkKey 288362753 = true :=
  checkSlices key288362753_slice0 key288362753_slice1 key288362753_slice2 key288362753_slice3 key288362753_sum key288362753_sign

private theorem batch12 : Checked [288362754] := checkedRun (by decide +kernel)

private def poly33 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x610100000000000081001000000000004100010000000000e10000100000000021000001000000010100000010000000600200000000000100011000000000008001010000000001c0010010000000004001000100000001c001000010000000400011000000000100001010000000010000100010000000800001100000000080000100100000008000002000000000400000110000000200000010100000004000000110000000600000002)

private theorem key288362768_slice0 : cauchyMapAt8 288362768 c4Blocks d2c3Map = poly33 := (CompiledRows.c4Check 288362768).trans (by decide +kernel)

private def poly34 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x31000010000000003001100000000000b0010010000000007001000010000000300011000000000070001001000000003000001100000000300000011)

private theorem key288362768_slice1 : cauchyMapAt8 288362768 P5Blocks negD2c2Map = poly34 := (CompiledRows.P5Check 288362768).trans (by decide +kernel)

private def poly35 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x310100000000000031000010000000007100000010000000300200000000000070010010000000007001000010000000700000101)

private theorem key288362768_slice2 : cauchyMapAt8 288362768 l5Blocks negL5Map = poly35 := (CompiledRows.l5Check 288362768).trans (by decide +kernel)

private theorem key288362768_slice3 : cauchyMapAt8 288362768 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362768).trans (by decide +kernel)

private def poly36 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x2101000000000000810010000000000041000100000000006100001000000000210000010000000081000000100000002002000000000000c001100000000000800101000000000080010010000000004001000100000000c0010000100000010000101000000000700010010000000100001000100000008000011000000000800001001000000080000020000000018000001010000000600000002)

private theorem key288362768_sum : mergeRows8 32 [poly33, poly34, poly35, poly3] = poly36 := by decide +kernel

private theorem key288362768_sign : coefficientCheck8 poly36 = true := by decide +kernel

private theorem key288362768 : checkKey 288362768 = true :=
  checkSlices key288362768_slice0 key288362768_slice1 key288362768_slice2 key288362768_slice3 key288362768_sum key288362768_sign

private def poly37 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x10100000000000001c0010000000000010000100000000000800001000000000200000010000000014000000100000000c00000001)

private theorem key288362769_slice0 : cauchyMapAt8 288362769 c4Blocks d2c3Map = poly37 := (CompiledRows.c4Check 288362769).trans (by decide +kernel)

private def poly38 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000010)

private theorem key288362769_slice1 : cauchyMapAt8 288362769 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 288362769).trans (by decide +kernel)

private def poly39 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000000000000070010000000000007000001000000000300000010)

private theorem key288362769_slice2 : cauchyMapAt8 288362769 l5Blocks negL5Map = poly39 := (CompiledRows.l5Check 288362769).trans (by decide +kernel)

private theorem key288362769_slice3 : cauchyMapAt8 288362769 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362769).trans (by decide +kernel)

private def poly40 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x8100000000000000c0010000000000010000100000000000800001000000000180000010000000008000000100000000c00000001)

private theorem key288362769_sum : mergeRows8 32 [poly37, poly38, poly39, poly3] = poly40 := by decide +kernel

private theorem key288362769_sign : coefficientCheck8 poly40 = true := by decide +kernel

private theorem key288362769 : checkKey 288362769 = true :=
  checkSlices key288362769_slice0 key288362769_slice1 key288362769_slice2 key288362769_slice3 key288362769_sum key288362769_sign

private theorem batch15 : Checked [288362770] := checkedRun (by decide +kernel)

private def poly41 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x410000000000000080010000000000004000100000000000400001000000000040000010000000002000000100000000800000001)

private theorem key288362784_slice0 : cauchyMapAt8 288362784 c4Blocks d2c3Map = poly41 := (CompiledRows.c4Check 288362784).trans (by decide +kernel)

private def poly42 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3001000000000000300000010)

private theorem key288362784_slice1 : cauchyMapAt8 288362784 P5Blocks negD2c2Map = poly42 := (CompiledRows.P5Check 288362784).trans (by decide +kernel)

private theorem key288362784_slice2 : cauchyMapAt8 288362784 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 288362784).trans (by decide +kernel)

private theorem key288362784_slice3 : cauchyMapAt8 288362784 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288362784).trans (by decide +kernel)

private def poly43 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x410000000000000040010000000000004000100000000000400001000000000040000010000000001000000100000000800000001)

private theorem key288362784_sum : mergeRows8 32 [poly41, poly42, poly3, poly3] = poly43 := by decide +kernel

private theorem key288362784_sign : coefficientCheck8 poly43 = true := by decide +kernel

private theorem key288362784 : checkKey 288362784 = true :=
  checkSlices key288362784_slice0 key288362784_slice1 key288362784_slice2 key288362784_slice3 key288362784_sum key288362784_sign

private theorem batch17 : Checked [288362785] := checkedRun (by decide +kernel)

private def poly44 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x2012000000000000c01100100000000080110000100000006010002000000000c010001010000000200210000000000080020010000000008002000010000000c001101000000000800110001000000140010020000000028001001010000000c0010000200000006000102000000000c00010101000000040000030000000018000002010000000c00000102)

private theorem key288366592_slice0 : cauchyMapAt8 288366592 c4Blocks d2c3Map = poly44 := (CompiledRows.c4Check 288366592).trans (by decide +kernel)

private def poly45 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100100000000030011010000000007001002000000000f00100101)

private theorem key288366592_slice1 : cauchyMapAt8 288366592 P5Blocks negD2c2Map = poly45 := (CompiledRows.P5Check 288366592).trans (by decide +kernel)

private def poly46 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x700200100000000070020000100000007001002000000000f001001010000000700000201)

private theorem key288366592_slice2 : cauchyMapAt8 288366592 l5Blocks negL5Map = poly46 := (CompiledRows.l5Check 288366592).trans (by decide +kernel)

private theorem key288366592_slice3 : cauchyMapAt8 288366592 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288366592).trans (by decide +kernel)

private def poly47 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x2012000000000000801100100000000080110000100000006010002000000000c01000101000000020021000000000008001101000000000800110001000000040010020000000008001001010000000c0010000200000006000102000000000c00010101000000040000030000000010000002010000000c00000102)

private theorem key288366592_sum : mergeRows8 32 [poly44, poly45, poly46, poly3] = poly47 := by decide +kernel

private theorem key288366592_sign : coefficientCheck8 poly47 = true := by decide +kernel

private theorem key288366592 : checkKey 288366592 = true :=
  checkSlices key288366592_slice0 key288366592_slice1 key288366592_slice2 key288366592_slice3 key288366592_sum key288366592_sign

private def poly48 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x8011000000000000c010001000000000601000010000000080020000000000008001100000000002800100100000000080010001000000018001000010000000c0001010000000006000100100000001800000200000000140000011000000018000001010000000800000011)

private theorem key288366593_slice0 : cauchyMapAt8 288366593 c4Blocks d2c3Map = poly48 := (CompiledRows.c4Check 288366593).trans (by decide +kernel)

private def poly49 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf0010010000000007001000100000000700000110)

private theorem key288366593_slice1 : cauchyMapAt8 288366593 P5Blocks negD2c2Map = poly49 := (CompiledRows.P5Check 288366593).trans (by decide +kernel)

private def poly50 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x7002000000000000f00100100000000070010001000000007000002000000000700000110)

private theorem key288366593_slice2 : cauchyMapAt8 288366593 l5Blocks negL5Map = poly50 := (CompiledRows.l5Check 288366593).trans (by decide +kernel)

private theorem key288366593_slice3 : cauchyMapAt8 288366593 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288366593).trans (by decide +kernel)

private def poly51 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x8011000000000000c01000100000000060100001000000008001100000000000800100100000000070010001000000018001000010000000c0001010000000006000100100000001000000200000000040000011000000018000001010000000800000011)

private theorem key288366593_sum : mergeRows8 32 [poly48, poly49, poly50, poly3] = poly51 := by decide +kernel

private theorem key288366593_sign : coefficientCheck8 poly51 = true := by decide +kernel

private theorem key288366593 : checkKey 288366593 = true :=
  checkSlices key288366593_slice0 key288366593_slice1 key288366593_slice2 key288366593_slice3 key288366593_sum key288366593_sign

private theorem batch20 : Checked [288366594] := checkedRun (by decide +kernel)

private def poly52 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0xc0110000000000002010010000000000c010001000000000c0100000100000008002000000000000c00110000000000080010100000000028001001000000000400100010000000280010000100000002000110000000000c000101000000000c00010001000000080000110000000008000010010000000c000002000000000400000110000000300000010100000004000000110000000c00000002)

private theorem key288366608_slice0 : cauchyMapAt8 288366608 c4Blocks d2c3Map = poly52 := (CompiledRows.c4Check 288366608).trans (by decide +kernel)

private def poly53 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3011000000000000101001000000000050100001000000003001100000000000f001001000000000f001000010000000100011000000000050001001000000007000001100000000700000011)

private theorem key288366608_slice1 : cauchyMapAt8 288366608 P5Blocks negD2c2Map = poly53 := (CompiledRows.P5Check 288366608).trans (by decide +kernel)

private def poly54 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7002000000000000f001001000000000f001000010000000f00000101)

private theorem key288366608_slice2 : cauchyMapAt8 288366608 l5Blocks negL5Map = poly54 := (CompiledRows.l5Check 288366608).trans (by decide +kernel)

private theorem key288366608_slice3 : cauchyMapAt8 288366608 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288366608).trans (by decide +kernel)

private def poly55 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x8011000000000000c0100010000000005010000100000000c01000001000000080011000000000008001010000000000800100100000000040010001000000008001000010000000c0001010000000005000100100000000c00010001000000080000110000000008000010010000000c000002000000000300000110000000200000010100000003000000110000000c00000002)

private theorem key288366608_sum : mergeRows8 32 [poly52, poly53, poly54, poly3] = poly55 := by decide +kernel

private theorem key288366608_sign : coefficientCheck8 poly55 = true := by decide +kernel

private theorem key288366608 : checkKey 288366608 = true :=
  checkSlices key288366608_slice0 key288366608_slice1 key288366608_slice2 key288366608_slice3 key288366608_sum key288366608_sign

private def poly56 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xc0100000000000028001000000000000c000100000000000800001000000000300000010000000018000000100000001800000001)

private theorem key288366609_slice0 : cauchyMapAt8 288366609 c4Blocks d2c3Map = poly56 := (CompiledRows.c4Check 288366609).trans (by decide +kernel)

private def poly57 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xf001000000000000f00000010)

private theorem key288366609_slice1 : cauchyMapAt8 288366609 P5Blocks negD2c2Map = poly57 := (CompiledRows.P5Check 288366609).trans (by decide +kernel)

private def poly58 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf001000000000000f000001000000000700000010)

private theorem key288366609_slice2 : cauchyMapAt8 288366609 l5Blocks negL5Map = poly58 := (CompiledRows.l5Check 288366609).trans (by decide +kernel)

private theorem key288366609_slice3 : cauchyMapAt8 288366609 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288366609).trans (by decide +kernel)

private def poly59 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc0100000000000008001000000000000c00010000000000080000100000000020000001000000001800000001)

private theorem key288366609_sum : mergeRows8 32 [poly56, poly57, poly58, poly3] = poly59 := by decide +kernel

private theorem key288366609_sign : coefficientCheck8 poly59 = true := by decide +kernel

private theorem key288366609 : checkKey 288366609 = true :=
  checkSlices key288366609_slice0 key288366609_slice1 key288366609_slice2 key288366609_slice3 key288366609_sum key288366609_sign

private theorem batch23 : Checked [288366610] := checkedRun (by decide +kernel)

private def poly60 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x6010000000000001400100000000000060001000000000008000010000000000c0000010000000004000000100000001800000001)

private theorem key288366624_slice0 : cauchyMapAt8 288366624 c4Blocks d2c3Map = poly60 := (CompiledRows.c4Check 288366624).trans (by decide +kernel)

private theorem key288366624_slice1 : cauchyMapAt8 288366624 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 288366624).trans (by decide +kernel)

private def poly61 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000001)

private theorem key288366624_slice2 : cauchyMapAt8 288366624 l5Blocks negL5Map = poly61 := (CompiledRows.l5Check 288366624).trans (by decide +kernel)

private theorem key288366624_slice3 : cauchyMapAt8 288366624 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288366624).trans (by decide +kernel)

private def poly62 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x6010000000000000400100000000000060001000000000008000010000000000c0000010000000003000000100000001000000001)

private theorem key288366624_sum : mergeRows8 32 [poly60, poly38, poly61, poly3] = poly62 := by decide +kernel

private theorem key288366624_sign : coefficientCheck8 poly62 = true := by decide +kernel

private theorem key288366624 : checkKey 288366624 = true :=
  checkSlices key288366624_slice0 key288366624_slice1 key288366624_slice2 key288366624_slice3 key288366624_sum key288366624_sign

private theorem batch25 : Checked [288366625, 288366640, 288366848, 288366849] := checkedRun (by decide +kernel)

private def poly63 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x4100000000000000c0010000000000008000001000000000800000001)

private theorem key288366864_slice0 : cauchyMapAt8 288366864 c4Blocks d2c3Map = poly63 := (CompiledRows.c4Check 288366864).trans (by decide +kernel)

private theorem key288366864_slice1 : cauchyMapAt8 288366864 P5Blocks negD2c2Map = poly42 := (CompiledRows.P5Check 288366864).trans (by decide +kernel)

private theorem key288366864_slice2 : cauchyMapAt8 288366864 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 288366864).trans (by decide +kernel)

private theorem key288366864_slice3 : cauchyMapAt8 288366864 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288366864).trans (by decide +kernel)

private def poly64 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x4100000000000000800100000000000080000010000000003000000100000000800000001)

private theorem key288366864_sum : mergeRows8 32 [poly63, poly42, poly3, poly3] = poly64 := by decide +kernel

private theorem key288366864_sign : coefficientCheck8 poly64 = true := by decide +kernel

private theorem key288366864 : checkKey 288366864 = true :=
  checkSlices key288366864_slice0 key288366864_slice1 key288366864_slice2 key288366864_slice3 key288366864_sum key288366864_sign

private theorem batch27 : Checked [288366865, 288366880, 288370688, 288370689] := checkedRun (by decide +kernel)

private def poly65 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x60010000000000004000001000000000400000001)

private theorem key288370704_slice0 : cauchyMapAt8 288370704 c4Blocks d2c3Map = poly65 := (CompiledRows.c4Check 288370704).trans (by decide +kernel)

private def poly66 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1001000000000000100000010)

private theorem key288370704_slice1 : cauchyMapAt8 288370704 P5Blocks negD2c2Map = poly66 := (CompiledRows.P5Check 288370704).trans (by decide +kernel)

private theorem key288370704_slice2 : cauchyMapAt8 288370704 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 288370704).trans (by decide +kernel)

private theorem key288370704_slice3 : cauchyMapAt8 288370704 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288370704).trans (by decide +kernel)

private def poly67 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x400100000000000040000010000000001000000100000000400000001)

private theorem key288370704_sum : mergeRows8 32 [poly65, poly66, poly3, poly3] = poly67 := by decide +kernel

private theorem key288370704_sign : coefficientCheck8 poly67 = true := by decide +kernel

private theorem key288370704 : checkKey 288370704 = true :=
  checkSlices key288370704_slice0 key288370704_slice1 key288370704_slice2 key288370704_slice3 key288370704_sum key288370704_sign

private theorem batch29 : Checked [288370705, 288370720] := checkedRun (by decide +kernel)

private def poly68 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x6010201000000000601020001000000080101020000000020010101010000000801010002000000080100020100000008010001020000000200030100000000020003000100000008000202000000002000020101000000080002000200000018000102010000001800010102)

private theorem key288423936_slice0 : cauchyMapAt8 288423936 c4Blocks d2c3Map = poly68 := (CompiledRows.c4Check 288423936).trans (by decide +kernel)

private theorem key288423936_slice1 : cauchyMapAt8 288423936 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 288423936).trans (by decide +kernel)

private def poly69 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7010101010000000700020101)

private theorem key288423936_slice2 : cauchyMapAt8 288423936 l5Blocks negL5Map = poly69 := (CompiledRows.l5Check 288423936).trans (by decide +kernel)

private theorem key288423936_slice3 : cauchyMapAt8 288423936 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288423936).trans (by decide +kernel)

private def poly70 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x6010201000000000601020001000000080101020000000018010101010000000801010002000000080100020100000008010001020000000200030100000000020003000100000008000202000000001800020101000000080002000200000018000102010000001800010102)

private theorem key288423936_sum : mergeRows8 32 [poly68, poly3, poly69, poly3] = poly70 := by decide +kernel

private theorem key288423936_sign : coefficientCheck8 poly70 = true := by decide +kernel

private theorem key288423936 : checkKey 288423936 = true :=
  checkSlices key288423936_slice0 key288423936_slice1 key288423936_slice2 key288423936_slice3 key288423936_sum key288423936_sign

private def poly71 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x60102000000000020010101000000000c01010010000000100101000100000008010002000000000e0100011000000010010001010000000801000011000000020003000000000020000201000000000c00020010000000100002000100000018000102000000002a000101100000003000010101000000180001001100000010000002100000001800000111)

private theorem key288423937_slice0 : cauchyMapAt8 288423937 c4Blocks d2c3Map = poly71 := (CompiledRows.c4Check 288423937).trans (by decide +kernel)

private def poly72 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70101001000000007010001100000000301000011000000070002001000000017000101100000000b00010011)

private theorem key288423937_slice1 : cauchyMapAt8 288423937 P5Blocks negD2c2Map = poly72 := (CompiledRows.P5Check 288423937).trans (by decide +kernel)

private def poly73 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x701010100000000030100011000000007000201000000000b00010110)

private theorem key288423937_slice2 : cauchyMapAt8 288423937 l5Blocks negL5Map = poly73 := (CompiledRows.l5Check 288423937).trans (by decide +kernel)

private theorem key288423937_slice3 : cauchyMapAt8 288423937 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288423937).trans (by decide +kernel)

private def poly74 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x601020000000000180101010000000004010100100000001001010001000000080100020000000002010001100000001001000101000000040100001100000002000300000000001800020100000000040002001000000010000200010000001800010200000000060001011000000030000101010000000c0001001100000010000002100000001800000111)

private theorem key288423937_sum : mergeRows8 32 [poly71, poly72, poly73, poly3] = poly74 := by decide +kernel

private theorem key288423937_sign : coefficientCheck8 poly74 = true := by decide +kernel

private theorem key288423937 : checkKey 288423937 = true :=
  checkSlices key288423937_slice0 key288423937_slice1 key288423937_slice2 key288423937_slice3 key288423937_sum key288423937_sign

private theorem batch32 : Checked [288423938] := checkedRun (by decide +kernel)

private def poly75 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x6010200000000000c0101100000000010010101000000000401010010000000200101000100000008010011000000000e01001001000000040100011000000010010001010000000601000011000000080100000200000002000300000000000c0002100000000010000201000000000400020010000000200002000100000018000111000000002a000110010000000c000101100000003000010101000000120001001100000018000100020000001800001101000000100000100200000010000001110000000800000012)

private theorem key288423952_slice0 : cauchyMapAt8 288423952 c4Blocks d2c3Map = poly75 := (CompiledRows.c4Check 288423952).trans (by decide +kernel)

private def poly76 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x70101100000000007010100100000000301001100000000070100100100000003010001100000000301000011000000070002100000000007000200100000000b0001110000000017000110010000000b000101100000000b00010011)

private theorem key288423952_slice1 : cauchyMapAt8 288423952 P5Blocks negD2c2Map = poly76 := (CompiledRows.P5Check 288423952).trans (by decide +kernel)

private def poly77 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7010100010000000301001001000000030100001100000007000200010000000b000110010000000b00010011)

private theorem key288423952_slice2 : cauchyMapAt8 288423952 l5Blocks negL5Map = poly77 := (CompiledRows.l5Check 288423952).trans (by decide +kernel)

private theorem key288423952_slice3 : cauchyMapAt8 288423952 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288423952).trans (by decide +kernel)

private def poly78 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x601020000000000040101100000000010010101000000000301010010000000180101000100000004010011000000000201001001000000100100010100000001010000110000000801000002000000020003000000000004000210000000001000020100000000030002001000000018000200010000000c0001110000000006000110010000003000010101000000050001001100000018000100020000001800001101000000100000100200000010000001110000000800000012)

private theorem key288423952_sum : mergeRows8 32 [poly75, poly76, poly77, poly3] = poly78 := by decide +kernel

private theorem key288423952_sign : coefficientCheck8 poly78 = true := by decide +kernel

private theorem key288423952 : checkKey 288423952 = true :=
  checkSlices key288423952_slice0 key288423952_slice1 key288423952_slice2 key288423952_slice3 key288423952_sum key288423952_sign

private def poly79 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x20010100000000000e0100100000000010010001000000001401000010000000100100000100000020000200000000002a0001100000000030000101000000003c000100100000003000010001000000180000110000000010000010100000002000001001000000300000011000000008000000200000002800000011)

private theorem key288423953_slice0 : cauchyMapAt8 288423953 c4Blocks d2c3Map = poly79 := (CompiledRows.c4Check 288423953).trans (by decide +kernel)

private def poly80 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x7010010000000000b01000010000000170001100000000023000100100000000f00001010)

private theorem key288423953_slice1 : cauchyMapAt8 288423953 P5Blocks negD2c2Map = poly80 := (CompiledRows.P5Check 288423953).trans (by decide +kernel)

private def poly81 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7010100000000000301001000000000070100001000000007000200000000000b0001100000000017000100100000000f000010100000000f00000020)

private theorem key288423953_slice2 : cauchyMapAt8 288423953 l5Blocks negL5Map = poly81 := (CompiledRows.l5Check 288423953).trans (by decide +kernel)

private theorem key288423953_slice3 : cauchyMapAt8 288423953 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288423953).trans (by decide +kernel)

private def poly82 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1801010000000000020100100000000010010001000000001001000001000000180002000000000006000110000000003000010100000000300001000100000018000011000000000f000010100000002000001001000000300000011000000007000000200000002800000011)

private theorem key288423953_sum : mergeRows8 32 [poly79, poly80, poly81, poly3] = poly82 := by decide +kernel

private theorem key288423953_sign : coefficientCheck8 poly82 = true := by decide +kernel

private theorem key288423953 : checkKey 288423953 = true :=
  checkSlices key288423953_slice0 key288423953_slice1 key288423953_slice2 key288423953_slice3 key288423953_sum key288423953_sign

private theorem batch35 : Checked [288423954] := checkedRun (by decide +kernel)

private def poly83 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x801010000000000080100100000000004010000100000000801000001000000080002000000000018000110000000000c0001001000000018000100010000000800002000000000080000101000000018000010010000001000000011)

private theorem key288423968_slice0 : cauchyMapAt8 288423968 c4Blocks d2c3Map = poly83 := (CompiledRows.c4Check 288423968).trans (by decide +kernel)

private def poly84 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x30100100000000003010000100000000b000110000000000b00010010)

private theorem key288423968_slice1 : cauchyMapAt8 288423968 P5Blocks negD2c2Map = poly84 := (CompiledRows.P5Check 288423968).trans (by decide +kernel)

private theorem key288423968_slice2 : cauchyMapAt8 288423968 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 288423968).trans (by decide +kernel)

private theorem key288423968_slice3 : cauchyMapAt8 288423968 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288423968).trans (by decide +kernel)

private def poly85 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x8010100000000000401001000000000080100000100000008000200000000000c0001100000000018000100010000000800002000000000080000101000000018000010010000001000000011)

private theorem key288423968_sum : mergeRows8 32 [poly83, poly84, poly3, poly3] = poly85 := by decide +kernel

private theorem key288423968_sign : coefficientCheck8 poly85 = true := by decide +kernel

private theorem key288423968 : checkKey 288423968 = true :=
  checkSlices key288423968_slice0 key288423968_slice1 key288423968_slice2 key288423968_slice3 key288423968_sum key288423968_sign

private theorem batch37 : Checked [288423969] := checkedRun (by decide +kernel)

private def poly86 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x4100200000000001010010100000000101001000100000004100002000000000c10000101000000041000000200000004001200000000001000110100000000100011000100000004001002000000000c0010010100000004001000020000000600020100000000060002000100000008000102000000002000010101000000080001000200000008000002010000000800000102)

private theorem key288424192_slice0 : cauchyMapAt8 288424192 c4Blocks d2c3Map = poly86 := (CompiledRows.c4Check 288424192).trans (by decide +kernel)

private def poly87 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x310010100000000031001000100000003100002000000000b1000010100000003100000020000000300110100000000030011000100000003001002000000000b001001010000000300100002)

private theorem key288424192_slice1 : cauchyMapAt8 288424192 P5Blocks negD2c2Map = poly87 := (CompiledRows.P5Check 288424192).trans (by decide +kernel)

private def poly88 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3100101000000000310010001000000030011010000000003001100010000000700010101)

private theorem key288424192_slice2 : cauchyMapAt8 288424192 l5Blocks negL5Map = poly88 := (CompiledRows.l5Check 288424192).trans (by decide +kernel)

private theorem key288424192_slice3 : cauchyMapAt8 288424192 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288424192).trans (by decide +kernel)

private def poly89 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x410020000000000081001010000000008100100010000000400120000000000080011010000000008001100010000000600020100000000060002000100000008000102000000001800010101000000080001000200000008000002010000000800000102)

private theorem key288424192_sum : mergeRows8 32 [poly86, poly87, poly88, poly3] = poly89 := by decide +kernel

private theorem key288424192_sign : coefficientCheck8 poly89 = true := by decide +kernel

private theorem key288424192 : checkKey 288424192 = true :=
  checkSlices key288424192_slice0 key288424192_slice1 key288424192_slice2 key288424192_slice3 key288424192_sum key288424192_sign

private def poly90 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x10100100000000000c100001000000000610000010000000081000000100000010001100000000000c0010010000000006001000100000000800100001000000060002000000000020000101000000000c00010010000000100001000100000008000002000000000e0000011000000010000001010000000800000011)

private theorem key288424193_slice0 : cauchyMapAt8 288424193 c4Blocks d2c3Map = poly90 := (CompiledRows.c4Check 288424193).trans (by decide +kernel)

private def poly91 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x710000100000000031000000100000003001100000000000b0010010000000003001000100000000700100001000000070001001000000007000001100000000300000011)

private theorem key288424193_slice1 : cauchyMapAt8 288424193 P5Blocks negD2c2Map = poly91 := (CompiledRows.P5Check 288424193).trans (by decide +kernel)

private def poly92 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31001000000000003100000100000000300110000000000030010001000000007000101000000000300000110)

private theorem key288424193_slice2 : cauchyMapAt8 288424193 l5Blocks negL5Map = poly92 := (CompiledRows.l5Check 288424193).trans (by decide +kernel)

private theorem key288424193_slice3 : cauchyMapAt8 288424193 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288424193).trans (by decide +kernel)

private def poly93 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xc100100000000000410000100000000021000001000000004100000010000000800110000000000010010001000000006000200000000001800010100000000040001001000000010000100010000000800000200000000020000011000000010000001010000000400000011)

private theorem key288424193_sum : mergeRows8 32 [poly90, poly91, poly92, poly3] = poly93 := by decide +kernel

private theorem key288424193_sign : coefficientCheck8 poly93 = true := by decide +kernel

private theorem key288424193 : checkKey 288424193 = true :=
  checkSlices key288424193_slice0 key288424193_slice1 key288424193_slice2 key288424193_slice3 key288424193_sum key288424193_sign

private theorem batch40 : Checked [288424194] := checkedRun (by decide +kernel)

private def poly94 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xc100100000000000610001000000000061000010000000002100000100000000a100000010000000c001100000000000600101000000000060010010000000002001000100000000a00100001000000040002000000000008000110000000000a000101000000000400010010000000140001000100000006000011000000000c0000100100000004000001100000000a0000010100000006000000110000000400000002)

private theorem key288424208_slice0 : cauchyMapAt8 288424208 c4Blocks d2c3Map = poly94 := (CompiledRows.c4Check 288424208).trans (by decide +kernel)

private def poly95 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31000010000000003100000010000000300100100000000030010000100000003000110000000000300010010)

private theorem key288424208_slice1 : cauchyMapAt8 288424208 P5Blocks negD2c2Map = poly95 := (CompiledRows.P5Check 288424208).trans (by decide +kernel)

private def poly96 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x31001000000000003100010000000000310000010000000030011000000000003001010000000000300100010000000030001000100000003000010010000000300000011)

private theorem key288424208_slice2 : cauchyMapAt8 288424208 l5Blocks negL5Map = poly96 := (CompiledRows.l5Check 288424208).trans (by decide +kernel)

private theorem key288424208_slice3 : cauchyMapAt8 288424208 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288424208).trans (by decide +kernel)

private def poly97 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x810010000000000021000100000000002100001000000000110000010000000061000000100000008001100000000000200101000000000020010010000000001001000100000000600100001000000040002000000000004000110000000000a0001010000000010000100010000000600001100000000080000100100000004000001100000000a0000010100000002000000110000000400000002)

private theorem key288424208_sum : mergeRows8 32 [poly94, poly95, poly96, poly3] = poly97 := by decide +kernel

private theorem key288424208_sign : coefficientCheck8 poly97 = true := by decide +kernel

private theorem key288424208 : checkKey 288424208 = true :=
  checkSlices key288424208_slice0 key288424208_slice1 key288424208_slice2 key288424208_slice3 key288424208_sum key288424208_sign

private theorem batch42 : Checked [288424209, 288424210, 288424224, 288424225] := checkedRun (by decide +kernel)

private def poly98 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x801110000000000100110010000000010011000010000000c010101000000000c010100010000000801000200000000200100010100000008010000020000000400120000000000200011010000000020001100010000000c0010020000000024001001010000000c001000020000000600020100000000060002000100000010000102000000004000010101000000100001000200000018000002010000001800000102)

private theorem key288428032_slice0 : cauchyMapAt8 288428032 c4Blocks d2c3Map = poly98 := (CompiledRows.c4Check 288428032).trans (by decide +kernel)

private def poly99 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3011001000000000301100001000000070011010000000007001100010000000b0010020000000023001001010000000b00100002)

private theorem key288428032_slice1 : cauchyMapAt8 288428032 P5Blocks negD2c2Map = poly99 := (CompiledRows.P5Check 288428032).trans (by decide +kernel)

private def poly100 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30110010000000003011000010000000701000101000000070011010000000007001100010000000f00010101)

private theorem key288428032_slice2 : cauchyMapAt8 288428032 l5Blocks negL5Map = poly100 := (CompiledRows.l5Check 288428032).trans (by decide +kernel)

private theorem key288428032_slice3 : cauchyMapAt8 288428032 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288428032).trans (by decide +kernel)

private def poly101 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x801110000000000080110010000000008011000010000000c010101000000000c010100010000000801000200000000180100010100000008010000020000000400120000000000100011010000000010001100010000000600020100000000060002000100000010000102000000003000010101000000100001000200000018000002010000001800000102)

private theorem key288428032_sum : mergeRows8 32 [poly98, poly99, poly100, poly3] = poly101 := by decide +kernel

private theorem key288428032_sign : coefficientCheck8 poly101 = true := by decide +kernel

private theorem key288428032 : checkKey 288428032 = true :=
  checkSlices key288428032_slice0 key288428032_slice1 key288428032_slice2 key288428032_slice3 key288428032_sum key288428032_sign

private def poly102 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x10011000000000000c0101000000000020010001000000000c0100001000000010010000010000002000110000000000240010010000000012001000100000001800100001000000060002000000000040000101000000001800010010000000200001000100000018000002000000002a0000011000000030000001010000001800000011)

private theorem key288428033_slice0 : cauchyMapAt8 288428033 c4Blocks d2c3Map = poly102 := (CompiledRows.c4Check 288428033).trans (by decide +kernel)

private def poly103 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x3011000000000000701000010000000070011000000000023001001000000000b0010001000000017001000010000000f0001001000000017000001100000000b00000011)

private theorem key288428033_slice1 : cauchyMapAt8 288428033 P5Blocks negD2c2Map = poly103 := (CompiledRows.P5Check 288428033).trans (by decide +kernel)

private def poly104 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x301100000000000070100010000000007001100000000000b001000100000000f000101000000000b00000110)

private theorem key288428033_slice2 : cauchyMapAt8 288428033 l5Blocks negL5Map = poly104 := (CompiledRows.l5Check 288428033).trans (by decide +kernel)

private theorem key288428033_slice3 : cauchyMapAt8 288428033 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288428033).trans (by decide +kernel)

private def poly105 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x8011000000000000c010100000000001801000100000000040100001000000010010000010000001000110000000000050010001000000006000200000000003000010100000000080001001000000020000100010000001800000200000000060000011000000030000001010000000c00000011)

private theorem key288428033_sum : mergeRows8 32 [poly102, poly103, poly104, poly3] = poly105 := by decide +kernel

private theorem key288428033_sign : coefficientCheck8 poly105 = true := by decide +kernel

private theorem key288428033 : checkKey 288428033 = true :=
  checkSlices key288428033_slice0 key288428033_slice1 key288428033_slice2 key288428033_slice3 key288428033_sum key288428033_sign

private theorem batch45 : Checked [288428034] := checkedRun (by decide +kernel)

private def poly106 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x10011000000000000c0101000000000008010010000000001001000100000000040100001000000020010000010000002000110000000000120010100000000018001001000000000600100010000000240010000100000006000200000000001000011000000000200001010000000008000100100000004000010001000000120000110000000024000010010000000c00000110000000300000010100000012000000110000001800000002)

private theorem key288428048_slice0 : cauchyMapAt8 288428048 c4Blocks d2c3Map = poly106 := (CompiledRows.c4Check 288428048).trans (by decide +kernel)

private def poly107 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3011000000000000301001000000000070100001000000007001100000000001700100100000000230010000100000007000110000000000f000100100000000b000001100000000b00000011)

private theorem key288428048_slice1 : cauchyMapAt8 288428048 P5Blocks negD2c2Map = poly107 := (CompiledRows.P5Check 288428048).trans (by decide +kernel)

private def poly108 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x301100000000000070100000100000007001100000000000b001010000000000b001000100000000f000100010000000b000010010000000b00000011)

private theorem key288428048_slice2 : cauchyMapAt8 288428048 l5Blocks negL5Map = poly108 := (CompiledRows.l5Check 288428048).trans (by decide +kernel)

private theorem key288428048_slice3 : cauchyMapAt8 288428048 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288428048).trans (by decide +kernel)

private def poly109 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x8011000000000000c0101000000000004010010000000001001000100000000030100001000000018010000010000001000110000000000060010100000000005001000100000000600020000000000080001100000000020000101000000000700010010000000300001000100000012000011000000001800001001000000300000010100000005000000110000001800000002)

private theorem key288428048_sum : mergeRows8 32 [poly106, poly107, poly108, poly3] = poly109 := by decide +kernel

private theorem key288428048_sign : coefficientCheck8 poly109 = true := by decide +kernel

private theorem key288428048 : checkKey 288428048 = true :=
  checkSlices key288428048_slice0 key288428048_slice1 key288428048_slice2 key288428048_slice3 key288428048_sum key288428048_sign

private def poly110 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x200100000000000024001000000000004000010000000000240000100000000030000001000000003c000000100000003000000001)

private theorem key288428049_slice0 : cauchyMapAt8 288428049 c4Blocks d2c3Map = poly110 := (CompiledRows.c4Check 288428049).trans (by decide +kernel)

private def poly111 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x23001000000000002300000010)

private theorem key288428049_slice1 : cauchyMapAt8 288428049 P5Blocks negD2c2Map = poly111 := (CompiledRows.P5Check 288428049).trans (by decide +kernel)

private def poly112 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7010000000000000f000100000000000b000010000000001700000010)

private theorem key288428049_slice2 : cauchyMapAt8 288428049 l5Blocks negL5Map = poly112 := (CompiledRows.l5Check 288428049).trans (by decide +kernel)

private theorem key288428049_slice3 : cauchyMapAt8 288428049 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288428049).trans (by decide +kernel)

private def poly113 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x18010000000000003000010000000000180000100000000030000001000000003000000001)

private theorem key288428049_sum : mergeRows8 32 [poly110, poly111, poly112, poly3] = poly113 := by decide +kernel

private theorem key288428049_sign : coefficientCheck8 poly113 = true := by decide +kernel

private theorem key288428049 : checkKey 288428049 = true :=
  checkSlices key288428049_slice0 key288428049_slice1 key288428049_slice2 key288428049_slice3 key288428049_sum key288428049_sign

private theorem batch48 : Checked [288428050, 288428064, 288428065] := checkedRun (by decide +kernel)

private def poly114 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x81010000000000008100100000000001010000100000000101000000100000008002000000000001000110000000000200010010000000020001000010000000c000101000000000c00010001000000080000020000000020000001010000000800000002)

private theorem key288428288_slice0 : cauchyMapAt8 288428288 c4Blocks d2c3Map = poly114 := (CompiledRows.c4Check 288428288).trans (by decide +kernel)

private def poly115 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000031000000100000007001001000000000700100001)

private theorem key288428288_slice1 : cauchyMapAt8 288428288 P5Blocks negD2c2Map = poly115 := (CompiledRows.P5Check 288428288).trans (by decide +kernel)

private def poly116 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x710100000000000031000010000000003100000010000000700200000000000070010010000000007001000010000000700000101)

private theorem key288428288_slice2 : cauchyMapAt8 288428288 l5Blocks negL5Map = poly116 := (CompiledRows.l5Check 288428288).trans (by decide +kernel)

private theorem key288428288_slice3 : cauchyMapAt8 288428288 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288428288).trans (by decide +kernel)

private def poly117 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x810010000000000081000010000000008100000010000001000110000000000100010010000000010001000010000000c000101000000000c00010001000000080000020000000018000001010000000800000002)

private theorem key288428288_sum : mergeRows8 32 [poly114, poly115, poly116, poly3] = poly117 := by decide +kernel

private theorem key288428288_sign : coefficientCheck8 poly117 = true := by decide +kernel

private theorem key288428288 : checkKey 288428288 = true :=
  checkSlices key288428288_slice0 key288428288_slice1 key288428288_slice2 key288428288_slice3 key288428288_sum key288428288_sign

private def poly118 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x101000000000000020001000000000000c0001000000000020000001000000000c000000100000001000000001)

private theorem key288428289_slice0 : cauchyMapAt8 288428289 c4Blocks d2c3Map = poly118 := (CompiledRows.c4Check 288428289).trans (by decide +kernel)

private theorem key288428289_slice1 : cauchyMapAt8 288428289 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 288428289).trans (by decide +kernel)

private def poly119 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31000000000000007001000000000000700000100)

private theorem key288428289_slice2 : cauchyMapAt8 288428289 l5Blocks negL5Map = poly119 := (CompiledRows.l5Check 288428289).trans (by decide +kernel)

private theorem key288428289_slice3 : cauchyMapAt8 288428289 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288428289).trans (by decide +kernel)

private def poly120 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc1000000000000010001000000000000c00010000000000180000010000000004000000100000001000000001)

private theorem key288428289_sum : mergeRows8 32 [poly118, poly38, poly119, poly3] = poly120 := by decide +kernel

private theorem key288428289_sign : coefficientCheck8 poly120 = true := by decide +kernel

private theorem key288428289 : checkKey 288428289 = true :=
  checkSlices key288428289_slice0 key288428289_slice1 key288428289_slice2 key288428289_slice3 key288428289_sum key288428289_sign

private theorem batch51 : Checked [288428290, 288428304, 288428305, 288428320] := checkedRun (by decide +kernel)

private def poly121 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x80110000000000006010001000000000601000001000000080020000000000008001100000000002000100100000000200010000100000006000101000000000600010001000000080000020000000020000001010000000800000002)

private theorem key288432128_slice0 : cauchyMapAt8 288432128 c4Blocks d2c3Map = poly121 := (CompiledRows.c4Check 288432128).trans (by decide +kernel)

private def poly122 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001001000000000700100001)

private theorem key288432128_slice1 : cauchyMapAt8 288432128 P5Blocks negD2c2Map = poly122 := (CompiledRows.P5Check 288432128).trans (by decide +kernel)

private def poly123 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x700200000000000070010010000000007001000010000000700000101)

private theorem key288432128_slice2 : cauchyMapAt8 288432128 l5Blocks negL5Map = poly123 := (CompiledRows.l5Check 288432128).trans (by decide +kernel)

private theorem key288432128_slice3 : cauchyMapAt8 288432128 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288432128).trans (by decide +kernel)

private def poly124 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x8011000000000000601000100000000060100000100000008001100000000001000100100000000100010000100000006000101000000000600010001000000080000020000000018000001010000000800000002)

private theorem key288432128_sum : mergeRows8 32 [poly121, poly122, poly123, poly3] = poly124 := by decide +kernel

private theorem key288432128_sign : coefficientCheck8 poly124 = true := by decide +kernel

private theorem key288432128 : checkKey 288432128 = true :=
  checkSlices key288432128_slice0 key288432128_slice1 key288432128_slice2 key288432128_slice3 key288432128_sum key288432128_sign

private theorem batch53 : Checked [288432129, 288432130] := checkedRun (by decide +kernel)

private def poly125 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x601000000000000200010000000000006000100000000000400001000000000100000010000000004000000100000002000000001)

private theorem key288432144_slice0 : cauchyMapAt8 288432144 c4Blocks d2c3Map = poly125 := (CompiledRows.c4Check 288432144).trans (by decide +kernel)

private theorem key288432144_slice1 : cauchyMapAt8 288432144 P5Blocks negD2c2Map = poly38 := (CompiledRows.P5Check 288432144).trans (by decide +kernel)

private theorem key288432144_slice2 : cauchyMapAt8 288432144 l5Blocks negL5Map = poly61 := (CompiledRows.l5Check 288432144).trans (by decide +kernel)

private theorem key288432144_slice3 : cauchyMapAt8 288432144 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 288432144).trans (by decide +kernel)

private def poly126 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x601000000000000100010000000000006000100000000000400001000000000100000010000000003000000100000001800000001)

private theorem key288432144_sum : mergeRows8 32 [poly125, poly38, poly61, poly3] = poly126 := by decide +kernel

private theorem key288432144_sign : coefficientCheck8 poly126 = true := by decide +kernel

private theorem key288432144 : checkKey 288432144 = true :=
  checkSlices key288432144_slice0 key288432144_slice1 key288432144_slice2 key288432144_slice3 key288432144_sum key288432144_sign

private theorem batch55 : Checked [288432145, 288432160, 288432384, 288432385, 288432400] := checkedRun (by decide +kernel)

private theorem batch56 : Checked [288436224, 288436225, 288436240, 288489472, 288489473] := checkedRun (by decide +kernel)

private theorem batch57 : Checked [288489474, 288489488, 288489489, 288489728, 288489729] := checkedRun (by decide +kernel)

private theorem batch58 : Checked [288489730, 288489744, 288489745, 288493568, 288493569] := checkedRun (by decide +kernel)

private theorem batch59 : Checked [288493570, 288493584, 288493585, 288493824, 288493825] := checkedRun (by decide +kernel)

private theorem batch60 : Checked [288493840, 288497664, 288497665, 288497680] := checkedRun (by decide +kernel)

private def poly127 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x6040201000000000c040102000000000c040101010000000204000300000000060400020100000008030301000000002403020200000000240302010100000018030103000000004803010201000000180301010200000002030004000000000c030003010000000c030002020000001802030200000000180203010100000024020203000000006c0202020100000024020201020000000c020104000000004802010301000000480201020200000006020004010000000c02000302000000080103030000000018010302010000000601020400000000240102030100000024010202020000000c010104010000001801010302)

private theorem key301989888_slice0 : cauchyMapAt8 301989888 c4Blocks d2c3Map = poly127 := (CompiledRows.c4Check 301989888).trans (by decide +kernel)

private theorem key301989888_slice1 : cauchyMapAt8 301989888 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 301989888).trans (by decide +kernel)

private def poly128 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3040102000000000b030202000000000703010300000000170301020100000007020302000000000b020203000000002302020201000000030201040000000017020103010000001702010202)

private theorem key301989888_slice2 : cauchyMapAt8 301989888 l5Blocks negL5Map = poly128 := (CompiledRows.l5Check 301989888).trans (by decide +kernel)

private theorem key301989888_slice3 : cauchyMapAt8 301989888 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989888).trans (by decide +kernel)

private def poly129 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x60402010000000008040102000000000c040101010000000204000300000000060400020100000008030301000000001803020200000000240302010100000010030103000000003003010201000000180301010200000002030004000000000c030003010000000c030002020000001002030200000000180203010100000018020203000000004802020201000000240202010200000008020104000000003002010301000000300201020200000006020004010000000c02000302000000080103030000000018010302010000000601020400000000240102030100000024010202020000000c010104010000001801010302)

private theorem key301989888_sum : mergeRows8 32 [poly127, poly3, poly128, poly3] = poly129 := by decide +kernel

private theorem key301989888_sign : coefficientCheck8 poly129 = true := by decide +kernel

private theorem key301989888 : checkKey 301989888 = true :=
  checkSlices key301989888_slice0 key301989888_slice1 key301989888_slice2 key301989888_slice3 key301989888_sum key301989888_sign

private def poly130 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1203000111000000180203010000000008020300100000006c02020200000000480202011000000048020201010000001202020011000000480201030000000064020102100000009002010201000000600201011100000006020004000000001802000310000000180200030100000030020002110000001801030200000000180103011000000024010203000000004801020210000000480102020100000036010201110000000c010104000000003001010310000000300101030100000060010102110000000601000410000000120100031100000008000302100000000c00020310000000120002021100000004000104100000000c00010311) ++ wordPoly (nat_lit 13) (nat_lit 0xc0401010000000004040100100000000604000200000000060400011000000024030201000000000c030200100000004803010200000000300301011000000030030101010000000c030100110000000c0300030000000018030002100000001803000201))

private theorem key301989889_slice0 : cauchyMapAt8 301989889 c4Blocks d2c3Map = poly130 := (CompiledRows.c4Check 301989889).trans (by decide +kernel)

private def poly131 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x1040001100000000f030101100000000703000210000000050300011100000017020201100000002302010210000000170201011100000007020003100000000b020002110000000701030110000000170102021000000011010201110000000f01010310000000170101021100000001010004100000000501000311)

private theorem key301989889_slice1 : cauchyMapAt8 301989889 P5Blocks negD2c2Map = poly131 := (CompiledRows.P5Check 301989889).trans (by decide +kernel)

private def poly132 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x17030102000000000f03010110000000070300021000000023020202000000001702020110000000170201030000000027020102100000002f02010201000000170201011100000007020003100000000b0200021100000017010202100000000f010103100000001701010211)

private theorem key301989889_slice2 : cauchyMapAt8 301989889 l5Blocks negL5Map = poly132 := (CompiledRows.l5Check 301989889).trans (by decide +kernel)

private theorem key301989889_slice3 : cauchyMapAt8 301989889 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989889).trans (by decide +kernel)

private def poly133 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc03000111000000180203010000000008020300100000004802020200000000180202011000000048020201010000001202020011000000300201030000000018020102100000006002010201000000300201011100000006020004000000000802000310000000180200030100000018020002110000001801030200000000100103011000000024010203000000001801020210000000480102020100000024010201110000000c0101040000000010010103100000003001010301000000300101021100000004010004100000000c0100031100000008000302100000000c00020310000000120002021100000004000104100000000c00010311) ++ wordPoly (nat_lit 13) (nat_lit 0xc0401010000000004040100100000000604000200000000040400011000000024030201000000000c030200100000003003010200000000100301011000000030030101010000000c030100110000000c0300030000000008030002100000001803000201))

private theorem key301989889_sum : mergeRows8 32 [poly130, poly131, poly132, poly3] = poly133 := by decide +kernel

private theorem key301989889_sign : coefficientCheck8 poly133 = true := by decide +kernel

private theorem key301989889 : checkKey 301989889 = true :=
  checkSlices key301989889_slice0 key301989889_slice1 key301989889_slice2 key301989889_slice3 key301989889_sum key301989889_sign

private def poly134 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x18030101000000000c030100100000000c030002000000001203000110000000020300002000000024020201000000001202020010000000480201020000000060020101100000000c020100200000000c020003000000003002000210000000100200012000000024010202000000003601020110000000060102002000000018010103000000006001010210000000200101012000000012010003100000001001000220000000120002021000000006000201200000000c000103100000000c000102200000000200000320)

private theorem key301989890_slice0 : cauchyMapAt8 301989890 c4Blocks d2c3Map = poly134 := (CompiledRows.c4Check 301989890).trans (by decide +kernel)

private def poly135 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x50300011000000017020101100000000b02000210000000030200012000000011010201100000001701010210000000070101012000000005010003100000000301000220)

private theorem key301989890_slice1 : cauchyMapAt8 301989890 P5Blocks negD2c2Map = poly135 := (CompiledRows.P5Check 301989890).trans (by decide +kernel)

private def poly136 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x1702010200000000170201011000000003020100200000000b0200021000000003020001200000001701010210000000070101012000000003010002200000000300010220)

private theorem key301989890_slice2 : cauchyMapAt8 301989890 l5Blocks negL5Map = poly136 := (CompiledRows.l5Check 301989890).trans (by decide +kernel)

private theorem key301989890_slice3 : cauchyMapAt8 301989890 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989890).trans (by decide +kernel)

private def poly137 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x18030101000000000c030100100000000c030002000000000c030001100000000203000020000000240202010000000012020200100000003002010200000000300201011000000008020100200000000c02000300000000180200021000000008020001200000002401020200000000240102011000000006010200200000001801010300000000300101021000000010010101200000000c010003100000000801000220000000120002021000000006000201200000000c0001031000000008000102200000000200000320)

private theorem key301989890_sum : mergeRows8 32 [poly134, poly135, poly136, poly3] = poly137 := by decide +kernel

private theorem key301989890_sign : coefficientCheck8 poly137 = true := by decide +kernel

private theorem key301989890 : checkKey 301989890 = true :=
  checkSlices key301989890_slice0 key301989890_slice1 key301989890_slice2 key301989890_slice3 key301989890_sum key301989890_sign

private def poly138 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180102030000000030010202100000006c0102020100000060010201110000004801020102000000120102001200000020010113000000009001011201000000780101110200000014010103100000003001010301000000480101021100000048010102020000003c01010112000000120100130100000024010012020000000c01000311000000120100021200000008000312000000001800031101000000080003021000000010000301110000000600021300000000240002120100000024000211020000000600020310000000180002021100000012000201120000000c00011301000000180001120200000008000103110000000c00010212) ++ (wordPoly (nat_lit 32) (nat_lit 0x48020210010000006c020202000000003c02020110000000d802020101000000240202001100000024020200020000006402011200000000e402011101000000300201100200000030020103000000003402010210000000d802010201000000680201011100000090020101020000001802010012000000100200130000000048020012010000003c020011020000000a020003100000001802000301000000240200021100000024020002020000001e020001120000002801031100000000180103100100000018010302000000001801030110000000300103010100000010010300110000004801021200000000b4010211010000002401021002) ++ (wordPoly (nat_lit 32) (nat_lit 0xa040011000000000604001001000000060400020000000006040001100000000c0400010100000004040000110000000803030000000000180302100000000048030201000000000c0302001000000024030200010000004c0301110000000030030110010000004803010200000000280301011000000090030101010000001803010011000000180301000200000018030012000000003c030011010000000c0300100200000008030003000000001003000210000000240300020100000020030001110000001803000102000000060300001200000010020310000000003002030100000000080203001000000018020300010000007202021100) ++ wordPoly (nat_lit 5) (nat_lit 0x6040200000000000804011000000000180401010000000004040100100000000c04010001))))

private theorem key301989904_slice0 : cauchyMapAt8 301989904 c4Blocks d2c3Map = poly138 := (CompiledRows.c4Check 301989904).trans (by decide +kernel)

private def poly139 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x23020112000000006b020111010000002f0201100200000023020102100000004702010111000000170201001200000003020013000000001702001201000000170200110200000003020003100000000f020002110000000b020001120000000f0103110000000017010310010000000f010301100000000f0103001100000017010212000000004701021101000000230102100200000017010202100000002f01020111000000110102001200000007010113000000002f010112010000002f0101110200000007010103100000001f01010211000000170101011200000005010013010000000b0100120200000003010003110000000501000212) ++ wordPoly (nat_lit 24) (nat_lit 0x704011000000000070401001000000003040011000000000504001001000000030400011000000003040000110000001703021000000000170302001000000023030111000000002f0301100100000023030101100000001f03010011000000070300120000000017030011010000000b0300100200000007030002100000000f0300011100000005030000120000000f020310000000000f020300100000003502021100000000470202100100000035020201100000002f02020011))

private theorem key301989904_slice1 : cauchyMapAt8 301989904 P5Blocks negD2c2Map = poly139 := (CompiledRows.P5Check 301989904).trans (by decide +kernel)

private def poly140 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7030002100000000f030001110000000f020301000000002f0202110000000023020202000000001702020110000000470202010100000027020112000000005f020111010000000f02010300000000170201021000000047020102010000002f020101110000002f0201010200000003020013000000001702001201000000170200110200000003020003100000000f020002110000000b020001120000000f010311000000000f010301100000001701021200000000470102110100000017010202100000002f0102011100000007010113000000002f010112010000002f0101110200000007010103100000001f010102110000001701010112) ++ wordPoly (nat_lit 10) (nat_lit 0x7040101000000000304001100000000030400011000000017030201000000001f0301110000000017030102000000000f030101100000002f0301010100000007030012000000001703001101))

private theorem key301989904_slice2 : cauchyMapAt8 301989904 l5Blocks negL5Map = poly140 := (CompiledRows.l5Check 301989904).trans (by decide +kernel)

private theorem key301989904_slice3 : cauchyMapAt8 301989904 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989904).trans (by decide +kernel)

private def poly141 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30010301010000001801021200000000240102110100000018010203000000006c01020201000000480102010200000010010113000000003001011201000000180101110200000004010103100000003001010301000000080101021100000048010102020000000c010101120000000c01001301000000180100120200000008010003110000000c0100021200000008000312000000001800031101000000080003021000000010000301110000000600021300000000240002120100000024000211020000000600020310000000180002021100000012000201120000000c00011301000000180001120200000008000103110000000c00010212) ++ (wordPoly (nat_lit 32) (nat_lit 0x8030012000000000c030011010000000803000300000000240300020100000018030001020000002002030100000000070203001000000018020300010000000c020211000000004802020200000000110202011000000090020201010000000b020200110000002402020002000000180201120000000018020111010000002002010300000000070201021000000090020102010000000f020101110000006002010102000000080200130000000018020012010000000c0200110200000002020003100000001802000301000000040200021100000024020002020000000602000112000000080103110000000018010302000000000701030110) ++ wordPoly (nat_lit 18) (nat_lit 0x604020000000000100401010000000003040100100000000c040100010000000204001100000000060400020000000001040001100000000c04000101000000080303000000000030030201000000000b030200100000002403020001000000080301110000000030030102000000000b03010110000000600301010100000007030100110000001803010002)))

private theorem key301989904_sum : mergeRows8 32 [poly138, poly139, poly140, poly3] = poly141 := by decide +kernel

private theorem key301989904_sign : coefficientCheck8 poly141 = true := by decide +kernel

private theorem key301989904 : checkKey 301989904 = true :=
  checkSlices key301989904_slice0 key301989904_slice1 key301989904_slice2 key301989904_slice3 key301989904_sum key301989904_sign

private def poly142 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1201001300000000280100121000000048010012010000004e01001111000000240100031000000010010002200000005a010002110000002801000121000000180003110000000008000310100000002000030110000000080003002000000024000212000000002400021110000000480002110100000012000210110000003c00020210000000180002012000000048000201110000000c000200210000000c00011300000000200001121000000030000112010000003c00011111000000180001031000000010000102200000003c0001021100000020000101210000000600001310000000120000121100000004000003200000000800000221) ++ (wordPoly (nat_lit 32) (nat_lit 0x900201001100000048020012000000003a020011100000007802001101000000240200101100000018020003000000006c02000210000000480200020100000018020001200000009c020001110000001402000021000000180103100000000030010301000000002801030010000000b401021100000000300102101000000048010210010000006c01020200000000f00102011000000090010201010000001e010200200000005a0102001100000090010112000000007401011110000000f00101110100000048010110110000003001010300000000d8010102100000009001010201000000300101012000000138010101110000002801010021) ++ wordPoly (nat_lit 29) (nat_lit 0xc0401000000000006040010000000000c040001000000000a04000010000000240302000000000030030110000000009003010100000000480301001000000030030100010000003c03001100000000100300101000000018030010010000002403000200000000500300011000000030030001010000000a030000200000001e0300001100000018020300000000004802021000000000d8020201000000006c020200100000004802020001000000e4020111000000003c020110100000006002011001000000d802010200000001300201011000000120020101010000001c02010020)))

private theorem key301989905_slice0 : cauchyMapAt8 301989905 c4Blocks d2c3Map = poly142 := (CompiledRows.c4Check 301989905).trans (by decide +kernel)

private def poly143 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f020001110000000702000021000000170103100000000017010300100000004701021100000000230102101000000047010210010000005f01020110000000050102002000000035010200110000002f0101120000000043010111100000005f010111010000003b010110110000004f0101021000000007010101200000005f010101110000000f0101002100000005010013000000001301001210000000170100120100000023010011110000000b010003100000001d0100021100000007010001210000000700031010000000170002111000000011000210110000000f00011210000000170001111100000001000013100000000500001211) ++ wordPoly (nat_lit 24) (nat_lit 0x50400100000000005040000100000002f030110000000002f0301001000000017030011000000000b0300101000000017030010010000001f0300011000000001030000200000001103000011000000470202100000000047020200100000006b020111000000002b020110100000005f020110010000008f020101100000000b020100200000004702010011000000170200120000000021020011100000002f020011010000001d0200101100000027020002100000000302000120))

private theorem key301989905_slice1 : cauchyMapAt8 301989905 P5Blocks negD2c2Map = poly143 := (CompiledRows.P5Check 301989905).trans (by decide +kernel)

private def poly144 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1702010020000000170201001100000017020012000000001f020011100000002f020011010000000b02001011000000270200021000000017020001200000002f020001110000000702000021000000470102110000000017010210100000005f0102011000000017010200200000002f010112000000003f010111100000005f0101110100000017010110110000004f010102100000002f010101200000005f010101110000000f01010021000000170100121000000023010011110000000f010002200000000f01000121000000170002111000000017000201200000000f0001121000000017000111110000000f000102200000000f00010121) ++ wordPoly (nat_lit 13) (nat_lit 0x2f030101000000000f03010010000000170300110000000007030010100000001f030001100000000703000020000000470202010000000017020200100000005f020111000000001f0201101000000047020102000000007f020101100000005f02010101))

private theorem key301989905_slice2 : cauchyMapAt8 301989905 l5Blocks negL5Map = poly144 := (CompiledRows.l5Check 301989905).trans (by decide +kernel)

private def poly145 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x6020010110000000c010210100000000c01011011)

private theorem key301989905_slice3 : cauchyMapAt8 301989905 P6m6N6Blocks W0Map = poly145 := (CompiledRows.P6m6N6Check 301989905).trans (by decide +kernel)

private def poly146 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3001010300000000380101021000000090010102010000000701010120000000780101011100000008010100210000000c0100130000000003010012100000003001001201000000060100111100000018010003100000003c01000211000000100100012100000018000311000000002000030110000000080003002000000024000212000000000b0002111000000048000211010000003c0002021000000048000201110000000c000200210000000c0001130000000030000112010000000c0001111100000018000103100000003c00010211000000100001012100000004000013100000000c0000121100000004000003200000000800000221) ++ (wordPoly (nat_lit 32) (nat_lit 0x30030001010000000c03000011000000180203000000000090020201000000000c02020010000000480202000100000018020111000000000f0201101000000090020102000000002002010110000000c0020101010000000702010020000000300201001100000018020012000000000702001110000000180200110100000018020003000000001c02000210000000480200020100000003020001200000003c0200011100000004020000210000003001030100000000100103001000000024010211000000006c0102020000000030010201100000009001020101000000240102001100000030010112000000000f010111100000003001011101) ++ wordPoly (nat_lit 11) (nat_lit 0xc040100000000000c04000100000000040400001000000024030200000000006003010100000000080301001000000030030100010000000c03001100000000030300101000000024030002000000001003000110)))

private theorem key301989905_sum : mergeRows8 32 [poly142, poly143, poly144, poly145] = poly146 := by decide +kernel

private theorem key301989905_sign : coefficientCheck8 poly146 = true := by decide +kernel

private theorem key301989905 : checkKey 301989905 = true :=
  checkSlices key301989905_slice0 key301989905_slice1 key301989905_slice2 key301989905_slice3 key301989905_sum key301989905_sign

private def poly147 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240200101000000024020002000000007e020001100000002402000020000000240102100000000048010201000000004801020010000000780101110000000048010110100000004801010200000000fc01010110000000480101002000000024010012000000004e010011100000000c01001020000000480100021000000048010001200000000601000030000000240002110000000012000210100000003600020110000000120002002000000018000112000000003c00011110000000080001102000000030000102100000003800010120000000040001003000000012000012100000000a000011200000000e000002200000000400000130) ++ wordPoly (nat_lit 9) (nat_lit 0x18030100000000000c030010000000001803000100000000180300001000000024020200000000003002011000000000900201010000000078020100100000003c02001100))

private theorem key301989906_slice0 : cauchyMapAt8 301989906 c4Blocks d2c3Map = poly147 := (CompiledRows.c4Check 301989906).trans (by decide +kernel)

private def poly148 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0xb030010000000000b030000100000002f020110000000002f0201001000000017020011000000001d0200101000000023020001100000000b02000020000000230102100000000023010200100000002f010111000000003b01011010000000470101011000000017010100200000000b010012000000002301001110000000090100102000000017010002100000000f01000120000000010100003000000011000210100000001700011110000000070001102000000005000012100000000300001120)

private theorem key301989906_slice1 : cauchyMapAt8 301989906 P5Blocks negD2c2Map = poly148 := (CompiledRows.P5Check 301989906).trans (by decide +kernel)

private def poly149 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x2f02010100000000170201001000000017020011000000000b0200101000000023020001100000000b020000200000002f01011100000000170101101000000047010101100000001701010020000000230100111000000003010010200000001701000120000000170001111000000017000101200000000300001120)

private theorem key301989906_slice2 : cauchyMapAt8 301989906 l5Blocks negL5Map = poly149 := (CompiledRows.l5Check 301989906).trans (by decide +kernel)

private theorem key301989906_slice3 : cauchyMapAt8 301989906 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989906).trans (by decide +kernel)

private def poly150 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600201010000000030020100100000000c020011000000000502001010000000240200020000000036020001100000000c020000200000004801020100000000240102001000000018010111000000000b0101101000000048010102000000006c01010110000000180101002000000018010012000000000601001110000000010100102000000030010002100000002001000120000000040100003000000024000211000000003600020110000000120002002000000018000112000000000c000111100000003000010210000000200001012000000004000100300000000c0000121000000002000011200000000e000002200000000400000130) ++ wordPoly (nat_lit 4) (nat_lit 0x180301000000000018030001000000000c030000100000002402020000))

private theorem key301989906_sum : mergeRows8 32 [poly147, poly148, poly149, poly3] = poly150 := by decide +kernel

private theorem key301989906_sign : coefficientCheck8 poly150 = true := by decide +kernel

private theorem key301989906 : checkKey 301989906 = true :=
  checkSlices key301989906_slice0 key301989906_slice1 key301989906_slice2 key301989906_slice3 key301989906_sum key301989906_sign

private def poly151 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10000300110000001200022100000000240002200100000012000212000000001800021110000000480002110100000024000210110000002400021002000000120002021000000006000201200000003000020111000000060002002100000012000200120000000c0001220000000024000121010000001800012002000000100001121000000024000112010000002000011111000000300001110200000018000110120000000400010220000000180001021100000004000101210000001800010112000000040001002200000006000022010000000c0000210200000008000012110000000c0000111200000002000002210000000200000122) ++ (wordPoly (nat_lit 32) (nat_lit 0x34010121000000005401012001000000600101120000000030010111100000012001011101000000480101101100000078010110020000003c01010210000000480101020100000008010101200000009001010111000000480101010200000008010100210000003c0101001200000010010022000000002a010021010000001801002002000000140100121000000036010012010000002001001111000000480100110200000018010010120000000401000220000000240100021100000002010001210000002401000112000000040100002200000008000320000000001000031100000000080003101000000018000310010000001000030110) ++ (wordPoly (nat_lit 32) (nat_lit 0xd8020101010000000802010020000000680201001100000048020100020000001a020021000000002a0200200100000030020012000000001802001110000000900200110100000024020010110000003c020010020000001e02000210000000240200020100000004020001200000004802000111000000240200010200000004020000210000001e0200001200000028010310000000001801030100000000180103001000000018010300010000002a0102200000000090010211000000002a01021010000000b401021001000000240102020000000060010201100000006c01020101000000060102002000000060010200110000002401020002) ++ wordPoly (nat_lit 31) (nat_lit 0xc040100000000000a0400100000000006040001000000000604000010000000060400000100000024030200000000004c030110000000004803010100000000280301001000000048030100010000000e0300200000000030030011000000000e030010100000003c030010010000000c0300020000000020030001100000002403000101000000020300002000000020030000110000000c03000002000000180203000000000072020210000000006c020201000000003c020200100000006c020200010000003002012000000000c8020111000000002c02011010000000e40201100100000048020102000000006802010110))))

private theorem key301989920_slice0 : cauchyMapAt8 301989920 c4Blocks d2c3Map = poly151 := (CompiledRows.c4Check 301989920).trans (by decide +kernel)

private def poly152 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb0200021000000002020001200000001f0200011100000002020000210000000b020000120000000f010310000000000f0103001000000005010220000000002f01021100000000050102101000000047010210010000002f010201100000002f010200110000000b010121000000000b01012001000000170101120000000007010111100000005f010111010000002f01011002000000170101021000000004010101200000003f0101011100000004010100210000001701010012000000030100220000000005010021010000000301001210000000110100120100000017010011020000000b0100021100000002010001210000000b01000112) ++ wordPoly (nat_lit 25) (nat_lit 0x30400100000000003040000100000002303011000000000230301001000000001030020000000000f03001100000000010300101000000017030010010000000f030001100000000f03000011000000350202100000000035020200100000000702012000000000470201110000000003020110100000006b02011001000000470201011000000004020100200000004702010011000000050200210000000005020020010000000b0200120000000003020011100000002f020011010000001702001002))

private theorem key301989920_slice1 : cauchyMapAt8 301989920 P5Blocks negD2c2Map = poly152 := (CompiledRows.P5Check 301989920).trans (by decide +kernel)

private def poly153 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17010102100000000f010101200000003f010101110000000f01010021000000170101001200000003010022000000001701002101000000170100200200000007010012100000001f01001111000000170100101200000003010002200000000701000121000000030100002200000007000320000000000f0003101000000007000300200000000b00022100000000230002200100000017000211100000002f000210110000000b000201200000000b0002002100000003000122000000001700012101000000170001200200000007000112100000001f000111110000001700011012000000030001022000000007000101210000000300010022) ++ (wordPoly (nat_lit 32) (nat_lit 0x47020101010000000b020100200000002f0201001100000017020100020000000f0200210000000023020020010000000b0200120000000017020011100000002f02001101000000270200101100000017020010020000000b0200021000000007020001200000001f0200011100000007020000210000000b020000120000000f010310000000000f0103001000000023010220000000002f010211000000002f0102101000000047010210010000002f010201100000000b010200200000002f010200110000001f01012100000000470101200100000017010112000000002f010111100000005f010111010000004f010110110000002f01011002) ++ wordPoly (nat_lit 26) (nat_lit 0x304010000000000030400100000000003040000100000000b030200000000001f0301100000000017030101000000000f0301001000000017030100010000000b030020000000000f030011000000000f0300101000000017030010010000000f0300011000000003030000200000000f0300001100000007020300000000002f0202100000000023020201000000001702020010000000230202000100000027020120000000004f020111000000002f020110100000005f0201100100000017020102000000002f02010110)))

private theorem key301989920_slice2 : cauchyMapAt8 301989920 l5Blocks negL5Map = poly153 := (CompiledRows.l5Check 301989920).trans (by decide +kernel)

private theorem key301989920_slice3 : cauchyMapAt8 301989920 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989920).trans (by decide +kernel)

private def poly154 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30100012100000018010001120000001000031100000000070003101000000018000310010000001000030110000000070003002000000010000300110000000600022100000000120002120000000048000211010000000b0002101100000024000210020000001200020210000000050002012000000030000201110000000500020021000000120002001200000008000122000000000c0001210100000008000112100000002400011201000000300001110200000018000102110000000300010121000000180001011200000006000022010000000c0000210200000008000012110000000c0000111200000002000002210000000200000122) ++ (wordPoly (nat_lit 32) (nat_lit 0x1020000210000000602000012000000080103100000000018010301000000000701030010000000180103000100000030010211000000000b01021010000000240102100100000024010202000000006c01020101000000050102002000000024010200020000000801012100000000300101120000000007010111100000006001011101000000070101101100000018010110020000000c01010210000000480101020100000003010101200000001001010111000000480101010200000003010100210000000c0101001200000008010022000000000c010021010000000801001210000000240100120100000030010011020000001801000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x3003010001000000100300110000000003030010100000000c030010010000000c03000200000000240300010100000001030000200000000c0300000200000010020300000000000c0202100000000048020201000000001102020010000000480202000100000030020111000000000702011010000000180201100100000030020102000000000f0201011000000090020101010000000f020100110000003002010002000000040200210000000018020012000000000302001110000000300200110100000003020010110000000c0200100200000006020002100000002402000201000000010200012000000008020001110000002402000102) ++ wordPoly (nat_lit 9) (nat_lit 0x80401000000000002040010000000000604000100000000010400001000000006040000010000001803020000000000080301100000000030030101000000000b03010010))))

private theorem key301989920_sum : mergeRows8 32 [poly151, poly152, poly153, poly3] = poly154 := by decide +kernel

private theorem key301989920_sign : coefficientCheck8 poly154 = true := by decide +kernel

private theorem key301989920 : checkKey 301989920 = true :=
  checkSlices key301989920_slice0 key301989920_slice1 key301989920_slice2 key301989920_slice3 key301989920_sum key301989920_sign

private def poly155 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x240002200000000048000211000000004800021010000000480002100100000054000201100000001e00020020000000360002001100000024000121000000000c00012010000000300001200100000024000112000000006000011110000000600001110100000004000110200000006c00011011000000300001021000000024000101200000005400010111000000030001003000000028000100210000000600002200000000060000211000000018000021010000000c000020110000001a0000121000000001000011200000003c000011110000000c000010210000000e00000220000000030000013000000014000001210000000200000031) ++ (wordPoly (nat_lit 32) (nat_lit 0x48020001010000001c020000200000006c020000110000001801030000000000b4010210000000006c01020100000000a801020010000000480102000100000054010120000000012001011100000000bc01011010000000f0010110010000004801010200000001200101011000000090010101010000003801010020000000d8010100110000002a010021000000000e01002010000000300100200100000036010012000000007001001110000000900100110100000002010010200000007e01001011000000480100021000000022010001200000007e010001110000000501000030000000300100002100000018000310000000001800030010) ++ wordPoly (nat_lit 17) (nat_lit 0x60400000000000048030100000000003c030010000000002403000100000000380300001000000018030000010000006c02020000000000e402011000000000d802010100000000cc0201001000000090020100010000002a0200200000000090020011000000005e02001010000000780200100100000024020002000000009002000110)))

private theorem key301989921_slice0 : cauchyMapAt8 301989921 c4Blocks d2c3Map = poly155 := (CompiledRows.c4Check 301989921).trans (by decide +kernel)

private def poly156 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1020000200000002302000011000000470102100000000047010200100000000b010120000000005f0101110000000043010110100000005f010110010000006f010101100000000301010020000000470101001100000005010021000000000501002010000000110100120000000027010011100000002f010011010000000401001020000000230100101100000017010002100000000201000120000000290100011100000002010000300000000701000021000000170002101000000003000120100000001f00011110000000040001102000000017000110110000000100002110000000050000121000000002000011200000000b00001111) ++ wordPoly (nat_lit 9) (nat_lit 0x170300100000000017030000100000006b020110000000006b0201001000000005020020000000002f0200110000000021020010100000002f020010010000003702000110))

private theorem key301989921_slice1 : cauchyMapAt8 301989921 P5Blocks negD2c2Map = poly156 := (CompiledRows.P5Check 301989921).trans (by decide +kernel)

private def poly157 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4701021000000000470102001000000047010120000000005f010111000000008f010110100000005f010110010000006f010101100000003f010100200000004701010011000000170100210000000007010020100000002f010020010000004f010011100000000301001020000000530100101100000027010001200000001701000021000000230002200000000047000210100000002300020020000000170001210000000007000120100000002f000120010000003f00011110000000070001102000000047000110110000002700010120000000170001002100000007000021100000000b0000201100000007000011200000000700001021) ++ wordPoly (nat_lit 15) (nat_lit 0x17030100000000001703001000000000170300001000000023020200000000005f02011000000000470201010000000057020100100000002f0201000100000023020020000000002f0200110000000047020010100000002f0200100100000037020001100000001f020000200000002302000011))

private theorem key301989921_slice2 : cauchyMapAt8 301989921 l5Blocks negL5Map = poly157 := (CompiledRows.l5Check 301989921).trans (by decide +kernel)

private theorem key301989921_slice3 : cauchyMapAt8 301989921 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989921).trans (by decide +kernel)

private def poly158 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x301000120000000540100011100000003010000300000001001000021000000180003100000000018000300100000004800021100000000170002101000000048000210010000005400020110000000050002002000000036000200110000000c00012100000000240001120000000060000111010000000c000110110000003000010210000000030001012000000054000101110000000300010030000000100001002100000006000022000000000300002110000000180000210100000014000012100000000700001120000000300000111100000004000010210000000e00000220000000030000013000000014000001210000000200000031) ++ (wordPoly (nat_lit 32) (nat_lit 0x180201100000000090020101000000000802010010000000600201000100000030020011000000000b02001010000000180200100100000024020002000000002002000110000000480200010100000005020000200000002402000011000000180103000000000024010210000000006c01020100000000180102001000000048010200010000006001011100000000170101101000000030010110010000004801010200000000400101011000000090010101010000000b0101002000000048010100110000000c01002100000000240100120000000007010011100000006001001101000000020100102000000006010010110000003001000210) ++ wordPoly (nat_lit 7) (nat_lit 0x60400000000000030030100000000000c030010000000002403000100000000080300001000000018030000010000004802020000)))

private theorem key301989921_sum : mergeRows8 32 [poly155, poly156, poly157, poly3] = poly158 := by decide +kernel

private theorem key301989921_sign : coefficientCheck8 poly158 = true := by decide +kernel

private theorem key301989921 : checkKey 301989921 = true :=
  checkSlices key301989921_slice0 key301989921_slice1 key301989921_slice2 key301989921_slice3 key301989921_sum key301989921_sign

private def poly159 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0xc0300000000000048020100000000003c0200100000000024020001000000004e020000100000002401020000000000780101100000000048010101000000009c010100100000001801002000000000480100110000000066010010100000005a010001100000003c01000020000000240002100000000024000200100000001800012000000000300001110000000054000110100000003c0001011000000030000100200000000c000021000000000c000020100000003000001110000000160000102000000018000001200000000600000030)

private theorem key301989922_slice0 : cauchyMapAt8 301989922 c4Blocks d2c3Map = poly159 := (CompiledRows.c4Check 301989922).trans (by decide +kernel)

private def poly160 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x170200100000000017020000100000002f010110000000002f01010010000000170100110000000023010010100000001d010001100000000b0100002000000017000110100000000b000011100000000300001020)

private theorem key301989922_slice1 : cauchyMapAt8 301989922 P5Blocks negD2c2Map = poly160 := (CompiledRows.P5Check 301989922).trans (by decide +kernel)

private def poly161 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x1702010000000000170200100000000017020000100000002f010110000000002f0101001000000017010020000000003b01001010000000170100002000000017000120000000002f0001101000000017000100200000000b000020100000000b00001020)

private theorem key301989922_slice2 : cauchyMapAt8 301989922 l5Blocks negL5Map = poly161 := (CompiledRows.l5Check 301989922).trans (by decide +kernel)

private theorem key301989922_slice3 : cauchyMapAt8 301989922 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989922).trans (by decide +kernel)

private def poly162 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc0300000000000030020100000000000c0200100000000024020001000000001e020000100000002401020000000000180101100000000048010101000000003c01010010000000300100110000000006010010100000003c0100011000000018010000200000002400021000000000240002001000000030000111000000000c000110100000003c0001011000000018000100200000000c000021000000002400001110000000060000102000000018000001200000000600000030)

private theorem key301989922_sum : mergeRows8 32 [poly159, poly160, poly161, poly3] = poly162 := by decide +kernel

private theorem key301989922_sign : coefficientCheck8 poly162 = true := by decide +kernel

private theorem key301989922 : checkKey 301989922 = true :=
  checkSlices key301989922_slice0 key301989922_slice1 key301989922_slice2 key301989922_slice3 key301989922_sum key301989922_sign

private def poly163 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80003100000000008000300100000001200022000000000120002110000000018000210100000002400021001000000120002011000000006000200200000001800020011000000180001210000000003000120100000002400012001000000200001111000000024000111010000000300011020000000200001101100000018000110020000000800010120000000180001011100000004000100210000000c00010012000000020000310000000004000021100000000c0000210100000003000020110000000c000020020000000200001120000000100000111100000003000010210000000c0000101200000004000001210000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x48020010010000001e020001100000001802000101000000040200002000000024020000110000000c020000020000000801030000000000480102100000000018010201000000003001020010000000240102000100000034010120000000006001011100000000300101101000000090010110010000003c010101100000003001010101000000080101002000000048010100110000001801010002000000200100210000000005010020100000002a01002001000000280100111000000036010011010000000501001020000000200100101100000024010010020000000801000120000000240100011100000002010000210000001201000012) ++ wordPoly (nat_lit 14) (nat_lit 0x20400000000000018030100000000001803001000000000080300010000000010030000100000000c03000001000000240202000000000064020110000000003002010100000000340201001000000048020100010000001a0200200000000030020011000000001802001010)))

private theorem key301989936_slice0 : cauchyMapAt8 301989936 c4Blocks d2c3Map = poly163 := (CompiledRows.c4Check 301989936).trans (by decide +kernel)

private def poly164 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x70300100000000007030000100000002302011000000000230201001000000005020020000000000b02001100000000030200101000000017020010010000000b0200011000000002020000200000000f02000011000000170102100000000017010200100000000b01012000000000170101110000000007010110100000002f01011001000000170101011000000004010100200000001f010100110000000701002100000000020100201000000005010020010000000701001110000000110100110100000002010010200000000b010010020000000b0100011100000002010000210000000501000012)

private theorem key301989936_slice1 : cauchyMapAt8 301989936 P5Blocks negD2c2Map = poly164 := (CompiledRows.P5Check 301989936).trans (by decide +kernel)

private def poly165 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17020100010000000f020020000000000b02001100000000170200101000000017020010010000000b0200011000000007020000200000000f02000011000000170102100000000017010200100000001f0101200000000017010111000000002f010110100000002f0101100100000017010101100000000f010100200000001f01010011000000070100210000000017010020010000000f010011100000001f01001011000000070100012000000007010000210000000b0002200000000017000210100000000b00020020000000070001210000000017000120010000000f000111100000001f0001101100000007000101200000000700010021) ++ wordPoly (nat_lit 7) (nat_lit 0x703010000000000070300100000000007030000100000000b0202000000000027020110000000000f020101000000001702010010))

private theorem key301989936_slice2 : cauchyMapAt8 301989936 l5Blocks negL5Map = poly165 := (CompiledRows.l5Check 301989936).trans (by decide +kernel)

private theorem key301989936_slice3 : cauchyMapAt8 301989936 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989936).trans (by decide +kernel)

private def poly166 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180100011100000003010000210000000c0100001200000008000310000000000800030010000000060002200000000012000211000000002400021001000000120002011000000005000200200000001800020011000000100001210000000003000120100000000c000120010000001000011110000000240001110100000003000110200000001800011002000000180001011100000003000100210000000c00010012000000020000310000000004000021100000000c0000210100000003000020110000000c000020020000000200001120000000100000111100000003000010210000000c0000101200000004000001210000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x200201010000000007020100100000003002010001000000040200200000000018020011000000000302001010000000180200100100000006020001100000001802000101000000010200002000000004020000110000000c02000002000000080103000000000018010210000000001801020100000000240102000100000008010120000000003001011100000000070101101000000030010110010000000c010101100000003001010101000000030101002000000008010100110000001801010002000000100100210000000003010020100000000c010020010000001001001110000000240100110100000003010010200000001801001002) ++ wordPoly (nat_lit 7) (nat_lit 0x2040000000000001003010000000000080300100000000008030001000000000c0300000100000018020200000000001802011000)))

private theorem key301989936_sum : mergeRows8 32 [poly163, poly164, poly165, poly3] = poly166 := by decide +kernel

private theorem key301989936_sign : coefficientCheck8 poly166 = true := by decide +kernel

private theorem key301989936 : checkKey 301989936 = true :=
  checkSlices key301989936_slice0 key301989936_slice1 key301989936_slice2 key301989936_slice3 key301989936_sum key301989936_sign

private def poly167 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3c020000100000001802000001000000240102000000000090010110000000003001010100000000780101001000000030010100010000002a010020000000003601001100000000480100101000000048010010010000003c01000110000000120100002000000036010000110000002400021000000000240002001000000024000120000000002400011100000000400001101000000030000110010000002800010110000000140001002000000024000100110000000c0000210000000002000020100000001800002001000000220000111000000005000010200000002a00001011000000100000012000000003000000300000000c00000021) ++ wordPoly (nat_lit 4) (nat_lit 0xc03000000000000480201000000000048020010000000001802000100))

private theorem key301989937_slice0 : cauchyMapAt8 301989937 c4Blocks d2c3Map = poly167 := (CompiledRows.c4Check 301989937).trans (by decide +kernel)

private def poly168 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x170200100000000017020000100000002f010110000000002f0101001000000005010020000000001101001100000000130100101000000017010010010000001301000110000000020100002000000011010000110000000f000110100000000100002010000000050000111000000002000010200000000500001011)

private theorem key301989937_slice1 : cauchyMapAt8 301989937 P5Blocks negD2c2Map = poly168 := (CompiledRows.P5Check 301989937).trans (by decide +kernel)

private def poly169 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x1702010000000000170200100000000017020000100000002f010110000000002f0101001000000017010020000000003701001010000000170100002000000017000120000000002f00011010000000170001002000000007000020100000000700001020)

private theorem key301989937_slice2 : cauchyMapAt8 301989937 l5Blocks negL5Map = poly169 := (CompiledRows.l5Check 301989937).trans (by decide +kernel)

private theorem key301989937_slice3 : cauchyMapAt8 301989937 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989937).trans (by decide +kernel)

private def poly170 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18020001000000000c020000100000001802000001000000240102000000000030010110000000003001010100000000180101001000000030010100010000000c01002000000000240100110000000003010010100000003001001001000000280100011000000003010000200000002401000011000000240002100000000024000200100000000c00012000000000240001110000000030000110010000002800010110000000030001002000000024000100110000000c00002100000000070000201000000018000020010000001c000011100000000b000010200000002400001011000000100000012000000003000000300000000c00000021) ++ wordPoly (nat_lit 3) (nat_lit 0xc0300000000000030020100000000001802001000))

private theorem key301989937_sum : mergeRows8 32 [poly167, poly168, poly169, poly3] = poly170 := by decide +kernel

private theorem key301989937_sign : coefficientCheck8 poly170 = true := by decide +kernel

private theorem key301989937 : checkKey 301989937 = true :=
  checkSlices key301989937_slice0 key301989937_slice1 key301989937_slice2 key301989937_slice3 key301989937_sum key301989937_sign

private def poly171 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xc02000000000000180101000000000024010010000000002401000010000000180001100000000018000100100000000c000020000000001e000010100000000c00000020)

private theorem key301989938_slice0 : cauchyMapAt8 301989938 c4Blocks d2c3Map = poly171 := (CompiledRows.c4Check 301989938).trans (by decide +kernel)

private def poly172 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xb010010000000000b010000100000000500001010)

private theorem key301989938_slice1 : cauchyMapAt8 301989938 P5Blocks negD2c2Map = poly172 := (CompiledRows.P5Check 301989938).trans (by decide +kernel)

private theorem key301989938_slice2 : cauchyMapAt8 301989938 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301989938).trans (by decide +kernel)

private theorem key301989938_slice3 : cauchyMapAt8 301989938 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989938).trans (by decide +kernel)

private def poly173 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xc02000000000000180101000000000018010010000000001801000010000000180001100000000018000100100000000c0000200000000018000010100000000c00000020)

private theorem key301989938_sum : mergeRows8 32 [poly171, poly172, poly3, poly3] = poly173 := by decide +kernel

private theorem key301989938_sign : coefficientCheck8 poly173 = true := by decide +kernel

private theorem key301989938 : checkKey 301989938 = true :=
  checkSlices key301989938_slice0 key301989938_slice1 key301989938_slice2 key301989938_slice3 key301989938_sum key301989938_sign

private def poly174 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x2030000000000000c0201000000000010020010000000000a0200001000000006020000010000000601020000000000200101100000000014010100100000000c0101000100000010010020000000001401001010000000120100100100000004010000200000000c01000011000000060002100000000006000200100000000c0001200000000010000110100000000c0001100100000004000100200000000800010011000000020000300000000004000020100000000600002001000000020000102000000008000010110000000200000021)

private theorem key301989952_slice0 : cauchyMapAt8 301989952 c4Blocks d2c3Map = poly174 := (CompiledRows.c4Check 301989952).trans (by decide +kernel)

private def poly175 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3020010000000000302000010000000070101100000000007010100100000000301002000000000030100101000000005010010010000000301000011)

private theorem key301989952_slice1 : cauchyMapAt8 301989952 P5Blocks negD2c2Map = poly175 := (CompiledRows.P5Check 301989952).trans (by decide +kernel)

private def poly176 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x3020100000000000302001000000000030200001000000007010110000000000701010010000000030100200000000007010010100000000301000020000000030001200000000007000110100000000300010020)

private theorem key301989952_slice2 : cauchyMapAt8 301989952 l5Blocks negL5Map = poly176 := (CompiledRows.l5Check 301989952).trans (by decide +kernel)

private theorem key301989952_slice3 : cauchyMapAt8 301989952 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989952).trans (by decide +kernel)

private def poly177 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x20300000000000008020100000000000802001000000000020200001000000006020000010000000601020000000000100101100000000004010100100000000c01010001000000080100200000000008010010100000000c01001001000000080100001100000006000210000000000600020010000000080001200000000008000110100000000c000110010000000800010011000000020000300000000004000020100000000600002001000000020000102000000008000010110000000200000021)

private theorem key301989952_sum : mergeRows8 32 [poly174, poly175, poly176, poly3] = poly177 := by decide +kernel

private theorem key301989952_sign : coefficientCheck8 poly177 = true := by decide +kernel

private theorem key301989952 : checkKey 301989952 = true :=
  checkSlices key301989952_slice0 key301989952_slice1 key301989952_slice2 key301989952_slice3 key301989952_sum key301989952_sign

private def poly178 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x6020000000000000c01010000000000120100100000000012010000100000000c000110000000000c0001001000000006000020000000000e000010100000000600000020)

private theorem key301989953_slice0 : cauchyMapAt8 301989953 c4Blocks d2c3Map = poly178 := (CompiledRows.c4Check 301989953).trans (by decide +kernel)

private def poly179 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x50100100000000005010000100000000100001010)

private theorem key301989953_slice1 : cauchyMapAt8 301989953 P5Blocks negD2c2Map = poly179 := (CompiledRows.P5Check 301989953).trans (by decide +kernel)

private theorem key301989953_slice2 : cauchyMapAt8 301989953 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301989953).trans (by decide +kernel)

private theorem key301989953_slice3 : cauchyMapAt8 301989953 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301989953).trans (by decide +kernel)

private def poly180 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x6020000000000000c010100000000000c010010000000000c010000100000000c000110000000000c0001001000000006000020000000000c000010100000000600000020)

private theorem key301989953_sum : mergeRows8 32 [poly178, poly179, poly3, poly3] = poly180 := by decide +kernel

private theorem key301989953_sign : coefficientCheck8 poly180 = true := by decide +kernel

private theorem key301989953 : checkKey 301989953 = true :=
  checkSlices key301989953_slice0 key301989953_slice1 key301989953_slice2 key301989953_slice3 key301989953_sum key301989953_sign

private def poly181 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc0112000200000014011103000000003c01110201000000240111010200000002011004000000000c011003010000000c01100202000000300103020000000030010301010000004801020300000000d80102020100000048010201020000001801010400000000900101030100000090010102020000000c01000401000000180100030200000004001302000000000600130101000000060012030000000012001202010000000c0012010200000002001104000000000c001103010000000c00110202000000080003030000000018000302010000000600020400000000240002030100000024000202020000000c000104010000001800010302) ++ (wordPoly (nat_lit 32) (nat_lit 0x2031200000000000a0311010000000006031100010000000403100200000000060310010100000018030201000000003003010200000000300301010100000008030003000000001803000201000000020213000000000012021201000000000c021200010000001a0211020000000030021101010000000c02110002000000060210030000000012021002010000000c0210010200000018020301000000006c020202000000006c020201010000004802010300000000d80201020100000048020101020000000602000400000000240200030100000024020002020000000a0113010000000006011300010000001a011202000000003001120101) ++ (wordPoly (nat_lit 32) (nat_lit 0x10130002000000001213000101000000081203000000000048120201000000002412020001000000641201020000000090120101010000001812010002000000181200030000000048120002010000002412000102000000281103010000000018110300010000007211020200000000b41102010100000024110200020000004c11010300000000e41101020100000078110101020000000a110004000000003c110003010000003c110002020000001010030200000000181003010100000018100203000000004810020201000000241002010200000008100104000000003010010301000000301001020200000006100004010000000c10000302) ++ wordPoly (nat_lit 3) (nat_lit 0x61302000000000020130101000000000c13010001))))

private theorem key301990144_slice0 : cauchyMapAt8 301990144 c4Blocks d2c3Map = poly181 := (CompiledRows.c4Check 301990144).trans (by decide +kernel)

private def poly182 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f100103010000002f1001020200000005100004010000000b10000302000000030311010000000003031002000000000503100101000000070212010000000011021102000000001702110101000000070210030000000017021002010000000b0210010200000003011301000000001101120200000000170112010100000011011103000000003501110201000000170111010200000003011004000000001701100301000000170110020200000003001302000000000500130101000000070012030000000017001202010000000b0012010200000003001104000000001700110301000000170011020200000005001004010000000b00100302) ++ wordPoly (nat_lit 24) (nat_lit 0x71301010000000003130002000000000513000101000000171202010000000023120102000000002f12010101000000071200030000000017120002010000000b120001020000000f110301000000003511020200000000471102010100000023110103000000006b110102010000002f110101020000000311000400000000171100030100000017110002020000000f1003020000000017100301010000001710020300000000471002020100000023100201020000000710010400))

private theorem key301990144_slice1 : cauchyMapAt8 301990144 P5Blocks negD2c2Map = poly182 := (CompiledRows.P5Check 301990144).trans (by decide +kernel)

private def poly183 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f12010101000000071200030000000017120002010000000f110301000000002f1102020000000047110201010000001f110103000000005f110102010000002f1101010200000003110004000000001711000301000000171100020200000003031101000000000f0301020000000007021201000000000b02110200000000170211010100000023020202000000001702010300000000470201020100000003011301000000000b0112020000000017011201010000000701110300000000170111020100000017011101020000000f010302000000001701020300000000470102020100000007010104000000002f010103010000002f01010202) ++ wordPoly (nat_lit 4) (nat_lit 0x713010100000000031300020000000017120201000000002712010200))

private theorem key301990144_slice2 : cauchyMapAt8 301990144 l5Blocks negL5Map = poly183 := (CompiledRows.l5Check 301990144).trans (by decide +kernel)

private theorem key301990144_slice3 : cauchyMapAt8 301990144 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990144).trans (by decide +kernel)

private def poly184 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3011202000000000c01120002000000050111030000000011011102010000000b0111010200000001011004000000000b011003010000000b01100202000000200103020000000030010301010000003001020300000000900102020100000048010201020000001001010400000000600101030100000060010102020000000c0100040100000018010003020000000100120300000000050012020100000001001104000000000b001103010000000b0011020200000005001004010000000b00100302000000080003030000000018000302010000000600020400000000240002030100000024000202020000000c000104010000001800010302) ++ (wordPoly (nat_lit 32) (nat_lit 0x8110103000000001811010201000000181101010200000002110004000000000c110003010000000c1100020200000002031200000000000203110100000000060311000100000018030201000000002003010200000000300301010100000008030003000000001803000201000000020213000000000002021201000000000c0212000100000003021102000000000c0211000200000001021003000000000502100201000000180203010000000048020202000000006c0202010100000030020103000000009002010201000000480201010200000006020004000000002402000301000000240200020200000002011301000000000601130001) ++ wordPoly (nat_lit 19) (nat_lit 0x61302000000000010130101000000000c1301000100000008130002000000000c13000101000000081203000000000018120201000000002412020001000000181201020000000030120101010000001812010002000000081200030000000018120002010000001812000102000000081103010000000018110300010000000c1102020000000024110201010000002411020002)))

private theorem key301990144_sum : mergeRows8 32 [poly181, poly182, poly183, poly3] = poly184 := by decide +kernel

private theorem key301990144_sign : coefficientCheck8 poly184 = true := by decide +kernel

private theorem key301990144 : checkKey 301990144 = true :=
  checkSlices key301990144_slice0 key301990144_slice1 key301990144_slice2 key301990144_slice3 key301990144_sum key301990144_sign

private def poly185 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x9001010300000000c8010102100000012001010201000000c0010101110000000c010004000000003001000310000000300100030100000060010002110000000600130100000000020013001000000012001202000000000a00120110000000180012010100000006001200110000000c001103000000000e0011021000000018001102010000001200110111000000040010031000000006001002110000001800030200000000180003011000000024000203000000004800020210000000480002020100000036000201110000000c0001040000000030000103100000003000010301000000600001021100000006000004100000001200000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x12021002000000000a02100110000000180210010100000006021000110000006c020201000000002402020010000000d802010200000000900201011000000090020101010000002402010011000000240200030000000048020002100000004802000201000000360200011100000006011300000000003001120100000000080112001000000018011200010000003c011102000000001c01110110000000480111010100000012011100110000000c011003000000000e011002100000001801100201000000120110011100000030010301000000001001030010000000d801020200000000900102011000000090010201010000002401020011) ++ (wordPoly (nat_lit 32) (nat_lit 0x5c11010110000000f01101010100000030110100110000003c110003000000002e1100021000000078110002010000003c110001110000001810030100000000081003001000000048100202000000002a10020110000000481002010100000012100200110000003010010300000000341001021000000060100102010000003c1001011100000006100004000000000e1000031000000018100003010000001e1000021100000006031100000000000603100100000000020310001000000030030101000000001003010010000000180300020000000018030001100000000c02120000000000300211010000000008021100100000001802110001) ++ wordPoly (nat_lit 16) (nat_lit 0xc1301000000000012130001000000000413000010000000241202000000000090120101000000001812010010000000301201000100000048120002000000001c1200011000000048120001010000000c120000110000001811030000000000b4110201000000001e110200100000004811020001000000e411010200))))

private theorem key301990145_slice0 : cauchyMapAt8 301990145 c4Blocks d2c3Map = poly185 := (CompiledRows.c4Check 301990145).trans (by decide +kernel)

private def poly186 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f011101010000000b0111001100000017011003000000000d011002100000002f0110020100000017011001110000002f0102011000000047010102100000002f010101110000000f01000310000000170100021100000005001301000000000100130010000000170012020000000009001201100000001700120101000000050012001100000017001103000000000d001102100000002f00110201000000170011011100000005001004000000000300100310000000170010030100000011001002110000000700030110000000170002021000000011000201110000000f00010310000000170001021100000001000004100000000500000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x171100030000000007110002100000002f110002010000000b1100011100000017100301000000004710020200000000051002011000000047100201010000002f100103000000000b100102100000005f1001020100000017100101110000000510000400000000011000031000000017100003010000000b100002110000000503100100000000010310001000000007030001100000001702110100000000070211001000000017021002000000000902100110000000170210010100000005021000110000002f02010110000000170200021000000011020001110000001701120100000000070112001000000035011102000000001701110110) ++ wordPoly (nat_lit 9) (nat_lit 0x5130001000000002f1201010000000017120002000000000312000110000000171200010100000047110201000000006b110102000000000f110101100000005f11010101)))

private theorem key301990145_slice1 : cauchyMapAt8 301990145 P5Blocks negD2c2Map = poly186 := (CompiledRows.P5Check 301990145).trans (by decide +kernel)

private def poly187 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1f10010210000000171001011100000007100003100000000b1000021100000017021101000000000702110010000000070210011000000047020102000000002f0201011000000017020002100000001701120100000000070112001000000017011102000000000f011101100000002f011101010000000b0111001100000007011002100000000b0110011100000047010202000000002f010201100000002f010103000000004f010102100000005f010102010000002f010101110000000f010003100000001701000211000000070012011000000007001102100000000b0011011100000017000202100000000f000103100000001700010211) ++ wordPoly (nat_lit 15) (nat_lit 0x2f120101000000000f1201001000000017120002000000000f12000110000000471102010000000017110200100000005f1101020000000037110101100000005f11010101000000171101001100000017110003000000001b110002100000002f1100020100000017110001110000001710020110))

private theorem key301990145_slice2 : cauchyMapAt8 301990145 l5Blocks negL5Map = poly187 := (CompiledRows.l5Check 301990145).trans (by decide +kernel)

private def poly188 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x60110011100000004001201100000000600110111)

private theorem key301990145_slice3 : cauchyMapAt8 301990145 P6m6N6Blocks W0Map = poly188 := (CompiledRows.P6m6N6Check 301990145).trans (by decide +kernel)

private def poly189 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30010201100000009001020101000000240102001100000060010103000000003001010210000000c00101020100000060010101110000000c01000400000000100100031000000030010003010000003001000211000000050012020000000003001201100000000b00110300000000070011021000000017001102010000000b00110111000000050010040000000017001003010000000b001002110000001800030200000000100003011000000024000203000000001800020210000000480002020100000024000201110000000c0001040000000010000103100000003000010301000000300001021100000004000004100000000c00000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x1003010010000000180300020000000010030001100000000c0212000000000007021100100000001802110001000000050210020000000007021001100000006c0202010000000024020200100000009002010200000000300201011000000090020101010000002402010011000000240200030000000018020002100000004802000201000000240200011100000006011300000000000701120010000000180112000100000011011102000000000b01110110000000170111010100000005011100110000000b01100300000000070110021000000017011002010000000b01100111000000300103010000000010010300100000009001020200) ++ wordPoly (nat_lit 32) (nat_lit 0xc130100000000000c13000100000000041300001000000024120200000000003012010100000000081201001000000030120100010000001812000200000000081200011000000030120001010000000c12000011000000181103000000000024110201000000000611020010000000481102000100000018110102000000001411010110000000301101010100000018110100110000000c110003000000000a110002100000001811000201000000181100011100000008100300100000000c10020110000000121002001100000008100102100000000c100101110000000410000310000000061000021100000006031100000000003003010100)))

private theorem key301990145_sum : mergeRows8 32 [poly185, poly186, poly187, poly188] = poly189 := by decide +kernel

private theorem key301990145_sign : coefficientCheck8 poly189 = true := by decide +kernel

private theorem key301990145 : checkKey 301990145 = true :=
  checkSlices key301990145_slice0 key301990145_slice1 key301990145_slice2 key301990145_slice3 key301990145_sum key301990145_sign

private def poly190 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2402000200000000360200011000000006020000200000000c01120000000000240111010000000012011100100000000c0110020000000012011001100000000201100020000000480102010000000024010200100000009001010200000000c00101011000000018010100200000001801000300000000600100021000000020010001200000000c0012010000000006001200100000000c00110200000000120011011000000002001100200000000600100210000000020010012000000024000202000000003600020110000000060002002000000018000103000000006000010210000000200001012000000012000003100000001000000220) ++ wordPoly (nat_lit 22) (nat_lit 0x181201000000000024120001000000000c120000100000002411020000000000781101010000000030110100100000003c110002000000003c1100011000000004110000200000002410020100000000121002001000000030100102000000003c1001011000000004100100200000000c100003000000001e1000021000000006100001200000000c021100000000000c02100100000000060210001000000048020101000000002402010010))

private theorem key301990146_slice0 : cauchyMapAt8 301990146 c4Blocks d2c3Map = poly190 := (CompiledRows.c4Check 301990146).trans (by decide +kernel)

private def poly191 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17110002000000000b1100011000000023100201000000002f1001020000000017100101100000000b100003000000000b1000021000000001100001200000000b021001000000000502100010000000110200011000000017011101000000000b011100100000001701100200000000170110011000000003011000200000002f01010110000000170100021000000007010001200000000b0012010000000005001200100000001700110200000000170011011000000003001100200000000b001003000000001100100210000000050010012000000011000201100000001700010210000000070001012000000005000003100000000300000220) ++ wordPoly (nat_lit 2) (nat_lit 0xb120001000000002f11010100))

private theorem key301990146_slice1 : cauchyMapAt8 301990146 P5Blocks negD2c2Map = poly191 := (CompiledRows.P5Check 301990146).trans (by decide +kernel)

private def poly192 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x2f1101010000000017110100100000001711000200000000171100011000000017100101100000000b1000021000000017011101000000000b011100100000000b011001100000002f010102000000002f010101100000000701010020000000170100021000000007010001200000000b00110110000000170001021000000007000101200000000300000220)

private theorem key301990146_slice2 : cauchyMapAt8 301990146 l5Blocks negL5Map = poly192 := (CompiledRows.l5Check 301990146).trans (by decide +kernel)

private theorem key301990146_slice3 : cauchyMapAt8 301990146 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990146).trans (by decide +kernel)

private def poly193 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24020100100000002402000200000000240200011000000006020000200000000c011200000000000b0111010000000005011100100000000b0110020000000011011001100000000101100020000000480102010000000024010200100000006001010200000000600101011000000010010100200000001801000300000000300100021000000010010001200000000b00110200000000110011011000000001001100200000000b001003000000000b0010021000000003001001200000002400020200000000240002011000000006000200200000001800010300000000300001021000000010000101200000000c000003100000000800000220) ++ wordPoly (nat_lit 16) (nat_lit 0x181201000000000018120001000000000c120000100000002411020000000000181101010000000018110100100000000c110002000000001811000110000000041100002000000012100200100000000c100101100000000410010020000000061000021000000004100001200000000c021100000000004802010100))

private theorem key301990146_sum : mergeRows8 32 [poly190, poly191, poly192, poly3] = poly193 := by decide +kernel

private theorem key301990146_sign : coefficientCheck8 poly193 = true := by decide +kernel

private theorem key301990146 : checkKey 301990146 = true :=
  checkSlices key301990146_slice0 key301990146_slice1 key301990146_slice2 key301990146_slice3 key301990146_sum key301990146_sign

private def poly194 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001012010000000c0010110200000002001003100000000800100211000000060010011200000020000311000000001800031001000000100003020000000018000301100000001800030101000000100003001100000036000212000000009000021101000000240002100200000012000203000000002a00020210000000480002020100000054000201110000002400020102000000120002001200000018000113000000006c000112010000006000011102000000100001031000000024000103010000003800010211000000300001020200000030000101120000000c00001301000000180000120200000008000003110000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0xa001010111000000c00101010200000024010100120000001601001300000000600100120100000054010011020000000e010003100000002401000301000000300100021100000030010002020000002a0100011200000004001310000000000600130100000000020013001000000006001300010000000c0012110000000012001210010000000e0012020000000006001201100000001e0012010100000008001200110000000c001200020000000e001112000000001e001111010000000c00111002000000060011030000000006001102100000001e001102010000000c00110111000000180011010200000006001100120000000200101300) ++ (wordPoly (nat_lit 32) (nat_lit 0x24011110010000003001110200000000040111011000000066011101010000000c0111001100000024011100020000000e011012000000001e011011010000000c01101002000000060110030000000006011002100000001e011002010000000c01100111000000180110010200000006011000120000001801031000000000400103010000000010010300100000001801030001000000a8010211000000006c01021001000000a201020200000000660102011000000120010201010000003c010200110000002401020002000000940101120000000150010111010000004801011002000000480101030000000050010102100000014401010201) ++ (wordPoly (nat_lit 32) (nat_lit 0xe0210020000000006021001100000001e0210010100000008021000110000000c0210000200000010020300000000003602021000000000a2020201000000001e020200100000004802020001000000b0020111000000006c02011001000000a8020102000000006002010110000001440201010100000038020100110000003002010002000000360200120000000084020011010000001802001002000000120200030000000024020002100000005402000201000000480200011100000030020001020000000c0200001200000008011300000000000e01121000000000280112010000000006011200100000002a011200010000001a01111100) ++ (wordPoly (nat_lit 32) (nat_lit 0x18100100120000000a100013000000002a10001201000000241000110200000006100003100000001210000301000000141000021100000018100002020000001210000112000000080311000000000004031010000000000603100100000000020310001000000006031000010000001203020000000000180301100000000048030101000000000c0301001000000024030100010000001e0300110000000012030010010000001203000200000000120300011000000024030001010000000c030000110000000e021200000000000e02111000000000280211010000000006021100100000002a021100010000000c021011000000001202101001) ++ (wordPoly (nat_lit 32) (nat_lit 0x34110101100000015011010101000000301101001100000060110100020000002e11001200000000601100110100000024110010020000001e110003000000001211000210000000841100020100000024110001110000005411000102000000121100001200000010100310000000001810030100000000081003001000000018100300010000003c100211000000004810021001000000361002020000000024100201100000006c100201010000002410020011000000241002000200000034100112000000007810011101000000301001100200000018100103000000001c100102100000006c1001020100000038100101110000004810010102) ++ wordPoly (nat_lit 25) (nat_lit 0x18130100000000000a13001000000000161300010000000006130000100000000c130000010000003612020000000000341201100000000094120101000000001c120100100000006c120100010000002e120011000000002a1200100100000036120002000000001c1200011000000060120001010000001412000011000000181200000200000020110300000000003c11021000000000a8110201000000001e11020010000000901102000100000078110111000000007811011001000000b011010200)))))))

private theorem key301990160_slice0 : cauchyMapAt8 301990160 c4Blocks d2c3Map = poly194 := (CompiledRows.c4Check 301990160).trans (by decide +kernel)

private def poly195 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3501021100000000470102100100000035010201100000002f0102001100000023010112000000006b010111010000002f0101100200000023010102100000004701010111000000170101001200000003010013000000001701001201000000170100110200000003010003100000000f010002110000000b01000112000000030013010000000001001211000000000f001202000000001700120101000000050011120000000005001111010000000b0011030000000002001102100000002f001102010000000400110111000000170011010200000003001013000000000500101201000000110010030100000004001002110000001700100202) ++ (wordPoly (nat_lit 32) (nat_lit 0x20211001000000001021011000000000f0210020000000017021001010000002f020210000000002f0202001000000047020111000000005f0201100100000047020101100000003f020100110000000f020012000000002f0200110100000017020010020000000f020002100000001f020001110000000b020000120000000201121000000000110112010000000002011200100000000101111100000000230111020000000004011101100000003501110101000000050110120000000005011011010000000b0110030000000002011002100000002f01100201000000040110011100000017011001020000000f010310000000000f01030010) ++ (wordPoly (nat_lit 32) (nat_lit 0x6b11010101000000071101001100000007110012000000000b110011010000000b110003000000002f1100020100000017110001020000000f1003010000000005100211000000002f1002020000000047100201010000000b100112000000000b10011101000000171001030000000004100102100000005f1001020100000008100101110000002f10010102000000031000130000000005100012010000001110000301000000041000021100000017100002020000000303100100000000170301100000000017030100100000000b0300110000000011030010010000000b030001100000000b0300001100000002021110000000001102110100) ++ wordPoly (nat_lit 19) (nat_lit 0x313001000000000031300010000000003130000100000000b1201100000000023120101000000000b12010010000000071200110000000005120010010000000f120002000000000512000110000000171200010100000003120000110000000511021000000000351102010000000005110200100000000f110111000000000b1101100100000047110102000000000311010110))))

private theorem key301990160_slice1 : cauchyMapAt8 301990160 P5Blocks negD2c2Map = poly195 := (CompiledRows.P5Check 301990160).trans (by decide +kernel)

private def poly196 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4f010101110000002f0101010200000003010013000000001701001201000000170100110200000003010003100000000f010002110000000b01000112000000030013100000000003001300100000000b0012110000000017001210010000000b001201100000000f0012001100000007001112000000001700111101000000170011100200000007001102100000000f001101110000000b001100120000000f000311000000000f000301100000001700021200000000470002110100000017000202100000002f0002011100000007000113000000002f000112010000002f0001110200000007000103100000001f000102110000001700010112) ++ (wordPoly (nat_lit 32) (nat_lit 0xf020012000000002f020011010000000f020002100000001f0200011100000003011300000000000f011210000000001301120100000000070112001000000017011200010000001b011111000000002f01111001000000130111020000000013011101100000002f011101010000001701110011000000170111000200000007011012000000001701101101000000170110100200000007011002100000000f011001110000000b011000120000000f0103010000000047010211000000002f010202000000002f01020110000000470102010100000037010112000000008f01011101000000170101030000000027010102100000005f01010201) ++ (wordPoly (nat_lit 32) (nat_lit 0x1f100112000000005f100111010000002f100110020000001f100102100000003f10010111000000171001001200000003100013000000001710001201000000171000110200000003100003100000000f100002110000000b1000011200000003031100000000000303101000000000030310001000000017030101000000000b030011000000000b0300011000000007021200000000000f021110000000001302110100000000070211001000000017021100010000000b0210110000000017021010010000000b021001100000000f021000110000002f020201000000004702011100000000370201020000000027020101100000005f02010101) ++ (wordPoly (nat_lit 32) (nat_lit 0x17120010010000000f12000200000000131200011000000017120001010000000f120000110000000f110300000000002f1102100000000047110201000000001711020010000000471102000100000057110111000000005f11011001000000471101020000000037110101100000008f110101010000002f110100110000002f110100020000001b11001200000000471100110100000017110010020000000b1100030000000013110002100000002f11000201000000271100011100000017110001020000000b110000120000000f100310000000000f100300100000002f1002110000000047100210010000002f100201100000002f10020011) ++ wordPoly (nat_lit 10) (nat_lit 0x71301000000000003130010000000000313000100000000031300001000000017120200000000001f1201100000000037120101000000000f120100100000002f120100010000001b12001100)))))

private theorem key301990160_slice2 : cauchyMapAt8 301990160 l5Blocks negL5Map = poly196 := (CompiledRows.l5Check 301990160).trans (by decide +kernel)

private theorem key301990160_slice3 : cauchyMapAt8 301990160 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990160).trans (by decide +kernel)

private def poly197 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x20010031000000011001003010000000c00100211000000170010020200000006001001120000001000031100000000180003100100000010000302000000000800030110000000180003010100000010000300110000001e000212000000004800021101000000240002100200000012000203000000001200020210000000480002020100000024000201110000002400020102000000120002001200000010000113000000003c000112010000003000011102000000080001031000000024000103010000001800010211000000300001020200000018000101120000000c00001301000000180000120200000008000003110000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x180101100200000030010103000000000401010210000000e401010201000000080101011100000090010101020000000c010100120000000e0100130000000030010012010000002401001102000000060100031000000024010003010000001001000211000000300100020200000012010001120000000200130100000000010013001000000006001300010000000100121100000000050012100100000001001202000000000500120110000000060012010100000007001200110000000c001200020000000b00111002000000050011030000000011001102010000000500110012000000010010130000000006001012010000000c00101102) ++ (wordPoly (nat_lit 32) (nat_lit 0x3002010002000000160200120000000024020011010000001202000300000000040200021000000054020002010000000802000111000000300200010200000004011300000000000201120100000000120112000100000003011111000000000b0111100100000007011102000000000b011101100000000b011100110000000c011100020000000b011010020000000501100300000000110110020100000005011000120000000801031000000000300103010000000018010300010000002a0102110000000024010210010000007201020200000000d8010201010000000c01020011000000240102000200000038010112000000005401011101) ++ (wordPoly (nat_lit 32) (nat_lit 0x20310010000000001031000100000000603100001000000120302000000000030030101000000000b03010010000000240301000100000006030011000000001203000200000000050300011000000024030001010000000602120000000000020211010000000012021100010000000102101100000000050210100100000001021002000000000502100110000000060210010100000007021000110000000c021000020000001002030000000000060202100000000072020201000000001102020010000000480202000100000020020111000000000c0201100100000070020102000000000f02010110000000e4020101010000000702010011) ++ (wordPoly (nat_lit 32) (nat_lit 0x5411010101000000071101001100000030110100020000000a110012000000000c110011010000000c11001002000000061100030000000001110002100000002411000201000000031100011100000024110001020000000611000012000000081003010000000007100300100000001810030001000000061002110000000006100202000000000b1002011000000024100201010000000b10020011000000241002000200000008100112000000000c100111010000000c10010201000000181001010200000002100013000000000c100012010000000c100011020000000210000310000000081000021100000006100001120000000403110000) ++ wordPoly (nat_lit 23) (nat_lit 0x101301000000000002130010000000000e1300010000000001130000100000000c130000010000001e12020000000000081201100000000038120101000000003c120100010000000a120011000000000c120010010000001612000200000000021200011000000030120001010000001812000002000000101103000000000006110210000000002a11020100000000481102000100000010110111000000000c1101100100000020110102000000000711010110))))))

private theorem key301990160_sum : mergeRows8 32 [poly194, poly195, poly196, poly3] = poly197 := by decide +kernel

private theorem key301990160_sign : coefficientCheck8 poly197 = true := by decide +kernel

private theorem key301990160 : checkKey 301990160 = true :=
  checkSlices key301990160_slice0 key301990160_slice1 key301990160_slice2 key301990160_slice3 key301990160_sum key301990160_sign

private def poly198 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1200100210000000180010011100000004001000210000001800031000000000180003010000000020000300100000009000021100000000240002101000000048000210010000004800020200000000c0000201100000004800020101000000180002002000000048000200110000006c000112000000005800011110000000c0000111010000003c000110110000002400010300000000a80001021000000060000102010000002400010120000000e40001011100000020000100210000000c000013000000001e0000121000000030000012010000003c000011110000001a000003100000000a000002200000003c000002110000001c00000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x90010110010000014401010200000001d80101011000000180010101010000002c01010020000000cc0101001100000060010012000000005801001110000000a80100110100000036010010110000002401000300000000a20100021000000060010002010000002201000120000000d8010001110000001c01000021000000060013000000000012001210000000001e00120100000000100012001000000018001200010000001e00111100000000060011101000000018001110010000001e00110200000000220011011000000030001101010000001e001100110000000c00101200000000040010111000000018001011010000000600101011) ++ (wordPoly (nat_lit 32) (nat_lit 0x48020200000000006c020110000000014402010100000000a80201001000000060020100010000008402001100000000260200101000000030020010010000005402000200000000ba02000110000000600200010100000018020000200000003c020000110000002a0112000000000024011110000000006601110100000000220111001000000048011100010000001e01101100000000060110101000000018011010010000001e01100200000000220110011000000030011001010000001e0110001100000018010300000000006c010210000000012001020100000000a801020010000000480102000100000150010111000000005c01011010) ++ (wordPoly (nat_lit 32) (nat_lit 0x181003000000000048100210000000006c10020100000000421002001000000048100200010000007810011100000000101001101000000060100110010000006c100102000000008410010110000000901001010100000060100100110000002a100012000000000e100011100000004810001101000000121000101100000012100003000000003410000210000000301000020100000001100001200000004e10000111000000081000002100000006031000000000002403010000000000120300100000000024030001000000001e030000100000002a0211000000000012021010000000001e0210010000000010021000100000001802100001) ++ wordPoly (nat_lit 19) (nat_lit 0xc130000000000006c120100000000002a120010000000006012000100000000261200001000000030120000010000009011020000000000781101100000000150110101000000007011010010000000c01101000100000060110011000000000c11001010000000481100100100000084110002000000006411000110000000a81100010100000001110000200000004e11000011)))))

private theorem key301990161_slice0 : cauchyMapAt8 301990161 c4Blocks d2c3Map = poly198 := (CompiledRows.c4Check 301990161).trans (by decide +kernel)

private def poly199 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x350100021000000001010001200000003b01000111000000070100002100000017001201000000000700120010000000050011110000000001001110100000002f0011020000000011001101100000002f0011010100000002001100200000000b0011001100000005001012000000000300101110000000110010030000000005001002100000002f001002010000000400100120000000170010011100000017000210100000001700020110000000270001111000000017000110110000001f000102100000000400010120000000170001011100000009000012100000000b00001111000000050000031000000002000002200000000b00000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x1103000010000000170210010000000007021000100000005f020110000000005f020100100000002f0200110000000019020010100000002f0200100100000045020001100000000302000020000000230200001100000035011101000000001101110010000000050110110000000001011010100000002f0110020000000011011001100000002f0110010100000002011000200000000b01100011000000470102100000000047010200100000006b010111000000003b010110100000005f01011001000000af010101100000000b01010020000000470101001100000017010012000000002b010011100000002f010011010000002301001011) ++ wordPoly (nat_lit 25) (nat_lit 0x512001000000000171200010000000005120000100000000b110110000000006b110101000000000b110100100000000b1100110000000005110010100000002f1100020000000009110001100000002f11000101000000011100002000000047100201000000000b1001110000000003100110100000005f1001020000000003100101100000005f100101010000000510001200000000031000111000000011100003000000002f1000020100000002100001200000000b100001110000001103001000)))

private theorem key301990161_slice1 : cauchyMapAt8 301990161 P5Blocks negD2c2Map = poly199 := (CompiledRows.P5Check 301990161).trans (by decide +kernel)

private def poly200 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f010011100000002f010011010000000b010010110000002f010002100000001f010001200000002f0100011100000007010000210000001700121000000000170012001000000017001111000000002f001110010000001f001101100000000400110020000000230011001100000007001011100000000b0010101100000047000211000000001700021010000000470002011000000017000200200000002f000112000000002f000111100000005f0001110100000017000110110000003f00010210000000270001012000000047000101110000000f000100210000000f00001210000000170000111100000007000002200000000700000121) ++ (wordPoly (nat_lit 32) (nat_lit 0xb100010110000001f1000021000000023100001110000001702110000000000170210100000000017021000100000005f020101000000001f020100100000002f020011000000000f020010100000003f020001100000000f0200002000000017011200000000002f011110000000002f0111010000000027011100100000002f0111000100000017011011000000002f011010010000001f0110011000000004011000200000002301100011000000470102010000000017010200100000008f010111000000002f010110100000005f01010200000000bf010101100000005f01010101000000270101002000000017010100110000001701001200) ++ wordPoly (nat_lit 26) (nat_lit 0x2f1201000000000017120010000000001712000100000000171200001000000047110200000000005f110110000000008f1101010000000057110100100000005f11010001000000471100110000000003110010100000002f110010010000002f110002000000004b110001100000002f110001010000002311000011000000471002100000000047100200100000005f1001110000000007100110100000005f100110010000006f10010110000000471001001100000017100012000000000b100011100000002f10001101)))

private theorem key301990161_slice2 : cauchyMapAt8 301990161 l5Blocks negL5Map = poly200 := (CompiledRows.l5Check 301990161).trans (by decide +kernel)

private theorem key301990161_slice3 : cauchyMapAt8 301990161 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990161).trans (by decide +kernel)

private def poly201 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x50010101100000011001003000000000c001002100000002f001002010000000400100120000000040010002100000018000310000000001800030100000000200003001000000048000211000000000b00021010000000480002100100000048000202000000006000020110000000480002010100000048000200110000003c0001120000000060000111010000000c00011011000000240001030000000048000102100000006000010201000000840001011100000010000100210000000c000013000000000400001210000000300000120100000018000011110000001400000310000000040000022000000030000002110000001400000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x480102000100000054010111000000000f010110100000003001011001000000e4010102000000006801010110000001200101010100000007010100200000006c01010011000000300100120000000003010011100000004801001101000000060100101100000024010003000000003c0100021000000060010002010000006c010001110000000c010000210000000600130000000000050012100000000006001201000000000f0012001000000018001200010000000400111010000000170011100100000011001102000000000f0011011000000006001100200000001100110011000000060010120000000007001011100000001800101101) ++ (wordPoly (nat_lit 32) (nat_lit 0xc030000100000001202110000000000050210100000000006021001000000000f02100010000000180210000100000048020200000000000c02011000000000e40201010000000028020100100000006002010001000000240200110000000003020010100000005402000200000000340200011000000060020001010000000402000020000000180200001100000012011200000000000b01111000000000170111001000000018011100010000000401101010000000170110100100000011011002000000000f011001100000000601100020000000110110001100000018010300000000002401021000000000d8010201000000004801020010) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1101100000000054110101000000000c1101001000000060110100010000000c110011000000000211001010000000181100100100000024110002000000000e11000110000000481100010100000003110000200000002a1100001100000018100300000000002410020100000000051002001000000048100200010000000c1001110000000004100110100000000c100102000000001010010110000000301001010100000018100100110000000c1000120000000001100011100000001810001101000000061000101100000014100002100000001e100001110000000810000021000000060310000000000024030100000000002403000100) ++ wordPoly (nat_lit 7) (nat_lit 0xc130000000000003c120100000000000c120010000000003012000100000000081200001000000030120000010000004811020000)))))

private theorem key301990161_sum : mergeRows8 32 [poly198, poly199, poly200, poly3] = poly201 := by decide +kernel

private theorem key301990161_sign : coefficientCheck8 poly201 = true := by decide +kernel

private theorem key301990161 : checkKey 301990161 = true :=
  checkSlices key301990161_slice0 key301990161_slice1 key301990161_slice2 key301990161_slice3 key301990161_sum key301990161_sign

private def poly202 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180110001000000024010200000000004801011000000000c001010100000000a801010010000000540100110000000036010010100000003001000200000000ae0100011000000032010000200000000c001200000000000c00111000000000180011010000000018001100100000000c0010110000000006001010100000001200100110000000060010002000000024000210000000002400020100000000360002001000000060000111000000003c000110100000003000010200000000b400010110000000380001002000000018000012000000003c000011100000000a00001020000000300000021000000032000001200000000400000030) ++ wordPoly (nat_lit 22) (nat_lit 0x18120000000000006011010000000000241100100000000054110001000000003c1100001000000024100200000000003010011000000000481001010000000048100100100000002410001100000000121000101000000018100002000000003c100001100000000c100000200000000c02100000000000300201000000000018020010000000003002000100000000300200001000000024011100000000000c011010000000001801100100))

private theorem key301990162_slice0 : cauchyMapAt8 301990162 c4Blocks d2c3Map = poly202 := (CompiledRows.c4Check 301990162).trans (by decide +kernel)

private def poly203 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x17110001000000002f1001010000000017100002000000000b100001100000001702001000000000170200001000000017011001000000000b011000100000002f010110000000002f01010010000000170100110000000023010010100000002f010001100000000b0100002000000017001101000000000b00110010000000170010020000000017001001100000000300100020000000170001101000000017000101100000000b0000111000000003000010200000000b000002100000000300000120)

private theorem key301990162_slice1 : cauchyMapAt8 301990162 P5Blocks negD2c2Map = poly203 := (CompiledRows.P5Check 301990162).trans (by decide +kernel)

private def poly204 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x2f110100000000001711001000000000171100010000000017110000100000002f100110000000002f1001001000000017100011000000000b1000101000000017100001100000001701110000000000170110100000000017011000100000002f01010100000000170101001000000017010011000000000b0100101000000023010001100000000b01000020000000170011100000000017001100100000000b001010100000002f0001110000000017000110100000002f000101100000001700010020000000170000111000000003000010200000000b00000120)

private theorem key301990162_slice2 : cauchyMapAt8 301990162 l5Blocks negL5Map = poly204 := (CompiledRows.l5Check 301990162).trans (by decide +kernel)

private theorem key301990162_slice3 : cauchyMapAt8 301990162 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990162).trans (by decide +kernel)

private def poly205 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb0110001000000024010200000000001801011000000000900101010000000060010100100000002401001100000000060100101000000030010002000000005a010001100000001a010000200000000c001200000000000b001110000000000b001100100000000c00101100000000050010101000000017001002000000000500100110000000020010002000000024000210000000002400020100000000360002001000000030000111000000000c0001101000000030000102000000006c000101100000002000010020000000180000120000000018000011100000000200001020000000240000021000000022000001200000000400000030) ++ wordPoly (nat_lit 18) (nat_lit 0x181200000000000030110100000000000c11001000000000241100010000000024110000100000002410020000000000181001010000000018100100100000000c10001100000000061000101000000018100001100000000c100000200000000c021000000000003002010000000000300200010000000018020000100000000c011100000000000b01101000))

private theorem key301990162_sum : mergeRows8 32 [poly202, poly203, poly204, poly3] = poly205 := by decide +kernel

private theorem key301990162_sign : coefficientCheck8 poly205 = true := by decide +kernel

private theorem key301990162 : checkKey 301990162 = true :=
  checkSlices key301990162_slice0 key301990162_slice1 key301990162_slice2 key301990162_slice3 key301990162_sum key301990162_sign

private def poly206 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480002100100000012000202000000003c000201100000002400020101000000060002002000000030000200110000001800012100000000240001200100000030000112000000001800011110000000900001110100000020000110110000003000011002000000200001021000000024000102010000000400010120000000500001011100000018000101020000000400010021000000180001001200000006000022000000000c000021010000000c0000200200000008000012100000001800001201000000080000111100000018000011020000000c00001012000000020000022000000010000002110000000c000001120000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x1801000012000000020013000000000008001210000000000a0012010000000004001200100000000c00120001000000010011200000000016001111000000000700111010000000180011100100000006001102000000000a001101100000001800110101000000030011002000000008001100110000000c0011000200000002001021000000000400101200000000120010110100000003001010110000000c00101002000000040010021000000001001001200000000c0010011100000001001000210000000600100012000000100003100000000008000301000000001000030010000000120002200000000048000211000000001800021010) ++ (wordPoly (nat_lit 32) (nat_lit 0x1801100101000000030110002000000008011000110000000c0110000200000010010300000000006c010210000000006c01020100000000480102001000000048010200010000003401012000000000dc010111000000003801011010000000d80101100100000048010102000000007c01010110000000d8010101010000000c01010020000000700101001100000030010100020000001c010021000000002a010020010000002c010012000000001e010011100000008a01001101000000280100101100000030010010020000001c01000210000000240100020100000006010001200000004c0100011100000018010001020000000601000021) ++ (wordPoly (nat_lit 32) (nat_lit 0xc030000010000000e0211000000000008021010000000000a0210010000000004021000100000000c0210000100000036020200000000007c02011000000000780201010000000044020100100000006c02010001000000180200200000000050020011000000001a020010100000005a02001001000000120200020000000034020001100000003c02000101000000040200002000000034020000110000000c020000020000000e011200000000001201111000000000240111010000000002011100100000002a01110001000000010110200000000016011011000000000701101010000000180110100100000006011002000000000a01100110) ++ (wordPoly (nat_lit 32) (nat_lit 0x81003000000000024100210000000002410020100000000181002001000000024100200010000004c100111000000000710011010000000481001100100000018100102000000002c1001011000000048100101010000000310010020000000201001001100000018100100020000000410002100000000141000120000000001100011100000003610001101000000071000101100000018100010020000000c10000210000000121000020100000003100001200000001c100001110000000c1000010200000003100000210000000c100000120000000203100000000000180301000000000014030010000000000c030001000000000c03000010) ++ wordPoly (nat_lit 20) (nat_lit 0x61300000000000030120100000000001c1200100000000024120001000000001412000010000000181200000100000036110200000000004c110110000000007c1101010000000024110100100000006c1101000100000002110020000000004411001100000000011100101000000036110010010000001e110002000000002011000110000000541100010100000014110000110000001811000002))))))

private theorem key301990176_slice0 : cauchyMapAt8 301990176 c4Blocks d2c3Map = poly206 := (CompiledRows.c4Check 301990176).trans (by decide +kernel)

private def poly207 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17011001010000002f010210000000002f010200100000000b010120000000003b0101110000000007010110100000005f010110010000003b0101011000000004010100200000003f01010011000000070100210000000005010020010000000701001200000000050100111000000029010011010000001701001002000000070100021000000002010001200000001b0100011100000002010000210000000b01000012000000070012010000000005001111000000000b0011020000000002001101100000001700110101000000070010120000000002001011100000000500101101000000110010020100000004001001110000000b00100102) ++ (wordPoly (nat_lit 32) (nat_lit 0x31100011000000017110001010000000211000020000000031100001100000017100201000000000b10011100000000171001020000000004100101100000002f10010101000000071000120000000002100011100000000510001101000000111000020100000004100001110000000b100001020000000703001000000000070300001000000007021001000000003b020110000000003b02010010000000050200200000000017020011000000000502001010000000290200100100000017020001100000001b0200001100000002011110000000001101110100000000020111001000000005011011000000000b011002000000000201100110) ++ wordPoly (nat_lit 10) (nat_lit 0x712001000000000071200010000000007120000100000000b1101100000000023110101000000000b110100100000000b11001100000000021100101000000005110010010000000b11000200)))

private theorem key301990176_slice1 : cauchyMapAt8 301990176 P5Blocks negD2c2Map = poly207 := (CompiledRows.P5Check 301990176).trans (by decide +kernel)

private def poly208 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1f010100110000000701002100000000170100200100000007010012000000000f0100111000000017010011010000001f01001011000000070100021000000007010001200000000f010001110000000701000021000000070012100000000007001200100000000b0011110000000017001110010000000b001101100000000f001100110000000b000220000000001700021100000000170002101000000017000201100000000b00020020000000070001210000000017000120010000000f000112000000000f000111100000002f000111010000001f000110110000000f0001021000000007000101200000001f000101110000000700010021) ++ (wordPoly (nat_lit 32) (nat_lit 0xb0202000000000027020110000000002702010100000000170201001000000017020100010000000f02002000000000170200110000000017020010100000001702001001000000170200011000000007020000200000000f02000011000000070112000000000013011110000000000f011101000000000b0111001000000017011100010000000b0110110000000017011010010000000b011001100000000f011000110000001701021000000000170102010000000017010200100000001f0101200000000047010111000000002f010110100000002f01011001000000170101020000000037010101100000002f010101010000000f01010020) ++ wordPoly (nat_lit 31) (nat_lit 0xf12010000000000071200100000000007120001000000000712000010000000171102000000000027110110000000002f1101010000000017110100100000002f110100010000001f1100110000000017110010010000000b11000200000000171100011000000017110001010000000f110000110000001710021000000000171002001000000027100111000000002f1001100100000027100101100000001f100100110000000710001200000000171000110100000007100002100000000f10000111000000070301000000000007030010000000000703000010000000070211000000000007021010000000000702100010)))

private theorem key301990176_slice2 : cauchyMapAt8 301990176 l5Blocks negL5Map = poly208 := (CompiledRows.l5Check 301990176).trans (by decide +kernel)

private theorem key301990176_slice3 : cauchyMapAt8 301990176 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990176).trans (by decide +kernel)

private def poly209 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300002110000000048000210010000001200020200000000240002011000000024000201010000000500020020000000300002001100000010000121000000000c000120010000002000011200000000080001111000000060000111010000003000011002000000100001021000000024000102010000000300010120000000300001011100000018000101020000000300010021000000180001001200000006000022000000000c000021010000000c0000200200000008000012100000001800001201000000080000111100000018000011020000000c00001012000000020000022000000010000002110000000c000001120000000200000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x2401000201000000200100011100000018010001020000000c010000120000000200130000000000020012010000000003001200100000000c001200010000000100112000000000040011110000000007001110100000000500110200000000030011002000000007001100110000000c001100020000000200102100000000030010120000000002001011100000000c0010110100000003001010110000000c0010100200000004001002100000001100100201000000010010012000000010001001110000000b00100102000000010010002100000006001000120000001000031000000000080003010000000010000300100000000600022000) ++ (wordPoly (nat_lit 32) (nat_lit 0xc0200000200000006011200000000000201110100000000070111001000000012011100010000000101102000000000040110110000000007011010100000000501100200000000030110002000000007011000110000000c01100002000000100103000000000024010210000000005401020100000000480102000100000008010120000000005801011100000000480101100100000030010102000000000801010110000000a801010101000000100101001100000030010100020000000c010021000000000c010020010000001c0100120000000008010011100000004801001101000000080100101100000018010010020000000c01000210) ++ (wordPoly (nat_lit 32) (nat_lit 0x18100011010000000710001011000000181000100200000004100002100000000310000120000000101000011100000003100000210000000c100000120000000203100000000000100301000000000004030010000000000c0300010000000003030000100000000c030000010000000602110000000000020210010000000003021000100000000c021000010000002a02020000000000180201100000000050020101000000000f0201001000000054020100010000000202002000000000200200110000000003020010100000001802001001000000120200020000000004020001100000003c0200010100000003020000200000000802000011) ++ wordPoly (nat_lit 31) (nat_lit 0x61300000000000020120100000000000c120010000000001412000100000000041200001000000018120000010000001e11020000000000181101100000000028110101000000003c110100010000000211002000000000181100110000000018110010010000000611000200000000041100011000000024110001010000000211000020000000181100000200000008100300000000000c100210000000000c100201000000002410020001000000181001110000000007100110100000001810011001000000081001011000000018100101010000000310010020000000181001000200000004100021000000000410001200)))))

private theorem key301990176_sum : mergeRows8 32 [poly206, poly207, poly208, poly3] = poly209 := by decide +kernel

private theorem key301990176_sign : coefficientCheck8 poly209 = true := by decide +kernel

private theorem key301990176 : checkKey 301990176 = true :=
  checkSlices key301990176_slice0 key301990176_slice1 key301990176_slice2 key301990176_slice3 key301990176_sum key301990176_sign

private def poly210 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180011000100000012001011000000000100101010000000180010100100000014001001100000000300100020000000120010001100000048000210000000002400020100000000540002001000000024000120000000009000011100000000600001101000000060000110010000002400010200000000a0000101100000003000010101000000240001002000000054000100110000000c000021000000000600002010000000180000200100000018000012000000003800001110000000300000110100000001000010200000003c00001011000000220000021000000016000001200000002a0000011100000003000000300000001400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x71000002000000024100000110000000c030000000000000c021000000000006c020100000000005a020010000000003c020001000000005e0200001000000018020000010000002a0111000000000018011010000000001801100100000000100110001000000018011000010000004801020000000000d801011000000000d801010100000000e00101001000000060010100010000002a010020000000008a010011000000006c0100101000000060010010010000002401000200000000a0010001100000003001000101000000280100002000000054010000110000000c00120000000000180011100000000018001101000000001000110010) ++ wordPoly (nat_lit 17) (nat_lit 0x18120000000000006c11010000000000361100100000000054110001000000002611000010000000301100000100000024100200000000004810011000000000481001010000000038100100100000003010010001000000361000110000000001100010100000003010001001000000121000020000000032100001100000001810000101)))

private theorem key301990177_slice0 : cauchyMapAt8 301990177 c4Blocks d2c3Map = poly210 := (CompiledRows.c4Check 301990177).trans (by decide +kernel)

private def poly211 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x210000110000000171000010100000029020010000000002902000010000000170110010000000007011000100000005f010110000000005f010100100000000501002000000000290100110000000023010010100000002f01001001000000370100011000000023010000110000001700110100000000070011001000000005001011000000000100101010000000110010020000000003001001100000001700100101000000020010002000000005001000110000001f000110100000000f0001011000000001000020100000000f0000111000000002000010200000000b00001011000000050000021000000002000001200000000500000111) ++ wordPoly (nat_lit 7) (nat_lit 0x511001000000000171100010000000005110000100000002f10010100000000051000110000000001100010100000001110000200))

private theorem key301990177_slice1 : cauchyMapAt8 301990177 P5Blocks negD2c2Map = poly211 := (CompiledRows.P5Check 301990177).trans (by decide +kernel)

private def poly212 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17110000100000002f100110000000002f100100100000001710001100000000071000101000000017100001100000001702010000000000170200100000000017020000100000001701110000000000170110100000000017011000100000002f010110000000002f010101000000003f01010010000000170100200000000017010011000000003f010010100000001f010001100000001f0100002000000017001110000000001700110010000000070010101000000017000120000000002f000111000000003f000110100000002f00010110000000270001002000000007000020100000000f0000111000000007000010200000000700000120) ++ wordPoly (nat_lit 3) (nat_lit 0x2f1101000000000017110010000000001711000100))

private theorem key301990177_slice2 : cauchyMapAt8 301990177 l5Blocks negL5Map = poly212 := (CompiledRows.l5Check 301990177).trans (by decide +kernel)

private theorem key301990177_slice3 : cauchyMapAt8 301990177 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990177).trans (by decide +kernel)

private def poly213 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001011000000000b00101010000000180010100100000011001002000000001000100110000000170010010100000001001000200000000c001000110000004800021000000000240002010000000054000200100000000c0001200000000060000111000000006000011001000000240001020000000060000101100000003000010101000000030001002000000054000100110000000c0000210000000003000020100000001800002001000000180000120000000018000011100000003000001101000000070000102000000030000010110000001c000002100000001000000120000000240000011100000003000000300000001400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0xb1000101000000030100010010000001c10000110000000071000002000000024100000110000000c030000000000000c02100000000000540201000000000018020010000000003c020001000000001c02000010000000180200000100000012011100000000000f01100010000000180110000100000048010200000000004801011000000000a801010100000000400101001000000060010100010000000c01002000000000480100110000000008010010100000003001001001000000240100020000000048010001100000003001000101000000080100002000000030010000110000000c001200000000000f001100100000001800110001) ++ wordPoly (nat_lit 12) (nat_lit 0x18120000000000003c110100000000001811001000000000241100010000000008110000100000003011000001000000241002000000000018100110000000001810010100000000081001001000000030100100010000001810001100)))

private theorem key301990177_sum : mergeRows8 32 [poly210, poly211, poly212, poly3] = poly213 := by decide +kernel

private theorem key301990177_sign : coefficientCheck8 poly213 = true := by decide +kernel

private theorem key301990177 : checkKey 301990177 = true :=
  checkSlices key301990177_slice0 key301990177_slice1 key301990177_slice2 key301990177_slice3 key301990177_sum key301990177_sign

private def poly214 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x1811000000000000181001000000000018100010000000000c1000010000000018100000100000000c020000000000000c011000000000003001010000000000300100100000000018010001000000003c010000100000000c001100000000000c001010000000000c00100010000000300001100000000018000101000000003c000100100000000c00002000000000180000110000000030000010100000001e000001100000001800000020)

private theorem key301990178_slice0 : cauchyMapAt8 301990178 c4Blocks d2c3Map = poly214 := (CompiledRows.c4Check 301990178).trans (by decide +kernel)

private def poly215 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xb10000100000000170100100000000017010000100000000b0010010000000005001000100000000b000010100000000500000110)

private theorem key301990178_slice1 : cauchyMapAt8 301990178 P5Blocks negD2c2Map = poly215 := (CompiledRows.P5Check 301990178).trans (by decide +kernel)

private theorem key301990178_slice2 : cauchyMapAt8 301990178 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990178).trans (by decide +kernel)

private theorem key301990178_slice3 : cauchyMapAt8 301990178 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990178).trans (by decide +kernel)

private def poly216 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x18110000000000001810010000000000181000100000000018100000100000000c020000000000000c0110000000000030010100000000001801001000000000180100010000000024010000100000000c001100000000000c001010000000000b001001000000000600100010000000300001100000000018000101000000003c000100100000000c000020000000001800001100000000240000101000000018000001100000001800000020)

private theorem key301990178_sum : mergeRows8 32 [poly214, poly215, poly3, poly3] = poly216 := by decide +kernel

private theorem key301990178_sign : coefficientCheck8 poly216 = true := by decide +kernel

private theorem key301990178 : checkKey 301990178 = true :=
  checkSlices key301990178_slice0 key301990178_slice1 key301990178_slice2 key301990178_slice3 key301990178_sum key301990178_sign

private def poly217 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x800111000000000020011010000000004001100100000000600110001000000020010200000000002001011000000000200101010000000060010100100000002001001100000000400100011000000120002100000000006000201000000001200020010000000180001200000000018000111000000002000011010000000240001100100000010000101100000000c00010101000000080001002000000018000100110000000200003000000000060000210000000004000020100000000c0000200100000008000011100000000c0000110100000002000010200000001000001011000000020000012000000008000001110000000400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x8100010100000000c1000100100000006100001100000000610000101000000021000002000000008100000110000000203000000000000020210000000000018020100000000001a02001000000000060200010000000010020000100000000c02000001000000080111000000000008011010000000000201100100000000040110001000000006011000010000001201020000000000480101100000000018010101000000002c0101001000000024010100010000001a01002000000000160100110000000020010010100000002a010010010000000e010001100000000c0100010100000006010000200000001c010000110000000200120000) ++ wordPoly (nat_lit 13) (nat_lit 0x612000000000000181101000000000016110010000000000a110001000000000e110000100000000c1100000100000006100200000000001810011000000000081001010000000010100100100000000c1001000100000006100020000000000a10001100)))

private theorem key301990192_slice0 : cauchyMapAt8 301990192 c4Blocks d2c3Map = poly217 := (CompiledRows.c4Check 301990192).trans (by decide +kernel)

private def poly218 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x3110010000000000311000100000000031100001000000007100101000000000310001100000000051000010100000007020010000000000702000010000000030110010000000017010110000000001701010010000000070100200000000003010011000000000701001010000000110100100100000003010001100000000b01000011000000030011010000000003001011000000000500100101)

private theorem key301990192_slice1 : cauchyMapAt8 301990192 P5Blocks negD2c2Map = poly218 := (CompiledRows.P5Check 301990192).trans (by decide +kernel)

private def poly219 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x71101000000000003110010000000000311000100000000031100001000000007100110000000000710010010000000031000110000000003100001100000000702010000000000070200100000000007020000100000000301110000000000030110100000000003011000100000000f0101100000000007010101000000000f01010010000000070100200000000003010011000000000f010010100000000301000110000000070100002000000003001110000000000300110010000000070001200000000007000111000000000f0001101000000007000101100000000700010020)

private theorem key301990192_slice2 : cauchyMapAt8 301990192 l5Blocks negL5Map = poly219 := (CompiledRows.l5Check 301990192).trans (by decide +kernel)

private theorem key301990192_slice3 : cauchyMapAt8 301990192 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990192).trans (by decide +kernel)

private def poly220 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2001200000000000400111000000000010011010000000006001100010000000200102000000000010010110000000002001010100000000600101001000000020010011000000005001001010000000400100011000000120002100000000006000201000000001200020010000000100001200000000010000111000000001000011010000000240001100100000008000101100000000c0001010100000018000100110000000200003000000000060000210000000004000020100000000c0000200100000008000011100000000c0000110100000002000010200000001000001011000000020000012000000008000001110000000400000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x8100100100000000c100100010000000610002000000000021000110000000008100010100000000c100010010000000210000110000000021000002000000008100000110000000203000000000000020210000000000010020100000000000a0200100000000006020001000000000c020000010000000401110000000000040110100000000001011001000000000601100001000000120102000000000020010110000000001001010100000000040101001000000024010100010000000a010020000000000e010011000000000801001010000000180100100100000006010001100000000c0100010100000001010000200000001001000011) ++ wordPoly (nat_lit 8) (nat_lit 0x61200000000000010110100000000000e11001000000000021100010000000006110000100000000c1100000100000006100200000000001010011000)))

private theorem key301990192_sum : mergeRows8 32 [poly217, poly218, poly219, poly3] = poly220 := by decide +kernel

private theorem key301990192_sign : coefficientCheck8 poly220 = true := by decide +kernel

private theorem key301990192 : checkKey 301990192 = true :=
  checkSlices key301990192_slice0 key301990192_slice1 key301990192_slice2 key301990192_slice3 key301990192_sum key301990192_sign

private def poly221 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xc110000000000000c100100000000000c1000100000000006100001000000000c100000100000000c02000000000000060110000000000024010100000000002a010010000000000c010001000000002e0100001000000006001100000000000600101000000000060010001000000024000110000000000c0001010000000028000100100000000c000020000000000c0000110000000022000010100000000e000001100000001000000020)

private theorem key301990193_slice0 : cauchyMapAt8 301990193 c4Blocks d2c3Map = poly221 := (CompiledRows.c4Check 301990193).trans (by decide +kernel)

private def poly222 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x510000100000000110100100000000011010000100000000500100100000000010010001000000005000010100000000100000110)

private theorem key301990193_slice1 : cauchyMapAt8 301990193 P5Blocks negD2c2Map = poly222 := (CompiledRows.P5Check 301990193).trans (by decide +kernel)

private theorem key301990193_slice2 : cauchyMapAt8 301990193 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990193).trans (by decide +kernel)

private theorem key301990193_slice3 : cauchyMapAt8 301990193 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990193).trans (by decide +kernel)

private def poly223 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0xc110000000000000c100100000000000c100010000000000c100000100000000c020000000000000601100000000000240101000000000018010010000000000c010001000000001c01000010000000060011000000000006001010000000000500100100000000040010001000000024000110000000000c0001010000000028000100100000000c000020000000000c000011000000001c000010100000000c000001100000001000000020)

private theorem key301990193_sum : mergeRows8 32 [poly221, poly222, poly3, poly3] = poly223 := by decide +kernel

private theorem key301990193_sign : coefficientCheck8 poly223 = true := by decide +kernel

private theorem key301990193 : checkKey 301990193 = true :=
  checkSlices key301990193_slice0 key301990193_slice1 key301990193_slice2 key301990193_slice3 key301990193_sum key301990193_sign

private def poly224 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2401100201000000180110010200000018010301000000006c010202000000006c010201010000004801010300000000d80101020100000048010101020000000601000400000000240100030100000024010002020000000a0013010000000006001300010000001a0012020000000030001201010000000c0012000200000014001103000000003c00110201000000240011010200000002001004000000000c001003010000000c001002020000001800030200000000180003010100000024000203000000006c0002020100000024000201020000000c000104000000004800010301000000480001020200000006000004010000000c00000302) ++ (wordPoly (nat_lit 32) (nat_lit 0xc10110002000000081010030000000018101002010000000c10100102000000281003010000000018100300010000007210020200000000b41002010100000024100200020000004c10010300000000e41001020100000078100101020000000a100004000000003c100003010000003c1000020200000006021200000000001e0211010000000012021100010000000c0210020000000012021001010000002402020100000000480201020000000048020101010000000c0200030000000024020002010000000401130000000000240112010000000018011200010000003401110200000000600111010100000018011100020000000c01100300) ++ (wordPoly (nat_lit 32) (nat_lit 0x18200100020000000e200003000000002a20000201000000182000010200000008121100000000000a121001000000000612100001000000121202000000000060120101000000002412010001000000301200020000000036120001010000000811120000000000181111010000000018111100010000000e111002000000001e111001010000000c11100002000000101103000000000090110201000000004811020001000000c8110102000000012011010101000000301101000200000030110003000000009011000201000000481100010200000004101300000000001210120100000000121012000100000016101102000000002a10110101) ++ wordPoly (nat_lit 14) (nat_lit 0xc22010000000000102200010000000006220000010000001221020000000000342101010000000024210100010000001a210002000000002a210001010000000c2100000200000008200300000000002a20020100000000242002000100000030200102000000005420010101))))

private theorem key301990400_slice0 : cauchyMapAt8 301990400 c4Blocks d2c3Map = poly224 := (CompiledRows.c4Check 301990400).trans (by decide +kernel)

private def poly225 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x171100010200000001101102000000000510110101000000011010030000000005101002010000000f100301000000003510020200000000471002010100000023100103000000006b100102010000002f100101020000000310000400000000171000030100000017100002020000000b021101000000000b0210020000000011021001010000000f0112010000000023011102000000002f011101010000000f011003000000002f011002010000001701100102000000030013010000000011001202000000001700120101000000110011030000000035001102010000001700110102000000030010040000000017001003010000001700100202) ++ wordPoly (nat_lit 21) (nat_lit 0x3220001000000000b2101010000000005210002000000000521000101000000052002010000000007200102000000000b2001010100000001200003000000000520000201000000031210010000000017120101000000000b1200020000000011120001010000000311110100000000051110020000000005111001010000002f1102010000000047110102000000005f110101010000000f110003000000002f11000201))

private theorem key301990400_slice1 : cauchyMapAt8 301990400 P5Blocks negD2c2Map = poly225 := (CompiledRows.P5Check 301990400).trans (by decide +kernel)

private def poly226 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x710100300000000171010020100000017101001020000000f100301000000002f1002020000000047100201010000001f100103000000005f100102010000002f100101020000000310000400000000171000030100000017100002020000000b0211010000000017020102000000000f0112010000000017011102000000002f0111010100000023010202000000001701010300000000470101020100000003001301000000000b00120200000000170012010100000007001103000000001700110201000000170011010200000007000302000000000b000203000000002300020201000000030001040000000017000103010000001700010202) ++ (wordPoly (nat_lit 32) (nat_lit 0x17210100010000000f2100020000000017210001010000000720030000000000232002010000000023200200010000002720010200000000472001010100000017200100020000000b20000300000000232000020100000017200001020000000312110000000000031210010000000017120101000000000b120002000000000711120000000000171111010000000017111100010000000b1110020000000017111001010000002f110201000000004f110102000000005f110101010000000f110003000000002f1100020100000003101300000000001310120100000000171012000100000017101102000000002f101101010000001710110002) ++ wordPoly (nat_lit 4) (nat_lit 0x32201000000000003220001000000000b210200000000001f21010100)))

private theorem key301990400_slice2 : cauchyMapAt8 301990400 l5Blocks negL5Map = poly226 := (CompiledRows.l5Check 301990400).trans (by decide +kernel)

private theorem key301990400_slice3 : cauchyMapAt8 301990400 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990400).trans (by decide +kernel)

private def poly227 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x180111000200000003011003000000000b01100201000000180103010000000048010202000000006c010201010000003001010300000000900101020100000048010101020000000601000400000000240100030100000024010002020000000200130100000000060013000100000003001202000000000c00120002000000050011030000000011001102010000000b0011010200000001001004000000000b001003010000000b001002020000001000030200000000180003010100000018000203000000004800020201000000240002010200000008000104000000003000010301000000300001020200000006000004010000000c00000302) ++ (wordPoly (nat_lit 32) (nat_lit 0x30110001020000000110120100000000051012000100000003101102000000000b101101010000000b10110002000000011010030000000005101002010000000b10100102000000081003010000000018100300010000000c100202000000002410020101000000241002000200000008100103000000001810010201000000181001010200000002100004000000000c100003010000000c100002020000000602120000000000060211010000000012021100010000002402020100000000300201020000000048020101010000000c0200030000000024020002010000000401130000000000040112010000000018011200010000000701110200) ++ wordPoly (nat_lit 28) (nat_lit 0x82201000000000008220001000000000622000001000000062102000000000008210101000000000c2101000100000004210002000000000c210001010000000c2100000200000004121100000000000212100100000000061210000100000012120200000000003012010100000000241201000100000018120002000000002412000101000000031111010000000003111002000000000c1110000200000010110300000000003011020100000000481102000100000030110102000000006011010101000000301101000200000010110003000000003011000201)))

private theorem key301990400_sum : mergeRows8 32 [poly224, poly225, poly226, poly3] = poly227 := by decide +kernel

private theorem key301990400_sign : coefficientCheck8 poly227 = true := by decide +kernel

private theorem key301990400 : checkKey 301990400 = true :=
  checkSlices key301990400_slice0 key301990400_slice1 key301990400_slice2 key301990400_slice3 key301990400_sum key301990400_sign

private def poly228 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x90010101010000002401010011000000240100030000000048010002100000004801000201000000360100011100000006001300000000003000120100000000080012001000000018001200010000003c001102000000001c00110110000000480011010100000012001100110000000c001003000000000e0010021000000018001002010000001200100111000000180003010000000008000300100000006c0002020000000048000201100000004800020101000000120002001100000048000103000000006400010210000000900001020100000060000101110000000600000400000000180000031000000018000003010000003000000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x6101000110000001810030000000000b4100201000000001e100200100000004810020001000000e4100102000000005c10010110000000f01001010100000030100100110000003c100003000000002e1000021000000078100002010000003c10000111000000120211000000000012021001000000000602100010000000480201010000000018020100100000002402000200000000240200011000000018011200000000006001110100000000100111001000000030011100010000002401100200000000140110011000000030011001010000000c011000110000006c010201000000002401020010000000d8010102000000009001010110) ++ (wordPoly (nat_lit 32) (nat_lit 0x2a21000100000000182100000100000024200200000000005420010100000000042001001000000030200100010000002a200002000000000620000110000000302000010100000006200000110000000612100000000000241201000000000036120001000000000c1200001000000018111100000000001e1110010000000018111000010000004811020000000001201101010000000030110100100000006011010001000000901100020000000038110001100000009011000101000000181100001100000012101200000000002a1011010000000004101100100000001810110001000000181010020000000006101001100000001810100101) ++ wordPoly (nat_lit 2) (nat_lit 0x6220000000000002421010000))))

private theorem key301990401_slice0 : cauchyMapAt8 301990401 c4Blocks d2c3Map = poly228 := (CompiledRows.c4Check 301990401).trans (by decide +kernel)

private def poly229 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f10010101000000171000030000000007100002100000002f100002010000000b10000111000000110210010000000005021000100000000b020001100000002f011101000000000f011100100000002f0110020000000013011001100000002f011001010000000b011000110000002f010101100000001701000210000000110100011100000017001201000000000700120010000000350011020000000017001101100000002f001101010000000b0011001100000017001003000000000d001002100000002f00100201000000170010011100000017000201100000002300010210000000170001011100000007000003100000000b00000211) ++ wordPoly (nat_lit 18) (nat_lit 0x5210001000000000b20010100000000052000020000000001200001100000001112000100000000051110010000000001111000100000005f110101000000002f1100020000000007110001100000002f11000101000000051011010000000001101100100000000510100200000000031010011000000047100201000000006b100102000000000f10010110))

private theorem key301990401_slice1 : cauchyMapAt8 301990401 P5Blocks negD2c2Map = poly229 := (CompiledRows.P5Check 301990401).trans (by decide +kernel)

private def poly230 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x471002010000000017100200100000005f1001020000000037100101100000005f10010101000000171001001100000017100003000000001b100002100000002f1000020100000017100001110000002f011101000000000f011100100000000f0110011000000047010102000000002f0101011000000017010002100000001700120100000000070012001000000017001102000000000f001101100000002f001101010000000b0011001100000007001002100000000b0010011100000023000202000000001700020110000000170001030000000027000102100000002f00010201000000170001011100000007000003100000000b00000211) ++ wordPoly (nat_lit 20) (nat_lit 0x17210100000000001721000100000000232002000000000047200101000000002f2001000100000023200002000000002f20000101000000171111000000000017111001000000005f110101000000001f110100100000002f110002000000001f1100011000000017101200000000002f1011010000000004101100100000002f10110001000000171010020000000004101001100000002f10100101))

private theorem key301990401_slice2 : cauchyMapAt8 301990401 l5Blocks negL5Map = poly230 := (CompiledRows.l5Check 301990401).trans (by decide +kernel)

private theorem key301990401_slice3 : cauchyMapAt8 301990401 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990401).trans (by decide +kernel)

private def poly231 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300101011000000090010101010000002401010011000000240100030000000018010002100000004801000201000000240100011100000006001300000000000700120010000000180012000100000011001102000000000b00110110000000170011010100000005001100110000000b0010030000000007001002100000001700100201000000110010011100000018000301000000000800030010000000480002020000000018000201100000004800020101000000120002001100000030000103000000001800010210000000600001020100000030000101110000000600000400000000080000031000000018000003010000001800000211) ++ (wordPoly (nat_lit 32) (nat_lit 0xb10110100000000061011001000000017101100010000000510100200000000061010011000000017101001010000000610100011000000181003000000000024100201000000000610020010000000481002000100000018100102000000001410010110000000301001010100000018100100110000000c100003000000000a10000210000000181000020100000018100001110000001202110000000000480201010000000018020100100000002402000200000000180200011000000018011200000000000f0111001000000030011100010000000b011002000000000f011001100000006c0102010000000024010200100000009001010200) ++ wordPoly (nat_lit 22) (nat_lit 0x6220000000000000c210100000000000c2100010000000018210000010000000420010010000000042000011000000006200000110000000612100000000000241201000000000024120001000000000c1200001000000001111000100000001811100001000000481102000000000060110101000000001011010010000000601101000100000030110002000000001011000110000000601100010100000018110000110000000510120000)))

private theorem key301990401_sum : mergeRows8 32 [poly228, poly229, poly230, poly3] = poly231 := by decide +kernel

private theorem key301990401_sign : coefficientCheck8 poly231 = true := by decide +kernel

private theorem key301990401 : checkKey 301990401 = true :=
  checkSlices key301990401_slice0 key301990401_slice1 key301990401_slice2 key301990401_slice3 key301990401_sum key301990401_sign

private def poly232 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x18110000100000000c101100000000000c1010010000000006101000100000002410020000000000781001010000000030100100100000003c100002000000003c100001100000000410000020000000180111000000000018011001000000000c01100010000000480101010000000024010100100000002401000200000000360100011000000006010000200000000c00120000000000240011010000000012001100100000000c001002000000001200100110000000020010002000000024000201000000001200020010000000480001020000000060000101100000000c000100200000000c0000030000000030000002100000001000000120) ++ wordPoly (nat_lit 7) (nat_lit 0xc210000000000001820010000000000182000010000000006200000100000000c1110000000000030110100000000004811000100))

private theorem key301990402_slice0 : cauchyMapAt8 301990402 c4Blocks d2c3Map = poly232 := (CompiledRows.c4Check 301990402).trans (by decide +kernel)

private def poly233 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x17110001000000002f1001010000000017100002000000000b1000011000000017011001000000000b01100010000000110100011000000017001101000000000b0011001000000017001002000000001700100110000000030010002000000017000101100000000b000002100000000300000120)

private theorem key301990402_slice1 : cauchyMapAt8 301990402 P5Blocks negD2c2Map = poly233 := (CompiledRows.P5Check 301990402).trans (by decide +kernel)

private def poly234 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x17200100000000001720000100000000171011000000000017101001000000002f1001010000000017100100100000001710000200000000171000011000000017001101000000000b001100100000000b001001100000001700010200000000170001011000000003000100200000000b000002100000000300000120)

private theorem key301990402_slice2 : cauchyMapAt8 301990402 l5Blocks negL5Map = poly234 := (CompiledRows.l5Check 301990402).trans (by decide +kernel)

private theorem key301990402_slice3 : cauchyMapAt8 301990402 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990402).trans (by decide +kernel)

private def poly235 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3011010000000000301100010000000018110000100000000b101100000000000b1010010000000006101000100000002410020000000000181001010000000018100100100000000c10000200000000181000011000000004100000200000001801110000000000480101010000000024010100100000002401000200000000240100011000000006010000200000000c001200000000000b0011010000000005001100100000000b0010020000000011001001100000000100100020000000240002010000000012000200100000003000010200000000300001011000000008000100200000000c0000030000000018000002100000000800000120) ++ wordPoly (nat_lit 3) (nat_lit 0xc2100000000000006200000100000000c11100000))

private theorem key301990402_sum : mergeRows8 32 [poly232, poly233, poly234, poly3] = poly235 := by decide +kernel

private theorem key301990402_sign : coefficientCheck8 poly235 = true := by decide +kernel

private theorem key301990402 : checkKey 301990402 = true :=
  checkSlices key301990402_slice0 key301990402_slice1 key301990402_slice2 key301990402_slice3 key301990402_sum key301990402_sign

private def poly236 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4001003000000000400100210000000120010020100000008001001110000000c0010010200000006001000120000000800031000000000100003010000000008000300100000003600021100000000240002100100000036000202000000002a000201100000004800020101000000180002001100000030000112000000006c00011101000000180001100200000018000103000000001c000102100000006c00010201000000380001011100000030000101020000000c0001001200000006000013000000001800001201000000180000110200000004000003100000000c000003010000000c000002110000000c000002020000000c00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x24010200010000007c01011100000000480101100100000078010102000000004801010110000000d80101010100000028010100110000001801010002000000240100120000000054010011010000000c010010020000000c0100030000000018010002100000003c01000201000000300100011100000018010001020000000601000012000000040013000000000008001210000000001c00120100000000040012001000000018001200010000001200111100000000180011100100000022001102000000000200110110000000480011010100000008001100110000001800110002000000080010120000000012001011010000000c00101002) ++ (wordPoly (nat_lit 32) (nat_lit 0x100211000000000008021010000000000c0210010000000004021000100000000c021000010000001202020000000000180201100000000048020101000000000c0201001000000024020100010000001e0200110000000012020010010000001202000200000000120200011000000024020001010000000c02000011000000140112000000000016011110000000003e011101000000000a011100100000003c011100010000001201101100000000180110100100000014011002000000000a011001100000002a011001010000000c011000110000000c01100002000000080103000000000024010210000000006c010201000000001801020010) ++ (wordPoly (nat_lit 32) (nat_lit 0x1811000002000000081012000000000003101110000000001c10110100000000071011001000000018101100010000000e1010020000000007101001100000001e1010010100000003101000110000000c10100002000000101003000000000024100210000000006c10020100000000181002001000000048100200010000004c1001110000000048100110010000007c100102000000002410010110000000d810010101000000201001001100000030100100020000001c100012000000003610001101000000181000100200000014100003000000000a100002100000005a10000201000000141000011100000030100001020000000c10000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x4210000100000000c2100000100000012200200000000003420010100000000032001001000000024200100010000000220001100000000182000020000000005200001100000002a2000010100000003200000110000000c200000020000000412100000000000301201000000000014120010000000002c120001000000000c1200001000000018120000010000000c1111000000000010111001000000000c1110000100000048110200000000004c11011000000000dc110101000000002c1101001000000090110100010000004411001100000000361100100100000050110002000000002a110001100000008a110001010000001c11000011) ++ wordPoly (nat_lit 4) (nat_lit 0x622000000000000182101000000000004210010000000001c21000100))))))

private theorem key301990416_slice0 : cauchyMapAt8 301990416 c4Blocks d2c3Map = poly236 := (CompiledRows.c4Check 301990416).trans (by decide +kernel)

private def poly237 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb020001100000000b0200001100000002011110000000001d0111010000000002011100100000000501101100000000170110020000000029011001010000001701021000000000170102001000000023010111000000002f0101100100000023010101100000001f01010011000000070100120000000017010011010000000b0100100200000007010002100000000f0100011100000005010000120000000f0012010000000005001111000000001d0011020000000002001101100000002f001101010000000700101200000000050010110100000007001003000000000200100210000000290010020100000004001001110000001700100102) ++ (wordPoly (nat_lit 32) (nat_lit 0x71200001000000007111001000000000b110110000000003b110101000000000b110100100000000b110011000000000511001001000000171100020000000005110001100000002911000101000000031100001100000003101101000000000510100200000000021010011000000005101001010000002f100201000000000b100111000000003b1001020000000004100101100000005f1001010100000007100012000000000510001101000000071000030000000002100002100000002910000201000000041000011100000017100001020000000702100100000000170201100000000017020100100000000b020011000000001102001001) ++ wordPoly (nat_lit 7) (nat_lit 0x7210001000000000b2001010000000005200002000000000220000110000000052000010100000007120010000000000712000100)))

private theorem key301990416_slice1 : cauchyMapAt8 301990416 P5Blocks negD2c2Map = poly237 := (CompiledRows.P5Check 301990416).trans (by decide +kernel)

private def poly238 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17011100010000000b0110110000000017011010010000000b011001100000000f0110001100000017010201000000002f0101110000000027010102000000001f010101100000002f010101010000000701001200000000170100110100000007010002100000000f010001110000000700121000000000070012010000000007001200100000000b0011110000000017001110010000000b001102000000000b0011011000000017001101010000000f0011001100000017000211000000000b0002020000000017000201100000000f000112000000002f0001110100000007000103000000000f0001021000000017000102010000001f00010111) ++ (wordPoly (nat_lit 32) (nat_lit 0x17110001010000000f110000110000000710120000000000171011010000000017101100010000000b10100200000000171010010100000017100210000000001710020100000000171002001000000027100111000000002f10011001000000271001020000000027100101100000002f100101010000001f10010011000000071000120000000017100011010000000710000300000000071000021000000017100002010000000f1000011100000007021100000000000702101000000000070210001000000017020101000000000b020011000000000b02000110000000070112000000000013011110000000001b011101000000000b01110010) ++ wordPoly (nat_lit 22) (nat_lit 0x72101000000000007210001000000000b200200000000001f2001010000000017200100010000000f2000020000000017200001010000000f120100000000000712001000000000071200010000000007120000100000000711110000000000071110010000000017110200000000002711011000000000471101010000000017110100100000002f110100010000001f11001100000000171100100100000017110002000000001711000110)))

private theorem key301990416_slice2 : cauchyMapAt8 301990416 l5Blocks negL5Map = poly238 := (CompiledRows.l5Check 301990416).trans (by decide +kernel)

private theorem key301990416_slice3 : cauchyMapAt8 301990416 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990416).trans (by decide +kernel)

private def poly239 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300100300000000060010021000000017001002010000000c001001110000000b0010010200000006001000120000000800031000000000100003010000000008000300100000001e0002110000000024000210010000002a0002020000000012000201100000004800020101000000180002001100000020000112000000003c00011101000000180001100200000010000103000000000c000102100000005400010201000000180001011100000030000101020000000c0001001200000006000013000000001800001201000000180000110200000004000003100000000c000003010000000c000002110000000c000002020000000c00000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x301100200000000010110011000000003011000110000000c0110000200000008010300000000000c01021000000000540102010000000024010200010000002801011100000000180101100100000050010102000000000401010110000000a80101010100000008010100110000001801010002000000140100120000000024010011010000000c0100030000000008010002100000003c0100020100000010010001110000001801000102000000040013000000000004001201000000000300120010000000180012000100000007001102000000000700110110000000070011001100000018001100020000000c001011010000000c00101002) ++ (wordPoly (nat_lit 32) (nat_lit 0x24100201000000004810020001000000181001110000000018100110010000001810010200000000481001010100000030100100020000000c1000120000000018100011010000001810001002000000041000030000000004100002100000001810000201000000081000011100000018100001020000000c100000120000000802110000000000040210010000000003021000100000000c02100001000000120202000000000030020101000000000b02010010000000240201000100000006020011000000001202000200000000050200011000000024020001010000000c01120000000000040111100000000004011101000000002401110001) ++ (wordPoly (nat_lit 32) (nat_lit 0x3200001100000000c2000010100000003200000110000000c200000020000000412100000000000201201000000000004120010000000001c120001000000000312000010000000181200000100000004111100000000000c11100001000000301102000000000018110110000000005811010100000000081101001000000060110100010000001811001100000000181100100100000020110002000000000c11000110000000481100010100000008110000110000001811000002000000031011100000000007101100100000000310100200000000051010011000000003101000110000000c1010000200000010100300000000000c10021000) ++ wordPoly (nat_lit 12) (nat_lit 0x622000000000000102101000000000004210010000000000c2100010000000004210000100000000c210000010000000620020000000000082001010000000003200100100000000c2001000100000002200011000000000220000200)))))

private theorem key301990416_sum : mergeRows8 32 [poly236, poly237, poly238, poly3] = poly239 := by decide +kernel

private theorem key301990416_sign : coefficientCheck8 poly239 = true := by decide +kernel

private theorem key301990416 : checkKey 301990416 = true :=
  checkSlices key301990416_slice0 key301990416_slice1 key301990416_slice2 key301990416_slice3 key301990416_sum key301990416_sign

private def poly240 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48001101000000001800110010000000300011000100000012001011000000000200101010000000180010100100000012001002000000001a00100110000000180010010100000001001000200000001800100011000000240002100000000048000201000000003c000200100000006c00011100000000200001101000000030000110010000006c00010200000000a800010110000000600001010100000010000100200000003c0001001100000018000012000000001e00001110000000300000110100000012000010110000000c00000300000000360000021000000018000002010000000a000001200000003c000001110000000800000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x61000101000000030100010010000005a1000020000000046100001100000006010000101000000031000002000000030100000110000000c021000000000002402010000000000120200100000000024020001000000001e020000100000003c0111000000000018011010000000002a011001000000001a01100010000000180110000100000024010200000000004801011000000000d8010101000000007801010010000000300101000100000054010011000000001c0100101000000018010010010000003c010002000000008401000110000000300100010100000012010000200000001e0100001100000018001200000000001800111000) ++ wordPoly (nat_lit 22) (nat_lit 0xc2100000000000024200100000000002a200001000000000320000010000000182000000100000018120000000000000c11100000000000901101000000000036110010000000008a110001000000003a11000010000000301100000100000018101100000000001e101001000000000310100010000000181010000100000048100200000000004810011000000000d810010100000000501001001000000060100100010000003610001100)))

private theorem key301990417_slice0 : cauchyMapAt8 301990417 c4Blocks d2c3Map = poly240 := (CompiledRows.c4Check 301990417).trans (by decide +kernel)

private def poly241 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x110001010000000291000020000000001100001100000002f100001010000001102001000000000110200001000000029011001000000000d011000100000002f010110000000002f0101001000000017010011000000000f0100101000000017010010010000002b01000110000000010100002000000011010000110000002f001101000000000f001100100000000500101100000000010010101000000029001002000000000d001001100000002f0010010100000002001000200000000b001000110000000f000110100000001f00010110000000090000111000000005000010110000000d0000021000000002000001200000000b00000111) ++ wordPoly (nat_lit 8) (nat_lit 0x520000100000000051100100000000029110001000000000511000010000000051010010000000001101000100000005f100101000000000510001100))

private theorem key301990417_slice1 : cauchyMapAt8 301990417 P5Blocks negD2c2Map = poly241 := (CompiledRows.P5Check 301990417).trans (by decide +kernel)

private def poly242 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1711000010000000171011000000000017101001000000002f100110000000002f100101000000003f1001001000000017100011000000000710001010000000171000020000000027100001100000001701110000000000170110100000000017011000100000002f010101000000000f01010010000000170100110000000007010010100000001f010001100000000701000020000000170011100000000017001101000000001f00110010000000070010101000000007001001100000002f000111000000000f0001101000000017000102000000003f000101100000000f000100200000000f0000111000000007000002100000000700000120) ++ wordPoly (nat_lit 5) (nat_lit 0x172001000000000017200001000000002f1101000000000017110010000000001711000100))

private theorem key301990417_slice2 : cauchyMapAt8 301990417 l5Blocks negL5Map = poly242 := (CompiledRows.l5Check 301990417).trans (by decide +kernel)

private theorem key301990417_slice3 : cauchyMapAt8 301990417 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990417).trans (by decide +kernel)

private def poly243 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300100010100000008010000200000000c010000110000001800120000000000170011001000000030001100010000000c00101100000000070010101000000018001010010000001700100200000000040010011000000017001001010000000c00100011000000240002100000000048000201000000003c000200100000003c0001110000000030000110010000005400010200000000480001011000000060000101010000003c000100110000001800001200000000040000111000000030000011010000000c000010110000000c0000030000000020000002100000001800000201000000040000012000000030000001110000000800000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x3011000001000000051010001000000018101000010000004810020000000000181001100000000048100101000000001010010010000000601001000100000018100011000000000310001010000000301000100100000018100002000000001c100001100000003010000101000000031000002000000030100000110000000c02100000000000240201000000000024020001000000000c0200001000000024011100000000000b01100010000000180110000100000024010200000000001801011000000000a80101010000000038010100100000003001010001000000240100110000000004010010100000003c010002000000003801000110) ++ wordPoly (nat_lit 11) (nat_lit 0xc210000000000000c200100000000000c200001000000000320000010000000182000000100000018120000000000000c111000000000006011010000000000181100100000000048110001000000001c11000010)))

private theorem key301990417_sum : mergeRows8 32 [poly240, poly241, poly242, poly3] = poly243 := by decide +kernel

private theorem key301990417_sign : coefficientCheck8 poly243 = true := by decide +kernel

private theorem key301990417 : checkKey 301990417 = true :=
  checkSlices key301990417_slice0 key301990417_slice1 key301990417_slice2 key301990417_slice3 key301990417_sum key301990417_sign

private def poly244 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc2000000000000018110000000000000c1010000000000030100100000000001810001000000000301000010000000024100000100000000c0110000000000018010100000000000c010010000000001801000100000000180100001000000018001100000000000c001010000000000c001001000000001200100010000000180001100000000030000101000000003000010010000000180000110000000012000010100000000c0000020000000030000001100000000e00000020)

private theorem key301990418_slice0 : cauchyMapAt8 301990418 c4Blocks d2c3Map = poly244 := (CompiledRows.c4Check 301990418).trans (by decide +kernel)

private def poly245 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x17100001000000000b010010000000000b0100001000000017001001000000000b0010001000000005000010100000000b00000110)

private theorem key301990418_slice1 : cauchyMapAt8 301990418 P5Blocks negD2c2Map = poly245 := (CompiledRows.P5Check 301990418).trans (by decide +kernel)

private theorem key301990418_slice2 : cauchyMapAt8 301990418 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990418).trans (by decide +kernel)

private theorem key301990418_slice3 : cauchyMapAt8 301990418 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990418).trans (by decide +kernel)

private def poly246 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0xc2000000000000018110000000000000c1010000000000030100100000000001810001000000000181000010000000024100000100000000c01100000000000180101000000000018010001000000000c0100001000000018001100000000000c001010000000000b00100100000000060010001000000018000110000000003000010100000000300001001000000018000011000000000c000010100000000c0000020000000024000001100000000e00000020)

private theorem key301990418_sum : mergeRows8 32 [poly244, poly245, poly3, poly3] = poly246 := by decide +kernel

private theorem key301990418_sign : coefficientCheck8 poly246 = true := by decide +kernel

private theorem key301990418 : checkKey 301990418 = true :=
  checkSlices key301990418_slice0 key301990418_slice1 key301990418_slice2 key301990418_slice3 key301990418_sum key301990418_sign

private def poly247 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x12001100010000000200102000000000080010110000000002001010100000000c0010100100000002001002000000000600100110000000060010010100000008001000110000001200021000000000120002010000000012000200100000000c000120000000003000011100000000100001101000000024000110010000000c00010200000000200001011000000024000101010000000400010020000000180001001100000006000021000000000600002001000000060000120000000008000011100000001800001101000000080000101100000004000002100000000600000201000000020000012000000010000001110000000200000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e100001010000000210000020000000101000001100000002021000000000000c020100000000000a0200100000000006020001000000000602000010000000060200000100000010011100000000000c01101000000000080110010000000006011000100000000c011000010000001201020000000000300101100000000030010101000000001c0101001000000024010100010000000a0100200000000020010011000000000c010010100000001e0100100100000006010002000000001401000110000000180100010100000002010000200000001401000011000000060012000000000010001110000000000e001101000000000800110010) ++ wordPoly (nat_lit 29) (nat_lit 0x6210000000000000c2001000000000006200010000000000a20000100000000042000001000000006200000010000000612000000000000041110000000000030110100000000002011001000000000201100010000000014110000100000001811000001000000081011000000000004101010000000000610100100000000021010001000000006101000010000001210020000000000301001100000000030100101000000002010010010000000241001000100000006100020000000002010001100000000081000101000000018100010010000000a100002000000001410000110)))

private theorem key301990432_slice0 : cauchyMapAt8 301990432 c4Blocks d2c3Map = poly247 := (CompiledRows.c4Check 301990432).trans (by decide +kernel)

private def poly248 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x3200001000000000711001000000000071100010000000007110000100000000310100100000000171001010000000007100011000000000310000200000000111000010100000003020010000000000302000010000000070110010000000017010110000000001701010010000000030100200000000007010011000000000301001010000000110100100100000007010001100000000b010000110000000b00110100000000070010110000000003001002000000001100100101)

private theorem key301990432_slice1 : cauchyMapAt8 301990432 P5Blocks negD2c2Map = poly248 := (CompiledRows.P5Check 301990432).trans (by decide +kernel)

private def poly249 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x711000010000000031011000000000003101001000000000f1001100000000007100101000000000f1001001000000007100011000000000310000200000000071000011000000003020100000000000302001000000000030200001000000007011100000000000701101000000000070110001000000007010110000000000f0101010000000007010100100000000301002000000000070100110000000007010010100000000701000110000000030100002000000007001110000000000300110100000000070011001000000003000120000000000f00011100000000070001101000000003000102000000000f000101100000000300010020) ++ wordPoly (nat_lit 5) (nat_lit 0x32001000000000003200001000000000f1101000000000007110010000000000711000100))

private theorem key301990432_slice2 : cauchyMapAt8 301990432 l5Blocks negL5Map = poly249 := (CompiledRows.l5Check 301990432).trans (by decide +kernel)

private theorem key301990432_slice3 : cauchyMapAt8 301990432 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990432).trans (by decide +kernel)

private def poly250 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80011100000000001001101000000001200110001000000020010200000000002001010100000000c00101001000000010010020000000006001001100000000b0010010100000008001000110000001200021000000000120002010000000012000200100000000800012000000000200001110000000008000110100000002400011001000000080001020000000010000101100000002400010101000000180001001100000006000021000000000600002001000000060000120000000008000011100000001800001101000000080000101100000004000002100000000600000201000000020000012000000010000001110000000200000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x10100011000000000810001010000000181000100100000002100002000000000c100001100000000c10000101000000021000002000000010100000110000000202100000000000080201000000000002020010000000000602000100000000010200001000000006020000010000000801110000000000040110100000000001011000100000000c0110000100000012010200000000001001011000000000200101010000000003010100100000002401010001000000020100200000000010010011000000000c01001001000000060100020000000004010001100000001801000101000000010100002000000008010000110000000600120000) ++ wordPoly (nat_lit 24) (nat_lit 0x62100000000000008200100000000000620001000000000022000010000000004200000100000000620000001000000061200000000000004111000000000002011010000000000101100100000000010110001000000000411000010000000181100000100000004101100000000000410101000000000011010010000000002101000100000000610100001000000121002000000000020100110000000001010010100000000101001001000000024100100010000000610002000)))

private theorem key301990432_sum : mergeRows8 32 [poly247, poly248, poly249, poly3] = poly250 := by decide +kernel

private theorem key301990432_sign : coefficientCheck8 poly250 = true := by decide +kernel

private theorem key301990432 : checkKey 301990432 = true :=
  checkSlices key301990432_slice0 key301990432_slice1 key301990432_slice2 key301990432_slice3 key301990432_sum key301990432_sign

private def poly251 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x62000000000000018110000000000000610100000000000241001000000000018100010000000001e100001000000001c1000001000000006020000000000000c0110000000000024010100000000001e010010000000001801000100000000260100001000000012001100000000000c0010100000000006001001000000000e00100010000000240001100000000024000101000000003000010010000000060000200000000018000011000000001a00001010000000060000020000000022000001100000000e00000020)

private theorem key301990433_slice0 : cauchyMapAt8 301990433 c4Blocks d2c3Map = poly251 := (CompiledRows.c4Check 301990433).trans (by decide +kernel)

private def poly252 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1110000100000000110100100000000011010000100000001100100100000000050010001000000005000010100000000500000110)

private theorem key301990433_slice1 : cauchyMapAt8 301990433 P5Blocks negD2c2Map = poly252 := (CompiledRows.P5Check 301990433).trans (by decide +kernel)

private theorem key301990433_slice2 : cauchyMapAt8 301990433 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990433).trans (by decide +kernel)

private theorem key301990433_slice3 : cauchyMapAt8 301990433 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990433).trans (by decide +kernel)

private def poly253 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x62000000000000018110000000000000610100000000000241001000000000018100010000000000c100001000000001c1000001000000006020000000000000c0110000000000024010100000000000c010010000000001801000100000000140100001000000012001100000000000c001010000000000b00100100000000080010001000000024000110000000002400010100000000300001001000000006000020000000001800001100000000140000101000000006000002000000001c000001100000000e00000020)

private theorem key301990433_sum : mergeRows8 32 [poly251, poly252, poly3, poly3] = poly253 := by decide +kernel

private theorem key301990433_sign : coefficientCheck8 poly253 = true := by decide +kernel

private theorem key301990433 : checkKey 301990433 = true :=
  checkSlices key301990433_slice0 key301990433_slice1 key301990433_slice2 key301990433_slice3 key301990433_sum key301990433_sign

private def poly254 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x181001000200000018100003000000004810000201000000241000010200000006011200000000001e0111010000000012011100010000000c01100200000000120110010100000018010201000000003001010200000000300101010100000008010003000000001801000201000000020013000000000012001201000000000c001200010000001a0011020000000030001101010000000c00110002000000060010030000000012001002010000000c0010010200000008000301000000002400020200000000240002010100000018000103000000004800010201000000180001010200000002000004000000000c000003010000000c00000202) ++ wordPoly (nat_lit 32) (nat_lit 0x2310000000000000221100000000000182101000000000020210001000000000c21000001000000012011000000000001201001000000001220020000000000342001010000000024200100010000001a200002000000002a200001010000000c20000002000000101111000000000014111001000000000c11100001000000121102000000000060110101000000002411010001000000301100020000000036110001010000000810120000000000181011010000000018101100010000000e101002000000001e101001010000000c1010000200000008100300000000004810020100000000241002000100000064100102000000009010010101))

private theorem key301990656_slice0 : cauchyMapAt8 301990656 c4Blocks d2c3Map = poly254 := (CompiledRows.c4Check 301990656).trans (by decide +kernel)

private def poly255 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x7210001000000000b2001010000000005200002000000000520000101000000071110010000000017110101000000000b110002000000001111000101000000031011010000000005101002000000000510100101000000171002010000000023100102000000002f10010101000000071000030000000017100002010000000b100001020000000b011101000000000b011002000000001101100101000000070012010000000011001102000000001700110101000000070010030000000017001002010000000b00100102)

private theorem key301990656_slice1 : cauchyMapAt8 301990656 P5Blocks negD2c2Map = poly255 := (CompiledRows.P5Check 301990656).trans (by decide +kernel)

private def poly256 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x72101000000000007210001000000000b200200000000001f2001010000000017200100010000000f2000020000000017200001010000000711110000000000071110010000000017110101000000000b110002000000000710120000000000171011010000000017101100010000000b101002000000001710100101000000171002010000000027100102000000002f10010101000000071000030000000017100002010000000b011101000000000f0101020000000007001201000000000b0011020000000017001101010000000b0002020000000007000103000000001700010201)

private theorem key301990656_slice2 : cauchyMapAt8 301990656 l5Blocks negL5Map = poly256 := (CompiledRows.l5Check 301990656).trans (by decide +kernel)

private theorem key301990656_slice3 : cauchyMapAt8 301990656 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990656).trans (by decide +kernel)

private def poly257 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1810020100000000241002000100000018100102000000003010010101000000181001000200000008100003000000001810000201000000181000010200000006011200000000000601110100000000120111000100000018010201000000002001010200000000300101010100000008010003000000001801000201000000020013000000000002001201000000000c0012000100000003001102000000000c001100020000000100100300000000050010020100000008000301000000001800020200000000240002010100000010000103000000003000010201000000180001010200000002000004000000000c000003010000000c00000202) ++ wordPoly (nat_lit 25) (nat_lit 0x2310000000000000221100000000000102101000000000010210001000000000c2100000100000001201100000000000120100100000000062002000000000008200101000000000c2001000100000004200002000000000c200001010000000c20000002000000081111000000000004111001000000000c1110000100000012110200000000003011010100000000241101000100000018110002000000002411000101000000031011010000000003101002000000000c101000020000000810030000))

private theorem key301990656_sum : mergeRows8 32 [poly254, poly255, poly256, poly3] = poly257 := by decide +kernel

private theorem key301990656_sign : coefficientCheck8 poly257 = true := by decide +kernel

private theorem key301990656 : checkKey 301990656 = true :=
  checkSlices key301990656_slice0 key301990656_slice1 key301990656_slice2 key301990656_slice3 key301990656_sum key301990656_sign

private def poly258 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x90100101000000001810010010000000301001000100000048100002000000001c1000011000000048100001010000000c1000001100000012011100000000001201100100000000060110001000000030010101000000001001010010000000180100020000000018010001100000000c0012000000000030001101000000000800110010000000180011000100000012001002000000000a001001100000001800100101000000060010001100000024000201000000000c000200100000004800010200000000300001011000000030000101010000000c000100110000000c00000300000000180000021000000018000002010000001200000111) ++ wordPoly (nat_lit 12) (nat_lit 0xc2100000000000024200100000000002a2000010000000018200000010000000c11100000000000241101000000000036110001000000000c1100001000000018101100000000001e1010010000000018101000010000002410020000))

private theorem key301990657_slice0 : cauchyMapAt8 301990657 c4Blocks d2c3Map = poly258 := (CompiledRows.c4Check 301990657).trans (by decide +kernel)

private def poly259 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x5200001000000001111000100000000051010010000000001101000100000002f100101000000001710000200000000031000011000000017100001010000001101100100000000050110001000000007010001100000001700110100000000070011001000000017001002000000000900100110000000170010010100000005001000110000000f0001011000000007000002100000000500000111)

private theorem key301990657_slice1 : cauchyMapAt8 301990657 P5Blocks negD2c2Map = poly259 := (CompiledRows.P5Check 301990657).trans (by decide +kernel)

private def poly260 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x17200100000000001720000100000000171011000000000017101001000000002f100101000000000f1001001000000017100002000000000f1000011000000017001101000000000700110010000000070010011000000017000102000000000f000101100000000700000210)

private theorem key301990657_slice2 : cauchyMapAt8 301990657 l5Blocks negL5Map = poly260 := (CompiledRows.l5Check 301990657).trans (by decide +kernel)

private theorem key301990657_slice3 : cauchyMapAt8 301990657 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990657).trans (by decide +kernel)

private def poly261 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24110001000000000c110000100000000110100010000000181010000100000024100200000000003010010100000000081001001000000030100100010000001810000200000000081000011000000030100001010000000c10000011000000120111000000000030010101000000001001010010000000180100020000000010010001100000000c00120000000000070011001000000018001100010000000500100200000000070010011000000024000201000000000c000200100000003000010200000000100001011000000030000101010000000c000100110000000c00000300000000080000021000000018000002010000000c00000111) ++ wordPoly (nat_lit 6) (nat_lit 0xc210000000000000c200100000000000c2000010000000018200000010000000c111000000000002411010000))

private theorem key301990657_sum : mergeRows8 32 [poly258, poly259, poly260, poly3] = poly261 := by decide +kernel

private theorem key301990657_sign : coefficientCheck8 poly261 = true := by decide +kernel

private theorem key301990657 : checkKey 301990657 = true :=
  checkSlices key301990657_slice0 key301990657_slice1 key301990657_slice2 key301990657_slice3 key301990657_sum key301990657_sign

private def poly262 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xc200000000000000c10100000000000181001000000000024100001000000000c100000100000000c001100000000000c00100100000000060010001000000018000101000000000c000100100000000c0000020000000012000001100000000200000020)

private theorem key301990658_slice0 : cauchyMapAt8 301990658 c4Blocks d2c3Map = poly262 := (CompiledRows.c4Check 301990658).trans (by decide +kernel)

private def poly263 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb100001000000000b0010010000000005001000100000000500000110)

private theorem key301990658_slice1 : cauchyMapAt8 301990658 P5Blocks negD2c2Map = poly263 := (CompiledRows.P5Check 301990658).trans (by decide +kernel)

private theorem key301990658_slice2 : cauchyMapAt8 301990658 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990658).trans (by decide +kernel)

private theorem key301990658_slice3 : cauchyMapAt8 301990658 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990658).trans (by decide +kernel)

private def poly264 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc200000000000000c10100000000000181001000000000018100001000000000c100000100000000c0011000000000018000101000000000c000100100000000c000002000000000c000001100000000200000020)

private theorem key301990658_sum : mergeRows8 32 [poly262, poly263, poly3, poly3] = poly264 := by decide +kernel

private theorem key301990658_sign : coefficientCheck8 poly264 = true := by decide +kernel

private theorem key301990658 : checkKey 301990658 = true :=
  checkSlices key301990658_slice0 key301990658_slice1 key301990658_slice2 key301990658_slice3 key301990658_sum key301990658_sign

private def poly265 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xa010011000000000601001001000000060100020000000006010001100000000c0100010100000004010000110000000600120000000000080011100000000016001101000000000400110010000000120011000100000006001011000000000600101001000000060010020000000004001001100000000c00100101000000040010001100000006000210000000001200020100000000060002001000000018000111000000000c00011001000000180001020000000010000101100000002400010101000000080001001100000006000012000000000c00001101000000020000030000000004000002100000000c000002010000000800000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x41110000000000018110100000000000a11001000000000161100010000000006110000100000000c1100000100000010101100000000000410101000000000101010010000000002101000100000000c101000010000001210020000000000181001100000000048100101000000001010010010000000241001000100000016100011000000000c100010010000001a100002000000000e100001100000002a1000010100000008100000110000000801110000000000040110100000000006011001000000000201100010000000060110000100000006010200000000000801011000000000180101010000000004010100100000000c01010001) ++ wordPoly (nat_lit 8) (nat_lit 0x23000000000000006210000000000000220100000000000182001000000000006200010000000001a2000010000000004200000100000000c20000001)))

private theorem key301990672_slice0 : cauchyMapAt8 301990672 c4Blocks d2c3Map = poly265 := (CompiledRows.c4Check 301990672).trans (by decide +kernel)

private def poly266 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x7200001000000000311001000000000031100010000000003110000100000000710100100000000171001010000000003100011000000000710000200000000111000010100000003011001000000000701011000000000070101001000000003010011000000000501001001000000030100011000000003010000110000000b00110100000000030010110000000007001002000000001100100101)

private theorem key301990672_slice1 : cauchyMapAt8 301990672 P5Blocks negD2c2Map = poly266 := (CompiledRows.P5Check 301990672).trans (by decide +kernel)

private def poly267 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x720010000000000072000010000000007110100000000000311001000000000031100010000000003110000100000000710110000000000071010010000000007100110000000000f100101000000000710010010000000031000110000000007100002000000000310000110000000030111000000000003011010000000000301100010000000070101010000000003010011000000000301000110000000030011100000000007001101000000000300110010000000070001110000000007000102000000000700010110)

private theorem key301990672_slice2 : cauchyMapAt8 301990672 l5Blocks negL5Map = poly267 := (CompiledRows.l5Check 301990672).trans (by decide +kernel)

private theorem key301990672_slice3 : cauchyMapAt8 301990672 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990672).trans (by decide +kernel)

private def poly268 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x100101010000000003010100100000000c010100010000000201001100000000060100020000000001010001100000000c01000101000000060012000000000004001110000000000200110100000000120011000100000002001011000000000600101001000000010010020000000004001001100000000500100101000000040010001100000006000210000000001200020100000000060002001000000010000111000000000c00011001000000100001020000000008000101100000002400010101000000080001001100000006000012000000000c00001101000000020000030000000004000002100000000c000002010000000800000111) ++ (wordPoly (nat_lit 32) (nat_lit 0x220100000000000102001000000000006200010000000000a2000010000000004200000100000000c200000010000000411100000000000101101000000000002110010000000000e1100010000000001110000100000000c110000010000000810110000000000041010100000000002101000100000000c10100001000000121002000000000010100110000000002010010100000000081001001000000024100100010000000e100011000000000c100010010000000a100002000000000a100001100000001810000101000000081000001100000004011100000000000201100100000000010110001000000006011000010000000601020000) ++ wordPoly (nat_lit 2) (nat_lit 0x2300000000000000621000000)))

private theorem key301990672_sum : mergeRows8 32 [poly265, poly266, poly267, poly3] = poly268 := by decide +kernel

private theorem key301990672_sign : coefficientCheck8 poly268 = true := by decide +kernel

private theorem key301990672 : checkKey 301990672 = true :=
  checkSlices key301990672_slice0 key301990672_slice1 key301990672_slice2 key301990672_slice3 key301990672_sum key301990672_sign

private def poly269 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xc200000000000000c110000000000000c1010000000000024100100000000000c100010000000002a10000100000000141000001000000006011000000000000c0101000000000006010010000000000c010001000000000a01000010000000120011000000000006001010000000000c001001000000000a001000100000000c00011000000000240001010000000018000100100000000c0000110000000006000010100000000c000002000000001a000001100000000400000020)

private theorem key301990673_slice0 : cauchyMapAt8 301990673 c4Blocks d2c3Map = poly269 := (CompiledRows.c4Check 301990673).trans (by decide +kernel)

private def poly270 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1110000100000000050100100000000005010000100000001100100100000000050010001000000001000010100000000500000110)

private theorem key301990673_slice1 : cauchyMapAt8 301990673 P5Blocks negD2c2Map = poly270 := (CompiledRows.P5Check 301990673).trans (by decide +kernel)

private theorem key301990673_slice2 : cauchyMapAt8 301990673 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990673).trans (by decide +kernel)

private theorem key301990673_slice3 : cauchyMapAt8 301990673 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990673).trans (by decide +kernel)

private def poly271 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0xc200000000000000c110000000000000c1010000000000024100100000000000c100010000000001810000100000000141000001000000006011000000000000c010100000000000c01000100000000040100001000000012001100000000000600101000000000050010010000000004001000100000000c00011000000000240001010000000018000100100000000c0000110000000004000010100000000c0000020000000014000001100000000400000020)

private theorem key301990673_sum : mergeRows8 32 [poly269, poly270, poly3, poly3] = poly271 := by decide +kernel

private theorem key301990673_sign : coefficientCheck8 poly271 = true := by decide +kernel

private theorem key301990673 : checkKey 301990673 = true :=
  checkSlices key301990673_slice0 key301990673_slice1 key301990673_slice2 key301990673_slice3 key301990673_sum key301990673_sign

private def poly272 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x23000000000000002201000000000000c200100000000001020000100000000062000000100000008101100000000000a101001000000000610100001000000061002000000000020100101000000000c100100010000001010000200000000121000010100000002001200000000000a0011010000000006001100010000000400100200000000060010010100000006000201000000000c000102000000000c0001010100000002000003000000000600000201)

private theorem key301990912_slice0 : cauchyMapAt8 301990912 c4Blocks d2c3Map = poly272 := (CompiledRows.c4Check 301990912).trans (by decide +kernel)

private def poly273 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3200001000000000310100100000000071001010000000003100002000000000510000101000000030011010000000003001002000000000500100101)

private theorem key301990912_slice1 : cauchyMapAt8 301990912 P5Blocks negD2c2Map = poly273 := (CompiledRows.P5Check 301990912).trans (by decide +kernel)

private def poly274 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3200100000000000320000100000000031011000000000003101001000000000710010100000000031000020000000003001101000000000300010200)

private theorem key301990912_slice2 : cauchyMapAt8 301990912 l5Blocks negL5Map = poly274 := (CompiledRows.l5Check 301990912).trans (by decide +kernel)

private theorem key301990912_slice3 : cauchyMapAt8 301990912 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990912).trans (by decide +kernel)

private def poly275 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x2300000000000000220100000000000082001000000000008200001000000000620000001000000041011000000000002101001000000000610100001000000061002000000000010100101000000000c1001000100000008100002000000000c10000101000000020012000000000002001101000000000600110001000000060002010000000008000102000000000c0001010100000002000003000000000600000201)

private theorem key301990912_sum : mergeRows8 32 [poly272, poly273, poly274, poly3] = poly275 := by decide +kernel

private theorem key301990912_sign : coefficientCheck8 poly275 = true := by decide +kernel

private theorem key301990912 : checkKey 301990912 = true :=
  checkSlices key301990912_slice0 key301990912_slice1 key301990912_slice2 key301990912_slice3 key301990912_sum key301990912_sign

private def poly276 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x62000000000000006101000000000000c10010000000000121000010000000004100000100000000600110000000000060010010000000002001000100000000c00010100000000040001001000000006000002000000000600000110)

private theorem key301990913_slice0 : cauchyMapAt8 301990913 c4Blocks d2c3Map = poly276 := (CompiledRows.c4Check 301990913).trans (by decide +kernel)

private def poly277 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x510000100000000050010010000000001001000100000000100000110)

private theorem key301990913_slice1 : cauchyMapAt8 301990913 P5Blocks negD2c2Map = poly277 := (CompiledRows.P5Check 301990913).trans (by decide +kernel)

private theorem key301990913_slice2 : cauchyMapAt8 301990913 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301990913).trans (by decide +kernel)

private theorem key301990913_slice3 : cauchyMapAt8 301990913 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301990913).trans (by decide +kernel)

private def poly278 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x62000000000000006101000000000000c100100000000000c10000100000000041000001000000006001100000000000c00010100000000040001001000000006000002000000000400000110)

private theorem key301990913_sum : mergeRows8 32 [poly276, poly277, poly3, poly3] = poly278 := by decide +kernel

private theorem key301990913_sign : coefficientCheck8 poly278 = true := by decide +kernel

private theorem key301990913 : checkKey 301990913 = true :=
  checkSlices key301990913_slice0 key301990913_slice1 key301990913_slice2 key301990913_slice3 key301990913_sum key301990913_sign

private def poly279 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x72021002010000003c02100102000000480202020000000048020201010000004802010300000000d80201020100000048020101020000000c0200040000000048020003010000004802000202000000300112020000000036011201010000003001110300000000900111020100000048011101020000000a011004000000003c011003010000003c01100202000000180102030000000048010202010000000c01010400000000480101030100000048010102020000000c0100040100000018010003020000000600120300000000120012020100000004001104000000001800110301000000180011020200000006001004010000000c00100302) ++ wordPoly (nat_lit 24) (nat_lit 0x4041100000000000a0410010000000006041000010000000c040101000000000c040002000000000c0400010100000006031200000000003003110100000000180311000100000026031002000000003c031001010000000c03100002000000180302010000000048030102000000004803010101000000180300030000000048030002010000001803000102000000300212010000000012021200010000006402110200000000900211010100000018021100020000002602100300))

private theorem key301993984_slice0 : cauchyMapAt8 301993984 c4Blocks d2c3Map = poly279 := (CompiledRows.c4Check 301993984).trans (by decide +kernel)

private def poly280 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x3041001000000000f03110100000000110310020000000017031001010000000b0212010000000023021102000000002f021101010000001102100300000000350210020100000017021001020000000b0112020000000011011201010000000f011103000000002f011102010000001701110102000000030110040000000017011003010000001701100202)

private theorem key301993984_slice1 : cauchyMapAt8 301993984 P5Blocks negD2c2Map = poly280 := (CompiledRows.P5Check 301993984).trans (by decide +kernel)

private def poly281 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x30410010000000003040002000000000f031101000000000f0310020000000017031001010000001703010200000000070300030000000017030002010000000b0212010000000027021102000000002f021101010000000f021003000000002f0210020100000017021001020000001702020200000000170201030000000047020102010000000302000400000000170200030100000017020002020000000b011202000000000f011103000000002f01110201000000030110040000000017011003010000001701100202)

private theorem key301993984_slice2 : cauchyMapAt8 301993984 l5Blocks negL5Map = poly281 := (CompiledRows.l5Check 301993984).trans (by decide +kernel)

private theorem key301993984_slice3 : cauchyMapAt8 301993984 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301993984).trans (by decide +kernel)

private def poly282 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc021002010000000c02100102000000300202020000000048020201010000003002010300000000900201020100000048020101020000000802000400000000300200030100000030020002020000001801120200000000240112010100000010011103000000003001110201000000300111010200000002011004000000000c011003010000000c01100202000000180102030000000048010202010000000c01010400000000480101030100000048010102020000000c0100040100000018010003020000000600120300000000120012020100000004001104000000001800110301000000180011020200000006001004010000000c00100302) ++ wordPoly (nat_lit 24) (nat_lit 0x404110000000000020410010000000006041000010000000c0401010000000008040002000000000c0400010100000006031200000000001003110100000000180311000100000004031002000000000c031001010000000c03100002000000180302010000000030030102000000004803010101000000100300030000000030030002010000001803000102000000180212010000000012021200010000001802110200000000300211010100000018021100020000000402100300))

private theorem key301993984_sum : mergeRows8 32 [poly279, poly280, poly281, poly3] = poly282 := by decide +kernel

private theorem key301993984_sign : coefficientCheck8 poly282 = true := by decide +kernel

private theorem key301993984 : checkKey 301993984 = true :=
  checkSlices key301993984_slice0 key301993984_slice1 key301993984_slice2 key301993984_slice3 key301993984_sum key301993984_sign

private def poly283 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5001110110000000900111010100000024011100110000003c011003000000003a0110021000000078011002010000004e01100111000000480102020000000048010201100000004801010300000000900101021000000090010102010000006c010101110000000c0100040000000030010003100000003001000301000000600100021100000012001202000000001200120110000000180011030000000020001102100000003000110201000000240011011100000006001004000000000c0010031000000018001003010000001e0010021100000018000202100000001800010310000000240001021100000004000004100000000c00000311) ++ (wordPoly (nat_lit 32) (nat_lit 0x40400001000000018031100000000003c031001000000000c031000100000001803100001000000480301010000000018030100100000004803000200000000300300011000000030030001010000000c03000011000000120212000000000090021101000000002002110010000000300211000100000072021002000000003a0210011000000078021001010000001e0210001100000048020201000000001802020010000000d8020102000000009002010110000000900201010100000024020100110000004802000300000000640200021000000090020002010000006002000111000000360112010000000012011200100000009001110200) ++ wordPoly (nat_lit 2) (nat_lit 0x6041000000000000c04000100)))

private theorem key301993985_slice0 : cauchyMapAt8 301993985 c4Blocks d2c3Map = poly283 := (CompiledRows.c4Check 301993985).trans (by decide +kernel)

private def poly284 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x170310010000000007031000100000000f030001100000002f021101000000000f02110010000000350210020000000021021001100000002f021001010000000b021000110000002f0201011000000023020002100000001702000111000000110112010000000005011200100000002f0111020000000027011101100000002f011101010000000b01110011000000170110030000000021011002100000002f01100201000000230110011100000017010201100000002f0101021000000023010101110000000f01000310000000170100021100000005001201100000000f001102100000000b0011011100000007001003100000000b00100211)

private theorem key301993985_slice1 : cauchyMapAt8 301993985 P5Blocks negD2c2Map = poly284 := (CompiledRows.P5Check 301993985).trans (by decide +kernel)

private def poly285 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x1703100100000000070310001000000017030002000000000f030001100000002f021101000000000f021100100000002f021002000000001f021001100000002f021001010000000b0210001100000047020102000000002f02010110000000170200030000000027020002100000002f0200020100000017020001110000002f011102000000002f0111011000000017011003000000001f011002100000002f0110020100000023011001110000002f010102100000000f0100031000000017010002110000000f0011021000000007001003100000000b00100211)

private theorem key301993985_slice2 : cauchyMapAt8 301993985 l5Blocks negL5Map = poly285 := (CompiledRows.l5Check 301993985).trans (by decide +kernel)

private def poly286 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x8011101100000000601100111)

private theorem key301993985_slice3 : cauchyMapAt8 301993985 P6m6N6Blocks W0Map = poly286 := (CompiledRows.P6m6N6Check 301993985).trans (by decide +kernel)

private def poly287 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc011200100000003001110200000000600111010100000018011100110000000c01100300000000070110021000000018011002010000000c011001110000004801020200000000300102011000000048010103000000003001010210000000900101020100000048010101110000000c0100040000000010010003100000003001000301000000300100021100000012001202000000000c00120110000000180011030000000030001102010000001800110111000000060010040000000003001003100000001800100301000000060010021100000018000202100000001800010310000000240001021100000004000004100000000c00000311) ++ wordPoly (nat_lit 31) (nat_lit 0x6041000000000000c04000100000000040400001000000018031100000000000c0310010000000003031000100000001803100001000000480301010000000018030100100000003003000200000000100300011000000030030001010000000c030000110000001202120000000000300211010000000030021100010000000c0210020000000007021001100000001802100101000000060210001100000048020201000000001802020010000000900201020000000030020101100000009002010101000000240201001100000030020003000000001802000210000000600200020100000030020001110000002401120100))

private theorem key301993985_sum : mergeRows8 32 [poly283, poly284, poly285, poly286] = poly287 := by decide +kernel

private theorem key301993985_sign : coefficientCheck8 poly287 = true := by decide +kernel

private theorem key301993985 : checkKey 301993985 = true :=
  checkSlices key301993985_slice0 key301993985_slice1 key301993985_slice2 key301993985_slice3 key301993985_sum key301993985_sign

private def poly288 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0xc0310000000000018030001000000000c0300001000000018021100000000003c021001000000001e0210001000000048020101000000002402010010000000480200020000000060020001100000000c02000020000000480111010000000024011100100000003c011002000000004e011001100000000a0110002000000048010102000000006c010101100000000c010100200000001801000300000000600100021000000020010001200000001800110200000000240011011000000004001100200000000c001003000000001e001002100000000a0010012000000024000102100000000c000101200000000c000003100000000c00000220)

private theorem key301993986_slice0 : cauchyMapAt8 301993986 c4Blocks d2c3Map = poly288 := (CompiledRows.c4Check 301993986).trans (by decide +kernel)

private def poly289 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x17021001000000000b02100010000000170200011000000017011101000000000b011100100000001701100200000000230110011000000003011000200000002301010110000000170100021000000007010001200000000b001101100000000b001002100000000300100120)

private theorem key301993986_slice1 : cauchyMapAt8 301993986 P5Blocks negD2c2Map = poly289 := (CompiledRows.P5Check 301993986).trans (by decide +kernel)

private def poly290 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x17021001000000000b02100010000000170200020000000017020001100000000302000020000000170110020000000023011001100000000301100020000000170100021000000007010001200000000b0010021000000003001001200000000300000220)

private theorem key301993986_slice2 : cauchyMapAt8 301993986 l5Blocks negL5Map = poly290 := (CompiledRows.l5Check 301993986).trans (by decide +kernel)

private theorem key301993986_slice3 : cauchyMapAt8 301993986 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301993986).trans (by decide +kernel)

private def poly291 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0xc0310000000000018030001000000000c0300001000000018021100000000000c02100100000000060210001000000048020101000000002402010010000000300200020000000030020001100000000802000020000000300111010000000018011100100000000c0110020000000006011001100000000201100020000000480101020000000048010101100000000c010100200000001801000300000000300100021000000010010001200000001800110200000000180011011000000004001100200000000c001003000000000600100210000000020010012000000024000102100000000c000101200000000c000003100000000800000220)

private theorem key301993986_sum : mergeRows8 32 [poly288, poly289, poly290, poly3] = poly291 := by decide +kernel

private theorem key301993986_sign : coefficientCheck8 poly291 = true := by decide +kernel

private theorem key301993986 : checkKey 301993986 = true :=
  checkSlices key301993986_slice0 key301993986_slice1 key301993986_slice2 key301993986_slice3 key301993986_sum key301993986_sign

private def poly292 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc0012001100000018001112000000003c001111010000001800111002000000100011030000000010001102100000004800110201000000200011011100000030001101020000000c0011001200000008001013000000001e001012010000001800101102000000040010031000000018001003010000000c0010021100000024001002020000000c0010011200000018000212000000004800021101000000180002021000000030000201110000000c00011300000000480001120100000048000111020000000c00010310000000300001021100000024000101120000000c00001301000000180000120200000008000003110000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0xb40110020100000024011001110000007801100102000000120110001200000078010211000000004801021001000000480102020000000048010201100000009001020101000000300102001100000090010112000000016801011101000000480101100200000030010103000000006001010210000000d801010201000000c0010101110000009001010102000000240101001200000020010013000000009001001201000000780100110200000014010003100000003001000301000000480100021100000048010002020000003c0100011200000018001211000000001200121001000000120012020000000012001201100000002400120101) ++ (wordPoly (nat_lit 32) (nat_lit 0xe4020111000000009002011001000000d8020102000000007802010110000001b002010101000000480201001100000048020100020000006402001200000000e402001101000000300200100200000030020003000000003402000210000000d8020002010000006802000111000000900200010200000018020000120000001e011210000000006001120100000000120112001000000036011200010000005c011111000000005401111001000000900111020000000038011101100000012001110101000000280111001100000048011100020000002e011012000000006001101101000000240110100200000028011003000000001201100210) ++ (wordPoly (nat_lit 32) (nat_lit 0x14031010000000004c031001000000000a031000100000003c03100001000000180302000000000030030110000000009003010100000000180301001000000048030100010000004c0300110000000030030010010000004803000200000000280300011000000090030001010000001803000011000000180300000200000030021200000000003402111000000000c8021101000000001c0211001000000090021100010000003c021011000000003c0210100100000072021002000000001a02100110000000e40210010100000018021000110000003c021000020000003002021000000000900202010000000018020200100000004802020001) ++ wordPoly (nat_lit 7) (nat_lit 0xa041000000000000c040100000000000804001000000000180400010000000004040000100000000c040000010000003003110000)))))

private theorem key301994000_slice0 : cauchyMapAt8 301994000 c4Blocks d2c3Map = poly292 := (CompiledRows.c4Check 301994000).trans (by decide +kernel)

private def poly293 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7011012000000000b011011010000000f011003000000001101100210000000470110020100000023011001110000002f011001020000000b011000120000002f0102110000000047010210010000002f010201100000002f010200110000002f010112000000008f0101110100000047010110020000002f010102100000005f01010111000000230101001200000007010013000000002f010012010000002f0100110200000007010003100000001f0100021100000017010001120000000b001201100000000b001200110000000f001102100000001f001101110000000b0011001200000003001003100000000f001002110000000b00100112) ++ (wordPoly (nat_lit 32) (nat_lit 0x1b021100100000002f0211000100000007021011000000000502101001000000350210020000000013021001100000006b02100101000000130210001100000017021000020000002f020210000000002f020200100000006b020111000000008f020110010000006b020101100000005f0201001100000023020012000000006b020011010000002f020010020000002302000210000000470200011100000017020000120000000b011210000000001701120100000000170112001000000011011200010000000f011111000000000b011110010000002f011102000000002f011101100000005f0111010100000027011100110000001701110002) ++ wordPoly (nat_lit 17) (nat_lit 0x304100000000000070400100000000007040000100000000f0311000000000001031010000000002303100100000000050310001000000017031000010000002f030110000000002f0301001000000023030011000000002f0300100100000023030001100000001f030000110000000b021200000000000b021110000000004702110100)))

private theorem key301994000_slice1 : cauchyMapAt8 301994000 P5Blocks negD2c2Map = poly293 := (CompiledRows.P5Check 301994000).trans (by decide +kernel)

private def poly294 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x470110110100000017011010020000000f011003000000000f0110021000000047011002010000001f011001110000002f011001020000000b011000120000002f010211000000002f010201100000002f010112000000008f010111010000002f010102100000005f0101011100000007010013000000002f010012010000002f0100110200000007010003100000001f0100021100000017010001120000000b001211000000000b001201100000000f001112000000002f001111010000000f001102100000001f0011011100000003001013000000001700101201000000170010110200000003001003100000000f001002110000000b00100112) ++ (wordPoly (nat_lit 32) (nat_lit 0x4f021101000000000f021100100000002f021100010000002b021011000000002f021010010000002f0210020000000017021001100000005f02100101000000170210001100000017021000020000002f020201000000005f0201110000000047020102000000002f020101100000008f0201010100000027020012000000005f020011010000000f02000300000000170200021000000047020002010000002f020001110000002f020001020000000b0112100000000017011201000000000b0112001000000037011111000000002f011110010000002f011102000000001f011101100000005f011101010000001f011100110000001b01101200) ++ wordPoly (nat_lit 14) (nat_lit 0x30410000000000007040001000000000f031100000000000f031010000000001f03100100000000070310001000000017031000010000002f030101000000001f0300110000000017030002000000000f030001100000002f030001010000000b021200000000001f02111000)))

private theorem key301994000_slice2 : cauchyMapAt8 301994000 l5Blocks negL5Map = poly294 := (CompiledRows.l5Check 301994000).trans (by decide +kernel)

private def poly295 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x6011200100000000601100012)

private theorem key301994000_slice3 : cauchyMapAt8 301994000 P6m6N6Blocks W0Map = poly295 := (CompiledRows.P6m6N6Check 301994000).trans (by decide +kernel)

private def poly296 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x12001202000000000500120110000000240012010100000008001112000000000c00111101000000180011100200000010001103000000000f0011021000000048001102010000001f0011011100000030001101020000000400101300000000060010120100000003001003100000001800100301000000130010021100000024001002020000000b0010011200000018000212000000004800021101000000180002021000000030000201110000000c00011300000000480001120100000048000111020000000c00010310000000300001021100000024000101120000000c00001301000000180000120200000008000003110000000c00000212) ++ (wordPoly (nat_lit 32) (nat_lit 0x3001110200000000170111011000000060011101010000001f0111001100000030011100020000000a011012000000000c011011010000000c0110100200000008011003000000000f0110021000000024011002010000001f0110011100000018011001020000001801021100000000480102020000000017010201100000009001020101000000300101120000000048010111010000003001010300000000d801010201000000900101010200000010010013000000003001001201000000180100110200000004010003100000003001000301000000080100021100000048010002020000000c010001120000000c001211000000001200121001) ++ (wordPoly (nat_lit 32) (nat_lit 0x30021101000000000f021100100000003002110001000000080210110000000006021010010000000c021002000000001102100110000000180210010100000013021000110000000c02100002000000600202010000000017020200100000004802020001000000180201110000000090020102000000002302010110000001200201010100000017020100110000004802010002000000180200120000000018020011010000002002000300000000070200021000000090020002010000000f020001110000006002000102000000060112100000000030011201000000000b01120010000000240112000100000014011111000000001801111001) ++ wordPoly (nat_lit 22) (nat_lit 0x2041000000000000c04010000000000100400010000000003040000100000000c0400000100000010031100000000000203101000000000080310010000000003031000100000000c031000010000001803020000000000600301010000000017030100100000004803010001000000080300110000000030030002000000000b0300011000000060030001010000000703000011000000180300000200000018021200000000000802111000))))

private theorem key301994000_sum : mergeRows8 32 [poly292, poly293, poly294, poly295] = poly296 := by decide +kernel

private theorem key301994000_sign : coefficientCheck8 poly296 = true := by decide +kernel

private theorem key301994000 : checkKey 301994000 = true :=
  checkSlices key301994000_slice0 key301994000_slice1 key301994000_slice2 key301994000_slice3 key301994000_sum key301994000_sign

private def poly297 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600011010100000004001100200000003c001100110000001e00101200000000100010111000000030001011010000001200101011000000180010030000000030001002100000004800100201000000540010011100000008001000210000004800021100000000180002101000000060000201100000001800020020000000480001120000000048000111100000009000011101000000240001101100000078000102100000003000010120000000900001011100000018000100210000000c00001300000000200000121000000030000012010000003c00001111000000180000031000000010000002200000003c000002110000002000000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x9801100110000000f0011001010000007201100011000000480102100000000090010201000000007801020010000001680101110000000060010110100000009001011001000000d801010200000001e00101011000000120010101010000003c01010020000000b40101001100000090010012000000007401001110000000f00100110100000048010010110000003001000300000000d8010002100000009001000201000000300100012000000138010001110000002801000021000000120012100000000024001201000000001e001200100000003c001111000000000c00111010000000300011100100000048001102000000006000110110) ++ (wordPoly (nat_lit 32) (nat_lit 0x4803010000000000300300100000000090030001000000004803000010000000300300000100000090021100000000003c02101000000000e4021001000000005202100010000000780210000100000048020200000000009002011000000001b002010100000000d8020100100000009002010001000000e4020011000000003c020010100000006002001001000000d802000200000001300200011000000120020001010000001c02000020000000900200001100000036011200000000005401111000000001200111010000000078011100100000009001110001000000600110110000000014011010100000004801101001000000b401100200) ++ wordPoly (nat_lit 2) (nat_lit 0xc040000000000003c03100000))))

private theorem key301994001_slice0 : cauchyMapAt8 301994001 c4Blocks d2c3Map = poly297 := (CompiledRows.c4Check 301994001).trans (by decide +kernel)

private def poly298 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3b01100011000000470102100000000047010200100000008f0101110000000047010110100000008f01011001000000bf010101100000000b010100200000006b010100110000002f0100120000000043010011100000005f010011010000003b010010110000004f0100021000000007010001200000005f010001110000000f01000021000000110012001000000003001110100000003f00110110000000030011002000000023001100110000000300101110000000270010021000000003001001200000002f00100111000000070010002100000017000210100000002f0001111000000023000110110000000f000012100000001700001111) ++ wordPoly (nat_lit 27) (nat_lit 0x17031000000000002f030010000000002f030000100000002f0211000000000005021010000000006b0210010000000035021000100000002f021000010000008f020110000000008f020100100000006b020011000000002b020010100000005f020010010000008f020001100000000b02000020000000470200001100000011011200000000000b011110000000005f011101000000004f011100100000002f011100010000000b011011000000000701101010000000470110020000000067011001100000005f011001010000000501100020))

private theorem key301994001_slice1 : cauchyMapAt8 301994001 P5Blocks negD2c2Map = poly298 := (CompiledRows.P5Check 301994001).trans (by decide +kernel)

private def poly299 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f0110010100000003011000200000003b011000110000008f010111000000002f01011010000000bf010101100000002f010100200000002f010012000000003f010011100000005f0100110100000017010010110000004f010002100000002f010001200000005f010001110000000f010000210000002f001111000000000f001110100000003f001101100000000f00110020000000170010120000000007001011100000002f001011010000000b0010101100000027001002100000002f0010011100000007001000210000002f000111100000002f000101200000000f0000121000000017000011110000000f000002200000000f00000121) ++ wordPoly (nat_lit 25) (nat_lit 0x17031000000000002f030001000000000f030000100000002f021100000000002f021010000000005f0210010000000037021000100000002f021000010000008f020101000000002f020100100000005f020011000000001f0200101000000047020002000000007f020001100000005f02000101000000170200002000000017020000110000002f011110000000005f011101000000004f0111001000000047011011000000000f011010100000002f0110100100000047011002000000005f01100110))

private theorem key301994001_slice2 : cauchyMapAt8 301994001 l5Blocks negL5Map = poly299 := (CompiledRows.l5Check 301994001).trans (by decide +kernel)

private def poly300 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x801110010000000060110001100000008010110100000000c01001011)

private theorem key301994001_slice3 : cauchyMapAt8 301994001 P6m6N6Blocks W0Map = poly300 := (CompiledRows.P6m6N6Check 301994001).trans (by decide +kernel)

private def poly301 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001111000000000700111010000000300011100100000048001102000000001f0011011000000060001101010000000f00110020000000180011001100000006001012000000000400101110000000060010101100000018001003000000001f00100210000000480010020100000003001001200000000b0010011100000007001000210000004800021100000000600002011000000018000200200000004800011200000000170001111000000090000111010000007800010210000000900001011100000018000100210000000c0000130000000030000012010000000c0000111100000018000003100000003c000002110000001000000121) ++ (wordPoly (nat_lit 32) (nat_lit 0x2401120000000000180111100000000060011101000000001f0111001000000060011100010000000c011011000000000301101010000000180110100100000024011002000000002f01100110000000300110010100000009011000200000009001020100000000300102001000000048010111000000000f01011010000000d80101020000000060010101100000012001010101000000480101001100000030010012000000000f010011100000003001001101000000300100030000000038010002100000009001000201000000070100012000000078010001110000000801000021000000120012100000000024001201000000000c00120010) ++ wordPoly (nat_lit 22) (nat_lit 0xc040000000000000c0310000000000048030100000000006003000100000000080300001000000030030000010000003002110000000000060210100000000018021001000000001b021000100000001802100001000000480202000000000120020101000000001802010010000000900201000100000018020011000000000f0200101000000090020002000000002002000110000000c00200010100000007020000200000003002000011)))

private theorem key301994001_sum : mergeRows8 32 [poly297, poly298, poly299, poly300] = poly301 := by decide +kernel

private theorem key301994001_sign : coefficientCheck8 poly301 = true := by decide +kernel

private theorem key301994001 : checkKey 301994001 = true :=
  checkSlices key301994001_slice0 key301994001_slice1 key301994001_slice2 key301994001_slice3 key301994001_sum key301994001_sign

private def poly302 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x900200010000000078020000100000004801110000000000240110100000000078011001000000006001100010000000480101100000000090010101000000009001010010000000780100110000000048010010100000004801000200000000fc01000110000000480100002000000018001110000000003000110100000000300011001000000018001011000000001200101010000000240010020000000048001001100000001200100020000000480001110000000024000110100000006c00010110000000240001002000000018000012000000003c000011100000000800001020000000300000021000000038000001200000000400000030) ++ wordPoly (nat_lit 4) (nat_lit 0x18030000000000003c0210000000000048020100000000003002001000))

private theorem key301994002_slice0 : cauchyMapAt8 301994002 c4Blocks d2c3Map = poly302 := (CompiledRows.c4Check 301994002).trans (by decide +kernel)

private def poly303 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x17021000000000002f020010000000002f0200001000000017011100000000002f011001000000002f01100010000000470101100000000047010100100000002f010011000000003b0100101000000047010001100000001701000020000000170011001000000023001001100000000b00100020000000230001101000000017000011100000000700001020)

private theorem key301994002_slice1 : cauchyMapAt8 301994002 P5Blocks negD2c2Map = poly303 := (CompiledRows.P5Check 301994002).trans (by decide +kernel)

private def poly304 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x17021000000000002f02000100000000170200001000000017011010000000002f011001000000002f011000100000002f0100110000000017010010100000004701000110000000170100002000000017001011000000000b0010101000000023001001100000000b0010002000000017000011100000001700000120)

private theorem key301994002_slice2 : cauchyMapAt8 301994002 l5Blocks negL5Map = poly304 := (CompiledRows.l5Check 301994002).trans (by decide +kernel)

private theorem key301994002_slice3 : cauchyMapAt8 301994002 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994002).trans (by decide +kernel)

private def poly305 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x18030000000000000c0210000000000048020100000000006002000100000000300200001000000030011100000000000c0110100000000018011001000000009001010100000000480101001000000018010011000000000b0100101000000048010002000000006c01000110000000180100002000000018001110000000003000110100000000180011001000000006001010100000002400100200000000050010002000000048000111000000006c00010110000000240001002000000018000012000000000c00001110000000300000021000000020000001200000000400000030)

private theorem key301994002_sum : mergeRows8 32 [poly302, poly303, poly304, poly3] = poly305 := by decide +kernel

private theorem key301994002_sign : coefficientCheck8 poly305 = true := by decide +kernel

private theorem key301994002 : checkKey 301994002 = true :=
  checkSlices key301994002_slice0 key301994002_slice1 key301994002_slice2 key301994002_slice3 key301994002_sum key301994002_sign

private def poly306 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc00100012000000180002200000000030000211000000001800021010000000480002100100000030000201100000003000020011000000240001210000000048000120010000002400011200000000300001111000000090000111010000004800011011000000480001100200000024000102100000000c0001012000000060000101110000000c0001002100000024000100120000000c00002200000000240000210100000018000020020000001000001210000000240000120100000020000011110000003000001102000000180000101200000004000002200000001800000211000000040000012100000018000001120000000400000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x480100020100000008010001200000009001000111000000480100010200000008010000210000003c0100001200000018001210000000001200120100000000120012001000000012001200010000000400112000000000300011110000000008001110100000003c001110010000001800110200000000200011011000000048001101010000000400110020000000200011001100000018001100020000000200102100000000180010120000000001001011100000003c00101101000000030010101100000018001010020000000c0010021000000024001002010000000100100120000000180010011100000024001001020000000100100021) ++ (wordPoly (nat_lit 32) (nat_lit 0x900111000100000002011020000000005c01101100000000010110101000000060011010010000003c011002000000002401100110000000b40110010100000024011000110000003c01100002000000780102100000000048010201000000004801020010000000480102000100000054010120000000012001011100000000540101101000000168010110010000004801010200000000c001010110000000d8010101010000000c01010020000000c001010011000000480101000200000034010021000000005401002001000000600100120000000030010011100000012001001101000000480100101100000078010010020000003c01000210) ++ wordPoly (nat_lit 31) (nat_lit 0xc04000000000000260310000000000048030100000000004c0300100000000048030001000000002803000010000000480300000100000064021100000000003c0210100000000072021001000000001a0210001000000072021000010000004802020000000000e402011000000000d8020101000000007802010010000000d8020100010000003002002000000000c8020011000000002c02001010000000e40200100100000048020002000000006802000110000000d80200010100000008020000200000006802000011000000480200000200000030011200000000005c0111100000000090011101000000003801110010))))

private theorem key301994016_slice0 : cauchyMapAt8 301994016 c4Blocks d2c3Map = poly306 := (CompiledRows.c4Check 301994016).trans (by decide +kernel)

private def poly307 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x230110001100000017011000020000002f010210000000002f010200100000000b010120000000005f010111000000000b010110100000008f010110010000005f010101100000005f010100110000000b010021000000000b01002001000000170100120000000007010011100000005f010011010000002f01001002000000170100021000000004010001200000003f01000111000000040100002100000017010000120000000b0012001000000003001110100000001f001101100000001f00110011000000050010111000000003001010110000000b0010021000000002001001200000001f0010011100000002001000210000000b00100012) ++ wordPoly (nat_lit 29) (nat_lit 0x110310000000000023030010000000002303000010000000230211000000000007021010000000003502100100000000130210001000000035021000010000006b020110000000006b020100100000000702002000000000470200110000000003020010100000006b020010010000004702000110000000040200002000000047020000110000000b011200000000000f011110000000002f011101000000002f011100100000002f011100010000000f0110110000000001011010100000000b011010010000001701100200000000230110011000000047011001010000000401100020))

private theorem key301994016_slice1 : cauchyMapAt8 301994016 P5Blocks negD2c2Map = poly307 := (CompiledRows.P5Check 301994016).trans (by decide +kernel)

private def poly308 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f001110010000001f0011011000000008001100200000001f001100110000000b0010120000000004001011100000002f00101101000000080010101100000017001010020000000b0010021000000004001001200000001f0010011100000004001000210000000b0010001200000017000220000000002f000210100000001700020020000000170001210000000047000120010000002f000111100000005f000110110000001700010120000000170001002100000003000022000000001700002101000000170000200200000007000012100000001f000011110000001700001012000000030000022000000007000001210000000300000022) ++ (wordPoly (nat_lit 32) (nat_lit 0x470110100100000017011002000000001f01100110000000470110010100000004011000200000001f0110001100000017011000020000002f010210000000002f0102001000000047010120000000005f010111000000005f010110100000008f010110010000005f0101011000000017010100200000005f010100110000001f01002100000000470100200100000017010012000000002f010011100000005f010011010000004f010010110000002f0100100200000017010002100000000f010001200000003f010001110000000f0100002100000017010000120000000b001210000000000b001200100000001f001111000000000800111010) ++ (wordPoly (nat_lit 32) (nat_lit 0x17030100000000001f0300100000000017030001000000000f03000010000000170300000100000027021100000000002b021010000000002f0210010000000017021000100000002f0210000100000017020200000000005f0201100000000047020101000000002f02010010000000470201000100000027020020000000004f020011000000002f020010100000005f0200100100000017020002000000002f0200011000000047020001010000000b020000200000002f0200001100000017020000020000000b0112000000000037011110000000002f011101000000001f011100100000002f0111000100000037011011000000000801101010) ++ wordPoly (nat_lit 2) (nat_lit 0x3040000000000000f03100000))))

private theorem key301994016_slice2 : cauchyMapAt8 301994016 l5Blocks negL5Map = poly308 := (CompiledRows.l5Check 301994016).trans (by decide +kernel)

private theorem key301994016_slice3 : cauchyMapAt8 301994016 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994016).trans (by decide +kernel)

private def poly309 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc001011010000000b00100210000000240010020100000004001001200000002700100111000000240010010200000004001000210000000b001000120000003000021100000000170002101000000048000210010000003000020110000000170002002000000030000200110000000c00012100000000240001120000000090000111010000001700011011000000480001100200000024000102100000000b0001012000000060000101110000000b00010021000000240001001200000008000022000000000c00002101000000080000121000000024000012010000003000001102000000180000021100000003000001210000001800000112) ++ (wordPoly (nat_lit 32) (nat_lit 0xb0101002000000048010100020000000801002100000000300100120000000007010011100000006001001101000000070100101100000018010010020000000c01000210000000480100020100000003010001200000001001000111000000480100010200000003010000210000000c010000120000000c00121000000000120012010000000005001200100000001200120001000000040011200000000010001111000000000c001110100000000c0011100100000018001102000000001f0011011000000048001101010000000c001100200000001f00110011000000180011000200000002001021000000000c001012000000000300101110) ++ (wordPoly (nat_lit 32) (nat_lit 0x30020011000000000702001010000000180200100100000030020002000000000f0200011000000090020001010000000f020000110000003002000002000000180112000000000014011110000000003001110100000000170111001000000030011100010000000201102000000000140110110000000004011010100000000c011010010000000c011002000000001f01100110000000240110010100000008011000200000001f011000110000000c0110000200000018010210000000004801020100000000170102001000000048010200010000006001011100000000170101101000000048010110010000004801010200000000d801010101) ++ wordPoly (nat_lit 17) (nat_lit 0x80400000000000004031000000000003003010000000000080300100000000030030001000000000b030000100000003003000001000000180211000000000008021010000000000c0210010000000011021000100000000c0210000100000030020200000000001802011000000000900201010000000023020100100000009002010001))))

private theorem key301994016_sum : mergeRows8 32 [poly306, poly307, poly308, poly3] = poly309 := by decide +kernel

private theorem key301994016_sign : coefficientCheck8 poly309 = true := by decide +kernel

private theorem key301994016 : checkKey 301994016 = true :=
  checkSlices key301994016_slice0 key301994016_slice1 key301994016_slice2 key301994016_slice3 key301994016_sum key301994016_sign

private def poly310 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400011001000000030001100010000003c001011000000000c00101010000000300010100100000024001002000000003c00100110000000480010010100000001001000200000003600100011000000480002100000000048000200100000004800012000000000900001110000000090000110100000009000011001000000a8000101100000003c000100200000006c0001001100000024000021000000000c00002010000000300000200100000024000012000000006000001110000000600000110100000004000010200000006c0000101100000030000002100000002400000120000000540000011100000003000000300000002800000021) ++ wordPoly (nat_lit 29) (nat_lit 0x48030000000000007202100000000000d802010000000000e402001000000000d802000100000000cc02000010000000900200000100000090011100000000006001101000000000b4011001000000005e01100010000000780110000100000048010200000000016801011000000000d8010101000000015001010010000000900101000100000054010020000000012001001100000000bc01001010000000f0010010010000004801000200000001200100011000000090010001010000003801000020000000d80100001100000012001200000000003c001110000000004800110100))

private theorem key301994017_slice0 : cauchyMapAt8 301994017 c4Blocks d2c3Map = poly310 := (CompiledRows.c4Check 301994017).trans (by decide +kernel)

private def poly311 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x35021000000000006b020010000000006b020000100000002f011100000000000b01101000000000470110010000000045011000100000002f011000010000008f010110000000008f010100100000000b010020000000005f0100110000000043010010100000005f010010010000006f01000110000000030100002000000047010000110000002f0011001000000007001010100000003700100110000000010010002000000023001000110000002f0001101000000003000020100000001f0000111000000004000010200000001700001011)

private theorem key301994017_slice1 : cauchyMapAt8 301994017 P5Blocks negD2c2Map = poly311 := (CompiledRows.P5Check 301994017).trans (by decide +kernel)

private def poly312 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f01110000000000470110100000000047011001000000003f011000100000002f011000010000008f010110000000008f0101001000000047010020000000005f010011000000008f010010100000005f010010010000006f010001100000003f0100002000000047010000110000002f001110000000002f001100100000002f001011000000002f0010100100000037001001100000000400100020000000230010001100000047000120000000008f000110100000004700010020000000170000210000000007000020100000002f000020010000003f000011100000000700001020000000470000101100000027000001200000001700000021) ++ wordPoly (nat_lit 7) (nat_lit 0x17030000000000002f0210000000000047020100000000005f02001000000000470200010000000057020000100000002f02000001))

private theorem key301994017_slice2 : cauchyMapAt8 301994017 l5Blocks negL5Map = poly312 := (CompiledRows.l5Check 301994017).trans (by decide +kernel)

private theorem key301994017_slice3 : cauchyMapAt8 301994017 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994017).trans (by decide +kernel)

private def poly313 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400100011000000090010001010000000b01000020000000480100001100000012001200000000000c0011100000000048001101000000001f0011001000000030001100010000000c00101100000000040010101000000024001002000000003300100110000000480010010100000011001000110000004800021000000000480002001000000090000111000000002f000110100000009000011001000000a8000101100000000b000100200000006c000100110000000c00002100000000240000120000000060000011010000000c0000101100000030000002100000000300000120000000540000011100000003000000300000001000000021) ++ wordPoly (nat_lit 21) (nat_lit 0x30030000000000000c021000000000009002010000000000180200100000000090020001000000000802000010000000600200000100000030011100000000000c0110100000000024011001000000002701100010000000180110000100000048010200000000004801011000000000d801010100000000300101001000000090010100010000006001001100000000170100101000000030010010010000004801000200))

private theorem key301994017_sum : mergeRows8 32 [poly310, poly311, poly312, poly3] = poly313 := by decide +kernel

private theorem key301994017_sign : coefficientCheck8 poly313 = true := by decide +kernel

private theorem key301994017 : checkKey 301994017 = true :=
  checkSlices key301994017_slice0 key301994017_slice1 key301994017_slice2 key301994017_slice3 key301994017_sum key301994017_sign

private def poly314 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x48020000000000003c011000000000004801010000000000780100100000000048010001000000009c010000100000001800110000000000180010100000000024001001000000002a00100010000000480001100000000048000100100000001800002000000000300000110000000054000010100000003c000001100000003000000020)

private theorem key301994018_slice0 : cauchyMapAt8 301994018 c4Blocks d2c3Map = poly314 := (CompiledRows.c4Check 301994018).trans (by decide +kernel)

private def poly315 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17011000000000002f010010000000002f0100001000000017001000100000001700001010)

private theorem key301994018_slice1 : cauchyMapAt8 301994018 P5Blocks negD2c2Map = poly315 := (CompiledRows.P5Check 301994018).trans (by decide +kernel)

private def poly316 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x170200000000000017011000000000002f010010000000002f010000100000001700101000000000170010001000000017000020000000002f000010100000001700000020)

private theorem key301994018_slice2 : cauchyMapAt8 301994018 l5Blocks negL5Map = poly316 := (CompiledRows.l5Check 301994018).trans (by decide +kernel)

private theorem key301994018_slice3 : cauchyMapAt8 301994018 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994018).trans (by decide +kernel)

private def poly317 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x30020000000000000c011000000000004801010000000000180100100000000048010001000000003c010000100000001800110000000000240010010000000005001000100000004800011000000000480001001000000030000011000000000c000010100000003c000001100000001800000020)

private theorem key301994018_sum : mergeRows8 32 [poly314, poly315, poly316, poly3] = poly317 := by decide +kernel

private theorem key301994018_sign : coefficientCheck8 poly317 = true := by decide +kernel

private theorem key301994018 : checkKey 301994018 = true :=
  checkSlices key301994018_slice0 key301994018_slice1 key301994018_slice2 key301994018_slice3 key301994018_sum key301994018_sign

private def poly318 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x100011001000000018001100010000000200102000000000180010110000000001001010100000001e001010010000000c00100110000000180010010100000001001000200000000c001000110000000c0010000200000018000210000000001800020010000000240001200000000024000111000000003000011010000000480001100100000024000101100000000c000100200000003000010011000000180000210000000003000020100000002400002001000000200000111000000024000011010000000300001020000000200000101100000018000010020000000800000120000000180000011100000004000000210000000c00000012) ++ wordPoly (nat_lit 29) (nat_lit 0x180300000000000026021000000000004802010000000000640200100000000030020001000000003402000010000000480200000100000030011100000000002e01101000000000280110010000000012011000100000003c011000010000001801020000000000900101100000000030010101000000006001010010000000480101000100000034010020000000006001001100000000300100101000000090010010010000003c010001100000003001000101000000080100002000000048010000110000001801000002000000060012000000000018001110000000001000110100))

private theorem key301994032_slice0 : cauchyMapAt8 301994032 c4Blocks d2c3Map = poly318 := (CompiledRows.c4Check 301994032).trans (by decide +kernel)

private def poly319 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x1102100000000000230200100000000023020000100000000f0111000000000007011010000000000f01100100000000110110001000000017011000010000002f010110000000002f010100100000000b01002000000000170100110000000007010010100000002f01001001000000170100011000000004010000200000001f010000110000000f0011001000000005001010100000000b0010011000000002001000200000000f00100011)

private theorem key301994032_slice1 : cauchyMapAt8 301994032 P5Blocks negD2c2Map = poly319 := (CompiledRows.P5Check 301994032).trans (by decide +kernel)

private def poly320 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x17020000010000000f011100000000001b011010000000000f011001000000000f0110001000000017011000010000002f010110000000002f010100100000001f0100200000000017010011000000002f010010100000002f0100100100000017010001100000000f010000200000001f010000110000000f001110000000000f001100100000000b00101100000000040010101000000017001010010000000b0010011000000004001000200000000f0010001100000017000120000000002f000110100000001700010020000000070000210000000017000020010000000f000011100000001f0000101100000007000001200000000700000021) ++ wordPoly (nat_lit 6) (nat_lit 0x7030000000000000f02100000000000170201000000000027020010000000000f020001000000001702000010))

private theorem key301994032_slice2 : cauchyMapAt8 301994032 l5Blocks negL5Map = poly320 := (CompiledRows.l5Check 301994032).trans (by decide +kernel)

private theorem key301994032_slice3 : cauchyMapAt8 301994032 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994032).trans (by decide +kernel)

private def poly321 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600120000000000080011100000000010001101000000000f00110010000000180011000100000002001020000000000c00101100000000030010101000000006001010010000000b001001100000001800100101000000040010002000000013001000110000000c00100002000000180002100000000018000200100000000c000120000000002400011100000000480001100100000024000101100000000b000100200000003000010011000000100000210000000003000020100000000c000020010000001000001110000000240000110100000003000010200000001800001002000000180000011100000003000000210000000c00000012) ++ wordPoly (nat_lit 25) (nat_lit 0x100300000000000004021000000000003002010000000000180200100000000020020001000000000702000010000000300200000100000010011100000000000a0110100000000008011001000000000f011000100000000c01100001000000180102000000000030010110000000003001010100000000480101000100000008010020000000003001001100000000070100101000000030010010010000000c010001100000003001000101000000030100002000000008010000110000001801000002))

private theorem key301994032_sum : mergeRows8 32 [poly318, poly319, poly320, poly3] = poly321 := by decide +kernel

private theorem key301994032_sign : coefficientCheck8 poly321 = true := by decide +kernel

private theorem key301994032 : checkKey 301994032 = true :=
  checkSlices key301994032_slice0 key301994032_slice1 key301994032_slice2 key301994032_slice3 key301994032_sum key301994032_sign

private def poly322 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x48020000000000003c011000000000004801010000000000900100100000000030010001000000007801000010000000300100000100000018001100000000001e00101000000000180010010000000018001000100000001800100001000000480001100000000048000100100000002400002000000000240000110000000040000010100000003000001001000000280000011000000014000000200000002400000011)

private theorem key301994033_slice0 : cauchyMapAt8 301994033 c4Blocks d2c3Map = poly322 := (CompiledRows.c4Check 301994033).trans (by decide +kernel)

private def poly323 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17011000000000002f010010000000002f0100001000000017001000100000000f00001010)

private theorem key301994033_slice1 : cauchyMapAt8 301994033 P5Blocks negD2c2Map = poly323 := (CompiledRows.P5Check 301994033).trans (by decide +kernel)

private theorem key301994033_slice2 : cauchyMapAt8 301994033 l5Blocks negL5Map = poly316 := (CompiledRows.l5Check 301994033).trans (by decide +kernel)

private theorem key301994033_slice3 : cauchyMapAt8 301994033 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994033).trans (by decide +kernel)

private def poly324 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x30020000000000000c011000000000004801010000000000300100100000000030010001000000001801000010000000300100000100000018001100000000000600101000000000180010010000000017001000100000001800100001000000480001100000000048000100100000000c0000200000000024000011000000003000001001000000280000011000000003000000200000002400000011)

private theorem key301994033_sum : mergeRows8 32 [poly322, poly323, poly316, poly3] = poly324 := by decide +kernel

private theorem key301994033_sign : coefficientCheck8 poly324 = true := by decide +kernel

private theorem key301994033 : checkKey 301994033 = true :=
  checkSlices key301994033_slice0 key301994033_slice1 key301994033_slice2 key301994033_slice3 key301994033_sum key301994033_sign

private theorem batch112 : Checked [301994034] := checkedRun (by decide +kernel)

private def poly325 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc020000000000000a011000000000000c01010000000000200100100000000014010000100000000c0100000100000004001100000000000800101000000000040010001000000006001000010000000c000110000000000c000100100000000c0000200000000010000010100000000c0000100100000004000000200000000800000011)

private theorem key301994048_slice0 : cauchyMapAt8 301994048 c4Blocks d2c3Map = poly325 := (CompiledRows.c4Check 301994048).trans (by decide +kernel)

private def poly326 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100000000000070100100000000007010000100000000300100010)

private theorem key301994048_slice1 : cauchyMapAt8 301994048 P5Blocks negD2c2Map = poly326 := (CompiledRows.P5Check 301994048).trans (by decide +kernel)

private def poly327 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30200000000000003011000000000000701001000000000070100001000000003001010000000000300100010000000030000200000000007000010100000000300000020)

private theorem key301994048_slice2 : cauchyMapAt8 301994048 l5Blocks negL5Map = poly327 := (CompiledRows.l5Check 301994048).trans (by decide +kernel)

private theorem key301994048_slice3 : cauchyMapAt8 301994048 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994048).trans (by decide +kernel)

private def poly328 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x80200000000000002011000000000000c01010000000000100100100000000004010000100000000c0100000100000004001100000000000400101000000000030010001000000006001000010000000c000110000000000c00010010000000080000200000000008000010100000000c000010010000000800000011)

private theorem key301994048_sum : mergeRows8 32 [poly325, poly326, poly327, poly3] = poly328 := by decide +kernel

private theorem key301994048_sign : coefficientCheck8 poly328 = true := by decide +kernel

private theorem key301994048 : checkKey 301994048 = true :=
  checkSlices key301994048_slice0 key301994048_slice1 key301994048_slice2 key301994048_slice3 key301994048_sum key301994048_sign

private theorem batch114 : Checked [301994049] := checkedRun (by decide +kernel)

private def poly329 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x9c01100102000000900102020000000090010201010000009001010300000001b00101020100000090010101020000001801000400000000900100030100000090010002020000000a0022010000000006002200010000000e002102000000001e002101010000000c00210002000000080020030000000018002002010000000c002001020000003c0012020000000048001201010000003c00110300000000b40011020100000060001101020000000c0010040000000048001003010000004800100202000000180002030000000048000202010000000c00010400000000480001030100000048000102020000000c000004010000001800000302) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e031000010000003003010100000000300300020000000030030001010000000802210000000000120220010000000012022000010000001802120000000000b40211010000000060021100010000008c02100200000000e40210010100000030021000020000004802020100000000d802010200000000d8020101010000004802000300000000d802000201000000480200010200000008012200000000001801210100000000180121000100000016012002000000002a012001010000000c012000020000007e011201000000003601120001000000fc011102000000018001110101000000480111000200000060011003000000012001100201) ++ (wordPoly (nat_lit 32) (nat_lit 0x7411110100000000481111000100000048111002000000007211100101000000181110000200000078110201000000004811020001000000e411010200000001681101010100000048110100020000004c11000300000000e4110002010000007811000102000000241012010000000012101200010000003c101102000000006010110101000000181011000200000016101003000000004210100201000000241010010200000030100202000000004810020101000000301001030000000090100102010000004810010102000000081000040000000030100003010000003010000202000000040320000000000014031100000000003203100100) ++ wordPoly (nat_lit 14) (nat_lit 0xa131000000000000c1301000000000020130001000000000c1300000100000020121100000000003a1210010000000024121000010000001812020000000000901201010000000048120100010000006412000200000000901200010100000018120000020000001e11120000))))

private theorem key301994240_slice0 : cauchyMapAt8 301994240 c4Blocks d2c3Map = poly329 := (CompiledRows.c4Check 301994240).trans (by decide +kernel)

private def poly330 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f100103000000008f10010201000000471001010200000007100004000000002f100003010000002f1000020200000013031001000000003f0211010000000047021002000000005f0210010100000003012101000000000101200200000000050120010100000023011201000000006b011102000000008f011101010000003501100300000000a101100201000000470110010200000003002201000000000500210200000000050021010100000001002003000000000500200201000000170012020000000023001201010000001f001103000000005f001102010000002f0011010200000007001004000000002f001003010000002f00100202) ++ wordPoly (nat_lit 30) (nat_lit 0x31310000000000007130001000000000f12110000000000211210010000000017121000010000002f1201010000000023120002000000002f120001010000000b1112000000000043111101000000002f111100010000002b111002000000004d1110010100000017111000020000002f110201000000006b110102000000008f1101010100000023110003000000006b110002010000002f110001020000001d1012010000000011101200010000002b10110200000000471011010100000017101100020000000d10100300000000291010020100000017101001020000002f100202000000004710020101))

private theorem key301994240_slice1 : cauchyMapAt8 301994240 P5Blocks negD2c2Map = poly330 := (CompiledRows.P5Check 301994240).trans (by decide +kernel)

private def poly331 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1702000300000000470200020100000003012200000000001701210100000000170121000100000017012002000000002f012001010000001701200002000000230112010000000067011102000000008f011101010000002701100300000000770110020100000047011001020000002f010202000000002f010103000000008f0101020100000007010004000000002f010003010000002f0100020200000003002201000000000b0021020000000017002101010000000700200300000000170020020100000017002001020000000b001202000000000f001103000000002f00110201000000030010040000000017001003010000001700100202) ++ (wordPoly (nat_lit 32) (nat_lit 0x17121000010000002f1201010000000027120002000000002f120001010000000b111200000000003f111101000000002f111100010000002b11100200000000471110010100000017111000020000002f110201000000005f110102000000008f110101010000001f110003000000005f110002010000002f110001020000000b101201000000001f101102000000002f101101010000000f101003000000002f101002010000001710100102000000030320000000000013031001000000000f030002000000000702210000000000130220010000000017022000010000003f021101000000003b021002000000005f021001010000004702010200) ++ wordPoly (nat_lit 4) (nat_lit 0x31310000000000007130001000000000f121100000000001f12100100)))

private theorem key301994240_slice2 : cauchyMapAt8 301994240 l5Blocks negL5Map = poly331 := (CompiledRows.l5Check 301994240).trans (by decide +kernel)

private def poly332 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x61012010000000008101101010000000c10100102)

private theorem key301994240_slice3 : cauchyMapAt8 301994240 P6m6N6Blocks W0Map = poly332 := (CompiledRows.P6m6N6Check 301994240).trans (by decide +kernel)

private def poly333 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60011101010000004801110002000000020110030000000006011002010000000c01100102000000600102020000000090010201010000006001010300000001200101020100000090010101020000001001000400000000600100030100000060010002020000000200220100000000060022000100000003002102000000000c00210002000000010020030000000005002002010000000b00200102000000180012020000000024001201010000000c0011030000000024001102010000003000110102000000180002030000000048000202010000000c00010400000000480001030100000048000102020000000c000004010000001800000302) ++ (wordPoly (nat_lit 32) (nat_lit 0xf101102000000000f101101010000000710100300000000171010020100000014031100000000000a031001000000001e031000010000003003010100000000200300020000000030030001010000000102200100000000050220000100000018021200000000003402110100000000600211000100000008021002000000002402100101000000300210000200000048020201000000009002010200000000d8020101010000003002000300000000900200020100000048020001020000000401220000000000030121010000000003012002000000000b012001010000000b01200002000000360112010000000036011200010000002801110200) ++ wordPoly (nat_lit 26) (nat_lit 0x2131000000000000c1301000000000010130001000000000c1300000100000007121001000000000b1210000100000018120200000000003012010100000000481201000100000018120002000000003012000101000000181200000200000006111200000000000f1111010000000017111100010000000f111002000000002311100101000000171110000200000018110201000000004811020001000000181101020000000048110101010000004811010002000000081100030000000018110002010000001811000102)))

private theorem key301994240_sum : mergeRows8 32 [poly329, poly330, poly331, poly332] = poly333 := by decide +kernel

private theorem key301994240_sign : coefficientCheck8 poly333 = true := by decide +kernel

private theorem key301994240 : checkKey 301994240 = true :=
  checkSlices key301994240_slice0 key301994240_slice1 key301994240_slice2 key301994240_slice3 key301994240_sum key301994240_sign

private def poly334 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x9001000300000000c8010002100000012001000201000000c00100011100000006002200000000001e0021010000000002002100100000001800210001000000180020020000000008002001100000001800200101000000060020001100000048001201000000001800120010000000b4001102000000006400110110000000c00011010100000030001100110000004800100300000000480010021000000090001002010000006000100111000000480002020000000048000201100000004800010300000000900001021000000090000102010000006c000101110000000c00000400000000300000031000000030000003010000006000000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x1e031000000000003003000100000000100300001000000012022000000000006002110000000000e4021001000000002c021000100000006002100001000000d8020101000000004802010010000000d80200020000000090020001100000009002000101000000240200001100000018012100000000002a012001000000000601200010000000180120000100000036011200000000018001110100000000500111001000000090011100010000012001100200000000900110011000000138011001010000004e0110001100000090010201000000003001020010000001b001010200000001200101011000000120010101010000004801010011) ++ (wordPoly (nat_lit 32) (nat_lit 0x181200001000000030120000010000004811110000000000721110010000000010111000100000003011100001000000481102000000000168110101000000003c110100100000009011010001000000e4110002000000005c11000110000000f0110001010000003011000011000000121012000000000060101101000000000c1011001000000030101100010000004210100200000000141010011000000048101001010000000c101000110000004810020100000000181002001000000090100102000000005410010110000000901001010100000024100100110000003010000300000000341000021000000060100002010000003c10000111) ++ wordPoly (nat_lit 4) (nat_lit 0xc13000000000000241210000000000048120100000000009012000100))))

private theorem key301994241_slice0 : cauchyMapAt8 301994241 c4Blocks d2c3Map = poly334 := (CompiledRows.c4Check 301994241).trans (by decide +kernel)

private def poly335 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1f021000100000002f02000110000000050120010000000001012000100000008f011101000000002f01110010000000a1011002000000005b011001100000008f0110010100000023011000110000005f0101011000000047010002100000002f01000111000000050021010000000001002100100000000500200200000000030020011000000023001201000000000b001200100000005f001102000000003b001101100000005f0011010100000017001100110000002f001003000000002f001002100000005f001002010000003b0010011100000017000201100000002f0001021000000023000101110000000f000003100000001700000211) ++ wordPoly (nat_lit 27) (nat_lit 0x17121000000000002f120001000000002f111100000000004d1110010000000007111000100000002f111000010000008f110101000000006b110002000000000f110001100000005f110001010000001110120000000000471011010000000003101100100000002f1011000100000029101002000000000d101001100000002f101001010000000b1010001100000047100201000000008f100102000000000b100101100000008f100101010000002f100003000000000b100002100000005f1000020100000017100001110000005f02100100))

private theorem key301994241_slice1 : cauchyMapAt8 301994241 P5Blocks negD2c2Map = poly335 := (CompiledRows.P5Check 301994241).trans (by decide +kernel)

private def poly336 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1f0210001000000047020002000000002f0200011000000017012100000000002f012001000000002f012000010000008f011101000000002f0111001000000077011002000000004f011001100000008f0110010100000023011000110000008f010102000000005f010101100000002f010003000000004f010002100000005f010002010000002f010001110000001700210100000000070021001000000017002002000000002f002001010000000b002000110000002f001102000000003f00110110000000170010030000000027001002100000002f001002010000002f001001110000002f000102100000000f000003100000001700000211) ++ wordPoly (nat_lit 24) (nat_lit 0x17121000000000002f120001000000000f120000100000002f11110000000000471110010000000003111000100000002f111000010000008f110101000000002f110100100000005f1100020000000037110001100000005f1100010100000017110000110000002f101101000000000f101100100000002f101002000000000b101001100000002f101001010000000b101000110000002f100101100000001f10000210000000171000011100000017022000000000005f02100100))

private theorem key301994241_slice2 : cauchyMapAt8 301994241 l5Blocks negL5Map = poly336 := (CompiledRows.l5Check 301994241).trans (by decide +kernel)

private def poly337 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x810110100000000061010010100000008001101100000000c00100111)

private theorem key301994241_slice3 : cauchyMapAt8 301994241 P6m6N6Blocks W0Map = poly337 := (CompiledRows.P6m6N6Check 301994241).trans (by decide +kernel)

private def poly338 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1200101020000000060010101100000012001010101000000480101001100000060010003000000003001000210000000c0010002010000006001000111000000060022000000000007002100100000001800210001000000050020020000000004002001100000001700200101000000050020001100000024001201000000000c0012001000000024001102000000000f00110110000000600011010100000018001100110000000f001002100000004800020200000000300002011000000048000103000000003000010210000000900001020100000048000101110000000c00000400000000100000031000000030000003010000003000000211) ++ (wordPoly (nat_lit 32) (nat_lit 0x18100200100000001810010110000000241001001100000008100002100000000c100001110000001e031000000000003003000100000000100300001000000005022000000000006002110000000000240210010000000013021000100000006002100001000000d802010100000000480201001000000090020002000000003002000110000000900200010100000024020000110000000b0120010000000004012000100000001701200001000000360112000000000060011101000000000f01110010000000900111000100000006011002000000001b011001100000001801100101000000060110001100000090010201000000003001020010) ++ wordPoly (nat_lit 24) (nat_lit 0xc130000000000000b1210000000000048120100000000003012000100000000081200001000000030120000010000001711110000000000231110010000000004111000100000002f11100001000000481102000000000048110101000000000c11010010000000901101000100000018110002000000001411000110000000301100010100000018110000110000000f1011010000000007101100100000001710100200000000051010011000000011101001010000000b10100011)))

private theorem key301994241_sum : mergeRows8 32 [poly334, poly335, poly336, poly337] = poly338 := by decide +kernel

private theorem key301994241_sign : coefficientCheck8 poly338 = true := by decide +kernel

private theorem key301994241 : checkKey 301994241 = true :=
  checkSlices key301994241_slice0 key301994241_slice1 key301994241_slice2 key301994241_slice3 key301994241_sum key301994241_sign

private def poly339 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc101000100000004810010100000000241001001000000030100002000000003c1000011000000004100000200000003002100000000000480200010000000024020000100000000c0120000000000048011100000000009c011001000000004e01100010000000900101010000000048010100100000009001000200000000c00100011000000018010000200000000c002100000000000c00200100000000060020001000000060001101000000003000110010000000480010020000000060001001100000000c0010002000000048000102000000006c000101100000000c00010020000000180000030000000060000002100000002000000120) ++ wordPoly (nat_lit 7) (nat_lit 0x1812000000000000181110000000000048110100000000007811000100000000301100001000000018101100000000002410100100))

private theorem key301994242_slice0 : cauchyMapAt8 301994242 c4Blocks d2c3Map = poly339 := (CompiledRows.c4Check 301994242).trans (by decide +kernel)

private def poly340 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x17111000000000002f11000100000000171011000000000017101001000000000b1010001000000047100101000000002f100002000000001710000110000000470110010000000023011000100000002f010001100000002f0011010000000017001100100000002f001002000000003b001001100000000700100020000000230001011000000017000002100000000700000120)

private theorem key301994242_slice1 : cauchyMapAt8 301994242 P5Blocks negD2c2Map = poly340 := (CompiledRows.P5Check 301994242).trans (by decide +kernel)

private def poly341 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x17111000000000002f11000100000000171100001000000017101001000000000b1010001000000017100001100000001701200000000000470110010000000023011000100000002f010002000000002f01000110000000070100002000000017002001000000000b0020001000000017001002000000002f00100110000000030010002000000017000002100000000700000120)

private theorem key301994242_slice2 : cauchyMapAt8 301994242 l5Blocks negL5Map = poly341 := (CompiledRows.l5Check 301994242).trans (by decide +kernel)

private theorem key301994242_slice3 : cauchyMapAt8 301994242 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994242).trans (by decide +kernel)

private def poly342 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4811010000000000181100010000000018110000100000000b101001000000000b1010001000000024100100100000000c1000011000000004100000200000003002100000000000480200010000000024020000100000000b0120000000000048011100000000000c011001000000000601100010000000900101010000000048010100100000006001000200000000600100011000000010010000200000000c002100000000000b002001000000000500200010000000300011010000000018001100100000000b00100110000000480001020000000048000101100000000c00010020000000180000030000000030000002100000001000000120) ++ wordPoly (nat_lit 2) (nat_lit 0x18120000000000001711100000))

private theorem key301994242_sum : mergeRows8 32 [poly339, poly340, poly341, poly3] = poly342 := by decide +kernel

private theorem key301994242_sign : coefficientCheck8 poly342 = true := by decide +kernel

private theorem key301994242 : checkKey 301994242 = true :=
  checkSlices key301994242_slice0 key301994242_slice1 key301994242_slice2 key301994242_slice3 key301994242_sum key301994242_sign

private def poly343 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30001012000000006000101101000000240010100200000024001003000000001200100210000000ae001002010000002400100111000000780010010200000012001000120000006000021100000000480002100100000030000202000000004800020110000000480002010100000030000200110000006c0001120000000120000111010000004800011002000000240001030000000054000102100000009000010201000000a8000101110000004800010102000000240001001200000018000013000000006c00001201000000600000110200000010000003100000002400000301000000380000021100000030000002020000003000000112) ++ (wordPoly (nat_lit 32) (nat_lit 0xcc01010110000002400101010100000078010100110000004801010002000000940100120000000150010011010000004801001002000000480100030000000050010002100000014401000201000000a001000111000000c0010001020000002401000012000000080022000000000016002101000000001800210001000000140020020000000007002001100000002a0020010100000003002000110000000c002000020000002400121000000000540012010000000018001200100000003600120001000000580011110000000060001110010000008c001102000000003800110110000001140011010100000030001100110000004800110002) ++ (wordPoly (nat_lit 32) (nat_lit 0x9002010001000000b0020011000000006c02001001000000a8020002000000006002000110000001440200010100000038020000110000003002000002000000120121000000000003012010000000002401200100000000070120001000000024012000010000005a011200000000006801111000000001880111010000000038011100100000012c0111000100000078011011000000007e01101001000000e6011002000000002a01100110000001da01100101000000300110001100000084011000020000004801021000000000c001020100000000300102001000000048010200010000015001011100000000d8010110010000014401010200) ++ (wordPoly (nat_lit 32) (nat_lit 0x781001110000000090100110010000006c100102000000004810010110000000d8100101010000004810010011000000481001000200000034100012000000007810001101000000301000100200000018100003000000001c100002100000006c1000020100000038100001110000004810000102000000181000001200000026031000000000002403010000000000180300100000000048030001000000000c0300001000000024030000010000000e022000000000008c021100000000003e02101000000000de021001000000001e02100010000000ba0210000100000030020200000000006c0201100000000144020101000000003c02010010) ++ (wordPoly (nat_lit 32) (nat_lit 0x58111100000000000c111010000000007611100100000000021110001000000054111000010000006011020000000000781101100000000150110101000000003c11010010000001201101000100000078110011000000007811001001000000b01100020000000034110001100000015011000101000000301100001100000060110000020000001e1012000000000010101110000000005c101101000000000c1011001000000048101100010000000a10101100000000061010100100000036101002000000000110100110000000661010010100000018101000020000003010021000000000481002010000000018100200100000004810020001) ++ wordPoly (nat_lit 7) (nat_lit 0x18130000000000002e121000000000006c12010000000000341200100000000094120001000000001c120000100000006c12000001))))))

private theorem key301994256_slice0 : cauchyMapAt8 301994256 c4Blocks d2c3Map = poly343 := (CompiledRows.c4Check 301994256).trans (by decide +kernel)

private def poly344 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2f010210000000002f010200100000006b010111000000008f010110010000006b010101100000005f0101001100000023010012000000006b010011010000002f010010020000002301000210000000470100011100000017010000120000000500210100000000020021001000000003002002000000000400200110000000050020010100000017001201000000000b0012001000000007001111000000003f0011020000000023001101100000005f001101010000001f001100110000000b001012000000000b0010110100000017001003000000000d001002100000005f001002010000001b001001110000002f001001020000000b00100012) ++ (wordPoly (nat_lit 32) (nat_lit 0x5f1000020100000008100001110000002f100001020000000b031000000000001703001000000000170300001000000002022000000000001f02110000000000010210100000000065021001000000000d021000100000002f021000010000005f020110000000005f0201001000000047020011000000005f0200100100000047020001100000003f02000011000000020121000000000002012000100000000b0112000000000007011110000000008b0111010000000027011100100000002f011100010000000f01101100000000050110100100000077011002000000001f01100110000000d10110010100000023011000110000001701100002) ++ (wordPoly (nat_lit 32) (nat_lit 0x311101000000000431110010000000003111000100000003b111000010000000b110110000000006b110101000000000b110100100000000f110011000000000b11001001000000471100020000000003110001100000006b1100010100000007110000110000000b1012000000000003101110000000003b1011010000000003101100100000002f10110001000000071010110000000005101010010000001f101002000000000210100110000000411010010100000017101000020000002f100201000000000b100111000000005f100102000000008f100101010000000b100012000000000b1000110100000017100003000000000410000210) ++ wordPoly (nat_lit 5) (nat_lit 0x17121000000000000b1200100000000023120001000000000b120000100000002711110000))))

private theorem key301994256_slice1 : cauchyMapAt8 301994256 P5Blocks negD2c2Map = poly344 := (CompiledRows.P5Check 301994256).trans (by decide +kernel)

private def poly345 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x800200011000000170020000200000017001210000000000b0012010000000017001200100000003f001111000000005f001110010000001f0011020000000037001101100000002f001101010000003f00110011000000170010120000000047001011010000002f001010020000000b0010030000000013001002100000002f001002010000002700100111000000170010010200000017001000120000002f000211000000002f000201100000002f000112000000008f000111010000002f000102100000005f0001011100000007000013000000002f000012010000002f0000110200000007000003100000001f000002110000001700000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x2f0120000100000017011200000000004f0111100000000097011101000000002f011100100000005f01110001000000570110110000000077011010010000005f011002000000003701100110000000bf011001010000003f011000110000002f011000020000002f010201000000008f010111000000005f010102000000005f010101100000008f0101010100000037010012000000008f01001101000000170100030000000027010002100000005f010002010000004f010001110000002f010001020000000300220000000000130021010000000004002100100000001700210001000000130020020000000004002001100000002f00200101) ++ (wordPoly (nat_lit 32) (nat_lit 0x8101001100000004710100101000000081010001100000017101000020000002f100210000000002f100200100000005f100111000000008f100110010000005f100101100000005f100100110000001f100012000000005f100011010000002f100010020000001f100002100000003f1000011100000017100000120000000f0310000000000017030001000000000f022000000000002f0211000000000033021010000000005f021001000000001b0210001000000047021000010000005f020101000000004702001100000000370200020000000027020001100000005f02000101000000130121000000000027012001000000000401200010) ++ wordPoly (nat_lit 29) (nat_lit 0x71300000000000013121000000000002f120100000000001f1200100000000037120001000000000f120000100000002f120000010000002f1111000000000007111010000000003f1110010000000003111000100000002f111000010000002f110200000000005f110110000000008f110101000000002f110100100000008f1101000100000057110011000000005f11001001000000471100020000000037110001100000008f110001010000002f110000110000002f110000020000000b1012000000000007101110000000002f101101000000002f101100010000002310100200))))

private theorem key301994256_slice2 : cauchyMapAt8 301994256 l5Blocks negL5Map = poly345 := (CompiledRows.l5Check 301994256).trans (by decide +kernel)

private theorem key301994256_slice3 : cauchyMapAt8 301994256 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994256).trans (by decide +kernel)

private def poly346 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48001100020000000c001012000000000c001011010000000b001010020000000f001002100000001e001002010000001f00100111000000300010010200000011001000120000003000021100000000480002100100000030000202000000001800020110000000480002010100000030000200110000003c000112000000009000011101000000480001100200000024000103000000002400010210000000900001020100000048000101110000004800010102000000240001001200000010000013000000003c00001201000000300000110200000008000003100000002400000301000000180000021100000030000002020000001800000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x480102000100000054010111000000004801011001000000e401010200000001b0010101010000001801010011000000480101000200000038010012000000005401001101000000180100100200000030010003000000000401000210000000e401000201000000080100011100000090010001020000000c0100001200000004002200000000000300210100000000060021001000000003002002000000000b0020010100000004002000110000000b002000020000000c0012100000000030001201000000000b00120010000000360012000100000010001111000000002c00110200000000230011011000000084001101010000002f00110011) ++ (wordPoly (nat_lit 32) (nat_lit 0x18021001000000000b02100010000000420210000100000030020200000000000c02011000000000e4020101000000002302010010000000900201000100000020020011000000000c0200100100000070020002000000000f02000110000000e402000101000000070200001100000030020000020000000301201000000000030120010000000001012000100000000b012000010000003601120000000000100111100000000064011101000000001f011100100000009c0111000100000010011011000000000e011002000000002d01100110000000480110010100000033011000110000003c0110000200000018010210000000009001020100) ++ (wordPoly (nat_lit 32) (nat_lit 0x3011000002000000061012000000000004101110000000000f101101000000000810110010000000171011000100000002101011000000000d1010020000000008101001100000002310100101000000081010001100000017101000020000001810020100000000171002001000000048100200010000000c100111000000000c10010200000000171001011000000048100101010000001710010011000000481001000200000008100012000000000c100011010000000c1000020100000018100001020000000a03100000000000240301000000000030030001000000000b0300001000000024030000010000003c021100000000000802101000) ++ wordPoly (nat_lit 19) (nat_lit 0x101300000000000002121000000000003c12010000000000081200100000000038120001000000003c120000010000000d111001000000000511100010000000171110000100000030110200000000000c110110000000005411010100000000901101000100000010110011000000000c110010010000002011000200000000071100011000000054110001010000000711000011)))))

private theorem key301994256_sum : mergeRows8 32 [poly343, poly344, poly345, poly3] = poly346 := by decide +kernel

private theorem key301994256_sign : coefficientCheck8 poly346 = true := by decide +kernel

private theorem key301994256 : checkKey 301994256 = true :=
  checkSlices key301994256_slice0 key301994256_slice1 key301994256_slice2 key301994256_slice3 key301994256_sum key301994256_sign

private def poly347 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6000111000000001140011010000000080001100100000009000110001000000600010110000000016001010100000004800101001000000ae001002000000009800100110000000f0001001010000007200100011000000480002100000000048000201000000006000020010000001200001110000000048000110100000009000011001000000900001020000000180000101100000009000010101000000300001002000000090000100110000006c000012000000005800001110000000c0000011010000003c000010110000002400000300000000a80000021000000060000002010000002400000120000000e4000001110000002000000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x60100000110000002403000000000000ba0210000000000090020100000000006c020010000000014402000100000000a802000010000000600200000100000024012000000000012c011100000000007e01101000000001da01100100000000a40110001000000108011000010000004801020000000000d80101100000000240010101000000015001010010000000900101000100000150010011000000005c0100101000000090010010010000014401000200000001d80100011000000180010001010000002c01000020000000cc0100001100000018002100000000002a00200100000000020020001000000018002000010000003600120000) ++ wordPoly (nat_lit 23) (nat_lit 0x6c1200000000000054111000000000012011010000000000781100100000000150110001000000007011000010000000c0110000010000004810110000000000061010100000000066101001000000001010100010000000301010000100000048100200000000009010011000000000d810010100000000841001001000000090100100010000007810001100000000101000101000000060100010010000006c1000020000000084100001100000009010000101)))

private theorem key301994257_slice0 : cauchyMapAt8 301994257 c4Blocks d2c3Map = poly347 := (CompiledRows.c4Check 301994257).trans (by decide +kernel)

private def poly348 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f020000100000002f011100000000000501101000000000d1011001000000006f011000100000002f011000010000008f010110000000008f010100100000006b010011000000003b010010100000005f01001001000000af010001100000000b010000200000004701000011000000050020010000000001002000100000005f001101000000004f001100100000000b0010110000000005001010100000005f001002000000006b001001100000005f0010010100000001001000200000003b001000110000002f000110100000002f00010110000000270000111000000017000010110000001f0000021000000004000001200000001700000111) ++ wordPoly (nat_lit 17) (nat_lit 0x3b111000000000000b110010000000006b110001000000000b110000100000002f101100000000000510101000000000411010010000000007101000100000002f101000010000008f100101000000000b1000110000000003100010100000005f1000020000000003100001100000005f100001010000002f021000000000005f02001000))

private theorem key301994257_slice1 : cauchyMapAt8 301994257 P5Blocks negD2c2Map = poly348 := (CompiledRows.P5Check 301994257).trans (by decide +kernel)

private def poly349 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f01000200000000bf010001100000005f010001010000002701000020000000170100001100000017002100000000002f0020010000000008002000100000002f002000010000005f001110000000002f001101000000006f00110010000000470010110000000007001010100000005f001010010000002f001002000000006f001001100000002f00100101000000040010002000000053001000110000008f000111000000002f000110100000008f000101100000002f000100200000002f000012000000002f000011100000005f0000110100000017000010110000003f00000210000000270000012000000047000001110000000f00000021) ++ wordPoly (nat_lit 31) (nat_lit 0x2f120000000000002f111000000000008f110100000000005f110010000000008f1100010000000057110000100000005f110000010000002f10110000000000471010010000000004101000100000002f101000010000008f100110000000008f100100100000005f1000110000000007100010100000005f100010010000006f10000110000000471000001100000047021000000000005f020001000000001f020000100000002f012000000000005f011100000000007701101000000000bf0110010000000087011000100000005f011000010000008f010101000000002f010100100000008f010011000000002f01001010))

private theorem key301994257_slice2 : cauchyMapAt8 301994257 l5Blocks negL5Map = poly349 := (CompiledRows.l5Check 301994257).trans (by decide +kernel)

private theorem key301994257_slice3 : cauchyMapAt8 301994257 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994257).trans (by decide +kernel)

private def poly350 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8002000100000001700200001000000360012000000000084001101000000003f0011001000000090001100010000000c00101100000000080010101000000017001010010000001e001002000000004300100110000000600010010100000002001000200000001d001000110000004800021000000000480002010000000060000200100000009000011100000000170001101000000090000110010000009000010200000000c000010110000000900001010100000090000100110000003c0000120000000060000011010000000c0000101100000024000003000000004800000210000000600000020100000084000001110000001000000021) ++ (wordPoly (nat_lit 32) (nat_lit 0xc1000110000000004100010100000000c100002000000001010000110000000301000010100000018100000110000002403000000000000420210000000000090020100000000000c02001000000000e402000100000000280200001000000060020000010000000b012000000000009c0111000000000048011001000000005301100010000000780110000100000048010200000000004801011000000001b0010101000000009001010010000000900101000100000054010011000000000f010010100000003001001001000000e4010002000000006801000110000001200100010100000007010000200000006c010000110000000b00200100) ++ wordPoly (nat_lit 15) (nat_lit 0x3c12000000000000171110000000000090110100000000000c1100100000000054110001000000000c110000100000006011000001000000171011000000000023101001000000000c101000100000002f10100001000000481002000000000048100101000000000b100100100000009010010001)))

private theorem key301994257_sum : mergeRows8 32 [poly347, poly348, poly349, poly3] = poly350 := by decide +kernel

private theorem key301994257_sign : coefficientCheck8 poly350 = true := by decide +kernel

private theorem key301994257 : checkKey 301994257 = true :=
  checkSlices key301994257_slice0 key301994257_slice1 key301994257_slice2 key301994257_slice3 key301994257_sum key301994257_sign

private def poly351 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x6011000000000000181010000000000048100100000000003010001000000000481000010000000048100000100000003002000000000000840110000000000048010100000000004801001000000000c001000100000000a8010000100000000c002000000000004800110000000000240010100000000078001001000000006000100010000000480001100000000048000101000000006c0001001000000060000011000000003c000010100000003000000200000000b4000001100000003800000020)

private theorem key301994258_slice0 : cauchyMapAt8 301994258 c4Blocks d2c3Map = poly351 := (CompiledRows.c4Check 301994258).trans (by decide +kernel)

private def poly352 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x17101000000000002f1000010000000017011000000000002f010010000000002f010000100000002f001001000000002f0010001000000017000010100000001700000110)

private theorem key301994258_slice1 : cauchyMapAt8 301994258 P5Blocks negD2c2Map = poly352 := (CompiledRows.P5Check 301994258).trans (by decide +kernel)

private def poly353 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x2f1100000000000017101000000000002f100010000000002f100000100000002f011000000000002f01000100000000170100001000000017002000000000002f0010100000000017001001000000003b001000100000002f0000110000000017000010100000002f000001100000001700000020)

private theorem key301994258_slice2 : cauchyMapAt8 301994258 l5Blocks negL5Map = poly353 := (CompiledRows.l5Check 301994258).trans (by decide +kernel)

private theorem key301994258_slice3 : cauchyMapAt8 301994258 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994258).trans (by decide +kernel)

private def poly354 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x3011000000000000171010000000000048100100000000001810000100000000181000001000000030020000000000003c0110000000000048010100000000001801001000000000900100010000000060010000100000000b0020000000000048001100000000000b0010100000000030001001000000000b00100010000000480001100000000048000101000000006c0001001000000030000011000000000c0000101000000030000002000000006c000001100000002000000020)

private theorem key301994258_sum : mergeRows8 32 [poly351, poly352, poly353, poly3] = poly354 := by decide +kernel

private theorem key301994258_sign : coefficientCheck8 poly354 = true := by decide +kernel

private theorem key301994258 : checkKey 301994258 = true :=
  checkSlices key301994258_slice0 key301994258_slice1 key301994258_slice2 key301994258_slice3 key301994258_sum key301994258_sign

private def poly355 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x24001002000000002200100110000000840010010100000005001000200000002000100011000000300010000200000030000210000000001800020100000000300002001000000024000120000000009000011100000000300001101000000090000110010000002400010200000000780001011000000048000101010000000c00010020000000600001001100000018000021000000002400002001000000300000120000000018000011100000009000001101000000200000101100000030000010020000002000000210000000240000020100000004000001200000005000000111000000180000010200000004000000210000001800000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x8c011100000000006401101000000000ac011001000000002601100010000000ba011000010000003001020000000000d801011000000000d801010100000000900101001000000090010100010000003401002000000000dc010011000000003801001010000000d80100100100000048010002000000007c01000110000000d8010001010000000c0100002000000070010000110000003001000002000000080021000000000010002001000000000500200010000000120020000100000018001200000000004000111000000000640011010000000028001100100000006000110001000000500010110000000009001010100000005400101001) ++ (wordPoly (nat_lit 32) (nat_lit 0x2e111000000000006c110100000000004c110010000000007c1100010000000024110000100000006c1100000100000020101100000000000a101010000000002a101001000000002410100001000000181002000000000048100110000000004810010100000000301001001000000048100100010000004c100011000000000710001010000000481000100100000018100002000000002c100001100000004810000101000000031000002000000020100000110000001810000002000000180300000000000052021000000000006c020100000000007c02001000000000780200010000000044020000100000006c020000010000000e01200000) ++ wordPoly (nat_lit 1) (nat_lit 0x3012000000))))

private theorem key301994272_slice0 : cauchyMapAt8 301994272 c4Blocks d2c3Map = poly355 := (CompiledRows.c4Check 301994272).trans (by decide +kernel)

private def poly356 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x171000020000000004100001100000002f100001010000001d021000000000003b020010000000003b0200001000000002012000000000001f0111000000000007011010000000004d011001000000001d011000100000002f011000010000005f010110000000005f010100100000000b010020000000003b0100110000000007010010100000005f010010010000003b0100011000000004010000200000003f01000011000000010020010000000002002000100000001f001101000000001f001100100000000b001011000000000500101010000000170010020000000019001001100000002f0010010100000002001000200000001f00100011) ++ wordPoly (nat_lit 11) (nat_lit 0x17111000000000000b1100100000000023110001000000000b110000100000000f1011000000000005101010000000001510100100000000031010001000000017101000010000002f100101000000000b10001100))

private theorem key301994272_slice1 : cauchyMapAt8 301994272 P5Blocks negD2c2Map = poly356 := (CompiledRows.P5Check 301994272).trans (by decide +kernel)

private def poly357 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xf010000200000001f0100001100000007002100000000000f00200100000000040020001000000017002000010000002f001110000000000f001101000000002f001100100000002700101100000000040010101000000047001010010000000b001002000000002300100110000000170010010100000004001000200000002f0010001100000017000120000000002f000111000000002f000110100000002f000101100000001700010020000000070000210000000017000020010000000f000012000000000f000011100000002f000011010000001f000010110000000f0000021000000007000001200000001f000001110000000700000021) ++ (wordPoly (nat_lit 32) (nat_lit 0x310101000000000171010010000000017101000010000002f100110000000002f1001001000000027100011000000002f1000100100000027100001100000001f1000001100000007030000000000002302100000000000170201000000000027020010000000002702000100000000170200001000000017020000010000000f012000000000002f01110000000000470110100000000047011001000000002b0110001000000047011000010000002f010110000000002f010101000000002f010100100000001f0100200000000047010011000000002f010010100000002f01001001000000170100020000000037010001100000002f01000101) ++ wordPoly (nat_lit 8) (nat_lit 0xf1200000000000013111000000000002f1101000000000027110010000000002f1100010000000017110000100000002f110000010000000f10110000)))

private theorem key301994272_slice2 : cauchyMapAt8 301994272 l5Blocks negL5Map = poly357 := (CompiledRows.l5Check 301994272).trans (by decide +kernel)

private theorem key301994272_slice3 : cauchyMapAt8 301994272 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994272).trans (by decide +kernel)

private def poly358 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x60001100010000001c001011000000000b001010100000000c001010010000001b001001100000003c001001010000002f0010001100000030001000020000003000021000000000180002010000000030000200100000000c00012000000000600001110000000090000110010000002400010200000000480001011000000048000101010000000b00010020000000600001001100000010000021000000000c0000200100000020000012000000000800001110000000600000110100000030000010020000001000000210000000240000020100000003000001200000003000000111000000180000010200000003000000210000001800000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x3100000200000001810000002000000100300000000000010021000000000005402010000000000180200100000000050020001000000000f0200001000000054020000010000003c01110000000000140110100000000016011001000000002301100010000000420110000100000030010200000000004801011000000000a801010100000000900101000100000008010020000000005801001100000000480100100100000030010002000000000801000110000000a80100010100000010010000110000003001000002000000010020010000000005002000010000001800120000000000100011100000000034001101000000002700110010) ++ wordPoly (nat_lit 18) (nat_lit 0x201200000000000002111000000000003c11010000000000181100100000000028110001000000003c11000001000000031010010000000003101000100000000b10100001000000181002000000000018100110000000001810010100000000481001000100000018100011000000000710001010000000181000100100000008100001100000001810000101)))

private theorem key301994272_sum : mergeRows8 32 [poly355, poly356, poly357, poly3] = poly358 := by decide +kernel

private theorem key301994272_sign : coefficientCheck8 poly358 = true := by decide +kernel

private theorem key301994272 : checkKey 301994272 = true :=
  checkSlices key301994272_slice0 key301994272_slice1 key301994272_slice2 key301994272_slice3 key301994272_sum key301994272_sign

private def poly359 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x6c110000000000002410100000000000481001000000000048100010000000004810000100000000381000001000000030100000010000006c02000000000000ba011000000000009001010000000000d801001000000000d801000100000000e001000010000000600100000100000012002000000000006000110000000000540010100000000084001001000000004c00100010000000600010000100000090000110000000004800010100000000a80001001000000024000020000000009000001100000000600000101000000060000010010000002400000200000000a000000110000000300000010100000024000000200000005400000011)

private theorem key301994273_slice0 : cauchyMapAt8 301994273 c4Blocks d2c3Map = poly359 := (CompiledRows.c4Check 301994273).trans (by decide +kernel)

private def poly360 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x17101000000000002f100001000000002f011000000000005f010010000000005f010000100000002f001001000000003f001000100000001f000010100000000f00000110)

private theorem key301994273_slice1 : cauchyMapAt8 301994273 P5Blocks negD2c2Map = poly360 := (CompiledRows.P5Check 301994273).trans (by decide +kernel)

private def poly361 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x2f1100000000000017101000000000002f100010000000002f10000010000000170200000000000047011000000000002f010010000000002f010001000000003f010000100000001700200000000000470010100000000017001001000000004f0010001000000017000020000000002f000011000000003f000010100000002f000001100000002700000020)

private theorem key301994273_slice2 : cauchyMapAt8 301994273 l5Blocks negL5Map = poly361 := (CompiledRows.l5Check 301994273).trans (by decide +kernel)

private theorem key301994273_slice3 : cauchyMapAt8 301994273 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994273).trans (by decide +kernel)

private def poly362 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x3c110000000000000b10100000000000481001000000000018100010000000001810000100000000081000001000000030100000010000005402000000000000420110000000000090010100000000004801001000000000a80100010000000040010000100000006001000001000000050020000000000060001100000000000c001010000000003c001001000000004300100010000000600010000100000090000110000000004800010100000000a8000100100000000c000020000000006000001100000000600000100100000024000002000000006000000110000000300000010100000003000000200000005400000011)

private theorem key301994273_sum : mergeRows8 32 [poly359, poly360, poly361, poly3] = poly362 := by decide +kernel

private theorem key301994273_sign : coefficientCheck8 poly362 = true := by decide +kernel

private theorem key301994273 : checkKey 301994273 = true :=
  checkSlices key301994273_slice0 key301994273_slice1 key301994273_slice2 key301994273_slice3 key301994273_sum key301994273_sign

private theorem batch123 : Checked [301994274] := checkedRun (by decide +kernel)

private def poly363 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x18110000000000000a101000000000000c100100000000001810001000000000081000010000000010100000100000000c10000001000000180200000000000026011000000000002401010000000000480100100000000018010001000000002c0100001000000024010000010000000400200000000000140011000000000020001010000000000c0010010000000010001000100000001e0010000100000024000110000000000c000101000000002400010010000000180000200000000018000011000000002000001010000000240000100100000010000001100000000c0000010100000008000000200000001800000011)

private theorem key301994288_slice0 : cauchyMapAt8 301994288 c4Blocks d2c3Map = poly363 := (CompiledRows.c4Check 301994288).trans (by decide +kernel)

private def poly364 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x31010000000000007100001000000000b011000000000001701001000000000170100001000000007001001000000000b00100010)

private theorem key301994288_slice1 : cauchyMapAt8 301994288 P5Blocks negD2c2Map = poly364 := (CompiledRows.P5Check 301994288).trans (by decide +kernel)

private def poly365 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x71100000000000003101000000000000710001000000000071000001000000007020000000000000f011000000000000f0100100000000007010001000000000f0100001000000003002000000000000f0010100000000003001001000000000f00100010000000070000200000000007000011000000000f0000101000000007000001100000000700000020)

private theorem key301994288_slice2 : cauchyMapAt8 301994288 l5Blocks negL5Map = poly365 := (CompiledRows.l5Check 301994288).trans (by decide +kernel)

private theorem key301994288_slice3 : cauchyMapAt8 301994288 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994288).trans (by decide +kernel)

private def poly366 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x101100000000000002101000000000000c10010000000000101000100000000008100000100000000c1000000100000010020000000000000a0110000000000024010100000000002001001000000000100100010000000004010000100000002401000001000000140011000000000010001010000000000b001000100000001e0010000100000024000110000000000c000101000000002400010010000000100000200000000010000011000000001000001010000000240000100100000008000001100000000c000001010000001800000011)

private theorem key301994288_sum : mergeRows8 32 [poly363, poly364, poly365, poly3] = poly366 := by decide +kernel

private theorem key301994288_sign : coefficientCheck8 poly366 = true := by decide +kernel

private theorem key301994288 : checkKey 301994288 = true :=
  checkSlices key301994288_slice0 key301994288_slice1 key301994288_slice2 key301994288_slice3 key301994288_sum key301994288_sign

private theorem batch125 : Checked [301994289] := checkedRun (by decide +kernel)

private def poly367 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7801110001000000a60110020000000114011001010000003c011000020000004801020100000000d801010200000000d8010101010000004801000300000000d801000201000000480100010200000008002200000000001800210100000000180021000100000016002002000000002a002001010000000c002000020000004e0012010000000024001200010000009800110200000000f00011010100000030001100020000003a00100300000000ae001002010000006000100102000000480002020000000048000201010000004800010300000000d80001020100000048000101020000000c0000040000000048000003010000004800000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x9011010001000000c81100020000000120110001010000003011000002000000021021000000000001102001000000002a1012000000000098101101000000006c101100010000005e101002000000009c10100101000000241010000200000078100201000000004810020001000000e410010200000001681001010100000048100100020000004c10000300000000e41000020100000078100001020000000c0220000000000024021100000000005a0210010000000036021000010000004802010100000000480200020000000048020001010000001001210000000000240120010000000024012000010000001e01120000000000d801110100) ++ wordPoly (nat_lit 24) (nat_lit 0xc2200000000000008211000000000002421010000000000342100010000000024210000010000000c201100000000000a2010010000000006201000010000001820020000000000542001010000000048200100010000003020000200000000542000010100000018200000020000002612100000000000241201000000000060120001000000002412000001000000021120000000000050111100000000008c11100100000000601110000100000030110200000000012011010100)))

private theorem key301994496_slice0 : cauchyMapAt8 301994496 c4Blocks d2c3Map = poly367 := (CompiledRows.c4Check 301994496).trans (by decide +kernel)

private def poly368 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x47111001000000002f111000010000005f1101010000000047110002000000005f11000101000000021021000000000002102001000000000b1012000000000043101101000000002f101100010000002d10100200000000531010010100000017101000020000002f100201000000006b100102000000008f1001010100000023100003000000006b100002010000002f1000010200000023021001000000004f0111010000000059011002000000007701100101000000030021010000000001002002000000000500200101000000170012010000000047001102000000005f0011010100000023001003000000006b001002010000002f00100102) ++ wordPoly (nat_lit 12) (nat_lit 0x5211000000000000b210001000000000320110000000000052010010000000005201000010000000b2001010000000007200002000000000b200001010000000b12100000000000171200010000000002112000000000001f11110000))

private theorem key301994496_slice1 : cauchyMapAt8 301994496 P5Blocks negD2c2Map = poly368 := (CompiledRows.P5Check 301994496).trans (by decide +kernel)

private def poly369 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5f100002010000002f100001020000000b02200000000000230210010000000017020002000000000f0121000000000027012001000000002f012000010000004f011101000000004701100200000000770110010100000047010102000000001701000300000000470100020100000003002200000000001700210100000000170021000100000017002002000000002f00200101000000170020000200000017001201000000003f001102000000005f00110101000000170010030000000047001002010000002f00100102000000170002020000000017000103000000004700010201000000030000040000000017000003010000001700000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x32110000000000017210100000000001f210001000000001721000001000000072011000000000003201001000000001720020000000000472001010000000047200100010000002720000200000000472000010100000017200000020000000f12100000000000171200010000000003112000000000002f11110000000000571110010000000047111000010000005f110101000000004f110002000000005f110001010000000310210000000000171012000000000067101101000000005f10110001000000431010020000000077101001010000002f101000020000002f100201000000005f100102000000008f100101010000001f10000300) ++ wordPoly (nat_lit 1) (nat_lit 0x322000000)))

private theorem key301994496_slice2 : cauchyMapAt8 301994496 l5Blocks negL5Map = poly369 := (CompiledRows.l5Check 301994496).trans (by decide +kernel)

private theorem key301994496_slice3 : cauchyMapAt8 301994496 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994496).trans (by decide +kernel)

private def poly370 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1e0112000000000038011101000000007801110001000000040110020000000024011001010000003c0110000200000048010201000000009001010200000000d8010101010000003001000300000000900100020100000048010001020000000400220000000000030021010000000003002002000000000b002001010000000b002000020000001e0012010000000024001200010000001000110200000000300011010100000030001100020000000100100300000000050010020100000030000202000000004800020101000000300001030000000090000102010000004800010102000000080000040000000030000003010000003000000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x301200010000000024120000010000001311100100000000171110000100000030110200000000006011010100000000901101000100000030110002000000006011000101000000301100000200000006101200000000001310110100000000231011000100000013101002000000002f1010010100000023101000020000001810020100000000481002000100000018100102000000004810010101000000481001000200000008100003000000001810000201000000181000010200000024021100000000001202100100000000360210000100000048020101000000003002000200000000480200010100000003012001000000000b01200001) ++ wordPoly (nat_lit 7) (nat_lit 0x82200000000000001211000000000000c2101000000000008210001000000000c210000010000000a121000000000002412010000)))

private theorem key301994496_sum : mergeRows8 32 [poly367, poly368, poly369, poly3] = poly370 := by decide +kernel

private theorem key301994496_sign : coefficientCheck8 poly370 = true := by decide +kernel

private theorem key301994496 : checkKey 301994496 = true :=
  checkSlices key301994496_slice0 key301994496_slice1 key301994496_slice2 key301994496_slice3 key301994496_sum key301994496_sign

private def poly371 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7801110000000001140110010000000034011000100000007801100001000000d8010101000000004801010010000000d80100020000000090010001100000009001000101000000240100001100000018002100000000002a00200100000000060020001000000018002000010000002400120000000000f00011010000000030001100100000006000110001000000ae001002000000005600100110000000c000100101000000300010001100000048000201000000001800020010000000d8000102000000009000010110000000900001010100000024000100110000004800000300000000640000021000000090000002010000006000000111) ++ wordPoly (nat_lit 28) (nat_lit 0x2421000000000000062010000000000048200100000000005420000100000000042000001000000030200000010000002412000000000000601110000000000090110100000000012011000100000000301100001000000060110000010000006c101100000000009c1010010000000014101000100000004810100001000000481002000000000168100101000000003c100100100000009010010001000000e4100002000000005c10000110000000f01000010100000030100000110000003602100000000000480200010000000018020000100000002401200000))

private theorem key301994497_slice0 : cauchyMapAt8 301994497 c4Blocks d2c3Map = poly371 := (CompiledRows.c4Check 301994497).trans (by decide +kernel)

private def poly372 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x5201000000000000b200001000000002f111000000000005f110001000000002f10110000000000531010010000000009101000100000002f101000010000008f100101000000006b100002000000000f100001100000005f10000101000000770110010000000027011000100000002f01000110000000050020010000000001002000100000005f001101000000001f001100100000006b0010020000000039001001100000005f0010010100000017001000110000002f0001011000000023000002100000001700000111)

private theorem key301994497_slice1 : cauchyMapAt8 301994497 P5Blocks negD2c2Map = poly372 := (CompiledRows.P5Check 301994497).trans (by decide +kernel)

private def poly373 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x47111000000000005f110001000000001f110000100000005f1011000000000077101001000000005f101000010000008f100101000000002f100100100000005f1000020000000037100001100000005f1000010100000017100000110000002f012000000000007701100100000000270110001000000047010002000000002f0100011000000017002100000000002f002001000000002f002000010000005f001101000000001f0011001000000047001002000000002f001001100000005f00100101000000170010001100000047000102000000002f00010110000000170000030000000027000002100000002f000002010000001700000111) ++ wordPoly (nat_lit 4) (nat_lit 0x1721000000000000472001000000000047200001000000002f20000001))

private theorem key301994497_slice2 : cauchyMapAt8 301994497 l5Blocks negL5Map = poly373 := (CompiledRows.l5Check 301994497).trans (by decide +kernel)

private theorem key301994497_slice3 : cauchyMapAt8 301994497 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994497).trans (by decide +kernel)

private def poly374 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480200010000000018020000100000000b01200000000000780111000000000024011001000000001b011000100000007801100001000000d801010100000000480101001000000090010002000000003001000110000000900100010100000024010000110000000b0020010000000004002000100000001700200001000000240012000000000030001101000000000f001100100000006000110001000000050010020000000013001001100000004800020100000000180002001000000090000102000000003000010110000000900001010100000024000100110000003000000300000000180000021000000060000002010000003000000111) ++ wordPoly (nat_lit 21) (nat_lit 0xc21000000000000042000001000000024120000000000001711100000000000901101000000000060110001000000001011000010000000601100000100000023101100000000002f101001000000000a101000100000004710100001000000481002000000000048100101000000000c10010010000000901001000100000018100002000000001410000110000000301000010100000018100000110000003602100000))

private theorem key301994497_sum : mergeRows8 32 [poly371, poly372, poly373, poly3] = poly374 := by decide +kernel

private theorem key301994497_sign : coefficientCheck8 poly374 = true := by decide +kernel

private theorem key301994497 : checkKey 301994497 = true :=
  checkSlices key301994497_slice0 key301994497_slice1 key301994497_slice2 key301994497_slice3 key301994497_sum key301994497_sign

private def poly375 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x1820000000000000301100000000000024101000000000004810010000000000781000010000000030100000100000003c01100000000000480100010000000024010000100000000c0020000000000030001100000000006000100100000000300010001000000048000101000000002400010010000000480000020000000060000001100000000c00000020)

private theorem key301994498_slice0 : cauchyMapAt8 301994498 c4Blocks d2c3Map = poly375 := (CompiledRows.c4Check 301994498).trans (by decide +kernel)

private def poly376 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17101000000000002f100001000000002f0010010000000017001000100000001700000110)

private theorem key301994498_slice1 : cauchyMapAt8 301994498 P5Blocks negD2c2Map = poly376 := (CompiledRows.P5Check 301994498).trans (by decide +kernel)

private def poly377 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x17200000000000002f101000000000002f10000100000000171000001000000017002000000000002f001001000000001700100010000000170000020000000017000001100000000300000020)

private theorem key301994498_slice2 : cauchyMapAt8 301994498 l5Blocks negL5Map = poly377 := (CompiledRows.l5Check 301994498).trans (by decide +kernel)

private theorem key301994498_slice3 : cauchyMapAt8 301994498 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994498).trans (by decide +kernel)

private def poly378 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x301100000000000023101000000000004810010000000000181000010000000018100000100000003c01100000000000480100010000000024010000100000000b00200000000000300011000000000048000101000000002400010010000000300000020000000030000001100000000800000020)

private theorem key301994498_sum : mergeRows8 32 [poly375, poly376, poly377, poly3] = poly378 := by decide +kernel

private theorem key301994498_sign : coefficientCheck8 poly378 = true := by decide +kernel

private theorem key301994498 : checkKey 301994498 = true :=
  checkSlices key301994498_slice0 key301994498_slice1 key301994498_slice2 key301994498_slice3 key301994498_sum key301994498_sign

private def poly379 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x50020001000000024002000010000001e001200000000002800111000000000a800110100000000180011001000000078001100010000003400101100000000360010100100000066001002000000000e00100110000000d80010010100000014001000110000003c001000020000001800021000000000300002010000000018000200100000006c0001110000000048000110010000006c0001020000000054000101100000009000010101000000300001001100000030000012000000006c00001101000000180000100200000018000003000000001c000002100000006c00000201000000380000011100000030000001020000000c00000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x48100010010000007c100002000000002410000110000000d810000101000000201000001100000030100000020000002e021000000000002402010000000000180200100000000048020001000000000c0200001000000024020000010000001a0120000000000078011100000000003a01101000000000c6011001000000001c01100010000000a80110000100000018010200000000004801011000000000d801010100000000300101001000000048010100010000007c01001100000000480100100100000078010002000000004801000110000000d8010001010000002801000011000000180100000200000010002100000000002200200100) ++ wordPoly (nat_lit 25) (nat_lit 0x1821000000000000082010000000000024200100000000003420000100000000032000001000000024200000010000003012000000000000581110000000000090110100000000004c11001000000000dc110001000000002c11000010000000901100000100000002102000000000005010110000000000061010100000000080101001000000000710100010000000601010000100000030100200000000004810011000000000d810010100000000301001001000000090100100010000004c10001100)))

private theorem key301994512_slice0 : cauchyMapAt8 301994512 c4Blocks d2c3Map = poly379 := (CompiledRows.c4Check 301994512).trans (by decide +kernel)

private def poly380 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x5101010000000003b1010010000000003101000100000002f101000010000005f100101000000000b100011000000003b1000020000000004100001100000005f100001010000000b021000000000001702001000000000170200001000000002012000000000000f0111000000000059011001000000000b0110001000000017011000010000002f010110000000002f0101001000000023010011000000002f0100100100000023010001100000001f01000011000000010020010000000002002000100000003f001101000000000f001100100000000b001011000000003b001002000000000d001001100000005f001001010000000f00100011) ++ wordPoly (nat_lit 8) (nat_lit 0x5201000000000000b2000010000000023111000000000000b110010000000003b110001000000000b1100001000000002102000000000001f10110000))

private theorem key301994512_slice1 : cauchyMapAt8 301994512 P5Blocks negD2c2Map = poly380 := (CompiledRows.P5Check 301994512).trans (by decide +kernel)

private def poly381 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1f011100000000002b0110100000000053011001000000001b011000100000002f011000010000002f010101000000002f0100110000000027010002000000001f010001100000002f010001010000000f00210000000000230020010000000004002000100000002f002000010000001f001110000000002f001101000000001f001100100000001b001011000000002f001010010000002700100200000000170010011000000047001001010000001f001000110000002f0001110000000017000102000000002f000101100000000f000012000000002f0000110100000007000003000000000f0000021000000017000002010000001f00000111) ++ wordPoly (nat_lit 29) (nat_lit 0x721000000000000032010000000000017200100000000001f2000010000000017200000010000000f1200000000000027111000000000002f110100000000002711001000000000471100010000000017110000100000002f1100000100000003102000000000002f1011000000000003101010000000004f1010010000000047101000010000002f100110000000002f100101000000002f1001001000000027100011000000002f10001001000000271000020000000027100001100000002f100001010000001f10000011000000130210000000000017020001000000001b01200000))

private theorem key301994512_slice2 : cauchyMapAt8 301994512 l5Blocks negL5Map = poly381 := (CompiledRows.l5Check 301994512).trans (by decide +kernel)

private theorem key301994512_slice3 : cauchyMapAt8 301994512 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994512).trans (by decide +kernel)

private def poly382 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3002001000000000b002000010000001e0012000000000008001110000000003800110100000000170011001000000078001100010000000c0010110000000006001010010000000200100200000000170010011000000030001001010000001b001000110000003c001000020000001800021000000000300002010000000018000200100000003c000111000000004800011001000000540001020000000024000101100000009000010101000000300001001100000020000012000000003c00001101000000180000100200000010000003000000000c000002100000005400000201000000180000011100000030000001020000000c00000012) ++ (wordPoly (nat_lit 32) (nat_lit 0xb1010001000000017101000010000003010020000000000181001100000000048100101000000009010010001000000181000110000000018100010010000001810000200000000481000010100000030100000020000000e02100000000000240201000000000030020001000000000b02000010000000240200000100000048011100000000000e0110100000000018011001000000000b01100010000000600110000100000018010200000000001801011000000000a80101010000000048010100010000002801001100000000180100100100000050010002000000000401000110000000a80100010100000008010000110000001801000002) ++ wordPoly (nat_lit 15) (nat_lit 0x102100000000000001201000000000000c20010000000000082000010000000003200000100000000c2000000100000020120000000000000c111000000000006011010000000000181100100000000058110001000000000811000010000000601100000100000003101010000000000b10100100)))

private theorem key301994512_sum : mergeRows8 32 [poly379, poly380, poly381, poly3] = poly382 := by decide +kernel

private theorem key301994512_sign : coefficientCheck8 poly382 = true := by decide +kernel

private theorem key301994512 : checkKey 301994512 = true :=
  checkSlices key301994512_slice0 key301994512_slice1 key301994512_slice2 key301994512_slice3 key301994512_sum key301994512_sign

private def poly383 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x24200000000000009011000000000000601010000000000090100100000000004810001000000000d810000100000000501000001000000060100000010000002402000000000000a80110000000000048010100000000004801001000000000d80100010000000078010000100000003001000001000000240020000000000078001100000000003600101000000000d800100100000000480010001000000078001000010000004800011000000000900001010000000078000100100000006c00001100000000200000101000000030000010010000006c00000200000000a800000110000000600000010100000010000000200000003c00000011)

private theorem key301994513_slice0 : cauchyMapAt8 301994513 c4Blocks d2c3Map = poly383 := (CompiledRows.c4Check 301994513).trans (by decide +kernel)

private def poly384 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x2f101000000000005f1000010000000017011000000000002f010010000000002f010000100000005f0010010000000037001000100000000f000010100000001f00000110)

private theorem key301994513_slice1 : cauchyMapAt8 301994513 P5Blocks negD2c2Map = poly384 := (CompiledRows.P5Check 301994513).trans (by decide +kernel)

private def poly385 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x17200000000000002f1100000000000047101000000000002f100010000000002f100001000000003f100000100000002f011000000000002f010001000000000f010000100000002f002000000000002f00101000000000470010010000000047001000100000002f000011000000000f0000101000000017000002000000003f000001100000000f00000020)

private theorem key301994513_slice2 : cauchyMapAt8 301994513 l5Blocks negL5Map = poly385 := (CompiledRows.l5Check 301994513).trans (by decide +kernel)

private theorem key301994513_slice3 : cauchyMapAt8 301994513 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994513).trans (by decide +kernel)

private def poly386 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0xc2000000000000060110000000000001710100000000000901001000000000018100010000000004810000100000000101000001000000060100000010000002402000000000000600110000000000048010100000000001801001000000000a801000100000000380100001000000030010000010000000b00200000000000780011000000000006001010000000003000100100000000370010001000000078001000010000004800011000000000900001010000000078000100100000003c0000110000000030000010010000005400000200000000480000011000000060000001010000003c00000011)

private theorem key301994513_sum : mergeRows8 32 [poly383, poly384, poly385, poly3] = poly386 := by decide +kernel

private theorem key301994513_sign : coefficientCheck8 poly386 = true := by decide +kernel

private theorem key301994513 : checkKey 301994513 = true :=
  checkSlices key301994513_slice0 key301994513_slice1 key301994513_slice2 key301994513_slice3 key301994513_sum key301994513_sign

private theorem batch131 : Checked [301994514] := checkedRun (by decide +kernel)

private def poly387 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30110000000000002610100000000000241001000000000030100010000000003010000100000000201000001000000024100000010000000c020000000000002e011000000000002401010000000000300100100000000030010001000000001c0100001000000024010000010000000c00200000000000240011000000000028001010000000002c00100100000000140010001000000036001000010000002400011000000000240001010000000024000100100000000c000020000000003000001100000000100000101000000024000010010000000c000002000000002000000110000000240000010100000004000000200000001800000011) ++ wordPoly (nat_lit 1) (nat_lit 0xc20000000))

private theorem key301994528_slice0 : cauchyMapAt8 301994528 c4Blocks d2c3Map = poly387 := (CompiledRows.c4Check 301994528).trans (by decide +kernel)

private def poly388 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xb1010000000000017100001000000000b011000000000001701001000000000170100001000000017001001000000000b00100010)

private theorem key301994528_slice1 : cauchyMapAt8 301994528 P5Blocks negD2c2Map = poly388 := (CompiledRows.P5Check 301994528).trans (by decide +kernel)

private def poly389 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x3200000000000000f110000000000000f101000000000000f1000100000000007100001000000000f100000100000000302000000000000130110000000000007010010000000000f0100010000000007010000100000000b0020000000000013001010000000000f00100100000000130010001000000003000020000000000f00001100000000070000101000000003000002000000000f000001100000000300000020)

private theorem key301994528_slice2 : cauchyMapAt8 301994528 l5Blocks negL5Map = poly389 := (CompiledRows.l5Check 301994528).trans (by decide +kernel)

private theorem key301994528_slice3 : cauchyMapAt8 301994528 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994528).trans (by decide +kernel)

private def poly390 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x82000000000000020110000000000000a101000000000002410010000000000201000100000000010100001000000001010000010000000241000000100000008020000000000000e01100000000000240101000000000010010010000000002001000100000000030100001000000024010000010000002400110000000000140010100000000004001001000000000b00100010000000360010000100000024000110000000002400010100000000240001001000000008000020000000002000001100000000080000101000000024000010010000000800000200000000100000011000000024000001010000001800000011)

private theorem key301994528_sum : mergeRows8 32 [poly387, poly388, poly389, poly3] = poly390 := by decide +kernel

private theorem key301994528_sign : coefficientCheck8 poly390 = true := by decide +kernel

private theorem key301994528 : checkKey 301994528 = true :=
  checkSlices key301994528_slice0 key301994528_slice1 key301994528_slice2 key301994528_slice3 key301994528_sum key301994528_sign

private theorem batch133 : Checked [301994529] := checkedRun (by decide +kernel)

private def poly391 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x210200000000000301011000000000052101001000000003c101000010000001810020000000000901001010000000048100100010000006410000200000000901000010100000018100000020000000c012000000000001c0111000000000046011001000000002a011000010000003001010100000000300100020000000030010001010000000800210000000000120020010000000012002000010000000c001200000000005400110100000000300011000100000040001002000000006c001001010000001800100002000000180002010000000048000102000000004800010101000000180000030000000048000002010000001800000102) ++ wordPoly (nat_lit 9) (nat_lit 0x182100000000000006201000000000002420010000000000342000010000000024200000010000002e11100000000000241101000000000060110001000000002411000001))

private theorem key301994752_slice0 : cauchyMapAt8 301994752 c4Blocks d2c3Map = poly391 := (CompiledRows.c4Check 301994752).trans (by decide +kernel)

private def poly392 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x5201000000000000b200001000000000b11100000000000171100010000000002102000000000000f10110000000000251010010000000017101000010000002f1001010000000023100002000000002f100001010000001b011001000000001f0011010000000023001002000000002f00100101)

private theorem key301994752_slice1 : cauchyMapAt8 301994752 P5Blocks negD2c2Map = poly392 := (CompiledRows.P5Check 301994752).trans (by decide +kernel)

private def poly393 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x721000000000000032010000000000017200100000000001f2000010000000017200000010000001311100000000000171100010000000003102000000000001f1011000000000037101001000000002f101000010000002f1001010000000027100002000000002f100001010000000b012000000000001b011001000000000f010002000000000700210000000000130020010000000017002000010000001f001101000000001b001002000000002f00100101000000170001020000000007000003000000001700000201)

private theorem key301994752_slice2 : cauchyMapAt8 301994752 l5Blocks negL5Map = poly393 := (CompiledRows.l5Check 301994752).trans (by decide +kernel)

private theorem key301994752_slice3 : cauchyMapAt8 301994752 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994752).trans (by decide +kernel)

private def poly394 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc200000010000000e111000000000002411010000000000301100010000000024110000010000000b101001000000000b101000010000001810020000000000301001010000000048100100010000001810000200000000301000010100000018100000020000001c011100000000000e011001000000002a01100001000000300101010000000020010002000000003001000101000000010020010000000005002000010000000c00120000000000140011010000000030001100010000000c001001010000001800100002000000180002010000000030000102000000004800010101000000100000030000000030000002010000001800000102) ++ wordPoly (nat_lit 4) (nat_lit 0x102100000000000003201000000000000c200100000000000820000100))

private theorem key301994752_sum : mergeRows8 32 [poly391, poly392, poly393, poly3] = poly394 := by decide +kernel

private theorem key301994752_sign : coefficientCheck8 poly394 = true := by decide +kernel

private theorem key301994752 : checkKey 301994752 = true :=
  checkSlices key301994752_slice0 key301994752_slice1 key301994752_slice2 key301994752_slice3 key301994752_sum key301994752_sign

private def poly395 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x242000000000000024110000000000003c1010000000000048100100000000009010000100000000181000001000000030100000010000002a0110000000000030010001000000001001000010000000120020000000000030001100000000006c0010010000000014001000100000003000100001000000480001010000000018000100100000004800000200000000300000011000000030000001010000000c00000011)

private theorem key301994753_slice0 : cauchyMapAt8 301994753 c4Blocks d2c3Map = poly395 := (CompiledRows.c4Check 301994753).trans (by decide +kernel)

private def poly396 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17101000000000002f100001000000002f001001000000000f001000100000000f00000110)

private theorem key301994753_slice1 : cauchyMapAt8 301994753 P5Blocks negD2c2Map = poly396 := (CompiledRows.P5Check 301994753).trans (by decide +kernel)

private def poly397 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x17200000000000002f101000000000002f100001000000000f1000001000000017002000000000002f001001000000000f0010001000000017000002000000000f00000110)

private theorem key301994753_slice2 : cauchyMapAt8 301994753 l5Blocks negL5Map = poly397 := (CompiledRows.l5Check 301994753).trans (by decide +kernel)

private theorem key301994753_slice3 : cauchyMapAt8 301994753 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994753).trans (by decide +kernel)

private def poly398 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xc2000000000000024110000000000000b1010000000000048100100000000003010000100000000081000001000000030100000010000002a0110000000000030010001000000001001000010000000050020000000000030001100000000000c001001000000000b001000100000003000100001000000480001010000000018000100100000003000000200000000100000011000000030000001010000000c00000011)

private theorem key301994753_sum : mergeRows8 32 [poly395, poly396, poly397, poly3] = poly398 := by decide +kernel

private theorem key301994753_sign : coefficientCheck8 poly398 = true := by decide +kernel

private theorem key301994753 : checkKey 301994753 = true :=
  checkSlices key301994753_slice0 key301994753_slice1 key301994753_slice2 key301994753_slice3 key301994753_sum key301994753_sign

private theorem batch136 : Checked [301994754] := checkedRun (by decide +kernel)

private def poly399 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x182000000000000018110000000000002e101000000000002410010000000000181000100000000048100001000000001010000010000000241000000100000012011000000000000c010100000000000801001000000000180100010000000004010000100000000c010000010000000c002000000000001c001100000000001000101000000000340010010000000008001000100000002a001000010000000c0001100000000024000101000000000c0001001000000018000011000000000c000010010000001800000200000000100000011000000024000001010000000800000011)

private theorem key301994768_slice0 : cauchyMapAt8 301994768 c4Blocks d2c3Map = poly399 := (CompiledRows.c4Check 301994768).trans (by decide +kernel)

private def poly400 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xb10100000000000171000010000000003011000000000000701001000000000070100001000000017001001000000000300100010)

private theorem key301994768_slice1 : cauchyMapAt8 301994768 P5Blocks negD2c2Map = poly400 := (CompiledRows.P5Check 301994768).trans (by decide +kernel)

private def poly401 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x7200000000000000711000000000000131010000000000007100010000000000f100001000000000710000010000000070110000000000007010001000000000b00200000000000070010100000000013001001000000000700100010000000070000110000000007000002000000000700000110)

private theorem key301994768_slice2 : cauchyMapAt8 301994768 l5Blocks negL5Map = poly401 := (CompiledRows.l5Check 301994768).trans (by decide +kernel)

private theorem key301994768_slice3 : cauchyMapAt8 301994768 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301994768).trans (by decide +kernel)

private def poly402 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x102000000000000010110000000000000e101000000000002410010000000000101000100000000020100001000000000810000010000000241000000100000006011000000000000c01010000000000100100010000000003010000100000000c010000010000001c001100000000000800101000000000080010010000000003001000100000002a001000010000000c0001100000000024000101000000000c0001001000000010000011000000000c000010010000001000000200000000080000011000000024000001010000000800000011)

private theorem key301994768_sum : mergeRows8 32 [poly399, poly400, poly401, poly3] = poly402 := by decide +kernel

private theorem key301994768_sign : coefficientCheck8 poly402 = true := by decide +kernel

private theorem key301994768 : checkKey 301994768 = true :=
  checkSlices key301994768_slice0 key301994768_slice1 key301994768_slice2 key301994768_slice3 key301994768_sum key301994768_sign

private theorem batch138 : Checked [301994769] := checkedRun (by decide +kernel)

private def poly403 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xc2000000000000012101000000000000c1001000000000020100001000000000c100000010000000400200000000000080011000000000014001001000000000c001000010000000c000101000000000c000002000000000c00000101)

private theorem key301995008_slice0 : cauchyMapAt8 301995008 c4Blocks d2c3Map = poly403 := (CompiledRows.c4Check 301995008).trans (by decide +kernel)

private def poly404 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31010000000000007100001000000000700100100)

private theorem key301995008_slice1 : cauchyMapAt8 301995008 P5Blocks negD2c2Map = poly404 := (CompiledRows.P5Check 301995008).trans (by decide +kernel)

private def poly405 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x32000000000000007101000000000000710000100000000030020000000000007001001000000000300000200)

private theorem key301995008_slice2 : cauchyMapAt8 301995008 l5Blocks negL5Map = poly405 := (CompiledRows.l5Check 301995008).trans (by decide +kernel)

private theorem key301995008_slice3 : cauchyMapAt8 301995008 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301995008).trans (by decide +kernel)

private def poly406 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x82000000000000006101000000000000c1001000000000010100001000000000c10000001000000080011000000000004001001000000000c001000010000000c0001010000000008000002000000000c00000101)

private theorem key301995008_sum : mergeRows8 32 [poly403, poly404, poly405, poly3] = poly406 := by decide +kernel

private theorem key301995008_sign : coefficientCheck8 poly406 = true := by decide +kernel

private theorem key301995008 : checkKey 301995008 = true :=
  checkSlices key301995008_slice0 key301995008_slice1 key301995008_slice2 key301995008_slice3 key301995008_sum key301995008_sign

private theorem batch140 : Checked [301995009] := checkedRun (by decide +kernel)

private def poly407 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x900210010100000018021000020000004802010200000000480201010100000024020003000000006c02000201000000240200010200000020012101000000000c012100010000001a012002000000002a012001010000000c0120000200000060011102000000006c01110101000000300110030000000090011002010000004801100102000000180101030000000048010102010000000601000400000000240100030100000024010002020000000c002102000000000c00210101000000060020030000000012002002010000000c002001020000000c001103000000002400110201000000040010040000000018001003010000001800100202) ++ wordPoly (nat_lit 15) (nat_lit 0x404100000000000060400010000000006032000000000000c03110000000000300310010000000018031000010000001803010100000000240300020000000024030001010000000c022100000000001a022001000000001202200001000000600211010000000024021100010000006402100200))

private theorem key301998080_slice0 : cauchyMapAt8 301998080 c4Blocks d2c3Map = poly407 := (CompiledRows.c4Check 301998080).trans (by decide +kernel)

private def poly408 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xf031001000000000502200100000000170211010000000023021002000000002f02100101000000070121010000000005012002000000000501200101000000170111020000000023011101010000000f011003000000002f011002010000001701100102)

private theorem key301998080_slice1 : cauchyMapAt8 301998080 P5Blocks negD2c2Map = poly408 := (CompiledRows.P5Check 301998080).trans (by decide +kernel)

private def poly409 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x3032000000000000f031001000000000b0300020000000003022100000000000f022001000000000b02200001000000170211010000000027021002000000002f0210010100000017020102000000000b02000300000000230200020100000007012101000000000f01200200000000170120010100000017011102000000000f011003000000002f01100201000000030021020000000003002003000000000b00200201)

private theorem key301998080_slice2 : cauchyMapAt8 301998080 l5Blocks negL5Map = poly409 := (CompiledRows.l5Check 301998080).trans (by decide +kernel)

private theorem key301998080_slice3 : cauchyMapAt8 301998080 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998080).trans (by decide +kernel)

private def poly410 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x300210010100000018021000020000003002010200000000480201010100000018020003000000004802000201000000240200010200000010012101000000000c0121000100000004012002000000000c012001010000000c01200002000000300111020000000048011101010000001001100300000000300110020100000030011001020000001801010300000000480101020100000006010004000000002401000301000000240100020200000008002102000000000c00210101000000020020030000000006002002010000000c002001020000000c001103000000002400110201000000040010040000000018001003010000001800100202) ++ wordPoly (nat_lit 15) (nat_lit 0x404100000000000060400010000000002032000000000000c0311000000000010031001000000001803100001000000180301010000000018030002000000002403000101000000080221000000000004022001000000000602200001000000300211010000000024021100010000001802100200))

private theorem key301998080_sum : mergeRows8 32 [poly407, poly408, poly409, poly3] = poly410 := by decide +kernel

private theorem key301998080_sign : coefficientCheck8 poly410 = true := by decide +kernel

private theorem key301998080 : checkKey 301998080 = true :=
  checkSlices key301998080_slice0 key301998080_slice1 key301998080_slice2 key301998080_slice3 key301998080_sum key301998080_sign

private def poly411 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x12020000110000000c012100000000002a01200100000000060120001000000018012000010000006c01110100000000240111001000000090011002000000005001100110000000900110010100000024011000110000004801010200000000480101011000000024010003000000004801000210000000480100020100000036010001110000000c002101000000000400210010000000120020020000000006002001100000001800200101000000060020001100000024001102000000002400110110000000180010030000000020001002100000003000100201000000240010011100000018000102100000000c000003100000001200000211) ++ wordPoly (nat_lit 13) (nat_lit 0x180310000000000024030001000000000c0300001000000012022000000000002402110000000000900210010000000020021000100000003002100001000000480201010000000018020100100000006c0200020000000048020001100000004802000101))

private theorem key301998081_slice0 : cauchyMapAt8 301998081 c4Blocks d2c3Map = poly411 := (CompiledRows.c4Check 301998081).trans (by decide +kernel)

private def poly412 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x2f021001000000000f0210001000000017020001100000000501200100000000010120001000000023011101000000000b011100100000002f0110020000000027011001100000002f011001010000000b0110001100000017010101100000001701000210000000110100011100000001002001100000000b001101100000000f001002100000000b00100111)

private theorem key301998081_slice1 : cauchyMapAt8 301998081 P5Blocks negD2c2Map = poly412 := (CompiledRows.P5Check 301998081).trans (by decide +kernel)

private def poly413 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xb022000000000002f021001000000000f0210001000000023020002000000001702000110000000170120010000000007012000100000002f011002000000002f0110011000000017010002100000000b0020020000000007002001100000000f00100210)

private theorem key301998081_slice2 : cauchyMapAt8 301998081 l5Blocks negL5Map = poly413 := (CompiledRows.l5Check 301998081).trans (by decide +kernel)

private theorem key301998081_slice3 : cauchyMapAt8 301998081 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998081).trans (by decide +kernel)

private def poly414 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x480200010100000012020000110000000c012100000000000c01200100000000030120001000000018012000010000004801110100000000180111001000000030011002000000000701100110000000600110010100000018011000110000004801010200000000300101011000000024010003000000001801000210000000480100020100000024010001110000000c00210100000000040021001000000006002002000000000300200110000000180020010100000006002000110000002400110200000000180011011000000018001003000000003000100201000000180010011100000018000102100000000c000003100000001200000211) ++ wordPoly (nat_lit 11) (nat_lit 0x180310000000000024030001000000000c0300001000000006022000000000002402110000000000300210010000000030021000010000004802010100000000180201001000000048020002000000001802000110))

private theorem key301998081_sum : mergeRows8 32 [poly411, poly412, poly413, poly3] = poly414 := by decide +kernel

private theorem key301998081_sign : coefficientCheck8 poly414 = true := by decide +kernel

private theorem key301998081 : checkKey 301998081 = true :=
  checkSlices key301998081_slice0 key301998081_slice1 key301998081_slice2 key301998081_slice3 key301998081_sum key301998081_sign

private def poly415 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x1802100000000000240200010000000012020000100000000c01200000000000480110010000000024011000100000002401000200000000360100011000000006010000200000000c00200100000000060020001000000018001002000000002400100110000000040010002000000012000002100000000600000120)

private theorem key301998082_slice0 : cauchyMapAt8 301998082 c4Blocks d2c3Map = poly415 := (CompiledRows.c4Check 301998082).trans (by decide +kernel)

private def poly416 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x17011001000000000b0110001000000011010001100000000b00100110)

private theorem key301998082_slice1 : cauchyMapAt8 301998082 P5Blocks negD2c2Map = poly416 := (CompiledRows.P5Check 301998082).trans (by decide +kernel)

private theorem key301998082_slice2 : cauchyMapAt8 301998082 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301998082).trans (by decide +kernel)

private theorem key301998082_slice3 : cauchyMapAt8 301998082 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998082).trans (by decide +kernel)

private def poly417 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x1802100000000000240200010000000012020000100000000c01200000000000300110010000000018011000100000002401000200000000240100011000000006010000200000000c00200100000000060020001000000018001002000000001800100110000000040010002000000012000002100000000600000120)

private theorem key301998082_sum : mergeRows8 32 [poly415, poly416, poly3, poly3] = poly417 := by decide +kernel

private theorem key301998082_sign : coefficientCheck8 poly417 = true := by decide +kernel

private theorem key301998082 : checkKey 301998082 = true :=
  checkSlices key301998082_slice0 key301998082_slice1 key301998082_slice2 key301998082_slice3 key301998082_sum key301998082_sign

private def poly418 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4002100100000000c0021000100000002002011000000001200200200000000020020011000000024002001010000000c0020000200000030001111000000002400111001000000240011020000000024001101100000004800110101000000180011001100000018001012000000003c001011010000001800101002000000100010030000000010001002100000004800100201000000200010011100000030001001020000000c001000120000001800011200000000480001110100000018000102100000003000010111000000060000130000000024000012010000002400001102000000060000031000000018000002110000001200000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x401201000000000340120010000000004012000100000002a012000010000003c01111000000000c00111010000000024011100100000006c011100010000005c011011000000005401101001000000900110020000000038011001100000012001100101000000280110001100000048011000020000007801011100000000480101100100000048010102000000004801010110000000900101010100000030010100110000004801001200000000b4010011010000002401001002000000180100030000000030010002100000006c0100020100000060010001110000004801000102000000120100001200000004002110000000001800210100) ++ wordPoly (nat_lit 25) (nat_lit 0x60400000000000030031000000000001803010000000000180300100000000048030001000000000c0300001000000024030000010000001a0220000000000060021100000000003402101000000000c8021001000000001c0210001000000090021000010000003002011000000000900201010000000018020100100000004802010001000000720200110000000048020010010000006c020002000000003c02000110000000d802000101000000240200001100000024020000020000002001210000)))

private theorem key301998096_slice0 : cauchyMapAt8 301998096 c4Blocks d2c3Map = poly418 := (CompiledRows.c4Check 301998096).trans (by decide +kernel)

private def poly419 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xb012001000000000501200010000000050120000100000017011110000000002f011101000000002f0111001000000023011100010000000f011011000000000b011010010000002f011002000000002f011001100000005f01100101000000270110001100000017011000020000002f0101110000000047010110010000002f010101100000002f0101001100000017010012000000004701001101000000230100100200000017010002100000002f010001110000001101000012000000070021001000000005002001100000000300200011000000170011011000000017001100110000000f001002100000001f001001110000000b00100012) ++ wordPoly (nat_lit 16) (nat_lit 0xf0310000000000017030010000000001703000010000000050220000000000017021100000000000b0210100000000047021001000000001b021000100000002f021000010000002f020110000000002f020100100000003502001100000000470200100100000035020001100000002f020000110000000701210000))

private theorem key301998096_slice1 : cauchyMapAt8 301998096 P5Blocks negD2c2Map = poly419 := (CompiledRows.P5Check 301998096).trans (by decide +kernel)

private def poly420 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x23020002000000001702000110000000470200010100000007012100000000001f012001000000000401200010000000170120000100000017011110000000002f01110100000000170111001000000037011011000000002f011010010000002f011002000000001f011001100000005f011001010000001f011000110000002f010111000000002f010101100000001701001200000000470100110100000017010002100000002f0100011100000007002101000000000b0020020000000004002001100000001700200101000000170011110000000017001101100000000f001012000000002f001011010000000f001002100000001f00100111) ++ wordPoly (nat_lit 10) (nat_lit 0xf0310000000000017030001000000000f0220000000000017021100000000001f021010000000004f021001000000000f021000100000002f021000010000002f020101000000002f02001100))

private theorem key301998096_slice2 : cauchyMapAt8 301998096 l5Blocks negL5Map = poly420 := (CompiledRows.l5Check 301998096).trans (by decide +kernel)

private theorem key301998096_slice3 : cauchyMapAt8 301998096 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998096).trans (by decide +kernel)

private def poly421 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400211000000000100021010000000003002100100000000c00210001000000020020110000000006002002000000000c0020010100000003002000110000000c002000020000001800111100000000240011100100000024001102000000000b00110110000000480011010100000008001012000000000c00101101000000180010100200000010001003000000000f0010021000000048001002010000001f0010011100000030001001020000001800011200000000480001110100000018000102100000003000010111000000060000130000000024000012010000002400001102000000060000031000000018000002110000001200000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x48020100010000000c020011000000004802000200000000110200011000000090020001010000000b02000011000000240200000200000010012100000000000401201000000000080120010000000002012000100000000c012000010000000c01111000000000600111010000000023011100100000004801110001000000140110110000000018011010010000003001100200000000170110011000000060011001010000001f01100011000000300110000200000018010111000000004801010200000000170101011000000090010101010000001801001200000000240100110100000018010003000000006c010002010000004801000102) ++ wordPoly (nat_lit 14) (nat_lit 0x6040000000000001003100000000000180301000000000030030001000000000b03000010000000240300000100000004022000000000003002110000000000080210100000000030021001000000000f02100010000000300210000100000060020101000000001702010010)))

private theorem key301998096_sum : mergeRows8 32 [poly418, poly419, poly420, poly3] = poly421 := by decide +kernel

private theorem key301998096_sign : coefficientCheck8 poly421 = true := by decide +kernel

private theorem key301998096 : checkKey 301998096 = true :=
  checkSlices key301998096_slice0 key301998096_slice1 key301998096_slice2 key301998096_slice3 key301998096_sum key301998096_sign

private def poly422 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6c01000200000000f00100011000000090010001010000001e010000200000005a010000110000000c00210000000000240020010000000006002000100000001800200001000000240011100000000048001101000000003c001100100000003c001011000000000c00101010000000300010100100000048001002000000006000100110000000600010010100000004001000200000003c00100011000000480001110000000018000110100000006000010110000000180001002000000024000012000000002400001110000000480000110100000012000010110000003c00000210000000180000012000000048000001110000000c00000021) ++ wordPoly (nat_lit 19) (nat_lit 0x2403000000000000900210000000000048020100000000004802001000000000d8020001000000006c0200001000000048020000010000002a012000000000006c011100000000005401101000000001200110010000000078011000100000009001100001000000480101100000000090010101000000007801010010000000b40100110000000030010010100000004801001001))

private theorem key301998097_slice0 : cauchyMapAt8 301998097 c4Blocks d2c3Map = poly422 := (CompiledRows.c4Check 301998097).trans (by decide +kernel)

private def poly423 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x2f0210000000000047020010000000004702000010000000050120000000000023011100000000000b011010000000005f011001000000004f011000100000002f01100001000000470101100000000047010100100000004701001100000000230100101000000047010010010000005f01000110000000050100002000000035010000110000000500200010000000230011001000000003001010100000003f0010011000000003001000200000002300100011000000170001101000000017000011100000001100001011)

private theorem key301998097_slice1 : cauchyMapAt8 301998097 P5Blocks negD2c2Map = poly423 := (CompiledRows.P5Check 301998097).trans (by decide +kernel)

private def poly424 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x2f021000000000004702000100000000170200001000000017012000000000002f011010000000005f011001000000004f01100010000000470100110000000017010010100000005f010001100000001701000020000000170020010000000007002000100000002f001011000000000f001010100000003f001001100000000f0010002000000017000011100000001700000120)

private theorem key301998097_slice2 : cauchyMapAt8 301998097 l5Blocks negL5Map = poly424 := (CompiledRows.l5Check 301998097).trans (by decide +kernel)

private theorem key301998097_slice3 : cauchyMapAt8 301998097 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998097).trans (by decide +kernel)

private def poly425 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x9001010100000000300101001000000024010011000000000b010010100000006c010002000000003001000110000000900100010100000024010000110000000c002100000000000c00200100000000070020001000000018002000010000002400111000000000480011010000000018001100100000000c001011000000000700101010000000300010100100000048001002000000001f0010011000000060001001010000000f00100020000000180010001100000048000111000000006000010110000000180001002000000024000012000000000b0000111000000048000011010000003c0000021000000048000001110000000c00000021) ++ wordPoly (nat_lit 12) (nat_lit 0x24030000000000003002100000000000480201000000000090020001000000000c0200001000000048020000010000000c0120000000000048011100000000001801101000000000600110010000000027011000100000006001100001))

private theorem key301998097_sum : mergeRows8 32 [poly422, poly423, poly424, poly3] = poly425 := by decide +kernel

private theorem key301998097_sign : coefficientCheck8 poly425 = true := by decide +kernel

private theorem key301998097 : checkKey 301998097 = true :=
  checkSlices key301998097_slice0 key301998097_slice1 key301998097_slice2 key301998097_slice3 key301998097_sum key301998097_sign

private def poly426 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x240200000000000048011000000000002401001000000000480100010000000048010000100000000c002000000000001800101000000000300010010000000030001000100000002400001100000000120000101000000036000001100000001200000020)

private theorem key301998098_slice0 : cauchyMapAt8 301998098 c4Blocks d2c3Map = poly426 := (CompiledRows.c4Check 301998098).trans (by decide +kernel)

private def poly427 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17011000000000002301001000000000230100001000000017001000100000001100001010)

private theorem key301998098_slice1 : cauchyMapAt8 301998098 P5Blocks negD2c2Map = poly427 := (CompiledRows.P5Check 301998098).trans (by decide +kernel)

private theorem key301998098_slice2 : cauchyMapAt8 301998098 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301998098).trans (by decide +kernel)

private theorem key301998098_slice3 : cauchyMapAt8 301998098 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998098).trans (by decide +kernel)

private def poly428 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x24020000000000003001100000000000480100010000000024010000100000000c00200000000000180010100000000030001001000000001800100010000000240000110000000036000001100000001200000020)

private theorem key301998098_sum : mergeRows8 32 [poly426, poly427, poly3, poly3] = poly428 := by decide +kernel

private theorem key301998098_sign : coefficientCheck8 poly428 = true := by decide +kernel

private theorem key301998098 : checkKey 301998098 = true :=
  checkSlices key301998098_slice0 key301998098_slice1 key301998098_slice2 key301998098_slice3 key301998098_sum key301998098_sign

private def poly429 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x30001110000000002400110100000000240011001000000024001100010000000400102000000000300010110000000008001010100000003c00101001000000180010020000000020001001100000004800100101000000040010002000000020001000110000001800100002000000180001200000000030000111000000001800011010000000480001100100000030000101100000003000010011000000120000210000000024000020010000001200001200000000180000111000000048000011010000002400001011000000240000100200000012000002100000000600000120000000300000011100000006000000210000001200000012) ++ wordPoly (nat_lit 32) (nat_lit 0x24030000000000006402100000000000480201000000000072020010000000006c020001000000003c020000100000006c020000010000001a0120000000000060011100000000005c0110100000000090011001000000003801100010000000900110000100000078010110000000004801010100000000480101001000000048010100010000002a0100200000000090010011000000002a01001010000000b401001001000000240100020000000060010001100000006c010001010000000601000020000000600100001100000024010000020000000c002100000000000200201000000000120020010000000002002000100000001200200001))

private theorem key301998112_slice0 : cauchyMapAt8 301998112 c4Blocks d2c3Map = poly429 := (CompiledRows.c4Check 301998112).trans (by decide +kernel)

private def poly430 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x230210000000000035020010000000003502000010000000050120000000000017011100000000000f011010000000002f011001000000002f011000100000002f011000010000002f010110000000002f0101001000000005010020000000002f01001100000000050100101000000047010010010000002f010001100000002f010000110000000500200010000000170011001000000003001010100000001f001001100000001f00100011)

private theorem key301998112_slice1 : cauchyMapAt8 301998112 P5Blocks negD2c2Map = poly430 := (CompiledRows.P5Check 301998112).trans (by decide +kernel)

private def poly431 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1f011000100000002f011000010000002f010110000000002f0101001000000023010020000000002f010011000000002f0100101000000047010010010000002f010001100000000b010000200000002f0100001100000003002100000000000b0020010000000004002000100000000b00200001000000170011100000000017001100100000001f0010110000000008001010100000002f001010010000001f0010011000000008001000200000001f0010001100000017000120000000002f0001101000000017000100200000000b00002100000000230000200100000017000011100000002f000010110000000b000001200000000b00000021) ++ wordPoly (nat_lit 11) (nat_lit 0xb03000000000000270210000000000017020100000000002f020010000000002302000100000000170200001000000023020000010000000f01200000000000170111000000000037011010000000002f01100100))

private theorem key301998112_slice2 : cauchyMapAt8 301998112 l5Blocks negL5Map = poly431 := (CompiledRows.l5Check 301998112).trans (by decide +kernel)

private theorem key301998112_slice3 : cauchyMapAt8 301998112 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998112).trans (by decide +kernel)

private def poly432 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6002001000000000600200001000000180011100000000024001101000000000b001100100000002400110001000000040010200000000010001011000000000c001010100000000c0010100100000018001002000000001f0010011000000048001001010000000c001000200000001f0010001100000018001000020000003000011100000000170001101000000048000110010000003000010110000000170001002000000030000100110000000600002100000000120000120000000048000011010000000b00001011000000240000100200000012000002100000000500000120000000300000011100000005000000210000001200000012) ++ wordPoly (nat_lit 26) (nat_lit 0x1803000000000000180210000000000030020100000000000c02001000000000480200010000000011020000100000004802000001000000040120000000000030011100000000001401101000000000300110010000000017011000100000003001100001000000180101100000000048010101000000001701010010000000480101000100000030010011000000000b01001010000000240100100100000024010002000000006c010001010000000501000020000000240100000200000008002100000000000200201000))

private theorem key301998112_sum : mergeRows8 32 [poly429, poly430, poly431, poly3] = poly432 := by decide +kernel

private theorem key301998112_sign : coefficientCheck8 poly432 = true := by decide +kernel

private theorem key301998112 : checkKey 301998112 = true :=
  checkSlices key301998112_slice0 key301998112_slice1 key301998112_slice2 key301998112_slice3 key301998112_sum key301998112_sign

private def poly433 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x6c0200000000000090011000000000004801010000000000b4010010000000006c01000100000000a8010000100000004801000001000000120020000000000024001100000000003c0010100000000048001001000000004000100010000000300010000100000048000110000000004800010010000000240000200000000048000011000000004800001010000000480000100100000054000001100000001e000000200000003600000011)

private theorem key301998113_slice0 : cauchyMapAt8 301998113 c4Blocks d2c3Map = poly433 := (CompiledRows.c4Check 301998113).trans (by decide +kernel)

private def poly434 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x2f01100000000000470100100000000047010000100000002f001000100000001700001010)

private theorem key301998113_slice1 : cauchyMapAt8 301998113 P5Blocks negD2c2Map = poly434 := (CompiledRows.P5Check 301998113).trans (by decide +kernel)

private def poly435 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x23020000000000002f01100000000000470100100000000047010000100000000b002000000000002f001010000000002f00100010000000230000200000000047000010100000002300000020)

private theorem key301998113_slice2 : cauchyMapAt8 301998113 l5Blocks negL5Map = poly435 := (CompiledRows.l5Check 301998113).trans (by decide +kernel)

private theorem key301998113_slice3 : cauchyMapAt8 301998113 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998113).trans (by decide +kernel)

private def poly436 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x48020000000000003001100000000000480101000000000024010010000000006c0100010000000018010000100000004801000001000000060020000000000024001100000000000c0010100000000048001001000000001f00100010000000300010000100000048000110000000004800010010000000480000110000000017000010100000004800001001000000540000011000000005000000200000003600000011)

private theorem key301998113_sum : mergeRows8 32 [poly433, poly434, poly435, poly3] = poly436 := by decide +kernel

private theorem key301998113_sign : coefficientCheck8 poly436 = true := by decide +kernel

private theorem key301998113 : checkKey 301998113 = true :=
  checkSlices key301998113_slice0 key301998113_slice1 key301998113_slice2 key301998113_slice3 key301998113_sum key301998113_sign

private theorem batch149 : Checked [301998114] := checkedRun (by decide +kernel)

private def poly437 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x240200000000000030011000000000001801010000000000480100100000000018010001000000003001000010000000240100000100000006002000000000000c001100000000001800101000000000100010010000000010001000100000001800100001000000180001100000000018000100100000001200002000000000120000110000000018000010100000002400001001000000120000011000000006000000200000001800000011)

private theorem key301998128_slice0 : cauchyMapAt8 301998128 c4Blocks d2c3Map = poly437 := (CompiledRows.c4Check 301998128).trans (by decide +kernel)

private def poly438 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf01100000000000170100100000000017010000100000000f00100010)

private theorem key301998128_slice1 : cauchyMapAt8 301998128 P5Blocks negD2c2Map = poly438 := (CompiledRows.P5Check 301998128).trans (by decide +kernel)

private def poly439 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb020000000000000f011000000000001701001000000000170100001000000003002000000000000f001010000000000f001000100000000b0000200000000017000010100000000b00000020)

private theorem key301998128_slice2 : cauchyMapAt8 301998128 l5Blocks negL5Map = poly439 := (CompiledRows.l5Check 301998128).trans (by decide +kernel)

private theorem key301998128_slice3 : cauchyMapAt8 301998128 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998128).trans (by decide +kernel)

private def poly440 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x18020000000000001001100000000000180101000000000018010010000000001801000100000000240100000100000002002000000000000c00110000000000080010100000000010001001000000000f00100010000000180010000100000018000110000000001800010010000000060000200000000012000011000000002400001001000000120000011000000005000000200000001800000011)

private theorem key301998128_sum : mergeRows8 32 [poly437, poly438, poly439, poly3] = poly440 := by decide +kernel

private theorem key301998128_sign : coefficientCheck8 poly440 = true := by decide +kernel

private theorem key301998128 : checkKey 301998128 = true :=
  checkSlices key301998128_slice0 key301998128_slice1 key301998128_slice2 key301998128_slice3 key301998128_sum key301998128_sign

private theorem batch151 : Checked [301998129, 301998144] := checkedRun (by decide +kernel)

private def poly441 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6c02000101000000010130000000000028012100000000004c012001000000003c01200001000000de011101000000005a01110001000000e20110020000000150011001010000003c01100002000000900101020000000090010101010000004801000300000000d801000201000000480100010200000002003100000000000100300100000000340021010000000018002100010000002800200200000000480020010100000018002000020000006c001102000000007e001101010000003600100300000000a200100201000000540010010200000018000103000000004800010201000000060000040000000024000003010000002400000202) ++ (wordPoly (nat_lit 32) (nat_lit 0x4812000100000000241200000100000008112000000000003c1111000000000074111001000000004811100001000000781101010000000048110100010000007211000200000000b411000101000000241100000200000008102100000000000a102001000000000610200001000000481011010000000024101100010000003c101002000000006010100101000000181010000200000030100102000000004810010101000000181000030000000048100002010000002410000102000000120310000000000018030001000000001a022000000000002a02110000000000a202100100000000540210000100000048020101000000006c02000200) ++ wordPoly (nat_lit 3) (nat_lit 0x61300000000000020121000000000001812010000)))

private theorem key301998336_slice0 : cauchyMapAt8 301998336 c4Blocks d2c3Map = poly441 := (CompiledRows.c4Check 301998336).trans (by decide +kernel)

private def poly442 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x171111000000000043111001000000002f111000010000002f11010100000000351100020000000047110001010000000710210000000000071020010000000005102000010000003b1011010000000023101100010000002b10100200000000471010010100000017101000020000002f10010200000000471001010100000017100003000000004710000201000000231000010200000037021001000000000f012001000000003b01110100000000590110020000000077011001010000000f002101000000000b002002000000000b0020010100000023001102000000003500110101000000170010030000000047001002010000002300100102) ++ wordPoly (nat_lit 3) (nat_lit 0xf1210000000000017120001000000000511200000))

private theorem key301998336_slice1 : cauchyMapAt8 301998336 P5Blocks negD2c2Map = poly442 := (CompiledRows.P5Check 301998336).trans (by decide +kernel)

private def poly443 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0xf121000000000001712000100000000031120000000000017111100000000003f111001000000002f111000010000002f110101000000002f110002000000004711000101000000031020010000000017101101000000001f101002000000002f101001010000001302200000000000370210010000000023020002000000000f0121000000000037012001000000002f012000010000003b011101000000005b0110020000000077011001010000002f01010200000000170100030000000047010002010000000f002101000000001b002002000000002f0020010100000017001102000000000f001003000000002f00100201)

private theorem key301998336_slice2 : cauchyMapAt8 301998336 l5Blocks negL5Map = poly443 := (CompiledRows.l5Check 301998336).trans (by decide +kernel)

private theorem key301998336_slice3 : cauchyMapAt8 301998336 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998336).trans (by decide +kernel)

private def poly444 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x48020002000000006c020001010000000101300000000000180121000000000004012001000000000c0120000100000066011101000000005a011100010000002c0110020000000060011001010000003c011000020000006001010200000000900101010100000030010003000000009001000201000000480100010200000002003100000000000100300100000000140021010000000018002100010000000c002001010000001800200002000000300011020000000048001101010000000e001003000000002a00100201000000300010010200000018000103000000004800010201000000060000040000000024000003010000002400000202) ++ wordPoly (nat_lit 24) (nat_lit 0x61300000000000018120100000000001812000100000000241200000100000001112000000000000c111100000000000f111001000000001711100001000000181101010000000048110100010000000c110002000000002411000101000000241100000200000001102001000000000b101101000000000f1010020000000017101001010000001203100000000000180300010000000006022000000000002a02110000000000320210010000000054021000010000004802010100))

private theorem key301998336_sum : mergeRows8 32 [poly441, poly442, poly443, poly3] = poly444 := by decide +kernel

private theorem key301998336_sign : coefficientCheck8 poly444 = true := by decide +kernel

private theorem key301998336 : checkKey 301998336 = true :=
  checkSlices key301998336_slice0 key301998336_slice1 key301998336_slice2 key301998336_slice3 key301998336_sum key301998336_sign

private def poly445 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4810000101000000121000001100000054021000000000006c0200010000000024020000100000003c012000000000005a0111000000000150011001000000004801100010000000780110000100000090010101000000003001010010000000d80100020000000090010001100000009001000101000000240100001100000018002100000000004800200100000000080020001000000030002000010000007e001101000000002a00110010000000a2001002000000005a00100110000000a8001001010000002a00100011000000480001020000000048000101100000002400000300000000480000021000000048000002010000003600000111) ++ wordPoly (nat_lit 15) (nat_lit 0x241200000000000048111000000000004811010000000000b4110001000000001e1100001000000048110000010000000610200000000000241011000000000060101001000000000c1010001000000030101000010000004810010100000000181001001000000048100002000000002a10000110))

private theorem key301998337_slice0 : cauchyMapAt8 301998337 c4Blocks d2c3Map = poly445 := (CompiledRows.c4Check 301998337).trans (by decide +kernel)

private def poly446 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x2f11100000000000471100010000000005102000000000002310110000000000471010010000000003101000100000002f101000010000004710010100000000471000020000000005100001100000004710000101000000770110010000000027011000100000002f010001100000000b002001000000000300200010000000350011010000000011001100100000004700100200000000310010011000000047001001010000001100100011000000170001011000000017000002100000001100000111)

private theorem key301998337_slice1 : cauchyMapAt8 301998337 P5Blocks negD2c2Map = poly446 := (CompiledRows.P5Check 301998337).trans (by decide +kernel)

private def poly447 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x2f11100000000000471100010000000017110000100000002f101001000000000f1010001000000017100001100000002f012000000000007701100100000000270110001000000047010002000000002f010001100000002f002001000000000f002000100000002f0010020000000037001001100000001700000210)

private theorem key301998337_slice2 : cauchyMapAt8 301998337 l5Blocks negL5Map = poly447 := (CompiledRows.l5Check 301998337).trans (by decide +kernel)

private theorem key301998337_slice3 : cauchyMapAt8 301998337 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998337).trans (by decide +kernel)

private def poly448 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc10000110000000121000001100000054021000000000006c0200010000000024020000100000000c012000000000005a0111000000000060011001000000000701100010000000780110000100000090010101000000003001010010000000900100020000000030010001100000009001000101000000240100001100000018002100000000000c002001000000000b002000100000003000200001000000480011010000000018001100100000002a001002000000000f0010011000000060001001010000001800100011000000480001020000000030000101100000002400000300000000180000021000000048000002010000002400000111) ++ wordPoly (nat_lit 9) (nat_lit 0x241200000000000017111000000000004811010000000000241100010000000006110000100000004811000001000000171010010000000007101000100000001810010010))

private theorem key301998337_sum : mergeRows8 32 [poly445, poly446, poly447, poly3] = poly448 := by decide +kernel

private theorem key301998337_sign : coefficientCheck8 poly448 = true := by decide +kernel

private theorem key301998337 : checkKey 301998337 = true :=
  checkSlices key301998337_slice0 key301998337_slice1 key301998337_slice2 key301998337_slice3 key301998337_sum key301998337_sign

private def poly449 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x24110000000000001810100000000000241000010000000012100000100000003c0110000000000048010001000000002401000010000000180020000000000054001001000000002a00100010000000240000020000000036000001100000000600000020)

private theorem key301998338_slice0 : cauchyMapAt8 301998338 c4Blocks d2c3Map = poly449 := (CompiledRows.c4Check 301998338).trans (by decide +kernel)

private def poly450 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x17101000000000002310000100000000230010010000000011001000100000001100000110)

private theorem key301998338_slice1 : cauchyMapAt8 301998338 P5Blocks negD2c2Map = poly450 := (CompiledRows.P5Check 301998338).trans (by decide +kernel)

private theorem key301998338_slice2 : cauchyMapAt8 301998338 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 301998338).trans (by decide +kernel)

private theorem key301998338_slice3 : cauchyMapAt8 301998338 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998338).trans (by decide +kernel)

private def poly451 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x241100000000000012100000100000003c0110000000000048010001000000002401000010000000180020000000000030001001000000001800100010000000240000020000000024000001100000000600000020)

private theorem key301998338_sum : mergeRows8 32 [poly449, poly450, poly3, poly3] = poly451 := by decide +kernel

private theorem key301998338_sign : coefficientCheck8 poly451 = true := by decide +kernel

private theorem key301998338 : checkKey 301998338 = true :=
  checkSlices key301998338_slice0 key301998338_slice1 key301998338_slice2 key301998338_slice3 key301998338_sum key301998338_sign

private def poly452 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10030000000000028002100000000000200201000000000420020010000000002002000100000003c002000010000003c0011100000000096001101000000002a001100100000005a001100010000004c001011000000004e001010010000007e001002000000003200100110000000f60010010100000028001000110000003c0010000200000060000111000000004800011001000000300001020000000048000101100000004800010101000000300001001100000036000012000000009000001101000000240000100200000012000003000000002a000002100000004800000201000000540000011100000024000001020000001200000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x48100100010000003c100011000000004810001001000000361000020000000024100001100000006c100001010000002410000011000000241000000200000012030000000000007e0210000000000030020100000000003602001000000000a2020001000000001e0200001000000048020000010000003e012000000000009c011100000000005a011010000000016001100100000000320110001000000102011000010000004801011000000000c00101010000000030010100100000004801010001000000a8010011000000006c01001001000000a201000200000000660100011000000120010001010000003c010000110000002401000002) ++ wordPoly (nat_lit 16) (nat_lit 0x3612000000000000581110000000000060110100000000003c11001000000000a8110001000000001e11000010000000901100000100000008102000000000003c1011000000000010101010000000005c101001000000000c101000100000004810100001000000301001100000000048100101000000001810010010)))

private theorem key301998352_slice0 : cauchyMapAt8 301998352 c4Blocks d2c3Map = poly452 := (CompiledRows.c4Check 301998352).trans (by decide +kernel)

private def poly453 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x3101010000000003b1010010000000003101000100000002f101000010000002f1001010000000005100011000000002f1000020000000047100001010000001f021000000000002f020010000000002f02000010000000030120000000000017011100000000000901101000000000790110010000000029011000100000002f011000010000002f010110000000002f010100100000003501001100000000470100100100000035010001100000002f010000110000000b0020010000000003002000100000002300110100000000170011001000000005001011000000002f00100200000000230010011000000047001001010000001f00100011) ++ wordPoly (nat_lit 6) (nat_lit 0x271110000000000005110010000000003511000100000000051100001000000005102000000000001710110000))

private theorem key301998352_slice1 : cauchyMapAt8 301998352 P5Blocks negD2c2Map = poly453 := (CompiledRows.P5Check 301998352).trans (by decide +kernel)

private def poly454 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x27021000000000002f020001000000002f0120000000000023011100000000003f011010000000008301100100000000270110001000000047011000010000002f0101010000000047010011000000002f010002000000002f0100011000000047010001010000000f002100000000002f0020010000000008002000100000002f00200001000000230011100000000017001101000000002300110010000000330010110000000047001010010000001f001002000000002b001001100000002f001001010000002f001000110000002f000111000000002f000101100000001700001200000000470000110100000017000002100000002f00000111) ++ wordPoly (nat_lit 18) (nat_lit 0x17120000000000002f111000000000002f110100000000002f110010000000004711000100000000171100001000000047110000010000000310200000000000171011000000000007101010000000002f101001000000002f101000010000002f100110000000002f100100100000002f1000110000000047100010010000002f100001100000002f10000011))

private theorem key301998352_slice2 : cauchyMapAt8 301998352 l5Blocks negL5Map = poly454 := (CompiledRows.l5Check 301998352).trans (by decide +kernel)

private theorem key301998352_slice3 : cauchyMapAt8 301998352 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998352).trans (by decide +kernel)

private def poly455 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10030000000000018002100000000000200201000000000060020010000000006002000100000000c0020000100000018001110000000005a0011010000000011001100100000005a00110001000000120010110000000006001010010000002e001002000000001d001001100000007e0010010100000027001000110000003c001000020000003000011100000000480001100100000030000102000000001800010110000000480001010100000030000100110000001e0000120000000048000011010000002400001002000000120000030000000012000002100000004800000201000000240000011100000024000001020000001200000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x1710100001000000181001010000000017100100100000004810010001000000061000110000000006100002000000000b1000011000000024100001010000000b10000011000000241000000200000012030000000000003602100000000000300201000000000006020010000000007202000100000000110200001000000048020000010000000a012000000000006001110000000000100110100000000062011001000000001f011000100000008a011000010000001801011000000000900101010000000048010100010000002a0100110000000024010010010000007201000200000000d8010001010000000c010000110000002401000002) ++ wordPoly (nat_lit 10) (nat_lit 0x1e12000000000000301101000000000006110010000000002a11000100000000481100000100000001102000000000000c1011000000000004101010000000000f101001000000000810100010)))

private theorem key301998352_sum : mergeRows8 32 [poly452, poly453, poly454, poly3] = poly455 := by decide +kernel

private theorem key301998352_sign : coefficientCheck8 poly455 = true := by decide +kernel

private theorem key301998352 : checkKey 301998352 = true :=
  checkSlices key301998352_slice0 key301998352_slice1 key301998352_slice2 key301998352_slice3 key301998352_sum key301998352_sign

private def poly456 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x90110000000000004810100000000000481001000000000048100010000000006c10000100000000421000001000000048100000010000004802000000000001020110000000000048010100000000006c010010000000012001000100000000a80100001000000048010000010000003c002000000000005a001100000000004e00101000000000f600100100000000700010001000000078001000010000004800011000000000480001010000000060000100100000009000001100000000240000101000000048000010010000004800000200000000c000000110000000480000010100000018000000200000004800000011)

private theorem key301998353_slice0 : cauchyMapAt8 301998353 c4Blocks d2c3Map = poly456 := (CompiledRows.c4Check 301998353).trans (by decide +kernel)

private def poly457 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x2f1010000000000047100001000000002f01100000000000470100100000000047010000100000004700100100000000470010001000000017000010100000001700000110)

private theorem key301998353_slice1 : cauchyMapAt8 301998353 P5Blocks negD2c2Map = poly457 := (CompiledRows.P5Check 301998353).trans (by decide +kernel)

private def poly458 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x47110000000000002f10100000000000471000100000000047100000100000004701100000000000470100010000000017010000100000002f0020000000000047001010000000002f0010010000000057001000100000004700001100000000170000101000000047000001100000001700000020)

private theorem key301998353_slice2 : cauchyMapAt8 301998353 l5Blocks negL5Map = poly458 := (CompiledRows.l5Check 301998353).trans (by decide +kernel)

private theorem key301998353_slice3 : cauchyMapAt8 301998353 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998353).trans (by decide +kernel)

private def poly459 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x48110000000000001710100000000000481001000000000024100001000000000510000010000000481000000100000048020000000000008a0110000000000048010100000000002401001000000000d801000100000000480100001000000048010000010000000c002000000000005a0011000000000006001010000000007e001001000000002f00100010000000780010000100000048000110000000004800010100000000600001001000000048000011000000000b0000101000000048000010010000004800000200000000600000011000000048000001010000004800000011)

private theorem key301998353_sum : mergeRows8 32 [poly456, poly457, poly458, poly3] = poly459 := by decide +kernel

private theorem key301998353_sign : coefficientCheck8 poly459 = true := by decide +kernel

private theorem key301998353 : checkKey 301998353 = true :=
  checkSlices key301998353_slice0 key301998353_slice1 key301998353_slice2 key301998353_slice3 key301998353_sum key301998353_sign

private theorem batch157 : Checked [301998354] := checkedRun (by decide +kernel)

private def poly460 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x361100000000000020101000000000001810010000000000241000100000000024100001000000001810000010000000241000000100000036020000000000007e0110000000000030010100000000006c010010000000006c01000100000000480100001000000048010000010000001a002000000000002a0011000000000038001010000000005a0010010000000024001000100000005400100001000000300001100000000018000101000000003000010010000000120000200000000048000011000000001800001010000000480000100100000012000002000000003c00000110000000240000010100000006000000200000003000000011)

private theorem key301998368_slice0 : cauchyMapAt8 301998368 c4Blocks d2c3Map = poly460 := (CompiledRows.c4Check 301998368).trans (by decide +kernel)

private def poly461 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xf1010000000000017100001000000001f011000000000002f010010000000002f0100001000000017001001000000001f00100010)

private theorem key301998368_slice1 : cauchyMapAt8 301998368 P5Blocks negD2c2Map = poly461 := (CompiledRows.P5Check 301998368).trans (by decide +kernel)

private def poly462 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x17110000000000000f10100000000000171000100000000017100000100000000b020000000000002701100000000000170100100000000017010001000000001701000010000000130020000000000027001010000000000f0010010000000027001000100000000b000020000000001700001100000000170000101000000017000001100000000b00000020)

private theorem key301998368_slice2 : cauchyMapAt8 301998368 l5Blocks negL5Map = poly462 := (CompiledRows.l5Check 301998368).trans (by decide +kernel)

private theorem key301998368_slice3 : cauchyMapAt8 301998368 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998368).trans (by decide +kernel)

private def poly463 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x1e1100000000000018100100000000000c100010000000000c1000010000000024100000010000002a020000000000003601100000000000300101000000000024010010000000005401000100000000480100000100000006002000000000002a00110000000000100010100000000032001001000000002300100010000000540010000100000030000110000000001800010100000000300001001000000006000020000000003000001100000000480000100100000012000002000000002400000110000000240000010100000005000000200000003000000011)

private theorem key301998368_sum : mergeRows8 32 [poly460, poly461, poly462, poly3] = poly463 := by decide +kernel

private theorem key301998368_sign : coefficientCheck8 poly463 = true := by decide +kernel

private theorem key301998368 : checkKey 301998368 = true :=
  checkSlices key301998368_slice0 key301998368_slice1 key301998368_slice2 key301998368_slice3 key301998368_sum key301998368_sign

private theorem batch159 : Checked [301998369, 301998384] := checkedRun (by decide +kernel)

private def poly464 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xa10200000000000481011000000000086101001000000005a10100001000000781001010000000048100100010000007210000200000000b41000010100000024100000020000001e02100000000000240200010000000022012000000000003001110000000000b401100100000000600110000100000048010101000000006c010002000000006c0100010100000001003000000000001c0021000000000032002001000000002a002000010000007e0011010000000036001100010000007e00100200000000c00010010100000024001000020000004800010200000000480001010100000024000003000000006c000002010000002400000102) ++ wordPoly (nat_lit 10) (nat_lit 0x12210000000000000c2010000000000018200100000000002a20000100000000242000000100000012120000000000004811100000000000301101000000000090110001000000004811000001))

private theorem key301998592_slice0 : cauchyMapAt8 301998592 c4Blocks d2c3Map = poly464 := (CompiledRows.c4Check 301998592).trans (by decide +kernel)

private def poly465 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x32010000000000005200001000000001f111000000000002f110001000000000310200000000000171011000000000043101001000000002f101000010000002f10010100000000351000020000000047100001010000003f011001000000000900200100000000230011010000000035001002000000004700100101)

private theorem key301998592_slice1 : cauchyMapAt8 301998592 P5Blocks negD2c2Map = poly465 := (CompiledRows.P5Check 301998592).trans (by decide +kernel)

private def poly466 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0xb21000000000000072010000000000017200100000000002320000100000000232000000100000027111000000000002f1100010000000007102000000000002310110000000000531010010000000047101000010000002f100101000000002f1000020000000047100001010000001b012000000000003f0110010000000023010002000000000b002100000000002700200100000000230020000100000023001101000000003300100200000000470010010100000017000102000000000b000003000000002300000201)

private theorem key301998592_slice2 : cauchyMapAt8 301998592 l5Blocks negL5Map = poly466 := (CompiledRows.l5Check 301998592).trans (by decide +kernel)

private theorem key301998592_slice3 : cauchyMapAt8 301998592 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998592).trans (by decide +kernel)

private def poly467 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x481100000100000001102000000000000c1011000000000011101001000000001d10100001000000181001010000000048100100010000000c10000200000000241000010100000024100000020000001e0210000000000024020001000000000601200000000000300111000000000034011001000000006001100001000000480101010000000048010002000000006c010001010000000100300000000000100021000000000006002000010000003600110100000000360011000100000014001002000000003000100101000000240010000200000030000102000000004800010101000000180000030000000048000002010000002400000102) ++ wordPoly (nat_lit 4) (nat_lit 0x621000000000000121200000000000030110100000000003011000100))

private theorem key301998592_sum : mergeRows8 32 [poly464, poly465, poly466, poly3] = poly467 := by decide +kernel

private theorem key301998592_sign : coefficientCheck8 poly467 = true := by decide +kernel

private theorem key301998592 : checkKey 301998592 = true :=
  checkSlices key301998592_slice0 key301998592_slice1 key301998592_slice2 key301998592_slice3 key301998592_sum key301998592_sign

private def poly468 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x242000000000000048110000000000005a101000000000004810010000000000b4100001000000001e10000010000000481000000100000060011000000000006c0100010000000024010000100000002a002000000000003600110000000000c00010010000000028001000100000004800100001000000480001010000000018000100100000006c00000200000000480000011000000048000001010000001200000011)

private theorem key301998593_slice0 : cauchyMapAt8 301998593 c4Blocks d2c3Map = poly468 := (CompiledRows.c4Check 301998593).trans (by decide +kernel)

private def poly469 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x2f101000000000004710000100000000470010010000000017001000100000001700000110)

private theorem key301998593_slice1 : cauchyMapAt8 301998593 P5Blocks negD2c2Map = poly469 := (CompiledRows.P5Check 301998593).trans (by decide +kernel)

private def poly470 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x232000000000000047101000000000004710000100000000171000001000000023002000000000004700100100000000170010001000000023000002000000001700000110)

private theorem key301998593_slice2 : cauchyMapAt8 301998593 l5Blocks negL5Map = poly470 := (CompiledRows.l5Check 301998593).trans (by decide +kernel)

private theorem key301998593_slice3 : cauchyMapAt8 301998593 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998593).trans (by decide +kernel)

private def poly471 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x48110000000000001d10100000000000481001000000000024100001000000000610000010000000481000000100000060011000000000006c01000100000000240100001000000006002000000000003600110000000000300010010000000007001000100000004800100001000000480001010000000018000100100000004800000200000000180000011000000048000001010000001200000011)

private theorem key301998593_sum : mergeRows8 32 [poly468, poly469, poly470, poly3] = poly471 := by decide +kernel

private theorem key301998593_sign : coefficientCheck8 poly471 = true := by decide +kernel

private theorem key301998593 : checkKey 301998593 = true :=
  checkSlices key301998593_slice0 key301998593_slice1 key301998593_slice2 key301998593_slice3 key301998593_sum key301998593_sign

private theorem batch162 : Checked [301998594] := checkedRun (by decide +kernel)

private def poly472 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x122000000000000048110000000000004810100000000000301001000000000024100010000000006c100001000000001810000010000000481000000100000012020000000000006401100000000000180101000000000024010010000000006c01000100000000180100001000000024010000010000002200200000000000300011000000000020001010000000008c00100100000000140010001000000060001000010000001800011000000000300001010000000018000100100000003600001100000000240000100100000036000002000000002a0000011000000048000001010000001800000011)

private theorem key301998608_slice0 : cauchyMapAt8 301998608 c4Blocks d2c3Map = poly472 := (CompiledRows.c4Check 301998608).trans (by decide +kernel)

private def poly473 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1f101000000000002f100001000000000f01100000000000170100100000000017010000100000002f001001000000000f00100010)

private theorem key301998608_slice1 : cauchyMapAt8 301998608 P5Blocks negD2c2Map = poly473 := (CompiledRows.P5Check 301998608).trans (by decide +kernel)

private def poly474 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0xb2000000000000017110000000000002710100000000000171000100000000017100001000000001710000010000000170110000000000017010001000000001b0020000000000017001010000000002700100100000000170010001000000017000011000000000b000002000000001700000110)

private theorem key301998608_slice2 : cauchyMapAt8 301998608 l5Blocks negL5Map = poly474 := (CompiledRows.l5Check 301998608).trans (by decide +kernel)

private theorem key301998608_slice3 : cauchyMapAt8 301998608 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998608).trans (by decide +kernel)

private def poly475 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x620000000000000301100000000000030100100000000000c100010000000002410000100000000481000000100000012020000000000003c0110000000000018010100000000000c01001000000000540100010000000024010000010000000600200000000000300011000000000008001010000000003400100100000000130010001000000060001000010000001800011000000000300001010000000018000100100000001e0000110000000024000010010000002a00000200000000120000011000000048000001010000001800000011)

private theorem key301998608_sum : mergeRows8 32 [poly472, poly473, poly474, poly3] = poly475 := by decide +kernel

private theorem key301998608_sign : coefficientCheck8 poly475 = true := by decide +kernel

private theorem key301998608 : checkKey 301998608 = true :=
  checkSlices key301998608_slice0 key301998608_slice1 key301998608_slice2 key301998608_slice3 key301998608_sum key301998608_sign

private theorem batch164 : Checked [301998609, 301998624] := checkedRun (by decide +kernel)

private def poly476 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x122000000000000012110000000000002810100000000000181001000000000048100001000000002410000001000000160110000000000018010001000000000e00200000000000120011000000000042001001000000002400100001000000180001010000000024000002000000002400000101)

private theorem key301998848_slice0 : cauchyMapAt8 301998848 c4Blocks d2c3Map = poly476 := (CompiledRows.c4Check 301998848).trans (by decide +kernel)

private def poly477 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf1010000000000017100001000000001700100100)

private theorem key301998848_slice1 : cauchyMapAt8 301998848 P5Blocks negD2c2Map = poly477 := (CompiledRows.P5Check 301998848).trans (by decide +kernel)

private def poly478 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xb20000000000000171010000000000017100001000000000b0020000000000017001001000000000b00000200)

private theorem key301998848_slice2 : cauchyMapAt8 301998848 l5Blocks negL5Map = poly478 := (CompiledRows.l5Check 301998848).trans (by decide +kernel)

private theorem key301998848_slice3 : cauchyMapAt8 301998848 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 301998848).trans (by decide +kernel)

private def poly479 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x6200000000000001211000000000000181001000000000018100001000000002410000001000000160110000000000018010001000000000200200000000000120011000000000012001001000000002400100001000000180001010000000018000002000000002400000101)

private theorem key301998848_sum : mergeRows8 32 [poly476, poly477, poly478, poly3] = poly479 := by decide +kernel

private theorem key301998848_sign : coefficientCheck8 poly479 = true := by decide +kernel

private theorem key301998848 : checkKey 301998848 = true :=
  checkSlices key301998848_slice0 key301998848_slice1 key301998848_slice2 key301998848_slice3 key301998848_sum key301998848_sign

private theorem batch166 : Checked [301998849, 301998864, 301999104] := checkedRun (by decide +kernel)

private def poly480 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x60310000000000008030001000000000c022000000000003002100100000000120210000100000018020002000000001802000101000000020130000000000020012001000000000c01200001000000300110020000000036011001010000000801000300000000180100020100000002003001000000000c002002000000000c0020010100000006001003000000001200100201)

private theorem key302002176_slice0 : cauchyMapAt8 302002176 c4Blocks d2c3Map = poly480 := (CompiledRows.c4Check 302002176).trans (by decide +kernel)

private def poly481 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb0210010000000007012001000000000b011002000000001101100101)

private theorem key302002176_slice1 : cauchyMapAt8 302002176 P5Blocks negD2c2Map = poly481 := (CompiledRows.P5Check 302002176).trans (by decide +kernel)

private def poly482 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x3022000000000000b02100100000000070200020000000007012001000000000b011002000000000300200200)

private theorem key302002176_slice2 : cauchyMapAt8 302002176 l5Blocks negL5Map = poly482 := (CompiledRows.l5Check 302002176).trans (by decide +kernel)

private theorem key302002176_slice3 : cauchyMapAt8 302002176 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002176).trans (by decide +kernel)

private def poly483 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x603100000000000080300010000000008022000000000001802100100000000120210000100000010020002000000001802000101000000020130000000000010012001000000000c012000010000001801100200000000240110010100000008010003000000001801000201000000020030010000000008002002000000000c0020010100000006001003000000001200100201)

private theorem key302002176_sum : mergeRows8 32 [poly480, poly481, poly482, poly3] = poly483 := by decide +kernel

private theorem key302002176_sign : coefficientCheck8 poly483 = true := by decide +kernel

private theorem key302002176 : checkKey 302002176 = true :=
  checkSlices key302002176_slice0 key302002176_slice1 key302002176_slice2 key302002176_slice3 key302002176_sum key302002176_sign

private def poly484 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x1202100000000000180200010000000008020000100000000c0120000000000036011001000000001201100010000000180100020000000018010001100000000c002001000000000400200010000000120010020000000012001001100000000800000210)

private theorem key302002177_slice0 : cauchyMapAt8 302002177 c4Blocks d2c3Map = poly484 := (CompiledRows.c4Check 302002177).trans (by decide +kernel)

private def poly485 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x1101100100000000050110001000000007010001100000000500100110)

private theorem key302002177_slice1 : cauchyMapAt8 302002177 P5Blocks negD2c2Map = poly485 := (CompiledRows.P5Check 302002177).trans (by decide +kernel)

private theorem key302002177_slice2 : cauchyMapAt8 302002177 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 302002177).trans (by decide +kernel)

private theorem key302002177_slice3 : cauchyMapAt8 302002177 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002177).trans (by decide +kernel)

private def poly486 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x1202100000000000180200010000000008020000100000000c0120000000000024011001000000000c01100010000000180100020000000010010001100000000c00200100000000040020001000000012001002000000000c001001100000000800000210)

private theorem key302002177_sum : mergeRows8 32 [poly484, poly485, poly3, poly3] = poly486 := by decide +kernel

private theorem key302002177_sign : coefficientCheck8 poly486 = true := by decide +kernel

private theorem key302002177 : checkKey 302002177 = true :=
  checkSlices key302002177_slice0 key302002177_slice1 key302002177_slice2 key302002177_slice3 key302002177_sum key302002177_sign

private def poly487 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x8030000000000003002100000000000100200100000000030020001000000000802000010000000180200000100000020012000000000001e0110100000000060011001000000001201100010000000360110000100000028010011000000001801001001000000180100020000000018010001100000003001000101000000100100001100000002003000000000000400201000000000180020010000000004002000100000000c00200001000000180010110000000012001010010000001200100200000000120010011000000024001001010000000c001000110000000800001200000000180000110100000008000002100000001000000111)

private theorem key302002192_slice0 : cauchyMapAt8 302002192 c4Blocks d2c3Map = poly487 := (CompiledRows.c4Check 302002192).trans (by decide +kernel)

private def poly488 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0xb021000000000000f020010000000000f0200001000000007012000000000000b011010000000001701100100000000170110001000000011011000010000000f0100110000000017010010010000000f010001100000000f0100001100000007002000100000000b001001100000000b00100011)

private theorem key302002192_slice1 : cauchyMapAt8 302002192 P5Blocks negD2c2Map = poly488 := (CompiledRows.P5Check 302002192).trans (by decide +kernel)

private def poly489 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xb021000000000000f0200010000000007012000000000000b0110100000000017011001000000000b011000100000000f010011000000000f0100011000000007002001000000000b001011000000000b00100110)

private theorem key302002192_slice2 : cauchyMapAt8 302002192 l5Blocks negL5Map = poly489 := (CompiledRows.l5Check 302002192).trans (by decide +kernel)

private theorem key302002192_slice3 : cauchyMapAt8 302002192 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002192).trans (by decide +kernel)

private def poly490 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x803000000000000180210000000000020020001000000000702000010000000180200000100000010012000000000000601101000000000300110010000000011011000100000002401100001000000080100110000000018010002000000000701000110000000300100010100000002003000000000000400201000000000100020010000000003002000100000000c002000010000000c0010110000000012001010010000001200100200000000050010011000000024001001010000000800001200000000180000110100000008000002100000001000000111)

private theorem key302002192_sum : mergeRows8 32 [poly487, poly488, poly489, poly3] = poly490 := by decide +kernel

private theorem key302002192_sign : coefficientCheck8 poly490 = true := by decide +kernel

private theorem key302002192 : checkKey 302002192 = true :=
  checkSlices key302002192_slice0 key302002192_slice1 key302002192_slice2 key302002192_slice3 key302002192_sum key302002192_sign

private def poly491 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x180200000000000036011000000000001801001000000000300100010000000028010000100000000c00200000000000120010100000000024001001000000001e001000100000001800001100000000080000101000000020000001100000000800000020)

private theorem key302002193_slice0 : cauchyMapAt8 302002193 c4Blocks d2c3Map = poly491 := (CompiledRows.c4Check 302002193).trans (by decide +kernel)

private def poly492 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x11011000000000001701001000000000170100001000000011001000100000000700001010)

private theorem key302002193_slice1 : cauchyMapAt8 302002193 P5Blocks negD2c2Map = poly492 := (CompiledRows.P5Check 302002193).trans (by decide +kernel)

private theorem key302002193_slice2 : cauchyMapAt8 302002193 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 302002193).trans (by decide +kernel)

private theorem key302002193_slice3 : cauchyMapAt8 302002193 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002193).trans (by decide +kernel)

private def poly493 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x18020000000000002401100000000000300100010000000010010000100000000c00200000000000120010100000000024001001000000000c00100010000000180000110000000020000001100000000800000020)

private theorem key302002193_sum : mergeRows8 32 [poly491, poly492, poly3, poly3] = poly493 := by decide +kernel

private theorem key302002193_sign : coefficientCheck8 poly493 = true := by decide +kernel

private theorem key302002193 : checkKey 302002193 = true :=
  checkSlices key302002193_slice0 key302002193_slice1 key302002193_slice2 key302002193_slice3 key302002193_sum key302002193_sign

private def poly494 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x1802000000000000300110000000000028010010000000001801000100000000180100001000000018010000010000000c002000000000001800101000000000120010010000000012001000100000001200100001000000080000200000000010000011000000000800001010000000180000100100000010000001100000001000000011)

private theorem key302002208_slice0 : cauchyMapAt8 302002208 c4Blocks d2c3Map = poly494 := (CompiledRows.c4Check 302002208).trans (by decide +kernel)

private def poly495 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb011000000000000f010010000000000f010000100000000b00100010)

private theorem key302002208_slice1 : cauchyMapAt8 302002208 P5Blocks negD2c2Map = poly495 := (CompiledRows.P5Check 302002208).trans (by decide +kernel)

private def poly496 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x7020000000000000b011000000000000f010010000000000f0100001000000003002000000000000b001010000000000b0010001000000007000020000000000f000010100000000700000020)

private theorem key302002208_slice2 : cauchyMapAt8 302002208 l5Blocks negL5Map = poly496 := (CompiledRows.l5Check 302002208).trans (by decide +kernel)

private theorem key302002208_slice3 : cauchyMapAt8 302002208 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002208).trans (by decide +kernel)

private def poly497 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x10020000000000001801100000000000080100100000000018010001000000000701000010000000180100000100000008002000000000000c00101000000000120010010000000005001000100000001200100001000000100000110000000007000010100000001800001001000000100000011000000007000000200000001000000011)

private theorem key302002208_sum : mergeRows8 32 [poly494, poly495, poly496, poly3] = poly497 := by decide +kernel

private theorem key302002208_sign : coefficientCheck8 poly497 = true := by decide +kernel

private theorem key302002208 : checkKey 302002208 = true :=
  checkSlices key302002208_slice0 key302002208_slice1 key302002208_slice2 key302002208_slice3 key302002208_sum key302002208_sign

private theorem batch172 : Checked [302002209, 302002224] := checkedRun (by decide +kernel)

private def poly498 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x8120000000000001e1110000000000028110001000000001811000001000000081020000000000024101001000000001210100001000000101000020000000018100001010000001402100000000000180200010000000020012000000000006a011001000000002a011000010000003001000200000000300100010100000004003000000000002a00200100000000120020000100000034001002000000003c0010010100000008000003000000001800000201)

private theorem key302002432_slice0 : cauchyMapAt8 302002432 c4Blocks d2c3Map = poly498 := (CompiledRows.c4Check 302002432).trans (by decide +kernel)

private def poly499 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xb111000000000000f1100010000000007102000000000001d1010010000000011101000010000000f1000020000000017100001010000001b011001000000000b002001000000000f001002000000001700100101)

private theorem key302002432_slice1 : cauchyMapAt8 302002432 P5Blocks negD2c2Map = poly499 := (CompiledRows.P5Check 302002432).trans (by decide +kernel)

private def poly500 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xb111000000000000f110001000000000b101001000000000b012000000000001b011001000000000f010002000000000b002001000000000b00100200)

private theorem key302002432_slice2 : cauchyMapAt8 302002432 l5Blocks negL5Map = poly500 := (CompiledRows.l5Check 302002432).trans (by decide +kernel)

private theorem key302002432_slice3 : cauchyMapAt8 302002432 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002432).trans (by decide +kernel)

private def poly501 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x812000000000000061110000000000008110001000000001811000001000000051010010000000014021000000000001802000100000000140120000000000032011001000000002a01100001000000200100020000000030010001010000000400300000000000120020010000000012002000010000001800100200000000240010010100000008000003000000001800000201)

private theorem key302002432_sum : mergeRows8 32 [poly498, poly499, poly500, poly3] = poly501 := by decide +kernel

private theorem key302002432_sign : coefficientCheck8 poly501 = true := by decide +kernel

private theorem key302002432 : checkKey 302002432 = true :=
  checkSlices key302002432_slice0 key302002432_slice1 key302002432_slice2 key302002432_slice3 key302002432_sum key302002432_sign

private def poly502 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x18110000000000001210100000000000181000010000000008100000100000002a011000000000003001000100000000100100001000000012002000000000003c00100100000000140010001000000018000002000000001800000110)

private theorem key302002433_slice0 : cauchyMapAt8 302002433 c4Blocks d2c3Map = poly502 := (CompiledRows.c4Check 302002433).trans (by decide +kernel)

private def poly503 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x11101000000000001710000100000000170010010000000007001000100000000700000110)

private theorem key302002433_slice1 : cauchyMapAt8 302002433 P5Blocks negD2c2Map = poly503 := (CompiledRows.P5Check 302002433).trans (by decide +kernel)

private theorem key302002433_slice2 : cauchyMapAt8 302002433 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 302002433).trans (by decide +kernel)

private theorem key302002433_slice3 : cauchyMapAt8 302002433 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002433).trans (by decide +kernel)

private def poly504 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x181100000000000008100000100000002a0110000000000030010001000000001001000010000000120020000000000024001001000000000c0010001000000018000002000000001000000110)

private theorem key302002433_sum : mergeRows8 32 [poly502, poly503, poly3, poly3] = poly504 := by decide +kernel

private theorem key302002433_sign : coefficientCheck8 poly504 = true := by decide +kernel

private theorem key302002433 : checkKey 302002433 = true :=
  checkSlices key302002433_slice0 key302002433_slice1 key302002433_slice2 key302002433_slice3 key302002433_sum key302002433_sign

private def poly505 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x20110000000000001e10100000000000101000100000000018100001000000000810000010000000181000000100000010020000000000004a01100000000000180100100000000040010001000000001001000010000000180100000100000020002000000000001c00101000000000480010010000000014001000100000002a00100001000000200000110000000018000010010000001000000200000000180000011000000018000001010000001000000011)

private theorem key302002448_slice0 : cauchyMapAt8 302002448 c4Blocks d2c3Map = poly505 := (CompiledRows.c4Check 302002448).trans (by decide +kernel)

private def poly506 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xb101000000000000f100001000000000b011000000000000f010010000000000f010000100000000f001001000000000b00100010)

private theorem key302002448_slice1 : cauchyMapAt8 302002448 P5Blocks negD2c2Map = poly506 := (CompiledRows.P5Check 302002448).trans (by decide +kernel)

private def poly507 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf110000000000000b101000000000000f100010000000000f100000100000000f011000000000000f010001000000000b002000000000000f001010000000000b001001000000000f001000100000000f000011000000000f00000110)

private theorem key302002448_slice2 : cauchyMapAt8 302002448 l5Blocks negL5Map = poly507 := (CompiledRows.l5Check 302002448).trans (by decide +kernel)

private theorem key302002448_slice3 : cauchyMapAt8 302002448 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002448).trans (by decide +kernel)

private def poly508 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x1011000000000000061010000000000008100001000000000710000010000000181000000100000010020000000000002e0110000000000008010010000000003001000100000000180100000100000014002000000000000c001010000000002c0010010000000007001000100000002a00100001000000100000110000000018000010010000001000000200000000080000011000000018000001010000001000000011)

private theorem key302002448_sum : mergeRows8 32 [poly505, poly506, poly507, poly3] = poly508 := by decide +kernel

private theorem key302002448_sign : coefficientCheck8 poly508 = true := by decide +kernel

private theorem key302002448 : checkKey 302002448 = true :=
  checkSlices key302002448_slice0 key302002448_slice1 key302002448_slice2 key302002448_slice3 key302002448_sum key302002448_sign

private theorem batch176 : Checked [302002449, 302002464] := checkedRun (by decide +kernel)

private def poly509 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x82000000000000010110000000000002210100000000000281000010000000018100000010000001601100000000000180100010000000014002000000000003a00100100000000180010000100000018000002000000001800000101)

private theorem key302002688_slice0 : cauchyMapAt8 302002688 c4Blocks d2c3Map = poly509 := (CompiledRows.c4Check 302002688).trans (by decide +kernel)

private def poly510 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xb101000000000000f100001000000000f00100100)

private theorem key302002688_slice1 : cauchyMapAt8 302002688 P5Blocks negD2c2Map = poly510 := (CompiledRows.P5Check 302002688).trans (by decide +kernel)

private def poly511 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7200000000000000f101000000000000f1000010000000007002000000000000f001001000000000700000200)

private theorem key302002688_slice2 : cauchyMapAt8 302002688 l5Blocks negL5Map = poly511 := (CompiledRows.l5Check 302002688).trans (by decide +kernel)

private theorem key302002688_slice3 : cauchyMapAt8 302002688 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 302002688).trans (by decide +kernel)

private def poly512 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x1011000000000000061010000000000008100001000000001810000001000000160110000000000018010001000000000c002000000000001a00100100000000180010000100000010000002000000001800000101)

private theorem key302002688_sum : mergeRows8 32 [poly509, poly510, poly511, poly3] = poly512 := by decide +kernel

private theorem key302002688_sign : coefficientCheck8 poly512 = true := by decide +kernel

private theorem key302002688 : checkKey 302002688 = true :=
  checkSlices key302002688_slice0 key302002688_slice1 key302002688_slice2 key302002688_slice3 key302002688_sum key302002688_sign

private theorem batch178 : Checked [302002689, 302002704] := checkedRun (by decide +kernel)

private theorem certified : Checked shard43 :=
  (both
 (both
 (both
 (both
 (both
 (both
 (both
 batch0
 (single key288362496))
 (both
 (single key288362497)
 (both
 batch3
 (single key288362512))))
 (both
 (both
 (single key288362513)
 (both
 batch6
 (single key288362528)))
 (both
 (single key288362529)
 (both
 batch9
 (single key288362752)))))
 (both
 (both
 (both
 (single key288362753)
 batch12)
 (both
 (single key288362768)
 (both
 (single key288362769)
 batch15)))
 (both
 (both
 (single key288362784)
 (both
 batch17
 (single key288366592)))
 (both
 (single key288366593)
 (both
 batch20
 (single key288366608))))))
 (both
 (both
 (both
 (both
 (single key288366609)
 batch23)
 (both
 (single key288366624)
 (both
 batch25
 (single key288366864))))
 (both
 (both
 batch27
 (both
 (single key288370704)
 batch29))
 (both
 (single key288423936)
 (both
 (single key288423937)
 batch32))))
 (both
 (both
 (both
 (single key288423952)
 (single key288423953))
 (both
 batch35
 (both
 (single key288423968)
 batch37)))
 (both
 (both
 (single key288424192)
 (both
 (single key288424193)
 batch40))
 (both
 (single key288424208)
 (both
 batch42
 (single key288428032)))))))
 (both
 (both
 (both
 (both
 (both
 (single key288428033)
 batch45)
 (both
 (single key288428048)
 (both
 (single key288428049)
 batch48)))
 (both
 (both
 (single key288428288)
 (both
 (single key288428289)
 batch51))
 (both
 (single key288432128)
 (both
 batch53
 (single key288432144)))))
 (both
 (both
 (both
 batch55
 batch56)
 (both
 batch57
 (both
 batch58
 batch59)))
 (both
 (both
 batch60
 (both
 (single key301989888)
 (single key301989889)))
 (both
 (single key301989890)
 (both
 (single key301989904)
 (single key301989905))))))
 (both
 (both
 (both
 (both
 (single key301989906)
 (single key301989920))
 (both
 (single key301989921)
 (both
 (single key301989922)
 (single key301989936))))
 (both
 (both
 (single key301989937)
 (both
 (single key301989938)
 (single key301989952)))
 (both
 (single key301989953)
 (both
 (single key301990144)
 (single key301990145)))))
 (both
 (both
 (both
 (single key301990146)
 (both
 (single key301990160)
 (single key301990161)))
 (both
 (single key301990162)
 (both
 (single key301990176)
 (single key301990177))))
 (both
 (both
 (single key301990178)
 (both
 (single key301990192)
 (single key301990193)))
 (both
 (single key301990400)
 (both
 (single key301990401)
 (single key301990402))))))))
 (both
 (both
 (both
 (both
 (both
 (both
 (single key301990416)
 (single key301990417))
 (both
 (single key301990418)
 (both
 (single key301990432)
 (single key301990433))))
 (both
 (both
 (single key301990656)
 (both
 (single key301990657)
 (single key301990658)))
 (both
 (single key301990672)
 (both
 (single key301990673)
 (single key301990912)))))
 (both
 (both
 (both
 (single key301990913)
 (single key301993984))
 (both
 (single key301993985)
 (both
 (single key301993986)
 (single key301994000))))
 (both
 (both
 (single key301994001)
 (both
 (single key301994002)
 (single key301994016)))
 (both
 (single key301994017)
 (both
 (single key301994018)
 (single key301994032))))))
 (both
 (both
 (both
 (both
 (single key301994033)
 batch112)
 (both
 (single key301994048)
 (both
 batch114
 (single key301994240))))
 (both
 (both
 (single key301994241)
 (both
 (single key301994242)
 (single key301994256)))
 (both
 (single key301994257)
 (both
 (single key301994258)
 (single key301994272)))))
 (both
 (both
 (both
 (single key301994273)
 (both
 batch123
 (single key301994288)))
 (both
 batch125
 (both
 (single key301994496)
 (single key301994497))))
 (both
 (both
 (single key301994498)
 (both
 (single key301994512)
 (single key301994513)))
 (both
 batch131
 (both
 (single key301994528)
 batch133))))))
 (both
 (both
 (both
 (both
 (both
 (single key301994752)
 (single key301994753))
 (both
 batch136
 (both
 (single key301994768)
 batch138)))
 (both
 (both
 (single key301995008)
 (both
 batch140
 (single key301998080)))
 (both
 (single key301998081)
 (both
 (single key301998082)
 (single key301998096)))))
 (both
 (both
 (both
 (single key301998097)
 (single key301998098))
 (both
 (single key301998112)
 (both
 (single key301998113)
 batch149)))
 (both
 (both
 (single key301998128)
 (both
 batch151
 (single key301998336)))
 (both
 (single key301998337)
 (both
 (single key301998338)
 (single key301998352))))))
 (both
 (both
 (both
 (both
 (single key301998353)
 batch157)
 (both
 (single key301998368)
 (both
 batch159
 (single key301998592))))
 (both
 (both
 (single key301998593)
 (both
 batch162
 (single key301998608)))
 (both
 batch164
 (both
 (single key301998848)
 batch166))))
 (both
 (both
 (both
 (single key302002176)
 (both
 (single key302002177)
 (single key302002192)))
 (both
 (single key302002193)
 (both
 (single key302002208)
 batch172)))
 (both
 (both
 (single key302002432)
 (both
 (single key302002433)
 (single key302002448)))
 (both
 batch176
 (both
 (single key302002688)
 batch178))))))))

theorem shard43_all : (shard43.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := certified.valid

theorem shard43_coeff : ∀ k ∈ shard43, coefficientCheck8 (cauchySumMapAt8 k bandPairs) = true :=
  List.all_eq_true.mp shard43_all

#print axioms shard43_all

#print axioms shard43_coeff

end Conjectures.EnzymeCRNT.VassenaBandShard43
