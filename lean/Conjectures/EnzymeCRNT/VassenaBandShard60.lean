import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandShard60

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

private theorem batch0 : Checked [805438465] := checkedRun (by decide +kernel)

private def poly0 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x20310000000000008030000010000000602100100000000100210000100000018020001010000001802000002000000120110010100000010011000020000001801000102000000080100000300000006001001020000000200100003)

private theorem key805441536_slice0 : cauchyMapAt8 805441536 c4Blocks d2c3Map = poly0 := (CompiledRows.c4Check 805441536).trans (by decide +kernel)

private def poly1 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30210000100000005011001010000000301100002)

private theorem key805441536_slice1 : cauchyMapAt8 805441536 P5Blocks negD2c2Map = poly1 := (CompiledRows.P5Check 805441536).trans (by decide +kernel)

private def poly2 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30210000100000007020000020000000301100002)

private theorem key805441536_slice2 : cauchyMapAt8 805441536 l5Blocks negL5Map = poly2 := (CompiledRows.l5Check 805441536).trans (by decide +kernel)

private def poly3 : Poly8 := wordPoly (nat_lit 0) (nat_lit 0x0)

private theorem key805441536_slice3 : cauchyMapAt8 805441536 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805441536).trans (by decide +kernel)

private def poly4 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x203100000000000080300000100000006021001000000000802100001000000180200010100000010020000020000000c0110010100000008011000020000001801000102000000080100000300000006001001020000000200100003)

private theorem key805441536_sum : mergeRows8 32 [poly0, poly1, poly2, poly3] = poly4 := by decide +kernel

private theorem key805441536_sign : coefficientCheck8 poly4 = true := by decide +kernel

private theorem key805441536 : checkKey 805441536 = true :=
  checkSlices key805441536_slice0 key805441536_slice1 key805441536_slice2 key805441536_slice3 key805441536_sum key805441536_sign

private def poly5 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x803000000000000100210000000000018020001000000001002000010000000300200000100000012011001000000000c011000100000002001100001000000180100011000000030010001010000002801000011000000180100000200000006001001100000000c001001010000000a00100011000000060010000200000018000001110000000800000012)

private theorem key805441537_slice0 : cauchyMapAt8 805441537 c4Blocks d2c3Map = poly5 := (CompiledRows.c4Check 805441537).trans (by decide +kernel)

private def poly6 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x3021000000000000f0200001000000005011001000000000901100010000000070110000100000017010001100000000f0100001100000005001001100000000300100011)

private theorem key805441537_slice1 : cauchyMapAt8 805441537 P5Blocks negD2c2Map = poly6 := (CompiledRows.P5Check 805441537).trans (by decide +kernel)

private def poly7 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x3021000000000000f02000001000000030110001000000007011000010000000f010000110000000300100011)

private theorem key805441537_slice2 : cauchyMapAt8 805441537 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 805441537).trans (by decide +kernel)

private def poly8 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x201100010)

private theorem key805441537_slice3 : cauchyMapAt8 805441537 P6m6N6Blocks W0Map = poly8 := (CompiledRows.P6m6N6Check 805441537).trans (by decide +kernel)

private def poly9 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x8030000000000000802100000000000180200010000000020020000010000000c0110010000000010011000010000003001000101000000080100001100000018010000020000000c001001010000000200100011000000060010000200000018000001110000000800000012)

private theorem key805441537_sum : mergeRows8 32 [poly5, poly6, poly7, poly8] = poly9 := by decide +kernel

private theorem key805441537_sign : coefficientCheck8 poly9 = true := by decide +kernel

private theorem key805441537 : checkKey 805441537 = true :=
  checkSlices key805441537_slice0 key805441537_slice1 key805441537_slice2 key805441537_slice3 key805441537_sum key805441537_sign

private def poly10 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x1802000000000000100110000000000018010001000000002801000010000000180100000100000006001001000000000a001000100000000600100001000000180000011000000008000000200000001000000011)

private theorem key805441538_slice0 : cauchyMapAt8 805441538 c4Blocks d2c3Map = poly10 := (CompiledRows.c4Check 805441538).trans (by decide +kernel)

private def poly11 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x3011000000000000f010000100000000300100010)

private theorem key805441538_slice1 : cauchyMapAt8 805441538 P5Blocks negD2c2Map = poly11 := (CompiledRows.P5Check 805441538).trans (by decide +kernel)

private def poly12 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x70200000000000003011000000000000f0100001000000003001000100000000700000020)

private theorem key805441538_slice2 : cauchyMapAt8 805441538 l5Blocks negL5Map = poly12 := (CompiledRows.l5Check 805441538).trans (by decide +kernel)

private theorem key805441538_slice3 : cauchyMapAt8 805441538 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805441538).trans (by decide +kernel)

private def poly13 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x1002000000000000080110000000000018010001000000000801000010000000180100000100000006001001000000000200100010000000060010000100000018000001100000001000000011)

private theorem key805441538_sum : mergeRows8 32 [poly10, poly11, poly12, poly3] = poly13 := by decide +kernel

private theorem key805441538_sign : coefficientCheck8 poly13 = true := by decide +kernel

private theorem key805441538 : checkKey 805441538 = true :=
  checkSlices key805441538_slice0 key805441538_slice1 key805441538_slice2 key805441538_slice3 key805441538_sum key805441538_sign

private theorem batch4 : Checked [805441539] := checkedRun (by decide +kernel)

private def poly14 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x602100000000000080200100000000018020000010000000401101000000000120110000100000018010010010000001801000002000000040010100100000006001000020000000800001002)

private theorem key805441552_slice0 : cauchyMapAt8 805441552 c4Blocks d2c3Map = poly14 := (CompiledRows.c4Check 805441552).trans (by decide +kernel)

private def poly15 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x5011000010000000701001001)

private theorem key805441552_slice1 : cauchyMapAt8 805441552 P5Blocks negD2c2Map = poly15 := (CompiledRows.P5Check 805441552).trans (by decide +kernel)

private theorem key805441552_slice2 : cauchyMapAt8 805441552 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 805441552).trans (by decide +kernel)

private theorem key805441552_slice3 : cauchyMapAt8 805441552 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805441552).trans (by decide +kernel)

private def poly16 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x6021000000000000802001000000000180200000100000004011010000000000c0110000100000010010010010000001801000002000000040010100100000006001000020000000800001002)

private theorem key805441552_sum : mergeRows8 32 [poly14, poly15, poly3, poly3] = poly16 := by decide +kernel

private theorem key805441552_sign : coefficientCheck8 poly16 = true := by decide +kernel

private theorem key805441552 : checkKey 805441552 = true :=
  checkSlices key805441552_slice0 key805441552_slice1 key805441552_slice2 key805441552_slice3 key805441552_sum key805441552_sign

private def poly17 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x18020000000000001201100000000000180100100000000018010000100000003001000001000000040010100000000006001000100000000c00100001000000080000101000000010000010010000001800000011)

private theorem key805441553_slice0 : cauchyMapAt8 805441553 c4Blocks d2c3Map = poly17 := (CompiledRows.c4Check 805441553).trans (by decide +kernel)

private def poly18 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5011000000000000701001000000000170100001000000005001000100000000700001010)

private theorem key805441553_slice1 : cauchyMapAt8 805441553 P5Blocks negD2c2Map = poly18 := (CompiledRows.P5Check 805441553).trans (by decide +kernel)

private theorem key805441553_slice2 : cauchyMapAt8 805441553 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 805441553).trans (by decide +kernel)

private theorem key805441553_slice3 : cauchyMapAt8 805441553 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805441553).trans (by decide +kernel)

private def poly19 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x18020000000000000c011000000000001001001000000000300100000100000004001010000000000c0010000100000010000010010000001800000011)

private theorem key805441553_sum : mergeRows8 32 [poly17, poly18, poly3, poly3] = poly19 := by decide +kernel

private theorem key805441553_sign : coefficientCheck8 poly19 = true := by decide +kernel

private theorem key805441553 : checkKey 805441553 = true :=
  checkSlices key805441553_slice0 key805441553_slice1 key805441553_slice2 key805441553_slice3 key805441553_sum key805441553_sign

private theorem batch7 : Checked [805441554] := checkedRun (by decide +kernel)

private def poly20 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x8120000000000000a111000000000001811000100000000281100000100000006101001000000000c10100001000000181000010100000010100000020000000c02100000000000180200000100000008012000000000001e011001000000003e011000010000003001000101000000300100000200000006002001000000000a0020000100000024001001010000001c0010000200000018000001020000000800000003)

private theorem key805441792_slice0 : cauchyMapAt8 805441792 c4Blocks d2c3Map = poly20 := (CompiledRows.c4Check 805441792).trans (by decide +kernel)

private def poly21 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3111000000000000f110000010000000510100100000000091010000100000017100001010000000f100000020000001301100001000000030020000100000017001001010000000f00100002)

private theorem key805441792_slice1 : cauchyMapAt8 805441792 P5Blocks negD2c2Map = poly21 := (CompiledRows.P5Check 805441792).trans (by decide +kernel)

private def poly22 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3111000000000000f110000010000000310100001000000030120000000000013011000010000000f0100000200000003002000010000000300100002)

private theorem key805441792_slice2 : cauchyMapAt8 805441792 l5Blocks negL5Map = poly22 := (CompiledRows.l5Check 805441792).trans (by decide +kernel)

private def poly23 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x210100001)

private theorem key805441792_slice3 : cauchyMapAt8 805441792 P6m6N6Blocks W0Map = poly23 := (CompiledRows.P6m6N6Check 805441792).trans (by decide +kernel)

private def poly24 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x8120000000000000211100000000000181100010000000008110000010000000c02100000000000180200000100000004012000000000001e01100100000000160110000100000030010001010000002001000002000000060020010000000002002000010000000c00100101000000080010000200000018000001020000000800000003)

private theorem key805441792_sum : mergeRows8 32 [poly20, poly21, poly22, poly23] = poly24 := by decide +kernel

private theorem key805441792_sign : coefficientCheck8 poly24 = true := by decide +kernel

private theorem key805441792 : checkKey 805441792 = true :=
  checkSlices key805441792_slice0 key805441792_slice1 key805441792_slice2 key805441792_slice3 key805441792_sum key805441792_sign

private def poly25 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x28110000000000000c1010000000000018100001000000001010000010000000201000000100000018020000000000003e011000000000003001000100000000200100001000000060010000010000000a002000000000002400100100000000180010001000000038001000010000001800000110000000300000010100000028000000110000001800000002)

private theorem key805441793_slice0 : cauchyMapAt8 805441793 c4Blocks d2c3Map = poly25 := (CompiledRows.c4Check 805441793).trans (by decide +kernel)

private def poly26 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x51010000000000007100001000000000f1000000100000013011000000000001f01000010000000030020000000000017001001000000000f001000100000001f0010000100000017000001100000000f00000011)

private theorem key805441793_slice1 : cauchyMapAt8 805441793 P5Blocks negD2c2Map = poly26 := (CompiledRows.P5Check 805441793).trans (by decide +kernel)

private def poly27 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xf1100000000000003101000000000000f1000001000000013011000000000001f0100000100000003002000000000000f0010001000000007001000010000000f00000011)

private theorem key805441793_slice2 : cauchyMapAt8 805441793 l5Blocks negL5Map = poly27 := (CompiledRows.l5Check 805441793).trans (by decide +kernel)

private def poly28 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb100010000000000200100010)

private theorem key805441793_slice3 : cauchyMapAt8 805441793 P6m6N6Blocks W0Map = poly28 := (CompiledRows.P6m6N6Check 805441793).trans (by decide +kernel)

private def poly29 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x181100000000000002101000000000000b1000100000000010100001000000001010000001000000180200000000000016011000000000003001000100000000400100000100000002002000000000000c0010010000000005001000100000001000100001000000300000010100000008000000110000001800000002)

private theorem key805441793_sum : mergeRows8 32 [poly25, poly26, poly27, poly28] = poly29 := by decide +kernel

private theorem key805441793_sign : coefficientCheck8 poly29 = true := by decide +kernel

private theorem key805441793 : checkKey 805441793 = true :=
  checkSlices key805441793_slice0 key805441793_slice1 key805441793_slice2 key805441793_slice3 key805441793_sum key805441793_sign

private def poly30 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x101000000000000030010000000000001c00100000000000180000010000000028000000100000001800000001)

private theorem key805441794_slice0 : cauchyMapAt8 805441794 c4Blocks d2c3Map = poly30 := (CompiledRows.c4Check 805441794).trans (by decide +kernel)

private def poly31 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xf001000000000000f00000010)

private theorem key805441794_slice1 : cauchyMapAt8 805441794 P5Blocks negD2c2Map = poly31 := (CompiledRows.P5Check 805441794).trans (by decide +kernel)

private def poly32 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf0100000000000003001000000000000f00000010)

private theorem key805441794_slice2 : cauchyMapAt8 805441794 l5Blocks negL5Map = poly32 := (CompiledRows.l5Check 805441794).trans (by decide +kernel)

private theorem key805441794_slice3 : cauchyMapAt8 805441794 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805441794).trans (by decide +kernel)

private def poly33 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x101000000000000020010000000000000800100000000000180000010000000008000000100000001800000001)

private theorem key805441794_sum : mergeRows8 32 [poly30, poly31, poly32, poly3] = poly33 := by decide +kernel

private theorem key805441794_sign : coefficientCheck8 poly33 = true := by decide +kernel

private theorem key805441794 : checkKey 805441794 = true :=
  checkSlices key805441794_slice0 key805441794_slice1 key805441794_slice2 key805441794_slice3 key805441794_sum key805441794_sign

private theorem batch11 : Checked [805441795] := checkedRun (by decide +kernel)

private def poly34 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x101100000000000004101000000000000810001000000000101000000100000014011000000000000801001000000000200100000100000004002000000000000800101000000000180010000100000010000010010000001000000002)

private theorem key805441808_slice0 : cauchyMapAt8 805441808 c4Blocks d2c3Map = poly34 := (CompiledRows.c4Check 805441808).trans (by decide +kernel)

private def poly35 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x3101000000000000f100000010000000f00100001)

private theorem key805441808_slice1 : cauchyMapAt8 805441808 P5Blocks negD2c2Map = poly35 := (CompiledRows.P5Check 805441808).trans (by decide +kernel)

private theorem key805441808_slice2 : cauchyMapAt8 805441808 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 805441808).trans (by decide +kernel)

private theorem key805441808_slice3 : cauchyMapAt8 805441808 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805441808).trans (by decide +kernel)

private def poly36 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x1011000000000000081000100000000014011000000000000801001000000000200100000100000004002000000000000800101000000000080010000100000010000010010000001000000002)

private theorem key805441808_sum : mergeRows8 32 [poly34, poly35, poly3, poly3] = poly36 := by decide +kernel

private theorem key805441808_sign : coefficientCheck8 poly36 = true := by decide +kernel

private theorem key805441808 : checkKey 805441808 = true :=
  checkSlices key805441808_slice0 key805441808_slice1 key805441808_slice2 key805441808_slice3 key805441808_sum key805441808_sign

private theorem batch13 : Checked [805441809, 805441810] := checkedRun (by decide +kernel)

private def poly37 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x8200000000000001011000000000000161010000000000018100001000000002810000001000000120110000000000018010000010000000c0020000000000018001001000000002e0010000100000018000001010000001800000002)

private theorem key805442048_slice0 : cauchyMapAt8 805442048 c4Blocks d2c3Map = poly37 := (CompiledRows.c4Check 805442048).trans (by decide +kernel)

private theorem key805442048_slice1 : cauchyMapAt8 805442048 P5Blocks negD2c2Map = poly35 := (CompiledRows.P5Check 805442048).trans (by decide +kernel)

private def poly38 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7200000000000000f101000000000000f1000000100000007002000000000000f001000010000000700000002)

private theorem key805442048_slice2 : cauchyMapAt8 805442048 l5Blocks negL5Map = poly38 := (CompiledRows.l5Check 805442048).trans (by decide +kernel)

private theorem key805442048_slice3 : cauchyMapAt8 805442048 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805442048).trans (by decide +kernel)

private def poly39 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x101100000000000002101000000000001810000100000000081000000100000012011000000000001801000001000000040020000000000018001001000000000e0010000100000018000001010000001000000002)

private theorem key805442048_sum : mergeRows8 32 [poly37, poly35, poly38, poly3] = poly39 := by decide +kernel

private theorem key805442048_sign : coefficientCheck8 poly39 = true := by decide +kernel

private theorem key805442048 : checkKey 805442048 = true :=
  checkSlices key805442048_slice0 key805442048_slice1 key805442048_slice2 key805442048_slice3 key805442048_sum key805442048_sign

private def poly40 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x281000000000000018010000000000002e00100000000000180000010000000010000000100000003000000001)

private theorem key805442049_slice0 : cauchyMapAt8 805442049 c4Blocks d2c3Map = poly40 := (CompiledRows.c4Check 805442049).trans (by decide +kernel)

private theorem key805442049_slice1 : cauchyMapAt8 805442049 P5Blocks negD2c2Map = poly31 := (CompiledRows.P5Check 805442049).trans (by decide +kernel)

private def poly41 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xf100000000000000f001000000000000f00000001)

private theorem key805442049_slice2 : cauchyMapAt8 805442049 l5Blocks negL5Map = poly41 := (CompiledRows.l5Check 805442049).trans (by decide +kernel)

private theorem key805442049_slice3 : cauchyMapAt8 805442049 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805442049).trans (by decide +kernel)

private def poly42 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x181000000000000018010000000000000e0010000000000018000001000000002000000001)

private theorem key805442049_sum : mergeRows8 32 [poly40, poly31, poly41, poly3] = poly42 := by decide +kernel

private theorem key805442049_sign : coefficientCheck8 poly42 = true := by decide +kernel

private theorem key805442049 : checkKey 805442049 = true :=
  checkSlices key805442049_slice0 key805442049_slice1 key805442049_slice2 key805442049_slice3 key805442049_sum key805442049_sign

private theorem batch16 : Checked [805442050, 805442064, 805442065, 805442304, 805442305] := checkedRun (by decide +kernel)

private theorem batch17 : Checked [805502976] := checkedRun (by decide +kernel)

private def poly43 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x4030000000000000802010000000000080200010000000008020000100000001802000001000000080101001000000010010100010000000801000110000000100100010100000014010000110000000c01000002000000080001001100000008000001110000000400000012)

private theorem key805502977_slice0 : cauchyMapAt8 805502977 c4Blocks d2c3Map = poly43 := (CompiledRows.c4Check 805502977).trans (by decide +kernel)

private def poly44 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x702000010000000070101001000000007010001100000000701000011)

private theorem key805502977_slice1 : cauchyMapAt8 805502977 P5Blocks negD2c2Map = poly44 := (CompiledRows.P5Check 805502977).trans (by decide +kernel)

private def poly45 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7020000010000000701000011)

private theorem key805502977_slice2 : cauchyMapAt8 805502977 l5Blocks negL5Map = poly45 := (CompiledRows.l5Check 805502977).trans (by decide +kernel)

private theorem key805502977_slice3 : cauchyMapAt8 805502977 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805502977).trans (by decide +kernel)

private def poly46 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x4030000000000000802010000000000080200010000000010020000010000001001010001000000100100010100000004010000110000000c01000002000000080001001100000008000001110000000400000012)

private theorem key805502977_sum : mergeRows8 32 [poly43, poly44, poly45, poly3] = poly46 := by decide +kernel

private theorem key805502977_sign : coefficientCheck8 poly46 = true := by decide +kernel

private theorem key805502977 : checkKey 805502977 = true :=
  checkSlices key805502977_slice0 key805502977_slice1 key805502977_slice2 key805502977_slice3 key805502977_sum key805502977_sign

private theorem batch19 : Checked [805502978, 805502979, 805502992, 805502993, 805502994] := checkedRun (by decide +kernel)

private def poly47 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x41200000000000008110100000000000811000100000000141100000100000008100100010000000810000101000000081000000200000004021000000000000c02000001000000060111000000000008011001000000001001100001000000100101000100000010010001010000001801000002000000060011000100000008001001010000000600100002000000080001000200000008000001020000000400000003)

private theorem key805503232_slice0 : cauchyMapAt8 805503232 c4Blocks d2c3Map = poly47 := (CompiledRows.c4Check 805503232).trans (by decide +kernel)

private def poly48 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x7110000010000000710010001000000071000010100000007100000020000000701100001000000050011000100000007001001010000000700100002)

private theorem key805503232_slice1 : cauchyMapAt8 805503232 P5Blocks negD2c2Map = poly48 := (CompiledRows.P5Check 805503232).trans (by decide +kernel)

private def poly49 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x71100000100000007011000010000000701000002)

private theorem key805503232_slice2 : cauchyMapAt8 805503232 l5Blocks negL5Map = poly49 := (CompiledRows.l5Check 805503232).trans (by decide +kernel)

private theorem key805503232_slice3 : cauchyMapAt8 805503232 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805503232).trans (by decide +kernel)

private def poly50 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x41200000000000008110100000000000811000100000000041100000100000004021000000000000c02000001000000060111000000000008011001000000001001010001000000100100010100000010010000020000000100100002000000080001000200000008000001020000000400000003)

private theorem key805503232_sum : mergeRows8 32 [poly47, poly48, poly49, poly3] = poly50 := by decide +kernel

private theorem key805503232_sign : coefficientCheck8 poly50 = true := by decide +kernel

private theorem key805503232 : checkKey 805503232 = true :=
  checkSlices key805503232_slice0 key805503232_slice1 key805503232_slice2 key805503232_slice3 key805503232_sum key805503232_sign

private def poly51 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x12110000000000000810010000000000081000010000000008100000100000000e100000010000000c02000000000000100110000000000010010100000000001001000100000000100100001000000030010000010000000600110000000000080010010000000006001000100000000c00100001000000080001001000000010000100010000000800000110000000100000010100000014000000110000000c00000002)

private theorem key805503233_slice0 : cauchyMapAt8 805503233 c4Blocks d2c3Map = poly51 := (CompiledRows.c4Check 805503233).trans (by decide +kernel)

private def poly52 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x110000100000000071000000100000007011000000000000f010000100000000500110000000000070010010000000001001000100000000f00100001000000070001001000000007000001100000000700000011)

private theorem key805503233_slice1 : cauchyMapAt8 805503233 P5Blocks negD2c2Map = poly52 := (CompiledRows.P5Check 805503233).trans (by decide +kernel)

private def poly53 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x711000000000000071000001000000007011000000000000f0100000100000007001000100000000700000011)

private theorem key805503233_slice2 : cauchyMapAt8 805503233 l5Blocks negL5Map = poly53 := (CompiledRows.l5Check 805503233).trans (by decide +kernel)

private theorem key805503233_slice3 : cauchyMapAt8 805503233 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805503233).trans (by decide +kernel)

private def poly54 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xa110000000000000810010000000000061000010000000006100000010000000c02000000000000100101000000000010010001000000002001000001000000030010001000000003001000010000001000010001000000100000010100000004000000110000000c00000002)

private theorem key805503233_sum : mergeRows8 32 [poly51, poly52, poly53, poly3] = poly54 := by decide +kernel

private theorem key805503233_sign : coefficientCheck8 poly54 = true := by decide +kernel

private theorem key805503233 : checkKey 805503233 = true :=
  checkSlices key805503233_slice0 key805503233_slice1 key805503233_slice2 key805503233_slice3 key805503233_sum key805503233_sign

private def poly55 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x610000000000000180100000000000006001000000000000800010000000000080000010000000014000000100000000c00000001)

private theorem key805503234_slice0 : cauchyMapAt8 805503234 c4Blocks d2c3Map = poly55 := (CompiledRows.c4Check 805503234).trans (by decide +kernel)

private def poly56 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000010)

private theorem key805503234_slice1 : cauchyMapAt8 805503234 P5Blocks negD2c2Map = poly56 := (CompiledRows.P5Check 805503234).trans (by decide +kernel)

private def poly57 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7010000000000000700000010)

private theorem key805503234_slice2 : cauchyMapAt8 805503234 l5Blocks negL5Map = poly57 := (CompiledRows.l5Check 805503234).trans (by decide +kernel)

private theorem key805503234_slice3 : cauchyMapAt8 805503234 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805503234).trans (by decide +kernel)

private def poly58 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x610000000000000100100000000000001001000000000000800010000000000080000010000000004000000100000000c00000001)

private theorem key805503234_sum : mergeRows8 32 [poly55, poly56, poly57, poly3] = poly58 := by decide +kernel

private theorem key805503234_sign : coefficientCheck8 poly58 = true := by decide +kernel

private theorem key805503234 : checkKey 805503234 = true :=
  checkSlices key805503234_slice0 key805503234_slice1 key805503234_slice2 key805503234_slice3 key805503234_sum key805503234_sign

private theorem batch23 : Checked [805503235, 805503248, 805503249, 805503250] := checkedRun (by decide +kernel)

private def poly59 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x4200000000000000811000000000000061010000000000008100100000000000810000100000000141000000100000008011000000000000c010000010000000200200000000000060011000000000008001001000000001000100001000000080001000100000008000001010000000c00000002)

private theorem key805503488_slice0 : cauchyMapAt8 805503488 c4Blocks d2c3Map = poly59 := (CompiledRows.c4Check 805503488).trans (by decide +kernel)

private def poly60 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7100000010000000700100001)

private theorem key805503488_slice1 : cauchyMapAt8 805503488 P5Blocks negD2c2Map = poly60 := (CompiledRows.P5Check 805503488).trans (by decide +kernel)

private def poly61 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x32000000000000007101000000000000710000001000000030020000000000007001000010000000300000002)

private theorem key805503488_slice2 : cauchyMapAt8 805503488 l5Blocks negL5Map = poly61 := (CompiledRows.l5Check 805503488).trans (by decide +kernel)

private theorem key805503488_slice3 : cauchyMapAt8 805503488 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 805503488).trans (by decide +kernel)

private def poly62 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x811000000000000011010000000000008100100000000000810000100000000041000000100000008011000000000000c01000001000000010020000000000006001100000000000800100100000000080001000100000008000001010000000800000002)

private theorem key805503488_sum : mergeRows8 32 [poly59, poly60, poly61, poly3] = poly62 := by decide +kernel

private theorem key805503488_sign : coefficientCheck8 poly62 = true := by decide +kernel

private theorem key805503488 : checkKey 805503488 = true :=
  checkSlices key805503488_slice0 key805503488_slice1 key805503488_slice2 key805503488_slice3 key805503488_sum key805503488_sign

private theorem batch25 : Checked [805503489, 805503490, 805503504, 805503505, 805503744] := checkedRun (by decide +kernel)

private theorem batch26 : Checked [805503745, 805507072, 805507073, 805507074, 805507328] := checkedRun (by decide +kernel)

private theorem batch27 : Checked [805507329, 805507330, 805507584, 805507585, 805568512] := checkedRun (by decide +kernel)

private theorem batch28 : Checked [805568513, 805568514, 805568768, 805568769, 805568770] := checkedRun (by decide +kernel)

private theorem batch29 : Checked [805569024, 805569025, 806354944] := checkedRun (by decide +kernel)

private def poly63 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x203000200000000020300011000000004030001010000000203000011000000060201020000000006020101100000000c02010101000000060201001100000004020003000000000802000210000000180200020100000014020001110000000c02000102000000040200001200000004010103000000000801010210000000180101020100000014010101110000000c01010102000000040101001200000006010003100000000c010003010000001e0100021100000012010002020000001201000112000000020001031000000004000103010000000a000102110000000600010202000000060001011200000008000003110000000800000212)

private theorem key806354945_slice0 : cauchyMapAt8 806354945 c4Blocks d2c3Map = poly63 := (CompiledRows.c4Check 806354945).trans (by decide +kernel)

private def poly64 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x1030001100000000502010110000000070200021000000007020001110000000701010210000000070101011100000005010003100000000b010002110000000501000112000000010001031000000003000102110000000100010112)

private theorem key806354945_slice1 : cauchyMapAt8 806354945 P5Blocks negD2c2Map = poly64 := (CompiledRows.P5Check 806354945).trans (by decide +kernel)

private def poly65 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7020002010000000702000111000000070101020100000007010101110000000b010002110000000300010211)

private theorem key806354945_slice2 : cauchyMapAt8 806354945 l5Blocks negL5Map = poly65 := (CompiledRows.l5Check 806354945).trans (by decide +kernel)

private theorem key806354945_slice3 : cauchyMapAt8 806354945 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354945).trans (by decide +kernel)

private def poly66 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x2030002000000000403000101000000020300001100000006020102000000000c0201010100000006020100110000000402000300000000100200020100000004020001110000000c0200010200000004020000120000000401010300000000100101020100000004010101110000000c0101010200000004010100120000000c01000301000000060100021100000012010002020000000c01000112000000040001030100000002000102110000000600010202000000040001011200000008000003110000000800000212)

private theorem key806354945_sum : mergeRows8 32 [poly63, poly64, poly65, poly3] = poly66 := by decide +kernel

private theorem key806354945_sign : coefficientCheck8 poly66 = true := by decide +kernel

private theorem key806354945 : checkKey 806354945 = true :=
  checkSlices key806354945_slice0 key806354945_slice1 key806354945_slice2 key806354945_slice3 key806354945_sum key806354945_sign

private def poly67 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x2030001000000000203000010000000060201010000000006020100100000000c0200020000000014020001100000000c02000101000000040200002000000008020000110000000c0101020000000014010101100000000c010101010000000401010020000000080101001100000006010003000000001e0100021000000012010002010000000c010001200000002401000111000000060100002100000002000103000000000a00010210000000060001020100000004000101200000000c0001011100000002000100210000000800000310000000080000022000000010000002110000000800000121)

private theorem key806354946_slice0 : cauchyMapAt8 806354946 c4Blocks d2c3Map = poly67 := (CompiledRows.c4Check 806354946).trans (by decide +kernel)

private def poly68 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70200011000000007010101100000000b010002100000000b0100011100000003000102100000000300010111)

private theorem key806354946_slice1 : cauchyMapAt8 806354946 P5Blocks negD2c2Map = poly68 := (CompiledRows.P5Check 806354946).trans (by decide +kernel)

private def poly69 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x302000200000000070200011000000003020000200000000301010200000000070101011000000003010100200000000b010002100000000b01000120000000030001021000000003000101200000000700000220)

private theorem key806354946_slice2 : cauchyMapAt8 806354946 l5Blocks negL5Map = poly69 := (CompiledRows.l5Check 806354946).trans (by decide +kernel)

private theorem key806354946_slice3 : cauchyMapAt8 806354946 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354946).trans (by decide +kernel)

private def poly70 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x203000100000000020300001000000006020101000000000602010010000000080200020000000004020001100000000c020001010000000802000011000000080101020000000004010101100000000c0101010100000008010100110000000601000300000000060100021000000012010002010000001801000111000000060100002100000002000103000000000200010210000000060001020100000008000101110000000200010021000000080000031000000010000002110000000800000121)

private theorem key806354946_sum : mergeRows8 32 [poly67, poly68, poly69, poly3] = poly70 := by decide +kernel

private theorem key806354946_sign : coefficientCheck8 poly70 = true := by decide +kernel

private theorem key806354946 : checkKey 806354946 = true :=
  checkSlices key806354946_slice0 key806354946_slice1 key806354946_slice2 key806354946_slice3 key806354946_sum key806354946_sign

private theorem batch32 : Checked [806354947] := checkedRun (by decide +kernel)

private def poly71 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x203001100000000020300100100000004030001010000000203000002000000060201110000000006020110010000000c0201010100000006020100020000000402001200000000140200110100000008020010020000000c02000201000000180200010200000004020000030000000401011200000000140101110100000008010110020000000c010102010000001801010102000000040101000300000012010012010000001e01001102000000060100100300000012010002020000000c0100010300000006000112010000000a0001110200000002000110030000000600010202000000040001010300000008000012020000000800001103)

private theorem key806354960_slice0 : cauchyMapAt8 806354960 c4Blocks d2c3Map = poly71 := (CompiledRows.c4Check 806354960).trans (by decide +kernel)

private def poly72 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x1030010010000000502011001000000070200110100000007020010020000000701011101000000070101100200000005010012010000000b010011020000000501001003000000010001120100000003000111020000000100011003)

private theorem key806354960_slice1 : cauchyMapAt8 806354960 P5Blocks negD2c2Map = poly72 := (CompiledRows.P5Check 806354960).trans (by decide +kernel)

private def poly73 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7020011010000000702000102000000070101110100000007010101020000000b010011020000000300011102)

private theorem key806354960_slice2 : cauchyMapAt8 806354960 l5Blocks negL5Map = poly73 := (CompiledRows.l5Check 806354960).trans (by decide +kernel)

private theorem key806354960_slice3 : cauchyMapAt8 806354960 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354960).trans (by decide +kernel)

private def poly74 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x2030011000000000403000101000000020300000200000006020111000000000c020101010000000602010002000000040200120000000004020011010000000c0200020100000010020001020000000402000003000000040101120000000004010111010000000c01010201000000100101010200000004010100030000000c01001201000000060100110200000012010002020000000c01000103000000040001120100000002000111020000000600010202000000040001010300000008000012020000000800001103)

private theorem key806354960_sum : mergeRows8 32 [poly71, poly72, poly73, poly3] = poly74 := by decide +kernel

private theorem key806354960_sign : coefficientCheck8 poly74 = true := by decide +kernel

private theorem key806354960 : checkKey 806354960 = true :=
  checkSlices key806354960_slice0 key806354960_slice1 key806354960_slice2 key806354960_slice3 key806354960_sum key806354960_sign

private def poly75 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010102000000001001010110000000300101010100000014010100110000000c01010002000000120100120000000012010011100000003c0100110100000012010010110000001201001002000000120100021000000024010002010000003c01000111000000240100010200000012010000120000000600011200000000060001111000000014000111010000000600011011000000060001100200000006000102100000000c0001020100000014000101110000000c0001010200000006000100120000000800001210000000100000120100000010000011110000001800001102000000080000101200000018000002110000001000000112) ++ wordPoly (nat_lit 19) (nat_lit 0x20300100000000004030001000000000203000010000000040300000100000006020110000000000c0201010000000006020100100000000c020100010000001402001100000000080200101000000010020010010000000c020002000000001002000110000000300200010100000014020000110000000c02000002000000140101110000000008010110100000001001011001))

private theorem key806354961_slice0 : cauchyMapAt8 806354961 c4Blocks d2c3Map = poly75 := (CompiledRows.c4Check 806354961).trans (by decide +kernel)

private def poly76 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10300001000000005020110000000000502010010000000070200110000000003020010100000000f020010010000000f020001100000000702000011000000070101110000000003010110100000000f010110010000000f01010110000000070101001100000005010012000000000b0100111000000017010011010000000b0100101100000011010010020000001101000210000000170100011100000005010000120000000100011200000000030001111000000007000111010000000300011011000000050001100200000005000102100000000700010111000000010001001200000007000012100000000f000011110000000700001012) ++ wordPoly (nat_lit 1) (nat_lit 0x103001000))

private theorem key806354961_slice1 : cauchyMapAt8 806354961 P5Blocks negD2c2Map = poly76 := (CompiledRows.P5Check 806354961).trans (by decide +kernel)

private def poly77 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x70200110000000007020010100000000f020001010000000702000011000000070101110000000007010110100000000f0101010100000007010100110000000b0100111000000017010011010000000b01001011000000170100011100000003000111100000000700011101000000030001101100000007000101110000000f00001111)

private theorem key806354961_slice2 : cauchyMapAt8 806354961 l5Blocks negL5Map = poly77 := (CompiledRows.l5Check 806354961).trans (by decide +kernel)

private def poly78 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2000111100000000200011011)

private theorem key806354961_slice3 : cauchyMapAt8 806354961 P6m6N6Blocks W0Map = poly78 := (CompiledRows.P6m6N6Check 806354961).trans (by decide +kernel)

private def poly79 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc02010001000000040200110000000003020010100000000c02000200000000200200010100000004020000110000000c02000002000000040101110000000003010110100000000c01010200000000200101010100000004010100110000000c010100020000000c0100120000000005010011100000000c01001101000000050100101100000024010002010000000c0100011100000024010001020000000c01000012000000040001120000000004000111010000000c0001020100000004000101110000000c00010102000000040001001200000010000012010000000f00001111000000180000110200000018000002110000001000000112) ++ wordPoly (nat_lit 3) (nat_lit 0x40300010000000004030000010000000c02010100))

private theorem key806354961_sum : mergeRows8 32 [poly75, poly76, poly77, poly78] = poly79 := by decide +kernel

private theorem key806354961_sign : coefficientCheck8 poly79 = true := by decide +kernel

private theorem key806354961 : checkKey 806354961 = true :=
  checkSlices key806354961_slice0 key806354961_slice1 key806354961_slice2 key806354961_slice3 key806354961_sum key806354961_sign

private def poly80 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x802001000000000180200010000000014020000100000000c020000010000000801011000000000180101010000000014010100100000000c010100010000001e010011000000001201001010000000120100100100000012010002000000003c0100011000000024010001010000000c0100002000000024010000110000000a0001110000000006000110100000000600011001000000060001020000000014000101100000000c0001010100000004000100200000000c0001001100000008000012000000001000001110000000180000110100000010000010110000001800000210000000100000012000000020000001110000000800000021) ++ wordPoly (nat_lit 2) (nat_lit 0x2030000000000000602010000))

private theorem key806354962_slice0 : cauchyMapAt8 806354962 c4Blocks d2c3Map = poly80 := (CompiledRows.c4Check 806354962).trans (by decide +kernel)

private def poly81 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x7020010000000000702000010000000070101100000000007010100100000000b010011000000000b01001010000000110100100100000017010001100000000b01000011000000030001110000000003000110100000000500011001000000070001011000000003000100110000000f000011100000000f00001011)

private theorem key806354962_slice1 : cauchyMapAt8 806354962 P5Blocks negD2c2Map = poly81 := (CompiledRows.P5Check 806354962).trans (by decide +kernel)

private def poly82 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x7020001000000000702000010000000070101010000000007010100100000000b010011000000000b0100101000000017010001100000000b0100002000000003000111000000000300011010000000070001011000000003000100200000000f000011100000000f00000120)

private theorem key806354962_slice2 : cauchyMapAt8 806354962 l5Blocks negL5Map = poly82 := (CompiledRows.l5Check 806354962).trans (by decide +kernel)

private def poly83 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x200011010)

private theorem key806354962_slice3 : cauchyMapAt8 806354962 P6m6N6Blocks W0Map = poly83 := (CompiledRows.P6m6N6Check 806354962).trans (by decide +kernel)

private def poly84 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x2030000000000000602010000000000100200010000000004020000100000000c02000001000000100101010000000004010100100000000c010100010000000601001100000000050100101000000012010002000000000c01000110000000240100010100000018010000110000000200011100000000060001020000000004000101100000000c00010101000000080001001100000008000012000000000f000011100000001800001101000000180000021000000020000001110000000800000021)

private theorem key806354962_sum : mergeRows8 32 [poly80, poly81, poly82, poly83] = poly84 := by decide +kernel

private theorem key806354962_sign : coefficientCheck8 poly84 = true := by decide +kernel

private theorem key806354962 : checkKey 806354962 = true :=
  checkSlices key806354962_slice0 key806354962_slice1 key806354962_slice2 key806354962_slice3 key806354962_sum key806354962_sign

private def poly85 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x402000000000000040101000000000006010010000000000c0100010000000012010000100000000200011000000000040001010000000006000100100000000800001100000000080000101000000010000001100000000800000020)

private theorem key806354963_slice0 : cauchyMapAt8 806354963 c4Blocks d2c3Map = poly85 := (CompiledRows.c4Check 806354963).trans (by decide +kernel)

private def poly86 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5010010000000000501000010000000010001100000000001000100100000000700001010)

private theorem key806354963_slice1 : cauchyMapAt8 806354963 P5Blocks negD2c2Map = poly86 := (CompiledRows.P5Check 806354963).trans (by decide +kernel)

private theorem key806354963_slice2 : cauchyMapAt8 806354963 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806354963).trans (by decide +kernel)

private theorem key806354963_slice3 : cauchyMapAt8 806354963 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354963).trans (by decide +kernel)

private def poly87 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x40200000000000004010100000000000c010001000000000c0100001000000004000101000000000400010010000000080000110000000010000001100000000800000020)

private theorem key806354963_sum : mergeRows8 32 [poly85, poly86, poly3, poly3] = poly87 := by decide +kernel

private theorem key806354963_sign : coefficientCheck8 poly87 = true := by decide +kernel

private theorem key806354963 : checkKey 806354963 = true :=
  checkSlices key806354963_slice0 key806354963_slice1 key806354963_slice2 key806354963_slice3 key806354963_sum key806354963_sign

private def poly88 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x2030010000000000203000001000000060201100000000006020100010000000402002000000000080200110000000014020010010000000c020001010000000c020000020000000401012000000000080101110000000014010110010000000c010101010000000c0101000200000006010021000000000c0100200100000024010011010000001e0100100200000012010001020000000601000003000000020001210000000004000120010000000c000111010000000a00011002000000060001010200000002000100030000000800002101000000080000200200000010000011020000000800001003)

private theorem key806354976_slice0 : cauchyMapAt8 806354976 c4Blocks d2c3Map = poly88 := (CompiledRows.c4Check 806354976).trans (by decide +kernel)

private def poly89 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70200100100000007010110010000000b010011010000000b0100100200000003000111010000000300011002)

private theorem key806354976_slice1 : cauchyMapAt8 806354976 P5Blocks negD2c2Map = poly89 := (CompiledRows.P5Check 806354976).trans (by decide +kernel)

private def poly90 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x302002000000000070200100100000003020000020000000301012000000000070101100100000003010100020000000b010020010000000b01001002000000030001200100000003000110020000000700002002)

private theorem key806354976_slice2 : cauchyMapAt8 806354976 l5Blocks negL5Map = poly90 := (CompiledRows.l5Check 806354976).trans (by decide +kernel)

private theorem key806354976_slice3 : cauchyMapAt8 806354976 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354976).trans (by decide +kernel)

private def poly91 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x203001000000000020300000100000006020110000000000602010001000000080200110000000004020010010000000c020001010000000802000002000000080101110000000004010110010000000c0101010100000008010100020000000601002100000000180100110100000006010010020000001201000102000000060100000300000002000121000000000800011101000000020001100200000006000101020000000200010003000000080000210100000010000011020000000800001003)

private theorem key806354976_sum : mergeRows8 32 [poly88, poly89, poly90, poly3] = poly91 := by decide +kernel

private theorem key806354976_sign : coefficientCheck8 poly91 = true := by decide +kernel

private theorem key806354976 : checkKey 806354976 = true :=
  checkSlices key806354976_slice0 key806354976_slice1 key806354976_slice2 key806354976_slice3 key806354976_sum key806354976_sign

private def poly92 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x14020010000000000c020001000000000802000010000000180200000100000014010110000000000c01010100000000080101001000000018010100010000000c01002000000000240100110000000012010010100000003c01001001000000120100011000000024010001010000001e01000011000000120100000200000004000120000000000c000111000000000600011010000000140001100100000006000101100000000c000101010000000a00010011000000060001000200000008000021000000001000002001000000100000111000000020000011010000001000001011000000180000100200000018000001110000000800000012) ++ wordPoly (nat_lit 2) (nat_lit 0x2030000000000000602010000))

private theorem key806354977_slice0 : cauchyMapAt8 806354977 c4Blocks d2c3Map = poly92 := (CompiledRows.c4Check 806354977).trans (by decide +kernel)

private def poly93 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x7020010000000000702000010000000070101100000000007010100100000000b010011000000000b01001010000000170100100100000011010001100000000b01000011000000030001110000000003000110100000000700011001000000050001011000000003000100110000000f000011100000000f00001011)

private theorem key806354977_slice1 : cauchyMapAt8 806354977 P5Blocks negD2c2Map = poly93 := (CompiledRows.P5Check 806354977).trans (by decide +kernel)

private def poly94 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x7020010000000000702000001000000070101100000000007010100010000000b010020000000000b0100101000000017010010010000000b0100001100000003000120000000000300011010000000070001100100000003000100110000000f000020010000000f00001011)

private theorem key806354977_slice2 : cauchyMapAt8 806354977 l5Blocks negL5Map = poly94 := (CompiledRows.l5Check 806354977).trans (by decide +kernel)

private theorem key806354977_slice3 : cauchyMapAt8 806354977 P6m6N6Blocks W0Map = poly83 := (CompiledRows.P6m6N6Check 806354977).trans (by decide +kernel)

private def poly95 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x203000000000000060201000000000004020010000000000c02000100000000100200000100000004010110000000000c010101000000001001010001000000180100110000000005010010100000000c01001001000000240100010100000006010000110000001201000002000000080001110000000004000110010000000c0001010100000002000100110000000600010002000000080000210000000020000011010000000f00001011000000180000100200000018000001110000000800000012)

private theorem key806354977_sum : mergeRows8 32 [poly92, poly93, poly94, poly83] = poly95 := by decide +kernel

private theorem key806354977_sign : coefficientCheck8 poly95 = true := by decide +kernel

private theorem key806354977 : checkKey 806354977 = true :=
  checkSlices key806354977_slice0 key806354977_slice1 key806354977_slice2 key806354977_slice3 key806354977_sum key806354977_sign

private def poly96 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc020000000000000c010100000000001e0100100000000012010001000000001e0100001000000012010000010000000a0001100000000006000101000000000a0001001000000006000100010000000800002000000000100000110000000010000010100000001800001001000000180000011000000008000000200000001000000011)

private theorem key806354978_slice0 : cauchyMapAt8 806354978 c4Blocks d2c3Map = poly96 := (CompiledRows.c4Check 806354978).trans (by decide +kernel)

private def poly97 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb010010000000000b01000010000000030001100000000003000100100000000f00001010)

private theorem key806354978_slice1 : cauchyMapAt8 806354978 P5Blocks negD2c2Map = poly97 := (CompiledRows.P5Check 806354978).trans (by decide +kernel)

private def poly98 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30200000000000003010100000000000b010010000000000b010000100000000300011000000000030001001000000007000020000000000f000010100000000700000020)

private theorem key806354978_slice2 : cauchyMapAt8 806354978 l5Blocks negL5Map = poly98 := (CompiledRows.l5Check 806354978).trans (by decide +kernel)

private theorem key806354978_slice3 : cauchyMapAt8 806354978 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354978).trans (by decide +kernel)

private def poly99 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x80200000000000008010100000000000601001000000000120100010000000006010000100000001201000001000000020001100000000006000101000000000200010010000000060001000100000010000011000000000f00001010000000180000100100000018000001100000001000000011)

private theorem key806354978_sum : mergeRows8 32 [poly96, poly97, poly98, poly3] = poly99 := by decide +kernel

private theorem key806354978_sign : coefficientCheck8 poly99 = true := by decide +kernel

private theorem key806354978 : checkKey 806354978 = true :=
  checkSlices key806354978_slice0 key806354978_slice1 key806354978_slice2 key806354978_slice3 key806354978_sum key806354978_sign

private theorem batch40 : Checked [806354979, 806354992] := checkedRun (by decide +kernel)

private def poly100 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x4020000000000000401010000000000120100100000000006010000100000000c010000010000000600011000000000020001001000000004000100010000000800002000000000080000101000000010000010010000000800000011)

private theorem key806354993_slice0 : cauchyMapAt8 806354993 c4Blocks d2c3Map = poly100 := (CompiledRows.c4Check 806354993).trans (by decide +kernel)

private theorem key806354993_slice1 : cauchyMapAt8 806354993 P5Blocks negD2c2Map = poly86 := (CompiledRows.P5Check 806354993).trans (by decide +kernel)

private theorem key806354993_slice2 : cauchyMapAt8 806354993 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806354993).trans (by decide +kernel)

private theorem key806354993_slice3 : cauchyMapAt8 806354993 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806354993).trans (by decide +kernel)

private def poly101 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x40200000000000004010100000000000c010010000000000c0100000100000004000110000000000400010001000000080000200000000010000010010000000800000011)

private theorem key806354993_sum : mergeRows8 32 [poly100, poly86, poly3, poly3] = poly101 := by decide +kernel

private theorem key806354993_sign : coefficientCheck8 poly101 = true := by decide +kernel

private theorem key806354993 : checkKey 806354993 = true :=
  checkSlices key806354993_slice0 key806354993_slice1 key806354993_slice2 key806354993_slice3 key806354993_sum key806354993_sign

private theorem batch42 : Checked [806354994] := checkedRun (by decide +kernel)

private def poly102 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6100003010000000c1000020200000006100001030000000202100200000000060210010100000002021000020000000602000201000000060200010200000004011102000000000c01110101000000040111000200000004011003000000001401100201000000140110010200000004011000030000000c010102010000000c0101010200000008010003010000001801000202000000080100010300000002001103000000000a001102010000000a00110102000000020011000300000006001003010000000c00100202000000060010010300000004000103010000000c00010202000000040001010300000006000003020000000600000203) ++ wordPoly (nat_lit 14) (nat_lit 0x2120002000000000612000101000000021200000200000004110102000000000c110101010000000411010002000000041100030000000014110002010000001411000102000000041100000300000002100103000000000a100102010000000a100101020000000210010003))

private theorem key806355200_slice0 : cauchyMapAt8 806355200 c4Blocks d2c3Map = poly102 := (CompiledRows.c4Check 806355200).trans (by decide +kernel)

private def poly103 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x1120001010000000311010101000000071100020100000007110001020000000310010201000000031001010200000005100003010000000b10000202000000051000010300000001021001010000000301110101000000070110020100000007011001020000000300110201000000030011010200000005001003010000000b001002020000000500100103)

private theorem key806355200_slice1 : cauchyMapAt8 806355200 P5Blocks negD2c2Map = poly103 := (CompiledRows.P5Check 806355200).trans (by decide +kernel)

private def poly104 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x711000201000000071100010200000003100102010000000310010102000000070110020100000007011001020000000701000202000000030011020100000003001101020000000300010202)

private theorem key806355200_slice2 : cauchyMapAt8 806355200 l5Blocks negL5Map = poly104 := (CompiledRows.l5Check 806355200).trans (by decide +kernel)

private theorem key806355200_slice3 : cauchyMapAt8 806355200 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355200).trans (by decide +kernel)

private def poly105 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x411000102000000041100000300000002100103000000000210010201000000021001010200000002100100030000000202100200000000040210010100000002021000020000000602000201000000060200010200000004011102000000000801110101000000040111000200000004011003000000000401100201000000040110010200000004011000030000000c010102010000000c01010102000000080100030100000010010002020000000801000103000000020011030000000002001102010000000200110102000000020011000300000004000103010000000800010202000000040001010300000006000003020000000600000203) ++ wordPoly (nat_lit 8) (nat_lit 0x2120002000000000412000101000000021200000200000004110102000000000811010101000000041101000200000004110003000000000411000201))

private theorem key806355200_sum : mergeRows8 32 [poly102, poly103, poly104, poly3] = poly105 := by decide +kernel

private theorem key806355200_sign : coefficientCheck8 poly105 = true := by decide +kernel

private theorem key806355200 : checkKey 806355200 = true :=
  checkSlices key806355200_slice0 key806355200_slice1 key806355200_slice2 key806355200_slice3 key806355200_sum key806355200_sign

private def poly106 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010102000000000c0101011000000018010101010000000c010100110000000801000300000000100100021000000030010002010000002801000111000000180100010200000008010000120000000a00110200000000060011011000000014001101010000000400110011000000060011000200000006001003000000000c00100210000000180010020100000012001001110000001200100102000000060010001200000004000103000000000800010210000000180001020100000014000101110000000c00010102000000040001001200000006000003100000000c000003010000001e0000021100000012000002020000001200000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x81101000100000014110002000000000c11000110000000281100010100000008110000110000000c110000020000000a10010200000000061001011000000014100101010000000410010011000000061001000200000006100003000000000c100002100000001810000201000000121000011100000012100001020000000610000012000000060210010000000002021000100000000402100001000000060200020000000006020001100000000c0200010100000006020000110000000c011101000000000401110010000000080111000100000014011002000000000c01100110000000280110010100000008011000110000000c01100002) ++ wordPoly (nat_lit 5) (nat_lit 0x612000100000000021200001000000004120000010000000c110101000000000411010010)))

private theorem key806355201_slice0 : cauchyMapAt8 806355201 c4Blocks d2c3Map = poly106 := (CompiledRows.c4Check 806355201).trans (by decide +kernel)

private def poly107 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x310010200000000071001010100000005100003000000001710000201000000111000010200000001021001000000000102100010000000050200011000000003011101000000000301110010000000070110020000000007011001100000000f0110010100000007011000110000000b010101100000000f010002100000000f0100011100000003001102000000000300110110000000070011010100000003001100110000000500100300000000050010021000000017001002010000000b00100111000000110010010200000005001000120000000700010210000000070001011100000005000003100000000b000002110000000500000112) ++ wordPoly (nat_lit 4) (nat_lit 0x112000100000000031101010000000007110002000000000f11000101))

private theorem key806355201_slice1 : cauchyMapAt8 806355201 P5Blocks negD2c2Map = poly107 := (CompiledRows.P5Check 806355201).trans (by decide +kernel)

private def poly108 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x71100020000000007110001100000000f11000101000000071100001100000003100102000000000310010110000000071001010100000003100100110000000b100002100000000b10000111000000070110020000000007011001100000000f0110010100000007011000110000000f010002010000000f0100011100000003001102000000000300110110000000070011010100000003001100110000000b001002100000000b00100111000000070001020100000007000101110000000b00000211)

private theorem key806355201_slice2 : cauchyMapAt8 806355201 l5Blocks negL5Map = poly108 := (CompiledRows.l5Check 806355201).trans (by decide +kernel)

private theorem key806355201_slice3 : cauchyMapAt8 806355201 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355201).trans (by decide +kernel)

private def poly109 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6020000110000000801110100000000080111000100000004011002000000000301100110000000080110010100000007011000110000000c011000020000000c0101020000000018010101010000000c010100110000000801000300000000200100020100000008010001110000001801000102000000080100001200000002001102000000000100110110000000040011010100000003001100110000000600110002000000050010021000000005001001110000000400010300000000100001020100000004000101110000000c0001010200000004000100120000000c00000301000000060000021100000012000002020000000c00000112) ++ wordPoly (nat_lit 20) (nat_lit 0x412000100000000021200001000000004120000010000000811010100000000041101001000000008110100010000000411000200000000041100011000000008110001010000000c110000020000000210010200000000021001011000000004100101010000000610010002000000061000011100000006100000120000000402100100000000040210000100000006020002000000000c02000101))

private theorem key806355201_sum : mergeRows8 32 [poly106, poly107, poly108, poly3] = poly109 := by decide +kernel

private theorem key806355201_sign : coefficientCheck8 poly109 = true := by decide +kernel

private theorem key806355201 : checkKey 806355201 = true :=
  checkSlices key806355201_slice0 key806355201_slice1 key806355201_slice2 key806355201_slice3 key806355201_sum key806355201_sign

private def poly110 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x202100000000000060200010000000006020000100000000401110000000000140110010000000008011000100000000c011000010000000c010101000000000c01010010000000180100020000000028010001100000001801000101000000080100002000000010010000110000000a00110100000000040011001000000006001100010000000c00100200000000120010011000000012001001010000000c001000110000000c0001020000000014000101100000000c000101010000000400010020000000080001001100000006000003000000001e0000021000000012000002010000000c0000012000000024000001110000000600000021) ++ wordPoly (nat_lit 12) (nat_lit 0x2120000000000000411010000000000141100010000000008110000100000000c110000010000000a10010100000000041001001000000006100100010000000c10000200000000121000011000000012100001010000000c10000011))

private theorem key806355202_slice0 : cauchyMapAt8 806355202 c4Blocks d2c3Map = poly110 := (CompiledRows.c4Check 806355202).trans (by decide +kernel)

private def poly111 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x71100010000000003100101000000000b100002000000001110000101000000070110010000000007011000100000000f01000110000000030011010000000003001100100000000b001002000000000b0010011000000011001001010000000b0010001100000007000101100000000b000002100000000b00000111)

private theorem key806355202_slice1 : cauchyMapAt8 806355202 P5Blocks negD2c2Map = poly111 := (CompiledRows.P5Check 806355202).trans (by decide +kernel)

private def poly112 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x7110001000000000711000010000000031001010000000003100100100000000b100001100000000701100100000000070110001000000007010002000000000f010001100000000701000020000000030011010000000003001100100000000b001001100000000300010200000000070001011000000003000100200000000b000002100000000b00000120)

private theorem key806355202_slice2 : cauchyMapAt8 806355202 l5Blocks negL5Map = poly112 := (CompiledRows.l5Check 806355202).trans (by decide +kernel)

private theorem key806355202_slice3 : cauchyMapAt8 806355202 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355202).trans (by decide +kernel)

private def poly113 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4110001000000000c110000010000000210010100000000061001000100000006100001100000000c100000110000000202100000000000060200010000000006020000100000000401110000000000040110010000000007011000100000000c011000010000000c010101000000000c0101001000000010010002000000000801000110000000180100010100000010010000110000000200110100000000030011001000000006001100010000000500100110000000080001020000000004000101100000000c00010101000000080001001100000006000003000000000600000210000000120000020100000018000001110000000600000021) ++ wordPoly (nat_lit 2) (nat_lit 0x2120000000000000411010000))

private theorem key806355202_sum : mergeRows8 32 [poly110, poly111, poly112, poly3] = poly113 := by decide +kernel

private theorem key806355202_sign : coefficientCheck8 poly113 = true := by decide +kernel

private theorem key806355202 : checkKey 806355202 = true :=
  checkSlices key806355202_slice0 key806355202_slice1 key806355202_slice2 key806355202_slice3 key806355202_sum key806355202_sign

private theorem batch46 : Checked [806355203] := checkedRun (by decide +kernel)

private def poly114 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80101110000000008010110010000001001010101000000080101000200000004010012000000001c010011010000000c010010020000001001000201000000200100010200000004010000030000000400111100000000060011100100000004001102000000000e001101010000000800110002000000060010120000000012001011010000000c001010020000000c001002010000001200100102000000060010000300000002000112000000000e0001110100000006000110020000000800010201000000100001010200000002000100030000000c00001201000000180000110200000006000010030000000c000002020000000600000103) ++ (wordPoly (nat_lit 32) (nat_lit 0x81101000100000008110011000000000c1100100100000008110002000000001c1100010100000010110000020000000410011100000000061001100100000004100102000000000e100101010000000810010002000000061000120000000012100011010000000c100010020000000c1000020100000012100001020000000610000003000000020210100000000002021001000000000402100001000000040200110000000004020010010000000802000101000000040200000200000004011110000000000401110100000000080111000100000008011011000000000c0110100100000008011002000000001c011001010000001001100002) ++ wordPoly (nat_lit 5) (nat_lit 0x2120010000000000212000100000000041200000100000004110110000000000411010100)))

private theorem key806355216_slice0 : cauchyMapAt8 806355216 c4Blocks d2c3Map = poly114 := (CompiledRows.c4Check 806355216).trans (by decide +kernel)

private def poly115 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x71100010100000003100101010000000b100002010000000b100001020000000302001001000000070110010100000007010110010000000701001101000000070100100200000003001101010000000b001002010000000b0010010200000003000111010000000300011002)

private theorem key806355216_slice1 : cauchyMapAt8 806355216 P5Blocks negD2c2Map = poly115 := (CompiledRows.P5Check 806355216).trans (by decide +kernel)

private def poly116 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x71100110000000007110010010000000711000101000000071100000200000003100111000000000310011001000000031001010100000003100100020000000b100011010000000b1000100200000007011011000000000701101001000000070110010100000007011000020000000701001101000000070100010200000003001111000000000300111001000000030011010100000003001100020000000b001011010000000b00101002000000030001110100000003000101020000000b00001102)

private theorem key806355216_slice2 : cauchyMapAt8 806355216 l5Blocks negL5Map = poly116 := (CompiledRows.l5Check 806355216).trans (by decide +kernel)

private theorem key806355216_slice3 : cauchyMapAt8 806355216 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355216).trans (by decide +kernel)

private def poly117 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x40110100100000008011002000000000c01100101000000080110000200000008010111000000001001010101000000080101000200000004010012000000000c0100110100000004010010020000001001000201000000180100010200000004010000030000000200111001000000040011020000000006001101010000000400110002000000060010120000000006001011010000000600100102000000060010000300000002000112000000000600011101000000020001100200000008000102010000000c0001010200000002000100030000000c000012010000000c0000110200000006000010030000000c000002020000000600000103) ++ wordPoly (nat_lit 27) (nat_lit 0x21200100000000002120001000000000412000001000000041101100000000004110101000000000811010001000000041100100100000008110002000000000c11000101000000081100000200000002100110010000000410010200000000061001010100000004100100020000000610001200000000061000110100000006100001020000000610000003000000020210100000000002021001000000000402100001000000040200110000000008020001010000000402000002000000040111100000000004011101000000000801110001))

private theorem key806355216_sum : mergeRows8 32 [poly114, poly115, poly116, poly3] = poly117 := by decide +kernel

private theorem key806355216_sign : coefficientCheck8 poly117 = true := by decide +kernel

private theorem key806355216 : checkKey 806355216 = true :=
  checkSlices key806355216_slice0 key806355216_slice1 key806355216_slice2 key806355216_slice3 key806355216_sum key806355216_sign

private def poly118 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x400100010100000020010000110000000c0100000200000006001110000000000e0011010000000004001100100000001000110001000000120010110000000018001010010000000c00100200000000120010011000000024001001010000000c0010001100000012001000020000000e0001110000000006000110100000000c0001100100000008000102000000000c000101100000002000010101000000100001001100000006000100020000000c000012000000000c0000111000000030000011010000000c0000101100000012000010020000000c000002100000001800000201000000300000011100000012000001020000000c00000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x811000010000000201100000100000006100110000000000e1001010000000004100100100000001010010001000000121000110000000018100010010000000c10000200000000121000011000000024100001010000000c1000001100000012100000020000000402100000000000040200100000000008020001000000000402000010000000080200000100000008011100000000000c011010000000001c011001000000000801100010000000200110000100000008010110000000001001010100000000080101001000000010010100010000001c010011000000000c01001010000000180100100100000010010002000000001801000110) ++ wordPoly (nat_lit 4) (nat_lit 0x41200000000000008110100000000000c110010000000001c11000100)))

private theorem key806355217_slice0 : cauchyMapAt8 806355217 c4Blocks d2c3Map = poly118 := (CompiledRows.c4Check 806355217).trans (by decide +kernel)

private def poly119 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x71100010000000003100101000000000b100002000000001710000101000000030200100000000003020000100000000701100100000000070110001000000007010110000000000701010010000000070100110000000007010010100000000f0100100100000017010001100000000701000011000000030011010000000003001100100000000b001002000000000b0010011000000017001001010000000b001000110000000300011100000000030001101000000007000110010000000b0001011000000003000100110000000b000011100000000b000010110000000b000002100000000b00000111)

private theorem key806355217_slice1 : cauchyMapAt8 806355217 P5Blocks negD2c2Map = poly119 := (CompiledRows.P5Check 806355217).trans (by decide +kernel)

private def poly120 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x71100100000000007110001000000000f110000010000000310011000000000031001010000000007100100010000000b1000110000000017100010010000000b100001100000000b10000011000000070110100000000007011001000000000f01100001000000070100110000000007010010100000000f0100010100000007010000110000000300111000000000030011010000000007001100010000000b0010110000000017001010010000000b001001100000000b00100011000000030001110000000003000110100000000700010101000000030001001100000017000011010000000b000010110000000b00000111)

private theorem key806355217_slice2 : cauchyMapAt8 806355217 l5Blocks negL5Map = poly120 := (CompiledRows.l5Check 806355217).trans (by decide +kernel)

private theorem key806355217_slice3 : cauchyMapAt8 806355217 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355217).trans (by decide +kernel)

private def poly121 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x100101010000000010010100010000000c01001100000000030100101000000008010010010000001001000200000000300100010100000010010000110000000c01000002000000020011100000000006001101000000000800110001000000060010110000000005001001100000000c001001010000000b00100011000000120010000200000006000111000000000100011010000000040001100100000008000102000000001800010101000000080001001100000006000100020000000c0000120000000018000011010000000b0000101100000012000010020000001800000201000000180000011100000012000001020000000c00000012) ++ wordPoly (nat_lit 21) (nat_lit 0x412000000000000081101000000000004110010000000000c11000100000000081100001000000010110000010000000210011000000000061001010000000004100100100000000810010001000000061000110000000006100001100000000c100001010000001210000002000000040210000000000008020001000000000802000001000000080111000000000004011010000000000c011001000000001001100001))

private theorem key806355217_sum : mergeRows8 32 [poly118, poly119, poly120, poly3] = poly121 := by decide +kernel

private theorem key806355217_sign : coefficientCheck8 poly121 = true := by decide +kernel

private theorem key806355217 : checkKey 806355217 = true :=
  checkSlices key806355217_slice0 key806355217_slice1 key806355217_slice2 key806355217_slice3 key806355217_sum key806355217_sign

private def poly122 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x101100000000000008100100000000000c1000100000000012100001000000000c1000001000000012100000010000000402000000000000100110000000000008010100000000000c01001000000000200100010000000020010000100000000c0100000100000008001100000000000c0010100000000012001001000000000c001000100000001200100001000000060001100000000010000101000000001000010010000000060001000100000018000011000000000c0000101000000012000010010000000c00000200000000300000011000000012000001010000000c000000200000001800000011)

private theorem key806355218_slice0 : cauchyMapAt8 806355218 c4Blocks d2c3Map = poly122 := (CompiledRows.c4Check 806355218).trans (by decide +kernel)

private def poly123 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xb10000100000000070100100000000007010000100000000b001001000000000b00100010000000030001100000000003000100100000000b000010100000000b00000110)

private theorem key806355218_slice1 : cauchyMapAt8 806355218 P5Blocks negD2c2Map = poly123 := (CompiledRows.P5Check 806355218).trans (by decide +kernel)

private def poly124 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x71100000000000003100100000000000b100010000000000b1000001000000007011000000000000701000100000000070100001000000003001100000000000b001010000000000b00100010000000030001010000000003000100100000000b000011000000000b000010100000000b000001100000000b00000020)

private theorem key806355218_slice2 : cauchyMapAt8 806355218 l5Blocks negL5Map = poly124 := (CompiledRows.l5Check 806355218).trans (by decide +kernel)

private theorem key806355218_slice3 : cauchyMapAt8 806355218 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355218).trans (by decide +kernel)

private def poly125 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x8110000000000000410010000000000061000010000000012100000010000000402000000000000080110000000000008010100000000000401001000000000180100010000000010010000100000000c01000001000000040011000000000006001001000000000b00100010000000120010000100000002000110000000000c00010100000000080001001000000006000100010000000c000011000000000b0000101000000012000010010000000c00000200000000180000011000000012000001010000001800000011)

private theorem key806355218_sum : mergeRows8 32 [poly122, poly123, poly124, poly3] = poly125 := by decide +kernel

private theorem key806355218_sign : coefficientCheck8 poly125 = true := by decide +kernel

private theorem key806355218 : checkKey 806355218 = true :=
  checkSlices key806355218_slice0 key806355218_slice1 key806355218_slice2 key806355218_slice3 key806355218_sum key806355218_sign

private theorem batch50 : Checked [806355219] := checkedRun (by decide +kernel)

private def poly126 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6100011000000000c100010010000000610000101000000061000000200000002020010000000000202000001000000040110100000000004011001000000000801100001000000040101100000000004010100010000000401002000000000040100110000000010010010010000000801000101000000080100000200000002001110000000000200110100000000040011000100000006001011000000000c00101001000000060010010100000006001000020000000200012000000000020001110000000008000110010000000400010101000000040001000200000006000020010000000c000011010000000c000010020000000600000102) ++ wordPoly (nat_lit 6) (nat_lit 0x41100100000000004110001000000000811000001000000021001100000000002100101000000000410010001))

private theorem key806355232_slice0 : cauchyMapAt8 806355232 c4Blocks d2c3Map = poly126 := (CompiledRows.c4Check 806355232).trans (by decide +kernel)

private def poly127 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x510000101000000070100100100000005001001010000000300011001)

private theorem key806355232_slice1 : cauchyMapAt8 806355232 P5Blocks negD2c2Map = poly127 := (CompiledRows.P5Check 806355232).trans (by decide +kernel)

private theorem key806355232_slice2 : cauchyMapAt8 806355232 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806355232).trans (by decide +kernel)

private theorem key806355232_slice3 : cauchyMapAt8 806355232 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355232).trans (by decide +kernel)

private def poly128 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x210010100000000041001000100000006100011000000000c10001001000000061000000200000002020010000000000202000001000000040110100000000004011001000000000801100001000000040101100000000004010100010000000401002000000000040100110000000008010010010000000801000101000000080100000200000002001110000000000200110100000000040011000100000006001011000000000c0010100100000006001000020000000200012000000000020001110000000004000110010000000400010101000000040001000200000006000020010000000c000011010000000c000010020000000600000102) ++ wordPoly (nat_lit 4) (nat_lit 0x411001000000000041100010000000008110000010000000210011000))

private theorem key806355232_sum : mergeRows8 32 [poly126, poly127, poly3, poly3] = poly128 := by decide +kernel

private theorem key806355232_sign : coefficientCheck8 poly128 = true := by decide +kernel

private theorem key806355232 : checkKey 806355232 = true :=
  checkSlices key806355232_slice0 key806355232_slice1 key806355232_slice2 key806355232_slice3 key806355232_sum key806355232_sign

private def poly129 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x81100000000000004100100000000000c10001000000000061000010000000006100000100000000c10000001000000020200000000000008011000000000000401010000000000100100100000000008010001000000000801000010000000100100000100000004001100000000000c00101000000000060010010000000006001000100000000c00100001000000080001100000000004000101000000000400010010000000080001000100000006000020000000000c000011000000000c00001010000000180000100100000006000001100000000c000001010000001200000011)

private theorem key806355233_slice0 : cauchyMapAt8 806355233 c4Blocks d2c3Map = poly129 := (CompiledRows.c4Check 806355233).trans (by decide +kernel)

private def poly130 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x5100001000000000701001000000000070100001000000005001001000000000500100010000000030001100000000003000100100000000b000010100000000500000110)

private theorem key806355233_slice1 : cauchyMapAt8 806355233 P5Blocks negD2c2Map = poly130 := (CompiledRows.P5Check 806355233).trans (by decide +kernel)

private theorem key806355233_slice2 : cauchyMapAt8 806355233 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806355233).trans (by decide +kernel)

private theorem key806355233_slice3 : cauchyMapAt8 806355233 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355233).trans (by decide +kernel)

private def poly131 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x81100000000000004100100000000000c1000100000000006100000100000000c1000000100000002020000000000000801100000000000040101000000000008010010000000000801000100000000100100000100000004001100000000000c001010000000000c0010000100000004000110000000000400010100000000080001000100000006000020000000000c0000110000000018000010010000000c000001010000001200000011)

private theorem key806355233_sum : mergeRows8 32 [poly129, poly130, poly3, poly3] = poly131 := by decide +kernel

private theorem key806355233_sign : coefficientCheck8 poly131 = true := by decide +kernel

private theorem key806355233 : checkKey 806355233 = true :=
  checkSlices key806355233_slice0 key806355233_slice1 key806355233_slice2 key806355233_slice3 key806355233_sum key806355233_sign

private theorem batch53 : Checked [806355234] := checkedRun (by decide +kernel)

private def poly132 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x81010000200000004100102000000000c10010101000000041001000200000004100003000000001410000201000000141000010200000004100000030000000201200100000000020120000100000004011002000000000c011001010000000401100002000000060100020100000006010001020000000200210100000000020021000100000004002002000000000800200101000000040020000200000004001102000000000c00110101000000040011000200000004001003000000001400100201000000140010010200000004001000030000000600010201000000060001010200000004000003010000000c000002020000000400000103) ++ wordPoly (nat_lit 16) (nat_lit 0x2210001000000000221000001000000022001010000000002200100010000000420000200000000082000010100000004200000020000000411100100000000041110000100000004110002000000000c1100010100000004110000020000000410110100000000041011000100000008101002000000001010100101))

private theorem key806355456_slice0 : cauchyMapAt8 806355456 c4Blocks d2c3Map = poly132 := (CompiledRows.c4Check 806355456).trans (by decide +kernel)

private def poly133 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3110001010000000310010101000000071000020100000007100001020000000301100101000000030011010100000007001002010000000700100102)

private theorem key806355456_slice1 : cauchyMapAt8 806355456 P5Blocks negD2c2Map = poly133 := (CompiledRows.P5Check 806355456).trans (by decide +kernel)

private def poly134 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x3200002000000000720000101000000032000000200000007101002000000000f10100101000000071010000200000007100002010000000710000102000000030020020000000007002001010000000300200002000000070010020100000007001001020000000300000202)

private theorem key806355456_slice2 : cauchyMapAt8 806355456 l5Blocks negL5Map = poly134 := (CompiledRows.l5Check 806355456).trans (by decide +kernel)

private theorem key806355456_slice3 : cauchyMapAt8 806355456 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355456).trans (by decide +kernel)

private def poly135 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8110001010000000411000002000000041011010000000004101100010000000410010200000000081001010100000004100100020000000410000300000000041000020100000004100001020000000410000003000000020120010000000002012000010000000401100200000000080110010100000004011000020000000601000201000000060100010200000002002101000000000200210001000000040011020000000008001101010000000400110002000000040010030000000004001002010000000400100102000000040010000300000006000102010000000600010102000000040000030100000008000002020000000400000103) ++ wordPoly (nat_lit 7) (nat_lit 0x221000100000000022100000100000002200101000000000220010001000000041110010000000004111000010000000411000200))

private theorem key806355456_sum : mergeRows8 32 [poly132, poly133, poly134, poly3] = poly135 := by decide +kernel

private theorem key806355456_sign : coefficientCheck8 poly135 = true := by decide +kernel

private theorem key806355456 : checkKey 806355456 = true :=
  checkSlices key806355456_slice0 key806355456_slice1 key806355456_slice2 key806355456_slice3 key806355456_sum key806355456_sign

private def poly136 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x281000010100000008100000110000000c1000000200000002012000000000000c0110010000000004011000100000000801100001000000060100020000000006010001100000000c0100010100000006010000110000000200210000000000080020010000000008002000010000000c001101000000000400110010000000080011000100000014001002000000000c00100110000000280010010100000008001000110000000c00100002000000060001020000000006000101100000000c00010101000000060001001100000004000003000000000800000210000000180000020100000014000001110000000c000001020000000400000012) ++ wordPoly (nat_lit 16) (nat_lit 0x22100000000000002200100000000000820000100000000082000000100000004111000000000000c11000100000000041100001000000008110000010000000410110000000000101010010000000010101000010000000c100101000000000410010010000000081001000100000014100002000000000c10000110))

private theorem key806355457_slice0 : cauchyMapAt8 806355457 c4Blocks d2c3Map = poly136 := (CompiledRows.c4Check 806355457).trans (by decide +kernel)

private def poly137 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x311000100000000031001010000000007100002000000000f1000010100000003011001000000000301100010000000050100011000000003001101000000000300110010000000070010020000000007001001100000000f001001010000000700100011000000050001011000000007000002100000000700000111)

private theorem key806355457_slice1 : cauchyMapAt8 806355457 P5Blocks negD2c2Map = poly137 := (CompiledRows.P5Check 806355457).trans (by decide +kernel)

private def poly138 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x72000010000000007200000010000000f101001000000000f10100001000000071000020000000007100001100000000f10000101000000071000001100000007002001000000000700200001000000070010020000000007001001100000000f00100101000000070010001100000007000002010000000700000111)

private theorem key806355457_slice2 : cauchyMapAt8 806355457 l5Blocks negL5Map = poly138 := (CompiledRows.l5Check 806355457).trans (by decide +kernel)

private theorem key806355457_slice3 : cauchyMapAt8 806355457 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355457).trans (by decide +kernel)

private def poly139 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x411000010000000081100000100000004101100000000000810010100000000041001001000000008100100010000000410000200000000041000011000000008100001010000000c1000000200000002012000000000000801100100000000080110000100000006010002000000000c01000101000000060100001100000002002100000000000800110100000000080011000100000004001002000000000300100110000000080010010100000007001000110000000c0010000200000006000102000000000c0001010100000006000100110000000400000300000000100000020100000004000001110000000c000001020000000400000012) ++ wordPoly (nat_lit 4) (nat_lit 0x221000000000000022001000000000004111000000000000811000100))

private theorem key806355457_sum : mergeRows8 32 [poly136, poly137, poly138, poly3] = poly139 := by decide +kernel

private theorem key806355457_sign : coefficientCheck8 poly139 = true := by decide +kernel

private theorem key806355457 : checkKey 806355457 = true :=
  checkSlices key806355457_slice0 key806355457_slice1 key806355457_slice2 key806355457_slice3 key806355457_sum key806355457_sign

private def poly140 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x420000000000000041100000000000008101000000000000410010000000000141000010000000008100000100000000c1000000100000004011000000000000601000100000000060100001000000004002000000000000400110000000000140010010000000008001000100000000c00100001000000060001010000000006000100100000000c0000020000000014000001100000000c0000010100000004000000200000000800000011)

private theorem key806355458_slice0 : cauchyMapAt8 806355458 c4Blocks d2c3Map = poly140 := (CompiledRows.c4Check 806355458).trans (by decide +kernel)

private def poly141 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000100000000070010010000000007001000100000000700000110)

private theorem key806355458_slice1 : cauchyMapAt8 806355458 P5Blocks negD2c2Map = poly141 := (CompiledRows.P5Check 806355458).trans (by decide +kernel)

private def poly142 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x320000000000000071010000000000007100001000000000710000010000000030020000000000007001001000000000700100010000000030000020000000007000001100000000300000020)

private theorem key806355458_slice2 : cauchyMapAt8 806355458 l5Blocks negL5Map = poly142 := (CompiledRows.l5Check 806355458).trans (by decide +kernel)

private theorem key806355458_slice3 : cauchyMapAt8 806355458 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355458).trans (by decide +kernel)

private def poly143 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x411000000000000041001000000000004100001000000000c100000010000000401100000000000060100010000000006010000100000000400110000000000040010010000000007001000100000000c0010000100000006000101000000000600010010000000080000020000000004000001100000000c000001010000000800000011)

private theorem key806355458_sum : mergeRows8 32 [poly140, poly141, poly142, poly3] = poly143 := by decide +kernel

private theorem key806355458_sign : coefficientCheck8 poly143 = true := by decide +kernel

private theorem key806355458 : checkKey 806355458 = true :=
  checkSlices key806355458_slice0 key806355458_slice1 key806355458_slice2 key806355458_slice3 key806355458_sum key806355458_sign

private theorem batch57 : Checked [806355459] := checkedRun (by decide +kernel)

private def poly144 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x2100101000000000410010001000000041000110000000008100010010000000410000200000000101000010100000008100000020000000201101000000000020110010000000004011000010000000201001100000000020100100100000004010001010000000201000002000000040020010000000004002000010000000200111000000000020011010000000004001100010000000400101100000000080010100100000004001002000000001000100101000000080010000200000002000111000000000200011001000000040001010100000002000100020000000800001101000000040000100200000004000002010000000800000102) ++ wordPoly (nat_lit 8) (nat_lit 0x4200001000000000420000001000000021100100000000002110001000000000411000001000000081010010000000008101000010000000210011000))

private theorem key806355472_slice0 : cauchyMapAt8 806355472 c4Blocks d2c3Map = poly144 := (CompiledRows.c4Check 806355472).trans (by decide +kernel)

private def poly145 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000101000000010100100100000007001001010000000100011001)

private theorem key806355472_slice1 : cauchyMapAt8 806355472 P5Blocks negD2c2Map = poly145 := (CompiledRows.P5Check 806355472).trans (by decide +kernel)

private theorem key806355472_slice2 : cauchyMapAt8 806355472 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806355472).trans (by decide +kernel)

private theorem key806355472_slice3 : cauchyMapAt8 806355472 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355472).trans (by decide +kernel)

private def poly146 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8101000010000000210011000000000021001010000000004100100010000000410001100000000081000100100000004100002000000000810000101000000081000000200000002011010000000000201100100000000040110000100000002010011000000000401000101000000020100000200000004002001000000000400200001000000020011100000000002001101000000000400110001000000040010110000000008001010010000000400100200000000080010010100000008001000020000000200011100000000040001010100000002000100020000000800001101000000040000100200000004000002010000000800000102) ++ wordPoly (nat_lit 6) (nat_lit 0x42000010000000004200000010000000211001000000000021100010000000004110000010000000810100100))

private theorem key806355472_sum : mergeRows8 32 [poly144, poly145, poly3, poly3] = poly146 := by decide +kernel

private theorem key806355472_sign : coefficientCheck8 poly146 = true := by decide +kernel

private theorem key806355472 : checkKey 806355472 = true :=
  checkSlices key806355472_slice0 key806355472_slice1 key806355472_slice2 key806355472_slice3 key806355472_sum key806355472_sign

private def poly147 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x42000000000000004110000000000000810100000000000041001000000000008100010000000001010000100000000081000001000000010100000010000000401100000000000020100100000000004010001000000000201000010000000040100000100000004002000000000000400110000000000080010100000000010001001000000000800100010000000100010000100000002000110000000000400010100000000020001001000000004000100010000000800001100000000040000101000000008000010010000000400000200000000080000011000000010000001010000000c00000011)

private theorem key806355473_slice0 : cauchyMapAt8 806355473 c4Blocks d2c3Map = poly147 := (CompiledRows.c4Check 806355473).trans (by decide +kernel)

private def poly148 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x71000010000000001010010000000000101000010000000070010010000000007001000100000000100011000000000010001001000000003000010100000000700000110)

private theorem key806355473_slice1 : cauchyMapAt8 806355473 P5Blocks negD2c2Map = poly148 := (CompiledRows.P5Check 806355473).trans (by decide +kernel)

private theorem key806355473_slice2 : cauchyMapAt8 806355473 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806355473).trans (by decide +kernel)

private theorem key806355473_slice3 : cauchyMapAt8 806355473 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806355473).trans (by decide +kernel)

private def poly149 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x4200000000000000411000000000000081010000000000004100100000000000810001000000000081000010000000008100000100000001010000001000000040110000000000004010001000000000401000001000000040020000000000004001100000000000800101000000000080010010000000010001000010000000400010100000000040001000100000008000011000000000800001001000000040000020000000010000001010000000c00000011)

private theorem key806355473_sum : mergeRows8 32 [poly147, poly148, poly3, poly3] = poly149 := by decide +kernel

private theorem key806355473_sign : coefficientCheck8 poly149 = true := by decide +kernel

private theorem key806355473 : checkKey 806355473 = true :=
  checkSlices key806355473_slice0 key806355473_slice1 key806355473_slice2 key806355473_slice3 key806355473_sum key806355473_sign

private theorem batch60 : Checked [806355474, 806355712, 806355713, 806355714] := checkedRun (by decide +kernel)

private def poly150 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x202100200000000060210010100000002021000020000000602000201000000060200010200000002011003000000000a011002010000000a01100102000000020110000300000004010003010000000c01000202000000040100010300000002001003010000000400100202000000020010010300000002000003020000000200000203)

private theorem key806359040_slice0 : cauchyMapAt8 806359040 c4Blocks d2c3Map = poly150 := (CompiledRows.c4Check 806359040).trans (by decide +kernel)

private def poly151 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10210010100000003011002010000000301100102000000010010030100000003001002020000000100100103)

private theorem key806359040_slice1 : cauchyMapAt8 806359040 P5Blocks negD2c2Map = poly151 := (CompiledRows.P5Check 806359040).trans (by decide +kernel)

private def poly152 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30110020100000003011001020000000301000202)

private theorem key806359040_slice2 : cauchyMapAt8 806359040 l5Blocks negL5Map = poly152 := (CompiledRows.l5Check 806359040).trans (by decide +kernel)

private theorem key806359040_slice3 : cauchyMapAt8 806359040 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359040).trans (by decide +kernel)

private def poly153 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2021002000000000402100101000000020210000200000006020002010000000602000102000000020110030000000002011002010000000201100102000000020110000300000004010003010000000801000202000000040100010300000002000003020000000200000203)

private theorem key806359040_sum : mergeRows8 32 [poly150, poly151, poly152, poly3] = poly153 := by decide +kernel

private theorem key806359040_sign : coefficientCheck8 poly153 = true := by decide +kernel

private theorem key806359040 : checkKey 806359040 = true :=
  checkSlices key806359040_slice0 key806359040_slice1 key806359040_slice2 key806359040_slice3 key806359040_sum key806359040_sign

private def poly154 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x60210010000000002021000100000000402100001000000060200020000000006020001100000000c0200010100000006020000110000000a01100200000000060110011000000014011001010000000401100011000000060110000200000004010003000000000801000210000000180100020100000014010001110000000c010001020000000401000012000000020010030000000004001002100000000800100201000000060010011100000006001001020000000200100012000000020000031000000004000003010000000a0000021100000006000002020000000600000112)

private theorem key806359041_slice0 : cauchyMapAt8 806359041 c4Blocks d2c3Map = poly154 := (CompiledRows.c4Check 806359041).trans (by decide +kernel)

private def poly155 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x10210010000000001021000100000000502000110000000030110020000000003011001100000000701100101000000030110001100000007010002100000000701000111000000010010030000000001001002100000000700100201000000030010011100000005001001020000000100100012000000010000031000000003000002110000000100000112)

private theorem key806359041_slice1 : cauchyMapAt8 806359041 P5Blocks negD2c2Map = poly155 := (CompiledRows.P5Check 806359041).trans (by decide +kernel)

private def poly156 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110020000000003011001100000000701100101000000030110001100000007010002010000000701000111000000030010021000000003001001110000000300000211)

private theorem key806359041_slice2 : cauchyMapAt8 806359041 l5Blocks negL5Map = poly156 := (CompiledRows.l5Check 806359041).trans (by decide +kernel)

private def poly157 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x2001002100000000200100111)

private theorem key806359041_slice3 : cauchyMapAt8 806359041 P6m6N6Blocks W0Map = poly157 := (CompiledRows.P6m6N6Check 806359041).trans (by decide +kernel)

private def poly158 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x402100100000000040210000100000006020002000000000c020001010000000602000011000000020110020000000001011001100000000401100101000000030110001100000006011000020000000401000300000000100100020100000004010001110000000c0100010200000004010000120000000400000301000000020000021100000006000002020000000400000112)

private theorem key806359041_sum : mergeRows8 32 [poly154, poly155, poly156, poly157] = poly158 := by decide +kernel

private theorem key806359041_sign : coefficientCheck8 poly158 = true := by decide +kernel

private theorem key806359041 : checkKey 806359041 = true :=
  checkSlices key806359041_slice0 key806359041_slice1 key806359041_slice2 key806359041_slice3 key806359041_sum key806359041_sign

private def poly159 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x202100000000000060200010000000006020000100000000a01100100000000040110001000000006011000010000000c0100020000000014010001100000000c0100010100000004010000200000000801000011000000040010020000000006001001100000000600100101000000040010001100000002000003000000000a00000210000000060000020100000004000001200000000c000001110000000200000021)

private theorem key806359042_slice0 : cauchyMapAt8 806359042 c4Blocks d2c3Map = poly159 := (CompiledRows.c4Check 806359042).trans (by decide +kernel)

private def poly160 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110010000000003011000100000000701000110000000030010020000000003001001100000000500100101000000030010001100000003000002100000000300000111)

private theorem key806359042_slice1 : cauchyMapAt8 806359042 P5Blocks negD2c2Map = poly160 := (CompiledRows.P5Check 806359042).trans (by decide +kernel)

private def poly161 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3011001000000000301100010000000030100020000000007010001100000000301000020000000030010011000000003000002100000000300000120)

private theorem key806359042_slice2 : cauchyMapAt8 806359042 l5Blocks negL5Map = poly161 := (CompiledRows.l5Check 806359042).trans (by decide +kernel)

private def poly162 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x200100110)

private theorem key806359042_slice3 : cauchyMapAt8 806359042 P6m6N6Blocks W0Map = poly162 := (CompiledRows.P6m6N6Check 806359042).trans (by decide +kernel)

private def poly163 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x20210000000000006020001000000000602000010000000020110010000000003011000100000000601100001000000080100020000000004010001100000000c01000101000000080100001100000002000003000000000200000210000000060000020100000008000001110000000200000021)

private theorem key806359042_sum : mergeRows8 32 [poly159, poly160, poly161, poly162] = poly163 := by decide +kernel

private theorem key806359042_sign : coefficientCheck8 poly163 = true := by decide +kernel

private theorem key806359042 : checkKey 806359042 = true :=
  checkSlices key806359042_slice0 key806359042_slice1 key806359042_slice2 key806359042_slice3 key806359042_sum key806359042_sign

private theorem batch64 : Checked [806359043] := checkedRun (by decide +kernel)

private def poly164 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x20210100000000004021001000000000602100001000000040200110000000004020010010000000c02000101000000060200000200000004011011000000000601101001000000060110020000000014011001010000000a0110000200000002010012000000000e0100110100000006010010020000000c010002010000001801000102000000040100000300000002001012000000000600101101000000040010100200000006001002010000000800100102000000020010000300000004000012010000000800001102000000020000100300000006000002020000000400000103)

private theorem key806359056_slice0 : cauchyMapAt8 806359056 c4Blocks d2c3Map = poly164 := (CompiledRows.c4Check 806359056).trans (by decide +kernel)

private def poly165 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x10210000100000003020010010000000701100101000000030110000200000003010011010000000301001002000000050010020100000007001001020000000100100003)

private theorem key806359056_slice1 : cauchyMapAt8 806359056 P5Blocks negD2c2Map = poly165 := (CompiledRows.P5Check 806359056).trans (by decide +kernel)

private def poly166 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110110000000003011010010000000701100101000000030110000200000003010011010000000701000102000000030010110100000003001010020000000300001102)

private theorem key806359056_slice2 : cauchyMapAt8 806359056 l5Blocks negL5Map = poly166 := (CompiledRows.l5Check 806359056).trans (by decide +kernel)

private def poly167 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb100011010000000b10001002)

private theorem key806359056_slice3 : cauchyMapAt8 806359056 P6m6N6Blocks W0Map = poly167 := (CompiledRows.P6m6N6Check 806359056).trans (by decide +kernel)

private def poly168 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0xb100011010000000b1000100200000002021010000000000402100100000000040210000100000004020011000000000c02000101000000060200000200000002011010010000000601100200000000040110010100000002011000020000000201001200000000060100110100000002010010020000000c01000201000000100100010200000004010000030000000200101200000000020010110100000004000012010000000400001102000000020000100300000006000002020000000400000103)

private theorem key806359056_sum : mergeRows8 32 [poly164, poly165, poly166, poly167] = poly168 := by decide +kernel

private theorem key806359056_sign : coefficientCheck8 poly168 = true := by decide +kernel

private theorem key806359056 : checkKey 806359056 = true :=
  checkSlices key806359056_slice0 key806359056_slice1 key806359056_slice2 key806359056_slice3 key806359056_sum key806359056_sign

private def poly169 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc0200010000000006020000100000000c0200000100000006011010000000001401100100000000060110001000000014011000010000000e0100110000000006010010100000000c010010010000000c010002000000001001000110000000300100010100000014010000110000000c0100000200000006001011000000000800101001000000060010020000000008001001100000001000100101000000060010001100000006001000020000000400001200000000040000111000000010000011010000000400001011000000060000100200000006000002100000000c0000020100000014000001110000000c000001020000000600000012) ++ wordPoly (nat_lit 2) (nat_lit 0x6021000000000000402001000))

private theorem key806359057_slice0 : cauchyMapAt8 806359057 c4Blocks d2c3Map = poly169 := (CompiledRows.c4Check 806359057).trans (by decide +kernel)

private def poly170 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x102100000000000030200100000000005020000100000000701100100000000030110001000000007011000010000000301001100000000030100101000000007010010010000000f010001100000000701000011000000050010020000000003001001100000000f001001010000000300100011000000050010000200000003000011100000000300001011000000050000021000000007000001110000000100000012)

private theorem key806359057_slice1 : cauchyMapAt8 806359057 P5Blocks negD2c2Map = poly170 := (CompiledRows.P5Check 806359057).trans (by decide +kernel)

private def poly171 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x301101000000000070110010000000003011000100000000701100001000000030100110000000003010010100000000f0100010100000007010000110000000300101100000000070010100100000007001001100000000300100011000000070000110100000003000010110000000700000111)

private theorem key806359057_slice2 : cauchyMapAt8 806359057 l5Blocks negL5Map = poly171 := (CompiledRows.l5Check 806359057).trans (by decide +kernel)

private def poly172 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb10001100000000171000100100000004001001100000000200100011)

private theorem key806359057_slice3 : cauchyMapAt8 806359057 P6m6N6Blocks W0Map = poly172 := (CompiledRows.P6m6N6Check 806359057).trans (by decide +kernel)

private def poly173 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0xb10001100000000171000100100000004021000000000000c020001000000000c0200000100000002011010000000000401100100000000010110001000000004011000010000000601001100000000010100101000000004010010010000000c01000200000000200100010100000004010000110000000c01000002000000020010110000000004000012000000000800001101000000030000101100000006000010020000000c0000020100000004000001110000000c000001020000000400000012)

private theorem key806359057_sum : mergeRows8 32 [poly169, poly170, poly171, poly172] = poly173 := by decide +kernel

private theorem key806359057_sign : coefficientCheck8 poly173 = true := by decide +kernel

private theorem key806359057 : checkKey 806359057 = true :=
  checkSlices key806359057_slice0 key806359057_slice1 key806359057_slice2 key806359057_slice3 key806359057_sum key806359057_sign

private def poly174 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x6020000000000000a011000000000000601001000000000180100010000000014010000100000000c010000010000000400101000000000080010010000000006001000100000000600100001000000080000110000000004000010100000000600001001000000060000020000000014000001100000000c0000010100000004000000200000000c00000011)

private theorem key806359058_slice0 : cauchyMapAt8 806359058 c4Blocks d2c3Map = poly174 := (CompiledRows.c4Check 806359058).trans (by decide +kernel)

private def poly175 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110000000000003010010000000000701000010000000070010010000000003001000100000000500100001000000030000101000000007000001100000000300000011)

private theorem key806359058_slice1 : cauchyMapAt8 806359058 P5Blocks negD2c2Map = poly175 := (CompiledRows.P5Check 806359058).trans (by decide +kernel)

private def poly176 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110000000000007010001000000000701000010000000030010100000000003001000100000000300001100000000030000101000000007000001100000000300000020)

private theorem key806359058_slice2 : cauchyMapAt8 806359058 l5Blocks negL5Map = poly176 := (CompiledRows.l5Check 806359058).trans (by decide +kernel)

private theorem key806359058_slice3 : cauchyMapAt8 806359058 P6m6N6Blocks W0Map = poly28 := (CompiledRows.P6m6N6Check 806359058).trans (by decide +kernel)

private def poly177 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb10001000000000060200000000000002011000000000000201001000000000100100010000000004010000100000000c01000001000000040000110000000003000010100000000600001001000000060000020000000004000001100000000c000001010000000800000011)

private theorem key806359058_sum : mergeRows8 32 [poly174, poly175, poly176, poly28] = poly177 := by decide +kernel

private theorem key806359058_sign : coefficientCheck8 poly177 = true := by decide +kernel

private theorem key806359058 : checkKey 806359058 = true :=
  checkSlices key806359058_slice0 key806359058_slice1 key806359058_slice2 key806359058_slice3 key806359058_sum key806359058_sign

private theorem batch68 : Checked [806359059] := checkedRun (by decide +kernel)

private def poly178 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x20210000000000004020010000000000602000001000000040110100000000006011001000000000a01100001000000020100200000000004010011000000000e010010010000000c010001010000000c01000002000000040010110000000006001010010000000600100101000000040010000200000002000020010000000800001101000000080000100200000006000001020000000200000003)

private theorem key806359072_slice0 : cauchyMapAt8 806359072 c4Blocks d2c3Map = poly178 := (CompiledRows.c4Check 806359072).trans (by decide +kernel)

private def poly179 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100001000000030100100100000005001001010000000300100002)

private theorem key806359072_slice1 : cauchyMapAt8 806359072 P5Blocks negD2c2Map = poly179 := (CompiledRows.P5Check 806359072).trans (by decide +kernel)

private def poly180 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30110100000000003011000010000000301001001000000030100000200000003001010010000000300001002)

private theorem key806359072_slice2 : cauchyMapAt8 806359072 l5Blocks negL5Map = poly180 := (CompiledRows.l5Check 806359072).trans (by decide +kernel)

private def poly181 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0xb10001001)

private theorem key806359072_slice3 : cauchyMapAt8 806359072 P6m6N6Blocks W0Map = poly181 := (CompiledRows.P6m6N6Check 806359072).trans (by decide +kernel)

private def poly182 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xb10001001000000020210000000000004020010000000000602000001000000060110010000000002011000010000000201002000000000040100110000000006010010010000000c0100010100000008010000020000000400101100000000020010100100000002000020010000000800001101000000040000100200000006000001020000000200000003)

private theorem key806359072_sum : mergeRows8 32 [poly178, poly179, poly180, poly181] = poly182 := by decide +kernel

private theorem key806359072_sign : coefficientCheck8 poly182 = true := by decide +kernel

private theorem key806359072 : checkKey 806359072 = true :=
  checkSlices key806359072_slice0 key806359072_slice1 key806359072_slice2 key806359072_slice3 key806359072_sum key806359072_sign

private def poly183 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x6020000000000000a011000000000000e010010000000000c01000100000000080100001000000018010000010000000600101000000000060010010000000004001000100000000800100001000000020000200000000008000011000000000400001010000000100000100100000006000001100000000c000001010000000a000000110000000600000002)

private theorem key806359073_slice0 : cauchyMapAt8 806359073 c4Blocks d2c3Map = poly183 := (CompiledRows.c4Check 806359073).trans (by decide +kernel)

private def poly184 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110000000000003010010000000000701000010000000050010010000000001001000100000000700100001000000030000101000000005000001100000000300000011)

private theorem key806359073_slice1 : cauchyMapAt8 806359073 P5Blocks negD2c2Map = poly184 := (CompiledRows.P5Check 806359073).trans (by decide +kernel)

private def poly185 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x301100000000000030100100000000007010000010000000300101000000000030010001000000007000010010000000300000011)

private theorem key806359073_slice2 : cauchyMapAt8 806359073 l5Blocks negL5Map = poly185 := (CompiledRows.l5Check 806359073).trans (by decide +kernel)

private theorem key806359073_slice3 : cauchyMapAt8 806359073 P6m6N6Blocks W0Map = poly28 := (CompiledRows.P6m6N6Check 806359073).trans (by decide +kernel)

private def poly186 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xb100010000000000602000000000000020110000000000006010010000000000c01000100000000100100000100000002001010000000000200002000000000080000110000000008000010010000000c0000010100000002000000110000000600000002)

private theorem key806359073_sum : mergeRows8 32 [poly183, poly184, poly185, poly28] = poly186 := by decide +kernel

private theorem key806359073_sign : coefficientCheck8 poly186 = true := by decide +kernel

private theorem key806359073 : checkKey 806359073 = true :=
  checkSlices key806359073_slice0 key806359073_slice1 key806359073_slice2 key806359073_slice3 key806359073_sum key806359073_sign

private theorem batch71 : Checked [806359074, 806359075, 806359088, 806359089, 806359090] := checkedRun (by decide +kernel)

private def poly187 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x411100100000000041110000100000004110002000000000c11000101000000041100000200000004101002000000000810100101000000041010000200000002100003000000000a100002010000000a100001020000000210000003000000040120010000000004012000010000000801100200000000180110010100000008011000020000000c010002010000000c01000102000000040020020000000008002001010000000400200002000000040010030000000014001002010000001400100102000000040010000300000004000003010000000c000002020000000400000103)

private theorem key806359296_slice0 : cauchyMapAt8 806359296 c4Blocks d2c3Map = poly187 := (CompiledRows.c4Check 806359296).trans (by decide +kernel)

private def poly188 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31100010100000003100002010000000310000102000000070110010100000007001002010000000700100102)

private theorem key806359296_slice1 : cauchyMapAt8 806359296 P5Blocks negD2c2Map = poly188 := (CompiledRows.P5Check 806359296).trans (by decide +kernel)

private def poly189 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x3101002000000000710100101000000031010000200000003100002010000000310000102000000030020020000000007002001010000000300200002000000070010020100000007001001020000000300000202)

private theorem key806359296_slice2 : cauchyMapAt8 806359296 l5Blocks negL5Map = poly189 := (CompiledRows.l5Check 806359296).trans (by decide +kernel)

private theorem key806359296_slice3 : cauchyMapAt8 806359296 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359296).trans (by decide +kernel)

private def poly190 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x41110010000000004111000010000000411000200000000081100010100000004110000020000000210000300000000021000020100000002100001020000000210000003000000040120010000000004012000010000000801100200000000100110010100000008011000020000000c010002010000000c010001020000000400100300000000040010020100000004001001020000000400100003000000040000030100000008000002020000000400000103)

private theorem key806359296_sum : mergeRows8 32 [poly187, poly188, poly189, poly3] = poly190 := by decide +kernel

private theorem key806359296_sign : coefficientCheck8 poly190 = true := by decide +kernel

private theorem key806359296 : checkKey 806359296 = true :=
  checkSlices key806359296_slice0 key806359296_slice1 key806359296_slice2 key806359296_slice3 key806359296_sum key806359296_sign

private def poly191 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x4111000000000000c1100010000000004110000100000000811000001000000081010010000000008101000010000000a10000200000000061000011000000014100001010000000410000011000000061000000200000004012000000000001801100100000000080110001000000010011000010000000c010002000000000c0100011000000018010001010000000c010000110000000800200100000000080020000100000014001002000000000c00100110000000280010010100000008001000110000000c0010000200000004000003000000000800000210000000180000020100000014000001110000000c000001020000000400000012)

private theorem key806359297_slice0 : cauchyMapAt8 806359297 c4Blocks d2c3Map = poly191 := (CompiledRows.c4Check 806359297).trans (by decide +kernel)

private def poly192 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x31100010000000003100002000000000710000101000000070110010000000007011000100000000b01000110000000070010020000000007001001100000000f00100101000000070010001100000007000002100000000700000111)

private theorem key806359297_slice1 : cauchyMapAt8 806359297 P5Blocks negD2c2Map = poly192 := (CompiledRows.P5Check 806359297).trans (by decide +kernel)

private def poly193 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x7101001000000000710100001000000031000020000000003100001100000000710000101000000031000001100000007002001000000000700200001000000070010020000000007001001100000000f00100101000000070010001100000007000002010000000700000111)

private theorem key806359297_slice2 : cauchyMapAt8 806359297 l5Blocks negL5Map = poly193 := (CompiledRows.l5Check 806359297).trans (by decide +kernel)

private theorem key806359297_slice3 : cauchyMapAt8 806359297 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359297).trans (by decide +kernel)

private def poly194 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x41110000000000008110001000000000411000010000000081100000100000002100002000000000210000110000000041000010100000006100000020000000401200000000000100110010000000010011000010000000c0100020000000018010001010000000c0100001100000004001002000000000300100110000000080010010100000007001000110000000c001000020000000400000300000000100000020100000004000001110000000c000001020000000400000012)

private theorem key806359297_sum : mergeRows8 32 [poly191, poly192, poly193, poly3] = poly194 := by decide +kernel

private theorem key806359297_sign : coefficientCheck8 poly194 = true := by decide +kernel

private theorem key806359297 : checkKey 806359297 = true :=
  checkSlices key806359297_slice0 key806359297_slice1 key806359297_slice2 key806359297_slice3 key806359297_sum key806359297_sign

private def poly195 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x41100000000000004101000000000000a100001000000000410000010000000061000000100000008011000000000000c010001000000000c010000100000000400200000000000140010010000000008001000100000000c001000010000000c0000020000000014000001100000000c0000010100000004000000200000000800000011)

private theorem key806359298_slice0 : cauchyMapAt8 806359298 c4Blocks d2c3Map = poly195 := (CompiledRows.c4Check 806359298).trans (by decide +kernel)

private def poly196 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000070010010000000007001000100000000700000110)

private theorem key806359298_slice1 : cauchyMapAt8 806359298 P5Blocks negD2c2Map = poly196 := (CompiledRows.P5Check 806359298).trans (by decide +kernel)

private def poly197 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x31010000000000003100001000000000310000010000000030020000000000007001001000000000700100010000000030000020000000007000001100000000300000020)

private theorem key806359298_slice2 : cauchyMapAt8 806359298 l5Blocks negL5Map = poly197 := (CompiledRows.l5Check 806359298).trans (by decide +kernel)

private theorem key806359298_slice3 : cauchyMapAt8 806359298 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359298).trans (by decide +kernel)

private def poly198 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x4110000000000000210000100000000061000000100000008011000000000000c010001000000000c01000010000000040010010000000007001000100000000c00100001000000080000020000000004000001100000000c000001010000000800000011)

private theorem key806359298_sum : mergeRows8 32 [poly195, poly196, poly197, poly3] = poly198 := by decide +kernel

private theorem key806359298_sign : coefficientCheck8 poly198 = true := by decide +kernel

private theorem key806359298 : checkKey 806359298 = true :=
  checkSlices key806359298_slice0 key806359298_slice1 key806359298_slice2 key806359298_slice3 key806359298_sum key806359298_sign

private theorem batch75 : Checked [806359299] := checkedRun (by decide +kernel)

private def poly199 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x211100000000000021100100000000004110001000000000811000001000000061010010000000006101000010000000210001100000000041000100100000004100002000000000e100001010000000810000002000000020120000000000004011010000000000a0110010000000010011000010000000401001100000000040100100100000010010001010000000801000002000000060020010000000006002000010000000400101100000000080010100100000008001002000000001c001001010000000e0010000200000008000011010000000400001002000000080000020100000010000001020000000200000003)

private theorem key806359312_slice0 : cauchyMapAt8 806359312 c4Blocks d2c3Map = poly199 := (CompiledRows.c4Check 806359312).trans (by decide +kernel)

private def poly200 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x310000101000000030110000100000003010010010000000b001001010000000300100002)

private theorem key806359312_slice1 : cauchyMapAt8 806359312 P5Blocks negD2c2Map = poly200 := (CompiledRows.P5Check 806359312).trans (by decide +kernel)

private def poly201 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x31010010000000003101000010000000310000101000000031000000200000003002001000000000300200001000000070010010100000003001000020000000300000102)

private theorem key806359312_slice2 : cauchyMapAt8 806359312 l5Blocks negL5Map = poly201 := (CompiledRows.l5Check 806359312).trans (by decide +kernel)

private theorem key806359312_slice3 : cauchyMapAt8 806359312 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359312).trans (by decide +kernel)

private def poly202 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x2111000000000000211001000000000041100010000000008110000010000000210100100000000021010000100000002100011000000000410001001000000041000020000000006100001010000000410000002000000020120000000000004011010000000000a011001000000000c0110000100000004010011000000001001000101000000080100000200000002002001000000000200200001000000040010110000000008001010010000000800100200000000080010010100000006001000020000000800001101000000040000100200000008000002010000000c000001020000000200000003)

private theorem key806359312_sum : mergeRows8 32 [poly199, poly200, poly201, poly3] = poly202 := by decide +kernel

private theorem key806359312_sign : coefficientCheck8 poly202 = true := by decide +kernel

private theorem key806359312 : checkKey 806359312 = true :=
  checkSlices key806359312_slice0 key806359312_slice1 key806359312_slice2 key806359312_slice3 key806359312_sum key806359312_sign

private def poly203 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x811000000000000061010000000000004100010000000000e100001000000000410000010000000101000000100000010011000000000000401001000000000100100010000000008010000100000001001000001000000060020000000000008001010000000001c001001000000000a001000100000001c0010000100000008000011000000000400001010000000080000100100000008000002000000000c00000110000000200000010100000010000000110000000600000002)

private theorem key806359313_slice0 : cauchyMapAt8 806359313 c4Blocks d2c3Map = poly203 := (CompiledRows.c4Check 806359313).trans (by decide +kernel)

private def poly204 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x3100001000000000301100000000000030100100000000007010000100000000b001001000000000700100010000000070010000100000003000010100000000b000001100000000300000011)

private theorem key806359313_slice1 : cauchyMapAt8 806359313 P5Blocks negD2c2Map = poly204 := (CompiledRows.P5Check 806359313).trans (by decide +kernel)

private def poly205 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x31010000000000003100001000000000710000001000000030020000000000007001001000000000300100010000000070010000100000007000001010000000300000011)

private theorem key806359313_slice2 : cauchyMapAt8 806359313 l5Blocks negL5Map = poly205 := (CompiledRows.l5Check 806359313).trans (by decide +kernel)

private theorem key806359313_slice3 : cauchyMapAt8 806359313 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359313).trans (by decide +kernel)

private def poly206 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x811000000000000021010000000000004100010000000000610000100000000041000001000000008100000010000000c011000000000001001000100000000100100000100000002002000000000000800101000000000080010010000000001001000100000000c00100001000000080000110000000008000010010000000800000200000000180000010100000008000000110000000600000002)

private theorem key806359313_sum : mergeRows8 32 [poly203, poly204, poly205, poly3] = poly206 := by decide +kernel

private theorem key806359313_sign : coefficientCheck8 poly206 = true := by decide +kernel

private theorem key806359313 : checkKey 806359313 = true :=
  checkSlices key806359313_slice0 key806359313_slice1 key806359313_slice2 key806359313_slice3 key806359313_sum key806359313_sign

private theorem batch78 : Checked [806359314, 806359315, 806359328, 806359329, 806359330] := checkedRun (by decide +kernel)

private def poly207 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x22000010000000002200000010000000810100100000000081010000100000004100002000000000c1000010100000004100000020000000600200100000000060020000100000006001002000000001200100101000000060010000200000006000002010000000600000102)

private theorem key806359552_slice0 : cauchyMapAt8 806359552 c4Blocks d2c3Map = poly207 := (CompiledRows.c4Check 806359552).trans (by decide +kernel)

private def poly208 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3100001010000000500100101)

private theorem key806359552_slice1 : cauchyMapAt8 806359552 P5Blocks negD2c2Map = poly208 := (CompiledRows.P5Check 806359552).trans (by decide +kernel)

private theorem key806359552_slice2 : cauchyMapAt8 806359552 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806359552).trans (by decide +kernel)

private theorem key806359552_slice3 : cauchyMapAt8 806359552 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359552).trans (by decide +kernel)

private def poly209 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2200001000000000220000001000000081010010000000008101000010000000410000200000000081000010100000004100000020000000600200100000000060020000100000006001002000000000c00100101000000060010000200000006000002010000000600000102)

private theorem key806359552_sum : mergeRows8 32 [poly207, poly208, poly3, poly3] = poly209 := by decide +kernel

private theorem key806359552_sign : coefficientCheck8 poly209 = true := by decide +kernel

private theorem key806359552 : checkKey 806359552 = true :=
  checkSlices key806359552_slice0 key806359552_slice1 key806359552_slice2 key806359552_slice3 key806359552_sum key806359552_sign

private def poly210 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x22000000000000008101000000000000c10000100000000041000001000000008100000010000000600200000000000120010010000000006001000100000000c00100001000000060000020000000006000001100000000c000001010000000600000011)

private theorem key806359553_slice0 : cauchyMapAt8 806359553 c4Blocks d2c3Map = poly210 := (CompiledRows.c4Check 806359553).trans (by decide +kernel)

private def poly211 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000050010010000000005001000100000000500000110)

private theorem key806359553_slice1 : cauchyMapAt8 806359553 P5Blocks negD2c2Map = poly211 := (CompiledRows.P5Check 806359553).trans (by decide +kernel)

private theorem key806359553_slice2 : cauchyMapAt8 806359553 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806359553).trans (by decide +kernel)

private theorem key806359553_slice3 : cauchyMapAt8 806359553 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806359553).trans (by decide +kernel)

private def poly212 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x220000000000000081010000000000008100001000000000410000010000000081000000100000006002000000000000c001001000000000c0010000100000006000002000000000c000001010000000600000011)

private theorem key806359553_sum : mergeRows8 32 [poly210, poly211, poly3, poly3] = poly212 := by decide +kernel

private theorem key806359553_sign : coefficientCheck8 poly212 = true := by decide +kernel

private theorem key806359553 : checkKey 806359553 = true :=
  checkSlices key806359553_slice0 key806359553_slice1 key806359553_slice2 key806359553_slice3 key806359553_sum key806359553_sign

private theorem batch81 : Checked [806359554, 806359568, 806359569, 806359570] := checkedRun (by decide +kernel)

private def poly213 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x40300010100000002030000020000000c0201010100000006020100020000000c02000201000000180200010200000004020000030000000c010102010000001801010102000000040101000300000012010002020000000c0100010300000006000102020000000400010103)

private theorem key806420480_slice0 : cauchyMapAt8 806420480 c4Blocks d2c3Map = poly213 := (CompiledRows.c4Check 806420480).trans (by decide +kernel)

private theorem key806420480_slice1 : cauchyMapAt8 806420480 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 806420480).trans (by decide +kernel)

private def poly214 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7020001020000000701010102)

private theorem key806420480_slice2 : cauchyMapAt8 806420480 l5Blocks negL5Map = poly214 := (CompiledRows.l5Check 806420480).trans (by decide +kernel)

private theorem key806420480_slice3 : cauchyMapAt8 806420480 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420480).trans (by decide +kernel)

private def poly215 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x40300010100000002030000020000000c0201010100000006020100020000000c02000201000000100200010200000004020000030000000c010102010000001001010102000000040101000300000012010002020000000c0100010300000006000102020000000400010103)

private theorem key806420480_sum : mergeRows8 32 [poly213, poly3, poly214, poly3] = poly215 := by decide +kernel

private theorem key806420480_sign : coefficientCheck8 poly215 = true := by decide +kernel

private theorem key806420480 : checkKey 806420480 = true :=
  checkSlices key806420480_slice0 key806420480_slice1 key806420480_slice2 key806420480_slice3 key806420480_sum key806420480_sign

private def poly216 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x403000100000000020300001000000004030000010000000c0201010000000006020100100000000c020100010000000c020002000000001002000110000000300200010100000014020000110000000c020000020000000c010102000000001001010110000000300101010100000014010100110000000c01010002000000120100021000000024010002010000003c010001110000002401000102000000120100001200000006000102100000000c0001020100000014000101110000000c00010102000000060001001200000018000002110000001000000112)

private theorem key806420481_slice0 : cauchyMapAt8 806420481 c4Blocks d2c3Map = poly216 := (CompiledRows.c4Check 806420481).trans (by decide +kernel)

private def poly217 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x10300001000000005020100100000000f0200011000000007020000110000000f010101100000000701010011000000110100021000000017010001110000000501000012000000050001021000000007000101110000000100010012)

private theorem key806420481_slice1 : cauchyMapAt8 806420481 P5Blocks negD2c2Map = poly217 := (CompiledRows.P5Check 806420481).trans (by decide +kernel)

private def poly218 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xf0200010100000007020000110000000f01010101000000070101001100000017010001110000000700010111)

private theorem key806420481_slice2 : cauchyMapAt8 806420481 l5Blocks negL5Map = poly218 := (CompiledRows.l5Check 806420481).trans (by decide +kernel)

private theorem key806420481_slice3 : cauchyMapAt8 806420481 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420481).trans (by decide +kernel)

private def poly219 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x40300010000000004030000010000000c020101000000000c020100010000000c02000200000000200200010100000004020000110000000c020000020000000c01010200000000200101010100000004010100110000000c0101000200000024010002010000000c0100011100000024010001020000000c010000120000000c0001020100000004000101110000000c00010102000000040001001200000018000002110000001000000112)

private theorem key806420481_sum : mergeRows8 32 [poly216, poly217, poly218, poly3] = poly219 := by decide +kernel

private theorem key806420481_sign : coefficientCheck8 poly219 = true := by decide +kernel

private theorem key806420481 : checkKey 806420481 = true :=
  checkSlices key806420481_slice0 key806420481_slice1 key806420481_slice2 key806420481_slice3 key806420481_sum key806420481_sign

private def poly220 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x2030000000000000602010000000000180200010000000014020000100000000c02000001000000180101010000000014010100100000000c0101000100000012010002000000003c0100011000000024010001010000000c010000200000002401000011000000060001020000000014000101100000000c0001010100000004000100200000000c000100110000001800000210000000100000012000000020000001110000000800000021)

private theorem key806420482_slice0 : cauchyMapAt8 806420482 c4Blocks d2c3Map = poly220 := (CompiledRows.c4Check 806420482).trans (by decide +kernel)

private def poly221 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x702000010000000070101001000000017010001100000000b0100001100000007000101100000000300010011)

private theorem key806420482_slice1 : cauchyMapAt8 806420482 P5Blocks negD2c2Map = poly221 := (CompiledRows.P5Check 806420482).trans (by decide +kernel)

private def poly222 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x70200010000000007020000100000000701010100000000070101001000000017010001100000000b01000020000000070001011000000003000100200000000f00000120)

private theorem key806420482_slice2 : cauchyMapAt8 806420482 l5Blocks negL5Map = poly222 := (CompiledRows.l5Check 806420482).trans (by decide +kernel)

private theorem key806420482_slice3 : cauchyMapAt8 806420482 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420482).trans (by decide +kernel)

private def poly223 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x2030000000000000602010000000000100200010000000004020000100000000c02000001000000100101010000000004010100100000000c0101000100000012010002000000000c0100011000000024010001010000001801000011000000060001020000000004000101100000000c000101010000000800010011000000180000021000000020000001110000000800000021)

private theorem key806420482_sum : mergeRows8 32 [poly220, poly221, poly222, poly3] = poly223 := by decide +kernel

private theorem key806420482_sign : coefficientCheck8 poly223 = true := by decide +kernel

private theorem key806420482 : checkKey 806420482 = true :=
  checkSlices key806420482_slice0 key806420482_slice1 key806420482_slice2 key806420482_slice3 key806420482_sum key806420482_sign

private theorem batch85 : Checked [806420483] := checkedRun (by decide +kernel)

private def poly224 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x203001000000000040300000100000006020110000000000c020100010000000802001100000000140200100100000018020001010000001802000002000000080101110000000014010110010000001801010101000000180101000200000024010011010000001e0100100200000024010001020000000c010000030000000c000111010000000a000110020000000c00010102000000040001000300000010000011020000000800001003)

private theorem key806420496_slice0 : cauchyMapAt8 806420496 c4Blocks d2c3Map = poly224 := (CompiledRows.c4Check 806420496).trans (by decide +kernel)

private theorem key806420496_slice1 : cauchyMapAt8 806420496 P5Blocks negD2c2Map = poly89 := (CompiledRows.P5Check 806420496).trans (by decide +kernel)

private def poly225 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7020010010000000702000002000000070101100100000007010100020000000b010010020000000300011002)

private theorem key806420496_slice2 : cauchyMapAt8 806420496 l5Blocks negL5Map = poly225 := (CompiledRows.l5Check 806420496).trans (by decide +kernel)

private theorem key806420496_slice3 : cauchyMapAt8 806420496 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420496).trans (by decide +kernel)

private def poly226 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x203001000000000040300000100000006020110000000000c02010001000000080200110000000004020010010000001802000101000000100200000200000008010111000000000401011001000000180101010100000010010100020000001801001101000000060100100200000024010001020000000c01000003000000080001110100000002000110020000000c00010102000000040001000300000010000011020000000800001003)

private theorem key806420496_sum : mergeRows8 32 [poly224, poly89, poly225, poly3] = poly226 := by decide +kernel

private theorem key806420496_sign : coefficientCheck8 poly226 = true := by decide +kernel

private theorem key806420496 : checkKey 806420496 = true :=
  checkSlices key806420496_slice0 key806420496_slice1 key806420496_slice2 key806420496_slice3 key806420496_sum key806420496_sign

private def poly227 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x4030000000000000c0201000000000014020010000000001802000100000000100200001000000030020000010000001401011000000000180101010000000010010100100000003001010001000000240100110000000012010010100000003c01001001000000240100011000000048010001010000003c0100001100000024010000020000000c00011100000000060001101000000014000110010000000c00010110000000180001010100000014000100110000000c00010002000000100000111000000020000011010000001000001011000000180000100200000030000001110000001000000012)

private theorem key806420497_slice0 : cauchyMapAt8 806420497 c4Blocks d2c3Map = poly227 := (CompiledRows.c4Check 806420497).trans (by decide +kernel)

private def poly228 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x7020010000000000f0200001000000007010110000000000f010100100000000b010011000000000b010010100000001701001001000000230100011000000017010000110000000300011100000000030001101000000007000110010000000b0001011000000007000100110000000f000011100000000f00001011)

private theorem key806420497_slice1 : cauchyMapAt8 806420497 P5Blocks negD2c2Map = poly228 := (CompiledRows.P5Check 806420497).trans (by decide +kernel)

private def poly229 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x7020010000000000f0200000100000007010110000000000f010100010000000b01001010000000170100100100000017010000110000000300011010000000070001100100000007000100110000000f00001011)

private theorem key806420497_slice2 : cauchyMapAt8 806420497 l5Blocks negL5Map = poly229 := (CompiledRows.l5Check 806420497).trans (by decide +kernel)

private theorem key806420497_slice3 : cauchyMapAt8 806420497 P6m6N6Blocks W0Map = poly83 := (CompiledRows.P6m6N6Check 806420497).trans (by decide +kernel)

private def poly230 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x4030000000000000c02010000000000040200100000000018020001000000002002000001000000040101100000000018010101000000002001010001000000180100110000000005010010100000000c0100100100000048010001010000000c01000011000000240100000200000008000111000000000400011001000000180001010100000004000100110000000c0001000200000020000011010000000f00001011000000180000100200000030000001110000001000000012)

private theorem key806420497_sum : mergeRows8 32 [poly227, poly228, poly229, poly83] = poly230 := by decide +kernel

private theorem key806420497_sign : coefficientCheck8 poly230 = true := by decide +kernel

private theorem key806420497 : checkKey 806420497 = true :=
  checkSlices key806420497_slice0 key806420497_slice1 key806420497_slice2 key806420497_slice3 key806420497_sum key806420497_sign

private def poly231 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x180200000000000018010100000000001e0100100000000024010001000000003c0100001000000024010000010000000a000110000000000c0001010000000014000100100000000c00010001000000100000110000000010000010100000001800001001000000300000011000000010000000200000002000000011)

private theorem key806420498_slice0 : cauchyMapAt8 806420498 c4Blocks d2c3Map = poly231 := (CompiledRows.c4Check 806420498).trans (by decide +kernel)

private def poly232 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb010010000000001701000010000000030001100000000007000100100000000f00001010)

private theorem key806420498_slice1 : cauchyMapAt8 806420498 P5Blocks negD2c2Map = poly232 := (CompiledRows.P5Check 806420498).trans (by decide +kernel)

private def poly233 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x70200000000000007010100000000000b010010000000001701000010000000030001100000000007000100100000000f000010100000000f00000020)

private theorem key806420498_slice2 : cauchyMapAt8 806420498 l5Blocks negL5Map = poly233 := (CompiledRows.l5Check 806420498).trans (by decide +kernel)

private theorem key806420498_slice3 : cauchyMapAt8 806420498 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420498).trans (by decide +kernel)

private def poly234 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x10020000000000001001010000000000060100100000000024010001000000000c01000010000000240100000100000002000110000000000c0001010000000004000100100000000c0001000100000010000011000000000f00001010000000180000100100000030000001100000002000000011)

private theorem key806420498_sum : mergeRows8 32 [poly231, poly232, poly233, poly3] = poly234 := by decide +kernel

private theorem key806420498_sign : coefficientCheck8 poly234 = true := by decide +kernel

private theorem key806420498 : checkKey 806420498 = true :=
  checkSlices key806420498_slice0 key806420498_slice1 key806420498_slice2 key806420498_slice3 key806420498_sum key806420498_sign

private theorem batch89 : Checked [806420499, 806420512] := checkedRun (by decide +kernel)

private def poly235 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xc020000000000000c010100000000002401001000000000120100001000000024010000010000000c0001100000000006000100100000000c000100010000000800002000000000100000101000000020000010010000001800000011)

private theorem key806420513_slice0 : cauchyMapAt8 806420513 c4Blocks d2c3Map = poly235 := (CompiledRows.c4Check 806420513).trans (by decide +kernel)

private def poly236 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb010010000000001101000010000000030001100000000005000100100000000f00001010)

private theorem key806420513_slice1 : cauchyMapAt8 806420513 P5Blocks negD2c2Map = poly236 := (CompiledRows.P5Check 806420513).trans (by decide +kernel)

private theorem key806420513_slice2 : cauchyMapAt8 806420513 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806420513).trans (by decide +kernel)

private theorem key806420513_slice3 : cauchyMapAt8 806420513 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420513).trans (by decide +kernel)

private def poly237 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xc020000000000000c010100000000001801001000000000240100000100000008000110000000000c00010001000000080000200000000020000010010000001800000011)

private theorem key806420513_sum : mergeRows8 32 [poly235, poly236, poly3, poly3] = poly237 := by decide +kernel

private theorem key806420513_sign : coefficientCheck8 poly237 = true := by decide +kernel

private theorem key806420513 : checkKey 806420513 = true :=
  checkSlices key806420513_slice0 key806420513_slice1 key806420513_slice2 key806420513_slice3 key806420513_sum key806420513_sign

private theorem batch91 : Checked [806420514] := checkedRun (by decide +kernel)

private def poly238 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1411000002000000061001020000000014100101010000000a10010002000000121000020100000018100001020000000610000003000000040210010000000006021000010000000c02000101000000060200000200000008011101000000000c011100010000000c011002000000002801100101000000140110000200000018010101010000000c01010002000000180100020100000030010001020000000801000003000000060011020000000014001101010000000a001100020000001200100201000000180010010200000006001000030000000c000102010000001800010102000000040001000300000012000002020000000c00000103) ++ wordPoly (nat_lit 6) (nat_lit 0x412000100000000061200000100000008110101000000000c110100010000000c110002000000002811000101))

private theorem key806420736_slice0 : cauchyMapAt8 806420736 c4Blocks d2c3Map = poly238 := (CompiledRows.c4Check 806420736).trans (by decide +kernel)

private def poly239 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x11200000100000003110100010000000f11000101000000071100000200000007100101010000000310010002000000111000020100000017100001020000000510000003000000010210000100000003011100010000000f01100101000000070110000200000007001101010000000300110002000000110010020100000017001001020000000500100003)

private theorem key806420736_slice1 : cauchyMapAt8 806420736 P5Blocks negD2c2Map = poly239 := (CompiledRows.P5Check 806420736).trans (by decide +kernel)

private def poly240 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xf110001010000000711000002000000071001010100000003100100020000000f0110010100000007011000020000000f01000102000000070011010100000003001100020000000700010102)

private theorem key806420736_slice2 : cauchyMapAt8 806420736 l5Blocks negL5Map = poly240 := (CompiledRows.l5Check 806420736).trans (by decide +kernel)

private theorem key806420736_slice3 : cauchyMapAt8 806420736 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420736).trans (by decide +kernel)

private def poly241 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x4120001000000000412000001000000081101010000000008110100010000000c1100020000000008110001010000000411000002000000061001020000000004100101010000000210010002000000040210010000000004021000010000000c020001010000000602000002000000080111010000000008011100010000000c011002000000000801100101000000040110000200000018010101010000000c010100020000001801000201000000200100010200000008010000030000000600110200000000040011010100000002001100020000000c000102010000001000010102000000040001000300000012000002020000000c00000103)

private theorem key806420736_sum : mergeRows8 32 [poly238, poly239, poly240, poly3] = poly241 := by decide +kernel

private theorem key806420736_sign : coefficientCheck8 poly241 = true := by decide +kernel

private theorem key806420736 : checkKey 806420736 = true :=
  checkSlices key806420736_slice0 key806420736_slice1 key806420736_slice2 key806420736_slice3 key806420736_sum key806420736_sign

private def poly242 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6020000100000000c020000010000000c0111000000000028011001000000000c01100010000000280110000100000018010101000000000c01010010000000180101000100000018010002000000002001000110000000600100010100000028010000110000001801000002000000140011010000000006001100100000001400110001000000120010020000000018001001100000003000100101000000120010001100000012001000020000000c000102000000001000010110000000300001010100000014000100110000000c00010002000000120000021000000024000002010000003c0000011100000024000001020000001200000012) ++ wordPoly (nat_lit 15) (nat_lit 0x6120000000000000c1101000000000028110001000000000c1100001000000028110000010000001410010100000000061001001000000014100100010000001210000200000000181000011000000030100001010000001210000011000000121000000200000006021000000000000c02000100))

private theorem key806420737_slice0 : cauchyMapAt8 806420737 c4Blocks d2c3Map = poly242 := (CompiledRows.c4Check 806420737).trans (by decide +kernel)

private def poly243 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x7110001000000000711000001000000031001010000000003100100010000000b1000020000000023100001010000000b100000020000000102100000000000050200001000000003011100000000000f0110010000000007011000100000000f011000010000000b010100100000001f010001100000000f0100001100000007001101000000000300110010000000070011000100000011001002000000000b001001100000002f001001010000000b0010001100000011001000020000000f000101100000000700010011000000110000021000000017000001110000000500000012)

private theorem key806420737_slice1 : cauchyMapAt8 806420737 P5Blocks negD2c2Map = poly243 := (CompiledRows.P5Check 806420737).trans (by decide +kernel)

private def poly244 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0xf1100010000000007110000100000000f1100000100000007100101000000000310010010000000071001000100000017100001100000000b100000110000000f0110010000000007011000100000000f011000010000001f010001010000000f0100001100000007001101000000000300110010000000070011000100000017001001100000000b001000110000000f0001010100000007000100110000001700000111)

private theorem key806420737_slice2 : cauchyMapAt8 806420737 l5Blocks negL5Map = poly244 := (CompiledRows.l5Check 806420737).trans (by decide +kernel)

private theorem key806420737_slice3 : cauchyMapAt8 806420737 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420737).trans (by decide +kernel)

private def poly245 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x210010010000000081001000100000006100002000000000c100001010000000610000011000000061000000200000004021000000000000c020001000000000c0200000100000008011100000000000801100100000000030110001000000008011000010000001801010100000000180101000100000018010002000000004001000101000000080100001100000018010000020000000400110100000000010011001000000004001100010000000b0010011000000005001000110000000c00010200000000200001010100000004000100110000000c0001000200000024000002010000000c0000011100000024000001020000000c00000012) ++ wordPoly (nat_lit 6) (nat_lit 0x6120000000000000c110100000000001011000100000000041100001000000010110000010000000810010100))

private theorem key806420737_sum : mergeRows8 32 [poly242, poly243, poly244, poly3] = poly245 := by decide +kernel

private theorem key806420737_sign : coefficientCheck8 poly245 = true := by decide +kernel

private theorem key806420737 : checkKey 806420737 = true :=
  checkSlices key806420737_slice0 key806420737_slice1 key806420737_slice2 key806420737_slice3 key806420737_sum key806420737_sign

private def poly246 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x14110000000000000a10010000000000181000010000000012100000100000001210000001000000060200000000000014011000000000000c010100000000003001000100000000280100001000000018010000010000000a00110000000000180010010000000012001000100000001200100001000000180001010000000014000100100000000c0001000100000012000002000000003c0000011000000024000001010000000c000000200000002400000011)

private theorem key806420738_slice0 : cauchyMapAt8 806420738 c4Blocks d2c3Map = poly246 := (CompiledRows.c4Check 806420738).trans (by decide +kernel)

private def poly247 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xb10000100000000051000000100000007011000000000000f01000010000000030011000000000017001001000000000b001000100000001100100001000000070001001000000017000001100000000b00000011)

private theorem key806420738_slice1 : cauchyMapAt8 806420738 P5Blocks negD2c2Map = poly247 := (CompiledRows.P5Check 806420738).trans (by decide +kernel)

private def poly248 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x71100000000000003100100000000000b1000001000000007011000000000000f010001000000000f0100001000000003001100000000000b001000100000000700010100000000070001001000000017000001100000000b00000020)

private theorem key806420738_slice2 : cauchyMapAt8 806420738 l5Blocks negL5Map = poly248 := (CompiledRows.l5Check 806420738).trans (by decide +kernel)

private theorem key806420738_slice3 : cauchyMapAt8 806420738 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420738).trans (by decide +kernel)

private def poly249 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0xc1100000000000006100100000000000c1000010000000006100000100000000c10000001000000060200000000000004011000000000000c0101000000000020010001000000000801000010000000180100000100000002001100000000000500100010000000100001010000000004000100100000000c0001000100000012000002000000000c0000011000000024000001010000001800000011)

private theorem key806420738_sum : mergeRows8 32 [poly246, poly247, poly248, poly3] = poly249 := by decide +kernel

private theorem key806420738_sign : coefficientCheck8 poly249 = true := by decide +kernel

private theorem key806420738 : checkKey 806420738 = true :=
  checkSlices key806420738_slice0 key806420738_slice1 key806420738_slice2 key806420738_slice3 key806420738_sum key806420738_sign

private theorem batch95 : Checked [806420739] := checkedRun (by decide +kernel)

private def poly250 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc100011000000001210001001000000181000010100000012100000020000000202100000000000040200100000000008020000010000000401110000000000080110100000000010011001000000001c011000010000000801011000000000100101000100000008010011000000001c0100100100000020010001010000002001000002000000040011100000000008001101000000000e001100010000000c0010110000000012001010010000001800100101000000120010000200000004000111000000000e00011001000000100001010100000010000100020000001800001101000000180000100200000018000001020000000600000003) ++ wordPoly (nat_lit 8) (nat_lit 0x2120000000000000411010000000000081100100000000010110001000000001c11000001000000041001100000000008100101000000000e10010001))

private theorem key806420752_slice0 : cauchyMapAt8 806420752 c4Blocks d2c3Map = poly250 := (CompiledRows.c4Check 806420752).trans (by decide +kernel)

private def poly251 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x711000001000000031001000100000017100001010000000b1000000200000007011000010000000701001001000000030011000100000017001001010000000b001000020000000300011001)

private theorem key806420752_slice1 : cauchyMapAt8 806420752 P5Blocks negD2c2Map = poly251 := (CompiledRows.P5Check 806420752).trans (by decide +kernel)

private def poly252 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x7110010000000000711000001000000031001100000000003100100010000000b100010010000000701101000000000070110000100000007010010010000000701000002000000030011100000000003001100010000000b00101001000000030001100100000003000100020000000b00001002)

private theorem key806420752_slice2 : cauchyMapAt8 806420752 l5Blocks negL5Map = poly252 := (CompiledRows.l5Check 806420752).trans (by decide +kernel)

private theorem key806420752_slice3 : cauchyMapAt8 806420752 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420752).trans (by decide +kernel)

private def poly253 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10110001000000000c11000001000000081001010000000006100100010000000c1000110000000006100010010000000610000002000000020210000000000004020010000000000802000001000000040111000000000010011001000000000c011000010000000801011000000000100101000100000008010011000000000c0100100100000020010001010000001801000002000000080011010000000006001100010000000c00101100000000060010100100000006001000020000000400011100000000060001100100000010000101010000000c0001000200000018000011010000000c0000100200000018000001020000000600000003) ++ wordPoly (nat_lit 2) (nat_lit 0x2120000000000000411010000))

private theorem key806420752_sum : mergeRows8 32 [poly250, poly251, poly252, poly3] = poly253 := by decide +kernel

private theorem key806420752_sign : coefficientCheck8 poly253 = true := by decide +kernel

private theorem key806420752 : checkKey 806420752 = true :=
  checkSlices key806420752_slice0 key806420752_slice1 key806420752_slice2 key806420752_slice3 key806420752_sum key806420752_sign

private def poly254 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x1c110000000000000e10010000000000121000100000000018100001000000001210000010000000241000000100000008020000000000001c0110000000000010010100000000001c010010000000002001000100000000180100001000000040010000010000000e0011000000000012001010000000001800100100000000120010001000000024001000010000000e0001100000000010000101000000000c00010010000000200001000100000018000011000000000c0000101000000030000010010000001800000110000000300000010100000030000000110000001200000002)

private theorem key806420753_slice0 : cauchyMapAt8 806420753 c4Blocks d2c3Map = poly254 := (CompiledRows.c4Check 806420753).trans (by decide +kernel)

private def poly255 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb100001000000000b10000001000000070110000000000007010010000000001701000010000000030011000000000017001001000000000b00100010000000170010000100000003000110000000000b000100100000000b0000101000000017000001100000000b00000011)

private theorem key806420753_slice1 : cauchyMapAt8 806420753 P5Blocks negD2c2Map = poly255 := (CompiledRows.P5Check 806420753).trans (by decide +kernel)

private def poly256 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x71100000000000003100100000000000b100010000000000b10000010000000070110000000000007010010000000000f0100000100000003001100000000000b001010000000000b001000100000000300011000000000070001000100000017000010010000000b00000011)

private theorem key806420753_slice2 : cauchyMapAt8 806420753 l5Blocks negL5Map = poly256 := (CompiledRows.l5Check 806420753).trans (by decide +kernel)

private theorem key806420753_slice3 : cauchyMapAt8 806420753 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420753).trans (by decide +kernel)

private def poly257 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x14110000000000000a1001000000000006100010000000000c100001000000000610000010000000181000000100000008020000000000000c0110000000000010010100000000000c01001000000000200100010000000030010000010000000600110000000000060010100000000005001000100000000c0010000100000006000110000000001000010100000000180001000100000018000011000000001800001001000000300000010100000018000000110000001200000002)

private theorem key806420753_sum : mergeRows8 32 [poly254, poly255, poly256, poly3] = poly257 := by decide +kernel

private theorem key806420753_sign : coefficientCheck8 poly257 = true := by decide +kernel

private theorem key806420753 : checkKey 806420753 = true :=
  checkSlices key806420753_slice0 key806420753_slice1 key806420753_slice2 key806420753_slice3 key806420753_sum key806420753_sign

private def poly258 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x12100000000000002001000000000000120010000000000010000100000000001800001000000000180000010000000030000000100000001200000001)

private theorem key806420754_slice0 : cauchyMapAt8 806420754 c4Blocks d2c3Map = poly258 := (CompiledRows.c4Check 806420754).trans (by decide +kernel)

private def poly259 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb001000000000000b00000010)

private theorem key806420754_slice1 : cauchyMapAt8 806420754 P5Blocks negD2c2Map = poly259 := (CompiledRows.P5Check 806420754).trans (by decide +kernel)

private def poly260 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70100000000000003000100000000000b000010000000000b00000010)

private theorem key806420754_slice2 : cauchyMapAt8 806420754 l5Blocks negL5Map = poly260 := (CompiledRows.l5Check 806420754).trans (by decide +kernel)

private theorem key806420754_slice3 : cauchyMapAt8 806420754 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420754).trans (by decide +kernel)

private def poly261 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1210000000000000180100000000000006001000000000000c000100000000000c00001000000000180000010000000018000000100000001200000001)

private theorem key806420754_sum : mergeRows8 32 [poly258, poly259, poly260, poly3] = poly261 := by decide +kernel

private theorem key806420754_sign : coefficientCheck8 poly261 = true := by decide +kernel

private theorem key806420754 : checkKey 806420754 = true :=
  checkSlices key806420754_slice0 key806420754_slice1 key806420754_slice2 key806420754_slice3 key806420754_sum key806420754_sign

private theorem batch99 : Checked [806420755, 806420768, 806420769, 806420770] := checkedRun (by decide +kernel)

private def poly262 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x22001000000000008200001000000000820000001000000041110000000000008110001000000000c1100000100000004101100000000001010100100000000101010000100000008100101000000000c100100010000000c1000020000000028100001010000001410000002000000020120000000000008011001000000000c011000010000000c01000101000000060100000200000002002100000000000800200100000000080020000100000008001101000000000c001100010000000c00100200000000280010010100000014001000020000000c0001010100000006000100020000000c0000020100000018000001020000000400000003) ++ wordPoly (nat_lit 1) (nat_lit 0x221000000))

private theorem key806420992_slice0 : cauchyMapAt8 806420992 c4Blocks d2c3Map = poly262 := (CompiledRows.c4Check 806420992).trans (by decide +kernel)

private def poly263 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x31100000100000003100100010000000f100001010000000710000002000000030110000100000003001100010000000f001001010000000700100002)

private theorem key806420992_slice1 : cauchyMapAt8 806420992 P5Blocks negD2c2Map = poly263 := (CompiledRows.P5Check 806420992).trans (by decide +kernel)

private def poly264 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x72000010000000007200000010000000f101001000000000f101000010000000f100001010000000710000002000000070020010000000007002000010000000f0010010100000007001000020000000700000102)

private theorem key806420992_slice2 : cauchyMapAt8 806420992 l5Blocks negL5Map = poly264 := (CompiledRows.l5Check 806420992).trans (by decide +kernel)

private theorem key806420992_slice3 : cauchyMapAt8 806420992 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420992).trans (by decide +kernel)

private def poly265 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x22100000000000002200100000000000411100000000000081100010000000008110000010000000410110000000000081001010000000008100100010000000c10000200000000081000010100000004100000020000000201200000000000080110010000000008011000010000000c0100010100000006010000020000000200210000000000080011010000000008001100010000000c00100200000000080010010100000004001000020000000c0001010100000006000100020000000c0000020100000010000001020000000400000003)

private theorem key806420992_sum : mergeRows8 32 [poly262, poly263, poly264, poly3] = poly265 := by decide +kernel

private theorem key806420992_sign : coefficientCheck8 poly265 = true := by decide +kernel

private theorem key806420992 : checkKey 806420992 = true :=
  checkSlices key806420992_slice0 key806420992_slice1 key806420992_slice2 key806420992_slice3 key806420992_sum key806420992_sign

private def poly266 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8200000000000000c1100000000000010101000000000000c1001000000000028100001000000000c1000001000000028100000010000000c011000000000000c0100010000000006010000100000000c0100000100000008002000000000000c0011000000000028001001000000000c0010001000000028001000010000000c0001010000000006000100100000000c000100010000000c000002000000001000000110000000300000010100000014000000110000000c00000002)

private theorem key806420993_slice0 : cauchyMapAt8 806420993 c4Blocks d2c3Map = poly266 := (CompiledRows.c4Check 806420993).trans (by decide +kernel)

private def poly267 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x71000010000000007100000010000000301100000000000050100001000000003001100000000000f0010010000000007001000100000000f0010000100000005000100100000000f000001100000000700000011)

private theorem key806420993_slice1 : cauchyMapAt8 806420993 P5Blocks negD2c2Map = poly267 := (CompiledRows.P5Check 806420993).trans (by decide +kernel)

private def poly268 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x7200000000000000f101000000000000f1000010000000007100000100000000f1000000100000007002000000000000f0010010000000007001000100000000f001000010000000f000001010000000700000011)

private theorem key806420993_slice2 : cauchyMapAt8 806420993 l5Blocks negL5Map = poly268 := (CompiledRows.l5Check 806420993).trans (by decide +kernel)

private theorem key806420993_slice3 : cauchyMapAt8 806420993 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420993).trans (by decide +kernel)

private def poly269 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc110000000000000c1001000000000010100001000000000410000010000000101000000100000008011000000000000c010001000000000c0100000100000008001100000000000800100100000000030010001000000008001000010000000c000101000000000c000100010000000c00000200000000200000010100000004000000110000000c00000002)

private theorem key806420993_sum : mergeRows8 32 [poly266, poly267, poly268, poly3] = poly269 := by decide +kernel

private theorem key806420993_sign : coefficientCheck8 poly269 = true := by decide +kernel

private theorem key806420993 : checkKey 806420993 = true :=
  checkSlices key806420993_slice0 key806420993_slice1 key806420993_slice2 key806420993_slice3 key806420993_sum key806420993_sign

private def poly270 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1410000000000000060100000000000014001000000000000600010000000000180000010000000014000000100000000c00000001)

private theorem key806420994_slice0 : cauchyMapAt8 806420994 c4Blocks d2c3Map = poly270 := (CompiledRows.c4Check 806420994).trans (by decide +kernel)

private theorem key806420994_slice1 : cauchyMapAt8 806420994 P5Blocks negD2c2Map = poly56 := (CompiledRows.P5Check 806420994).trans (by decide +kernel)

private def poly271 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000000000000070010000000000007000001000000000700000010)

private theorem key806420994_slice2 : cauchyMapAt8 806420994 l5Blocks negL5Map = poly271 := (CompiledRows.l5Check 806420994).trans (by decide +kernel)

private theorem key806420994_slice3 : cauchyMapAt8 806420994 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806420994).trans (by decide +kernel)

private def poly272 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xc10000000000000060100000000000004001000000000000600010000000000100000010000000004000000100000000c00000001)

private theorem key806420994_sum : mergeRows8 32 [poly270, poly56, poly271, poly3] = poly272 := by decide +kernel

private theorem key806420994_sign : coefficientCheck8 poly272 = true := by decide +kernel

private theorem key806420994 : checkKey 806420994 = true :=
  checkSlices key806420994_slice0 key806420994_slice1 key806420994_slice2 key806420994_slice3 key806420994_sum key806420994_sign

private theorem batch103 : Checked [806420995] := checkedRun (by decide +kernel)

private def poly273 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x4200000000000000211000000000000081010000000000002100100000000000410001000000000081000010000000010100000010000000201100000000000020100100000000004010000010000000400200000000000020011000000000004001010000000000800100100000000100010000100000002000110000000000400010001000000080000100100000008000001010000000800000002)

private theorem key806421008_slice0 : cauchyMapAt8 806421008 c4Blocks d2c3Map = poly273 := (CompiledRows.c4Check 806421008).trans (by decide +kernel)

private theorem key806421008_slice1 : cauchyMapAt8 806421008 P5Blocks negD2c2Map = poly60 := (CompiledRows.P5Check 806421008).trans (by decide +kernel)

private theorem key806421008_slice2 : cauchyMapAt8 806421008 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806421008).trans (by decide +kernel)

private theorem key806421008_slice3 : cauchyMapAt8 806421008 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806421008).trans (by decide +kernel)

private def poly274 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x4200000000000000211000000000000081010000000000002100100000000000410001000000000081000010000000008100000010000000201100000000000020100100000000004010000010000000400200000000000020011000000000004001010000000000800100100000000080010000100000002000110000000000400010001000000080000100100000008000001010000000800000002)

private theorem key806421008_sum : mergeRows8 32 [poly273, poly60, poly3, poly3] = poly274 := by decide +kernel

private theorem key806421008_sign : coefficientCheck8 poly274 = true := by decide +kernel

private theorem key806421008 : checkKey 806421008 = true :=
  checkSlices key806421008_slice0 key806421008_slice1 key806421008_slice2 key806421008_slice3 key806421008_sum key806421008_sign

private theorem batch105 : Checked [806421009, 806421010, 806421248, 806421249, 806421250] := checkedRun (by decide +kernel)

private def poly275 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x40210010000000006021000010000000c020001010000000602000002000000060110020000000014011001010000000a011000020000000c010002010000001801000102000000040100000300000006001002010000000800100102000000020010000300000006000002020000000400000103)

private theorem key806424576_slice0 : cauchyMapAt8 806424576 c4Blocks d2c3Map = poly275 := (CompiledRows.c4Check 806424576).trans (by decide +kernel)

private def poly276 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10210000100000007011001010000000301100002000000050010020100000007001001020000000100100003)

private theorem key806424576_slice1 : cauchyMapAt8 806424576 P5Blocks negD2c2Map = poly276 := (CompiledRows.P5Check 806424576).trans (by decide +kernel)

private def poly277 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70110010100000003011000020000000701000102)

private theorem key806424576_slice2 : cauchyMapAt8 806424576 l5Blocks negL5Map = poly277 := (CompiledRows.l5Check 806424576).trans (by decide +kernel)

private theorem key806424576_slice3 : cauchyMapAt8 806424576 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424576).trans (by decide +kernel)

private def poly278 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x40210010000000004021000010000000c0200010100000006020000020000000601100200000000040110010100000002011000020000000c010002010000001001000102000000040100000300000006000002020000000400000103)

private theorem key806424576_sum : mergeRows8 32 [poly275, poly276, poly277, poly3] = poly278 := by decide +kernel

private theorem key806424576_sign : coefficientCheck8 poly278 = true := by decide +kernel

private theorem key806424576 : checkKey 806424576 = true :=
  checkSlices key806424576_slice0 key806424576_slice1 key806424576_slice2 key806424576_slice3 key806424576_sum key806424576_sign

private def poly279 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x6021000000000000c0200010000000006020000100000000c020000010000001401100100000000060110001000000014011000010000000c010002000000001001000110000000300100010100000014010000110000000c010000020000000600100200000000080010011000000010001001010000000600100011000000060010000200000006000002100000000c0000020100000014000001110000000c000001020000000600000012)

private theorem key806424577_slice0 : cauchyMapAt8 806424577 c4Blocks d2c3Map = poly279 := (CompiledRows.c4Check 806424577).trans (by decide +kernel)

private def poly280 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x10210000000000005020000100000000701100100000000030110001000000007011000010000000f010001100000000701000011000000050010020000000003001001100000000f0010010100000003001000110000000500100002000000050000021000000007000001110000000100000012)

private theorem key806424577_slice1 : cauchyMapAt8 806424577 P5Blocks negD2c2Map = poly280 := (CompiledRows.P5Check 806424577).trans (by decide +kernel)

private def poly281 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x701100100000000030110001000000007011000010000000f010001010000000701000011000000070010011000000003001000110000000700000111)

private theorem key806424577_slice2 : cauchyMapAt8 806424577 l5Blocks negL5Map = poly281 := (CompiledRows.l5Check 806424577).trans (by decide +kernel)

private def poly282 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xb100011000000000b1000100100000004001001100000000200100011)

private theorem key806424577_slice3 : cauchyMapAt8 806424577 P6m6N6Blocks W0Map = poly282 := (CompiledRows.P6m6N6Check 806424577).trans (by decide +kernel)

private def poly283 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xb100011000000000b1000100100000004021000000000000c020001000000000c020000010000000401100100000000010110001000000004011000010000000c01000200000000200100010100000004010000110000000c010000020000000c0000020100000004000001110000000c000001020000000400000012)

private theorem key806424577_sum : mergeRows8 32 [poly279, poly280, poly281, poly282] = poly283 := by decide +kernel

private theorem key806424577_sign : coefficientCheck8 poly283 = true := by decide +kernel

private theorem key806424577 : checkKey 806424577 = true :=
  checkSlices key806424577_slice0 key806424577_slice1 key806424577_slice2 key806424577_slice3 key806424577_sum key806424577_sign

private def poly284 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x6020000000000000a01100000000000180100010000000014010000100000000c01000001000000080010010000000006001000100000000600100001000000060000020000000014000001100000000c0000010100000004000000200000000c00000011)

private theorem key806424578_slice0 : cauchyMapAt8 806424578 c4Blocks d2c3Map = poly284 := (CompiledRows.c4Check 806424578).trans (by decide +kernel)

private def poly285 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x301100000000000070100001000000007001001000000000300100010000000050010000100000007000001100000000300000011)

private theorem key806424578_slice1 : cauchyMapAt8 806424578 P5Blocks negD2c2Map = poly285 := (CompiledRows.P5Check 806424578).trans (by decide +kernel)

private def poly286 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30110000000000007010001000000000701000010000000030010001000000007000001100000000300000020)

private theorem key806424578_slice2 : cauchyMapAt8 806424578 l5Blocks negL5Map = poly286 := (CompiledRows.l5Check 806424578).trans (by decide +kernel)

private theorem key806424578_slice3 : cauchyMapAt8 806424578 P6m6N6Blocks W0Map = poly28 := (CompiledRows.P6m6N6Check 806424578).trans (by decide +kernel)

private def poly287 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xb1000100000000006020000000000000201100000000000100100010000000004010000100000000c01000001000000060000020000000004000001100000000c000001010000000800000011)

private theorem key806424578_sum : mergeRows8 32 [poly284, poly285, poly286, poly28] = poly287 := by decide +kernel

private theorem key806424578_sign : coefficientCheck8 poly287 = true := by decide +kernel

private theorem key806424578 : checkKey 806424578 = true :=
  checkSlices key806424578_slice0 key806424578_slice1 key806424578_slice2 key806424578_slice3 key806424578_sum key806424578_sign

private theorem batch109 : Checked [806424579] := checkedRun (by decide +kernel)

private def poly288 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x40210000000000004020010000000000c0200000100000004011010000000000c01100100000000140110000100000004010011000000000e0100100100000018010001010000001801000002000000040010110000000006001010010000000c001001010000000800100002000000080000110100000008000010020000000c000001020000000400000003)

private theorem key806424592_slice0 : cauchyMapAt8 806424592 c4Blocks d2c3Map = poly288 := (CompiledRows.c4Check 806424592).trans (by decide +kernel)

private def poly289 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70110000100000003010010010000000b001001010000000700100002)

private theorem key806424592_slice1 : cauchyMapAt8 806424592 P5Blocks negD2c2Map = poly289 := (CompiledRows.P5Check 806424592).trans (by decide +kernel)

private def poly290 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30110100000000007011000010000000301001001000000070100000200000003001010010000000300001002)

private theorem key806424592_slice2 : cauchyMapAt8 806424592 l5Blocks negL5Map = poly290 := (CompiledRows.l5Check 806424592).trans (by decide +kernel)

private theorem key806424592_slice3 : cauchyMapAt8 806424592 P6m6N6Blocks W0Map = poly181 := (CompiledRows.P6m6N6Check 806424592).trans (by decide +kernel)

private def poly291 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xb10001001000000040210000000000004020010000000000c020000010000000c011001000000000401100001000000040100110000000006010010010000001801000101000000100100000200000004001011000000000200101001000000080000110100000004000010020000000c000001020000000400000003)

private theorem key806424592_sum : mergeRows8 32 [poly288, poly289, poly290, poly181] = poly291 := by decide +kernel

private theorem key806424592_sign : coefficientCheck8 poly291 = true := by decide +kernel

private theorem key806424592 : checkKey 806424592 = true :=
  checkSlices key806424592_slice0 key806424592_slice1 key806424592_slice2 key806424592_slice3 key806424592_sum key806424592_sign

private def poly292 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc0200000000000014011000000000000e0100100000000018010001000000001001000010000000300100000100000006001010000000000c00100100000000080010001000000010001000010000000800001100000000040000101000000010000010010000000c00000110000000180000010100000014000000110000000c00000002)

private theorem key806424593_slice0 : cauchyMapAt8 806424593 c4Blocks d2c3Map = poly292 := (CompiledRows.c4Check 806424593).trans (by decide +kernel)

private def poly293 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x70110000000000003010010000000000f010000100000000b0010010000000003001000100000000f0010000100000003000010100000000b000001100000000700000011)

private theorem key806424593_slice1 : cauchyMapAt8 806424593 P5Blocks negD2c2Map = poly293 := (CompiledRows.P5Check 806424593).trans (by decide +kernel)

private def poly294 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x70110000000000003010010000000000f010000010000000300101000000000070010001000000007000010010000000700000011)

private theorem key806424593_slice2 : cauchyMapAt8 806424593 l5Blocks negL5Map = poly294 := (CompiledRows.l5Check 806424593).trans (by decide +kernel)

private def poly295 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x17100010000000000400100010)

private theorem key806424593_slice3 : cauchyMapAt8 806424593 P6m6N6Blocks W0Map = poly295 := (CompiledRows.P6m6N6Check 806424593).trans (by decide +kernel)

private def poly296 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x17100010000000000c020000000000000401100000000000060100100000000018010001000000002001000001000000020010100000000008000011000000000800001001000000180000010100000004000000110000000c00000002)

private theorem key806424593_sum : mergeRows8 32 [poly292, poly293, poly294, poly295] = poly296 := by decide +kernel

private theorem key806424593_sign : coefficientCheck8 poly296 = true := by decide +kernel

private theorem key806424593 : checkKey 806424593 = true :=
  checkSlices key806424593_slice0 key806424593_slice1 key806424593_slice2 key806424593_slice3 key806424593_sum key806424593_sign

private def poly297 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x1801000000000000080010000000000008000010000000000c0000010000000014000000100000000c00000001)

private theorem key806424594_slice0 : cauchyMapAt8 806424594 c4Blocks d2c3Map = poly297 := (CompiledRows.c4Check 806424594).trans (by decide +kernel)

private theorem key806424594_slice1 : cauchyMapAt8 806424594 P5Blocks negD2c2Map = poly56 := (CompiledRows.P5Check 806424594).trans (by decide +kernel)

private def poly298 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70100000000000003000010000000000700000010)

private theorem key806424594_slice2 : cauchyMapAt8 806424594 l5Blocks negL5Map = poly298 := (CompiledRows.l5Check 806424594).trans (by decide +kernel)

private theorem key806424594_slice3 : cauchyMapAt8 806424594 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424594).trans (by decide +kernel)

private def poly299 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x100100000000000004000010000000000c0000010000000004000000100000000c00000001)

private theorem key806424594_sum : mergeRows8 32 [poly297, poly56, poly298, poly3] = poly299 := by decide +kernel

private theorem key806424594_sign : coefficientCheck8 poly299 = true := by decide +kernel

private theorem key806424594 : checkKey 806424594 = true :=
  checkSlices key806424594_slice0 key806424594_slice1 key806424594_slice2 key806424594_slice3 key806424594_sum key806424594_sign

private theorem batch113 : Checked [806424595, 806424608, 806424609, 806424610] := checkedRun (by decide +kernel)

private def poly300 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x41110000000000008110001000000000c1100000100000008101001000000000810100001000000061000020000000014100001010000000a1000000200000004012000000000001001100100000000180110000100000018010001010000000c01000002000000080020010000000008002000010000000c00100200000000280010010100000014001000020000000c0000020100000018000001020000000400000003)

private theorem key806424832_slice0 : cauchyMapAt8 806424832 c4Blocks d2c3Map = poly300 := (CompiledRows.c4Check 806424832).trans (by decide +kernel)

private def poly301 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x3110000010000000710000101000000031000000200000007011000010000000f001001010000000700100002)

private theorem key806424832_slice1 : cauchyMapAt8 806424832 P5Blocks negD2c2Map = poly301 := (CompiledRows.P5Check 806424832).trans (by decide +kernel)

private def poly302 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x710100100000000071010000100000007100001010000000310000002000000070020010000000007002000010000000f0010010100000007001000020000000700000102)

private theorem key806424832_slice2 : cauchyMapAt8 806424832 l5Blocks negL5Map = poly302 := (CompiledRows.l5Check 806424832).trans (by decide +kernel)

private theorem key806424832_slice3 : cauchyMapAt8 806424832 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424832).trans (by decide +kernel)

private def poly303 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x4111000000000000811000100000000081100000100000006100002000000000410000101000000021000000200000004012000000000001001100100000000100110000100000018010001010000000c010000020000000c00100200000000080010010100000004001000020000000c0000020100000010000001020000000400000003)

private theorem key806424832_sum : mergeRows8 32 [poly300, poly301, poly302, poly3] = poly303 := by decide +kernel

private theorem key806424832_sign : coefficientCheck8 poly303 = true := by decide +kernel

private theorem key806424832 : checkKey 806424832 = true :=
  checkSlices key806424832_slice0 key806424832_slice1 key806424832_slice2 key806424832_slice3 key806424832_sum key806424832_sign

private def poly304 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc110000000000000810100000000000141000010000000006100000100000001410000001000000180110000000000018010001000000000c010000100000001801000001000000080020000000000028001001000000000c0010001000000028001000010000000c000002000000001000000110000000300000010100000014000000110000000c00000002)

private theorem key806424833_slice0 : cauchyMapAt8 806424833 c4Blocks d2c3Map = poly304 := (CompiledRows.c4Check 806424833).trans (by decide +kernel)

private def poly305 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x310000100000000031000000100000007011000000000000b010000100000000f0010010000000007001000100000000f001000010000000f000001100000000700000011)

private theorem key806424833_slice1 : cauchyMapAt8 806424833 P5Blocks negD2c2Map = poly305 := (CompiledRows.P5Check 806424833).trans (by decide +kernel)

private def poly306 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x71010000000000007100001000000000310000010000000071000000100000007002000000000000f0010010000000007001000100000000f001000010000000f000001010000000700000011)

private theorem key806424833_slice2 : cauchyMapAt8 806424833 l5Blocks negL5Map = poly306 := (CompiledRows.l5Check 806424833).trans (by decide +kernel)

private theorem key806424833_slice3 : cauchyMapAt8 806424833 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424833).trans (by decide +kernel)

private def poly307 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xc110000000000000810000100000000021000001000000008100000010000001001100000000000180100010000000018010000010000000800100100000000030010001000000008001000010000000c00000200000000200000010100000004000000110000000c00000002)

private theorem key806424833_sum : mergeRows8 32 [poly304, poly305, poly306, poly3] = poly307 := by decide +kernel

private theorem key806424833_sign : coefficientCheck8 poly307 = true := by decide +kernel

private theorem key806424833 : checkKey 806424833 = true :=
  checkSlices key806424833_slice0 key806424833_slice1 key806424833_slice2 key806424833_slice3 key806424833_sum key806424833_sign

private def poly308 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xa100000000000000c010000000000001400100000000000180000010000000014000000100000000c00000001)

private theorem key806424834_slice0 : cauchyMapAt8 806424834 c4Blocks d2c3Map = poly308 := (CompiledRows.c4Check 806424834).trans (by decide +kernel)

private theorem key806424834_slice1 : cauchyMapAt8 806424834 P5Blocks negD2c2Map = poly56 := (CompiledRows.P5Check 806424834).trans (by decide +kernel)

private def poly309 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000000000000070010000000000007000001000000000700000010)

private theorem key806424834_slice2 : cauchyMapAt8 806424834 l5Blocks negL5Map = poly309 := (CompiledRows.l5Check 806424834).trans (by decide +kernel)

private theorem key806424834_slice3 : cauchyMapAt8 806424834 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424834).trans (by decide +kernel)

private def poly310 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x6100000000000000c010000000000000400100000000000100000010000000004000000100000000c00000001)

private theorem key806424834_sum : mergeRows8 32 [poly308, poly56, poly309, poly3] = poly310 := by decide +kernel

private theorem key806424834_sign : coefficientCheck8 poly310 = true := by decide +kernel

private theorem key806424834 : checkKey 806424834 = true :=
  checkSlices key806424834_slice0 key806424834_slice1 key806424834_slice2 key806424834_slice3 key806424834_sum key806424834_sign

private theorem batch117 : Checked [806424835] := checkedRun (by decide +kernel)

private def poly311 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x4110000000000000610100000000000021000100000000008100001000000000e100000010000000a01100000000000040100100000000010010000010000000600200000000000040010100000000010001001000000001c00100001000000080000100100000010000001010000001000000002)

private theorem key806424848_slice0 : cauchyMapAt8 806424848 c4Blocks d2c3Map = poly311 := (CompiledRows.c4Check 806424848).trans (by decide +kernel)

private def poly312 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3100000010000000b00100001)

private theorem key806424848_slice1 : cauchyMapAt8 806424848 P5Blocks negD2c2Map = poly312 := (CompiledRows.P5Check 806424848).trans (by decide +kernel)

private def poly313 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3101000000000000310000001000000030020000000000007001000010000000300000002)

private theorem key806424848_slice2 : cauchyMapAt8 806424848 l5Blocks negL5Map = poly313 := (CompiledRows.l5Check 806424848).trans (by decide +kernel)

private theorem key806424848_slice3 : cauchyMapAt8 806424848 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424848).trans (by decide +kernel)

private def poly314 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x41100000000000002101000000000000210001000000000081000010000000006100000010000000a01100000000000040100100000000010010000010000000200200000000000040010100000000010001001000000000800100001000000080000100100000010000001010000000c00000002)

private theorem key806424848_sum : mergeRows8 32 [poly311, poly312, poly313, poly3] = poly314 := by decide +kernel

private theorem key806424848_sign : coefficientCheck8 poly314 = true := by decide +kernel

private theorem key806424848 : checkKey 806424848 = true :=
  checkSlices key806424848_slice0 key806424848_slice1 key806424848_slice2 key806424848_slice3 key806424848_sum key806424848_sign

private def poly315 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xe1000000000000010010000000000001c00100000000000080000100000000010000001000000000c000000100000002000000001)

private theorem key806424849_slice0 : cauchyMapAt8 806424849 c4Blocks d2c3Map = poly315 := (CompiledRows.c4Check 806424849).trans (by decide +kernel)

private theorem key806424849_slice1 : cauchyMapAt8 806424849 P5Blocks negD2c2Map = poly259 := (CompiledRows.P5Check 806424849).trans (by decide +kernel)

private def poly316 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31000000000000007001000000000000700000001)

private theorem key806424849_slice2 : cauchyMapAt8 806424849 l5Blocks negL5Map = poly316 := (CompiledRows.l5Check 806424849).trans (by decide +kernel)

private theorem key806424849_slice3 : cauchyMapAt8 806424849 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806424849).trans (by decide +kernel)

private def poly317 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xa1000000000000010010000000000000800100000000000080000100000000010000001000000001800000001)

private theorem key806424849_sum : mergeRows8 32 [poly315, poly259, poly316, poly3] = poly317 := by decide +kernel

private theorem key806424849_sign : coefficientCheck8 poly317 = true := by decide +kernel

private theorem key806424849 : checkKey 806424849 = true :=
  checkSlices key806424849_slice0 key806424849_slice1 key806424849_slice2 key806424849_slice3 key806424849_sum key806424849_sign

private theorem batch120 : Checked [806424850, 806424864, 806424865, 806425088, 806425089] := checkedRun (by decide +kernel)

private theorem batch121 : Checked [806425090, 806425104, 806425105, 806486016] := checkedRun (by decide +kernel)

private def poly318 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x20300000000000006020100000000000c02000100000000080200001000000018020000010000000c0101010000000008010100100000001801010001000000120100011000000024010001010000001e01000011000000120100000200000006000101100000000c000101010000000a00010011000000060001000200000018000001110000000800000012)

private theorem key806486017_slice0 : cauchyMapAt8 806486017 c4Blocks d2c3Map = poly318 := (CompiledRows.c4Check 806486017).trans (by decide +kernel)

private def poly319 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x702000010000000070101001000000011010001100000000b0100001100000005000101100000000300010011)

private theorem key806486017_slice1 : cauchyMapAt8 806486017 P5Blocks negD2c2Map = poly319 := (CompiledRows.P5Check 806486017).trans (by decide +kernel)

private def poly320 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70200000100000007010100010000000b010000110000000300010011)

private theorem key806486017_slice2 : cauchyMapAt8 806486017 l5Blocks negL5Map = poly320 := (CompiledRows.l5Check 806486017).trans (by decide +kernel)

private theorem key806486017_slice3 : cauchyMapAt8 806486017 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806486017).trans (by decide +kernel)

private def poly321 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x20300000000000006020100000000000c0200010000000010020000010000000c0101010000000010010100010000002401000101000000060100001100000012010000020000000c000101010000000200010011000000060001000200000018000001110000000800000012)

private theorem key806486017_sum : mergeRows8 32 [poly318, poly319, poly320, poly3] = poly321 := by decide +kernel

private theorem key806486017_sign : coefficientCheck8 poly321 = true := by decide +kernel

private theorem key806486017 : checkKey 806486017 = true :=
  checkSlices key806486017_slice0 key806486017_slice1 key806486017_slice2 key806486017_slice3 key806486017_sum key806486017_sign

private def poly322 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc020000000000000c0101000000000012010001000000001e01000010000000120100000100000006000101000000000a000100100000000600010001000000180000011000000008000000200000001000000011)

private theorem key806486018_slice0 : cauchyMapAt8 806486018 c4Blocks d2c3Map = poly322 := (CompiledRows.c4Check 806486018).trans (by decide +kernel)

private def poly323 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb010000100000000300010010)

private theorem key806486018_slice1 : cauchyMapAt8 806486018 P5Blocks negD2c2Map = poly323 := (CompiledRows.P5Check 806486018).trans (by decide +kernel)

private def poly324 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x30200000000000003010100000000000b0100001000000003000100100000000700000020)

private theorem key806486018_slice2 : cauchyMapAt8 806486018 l5Blocks negL5Map = poly324 := (CompiledRows.l5Check 806486018).trans (by decide +kernel)

private theorem key806486018_slice3 : cauchyMapAt8 806486018 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806486018).trans (by decide +kernel)

private def poly325 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x802000000000000080101000000000012010001000000000601000010000000120100000100000006000101000000000200010010000000060001000100000018000001100000001000000011)

private theorem key806486018_sum : mergeRows8 32 [poly322, poly323, poly324, poly3] = poly325 := by decide +kernel

private theorem key806486018_sign : coefficientCheck8 poly325 = true := by decide +kernel

private theorem key806486018 : checkKey 806486018 = true :=
  checkSlices key806486018_slice0 key806486018_slice1 key806486018_slice2 key806486018_slice3 key806486018_sum key806486018_sign

private theorem batch124 : Checked [806486019, 806486032] := checkedRun (by decide +kernel)

private def poly326 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc020000000000000c01010000000000120100100000000012010000100000002401000001000000060001100000000006000100100000000c00010001000000080000101000000010000010010000001800000011)

private theorem key806486033_slice0 : cauchyMapAt8 806486033 c4Blocks d2c3Map = poly326 := (CompiledRows.c4Check 806486033).trans (by decide +kernel)

private def poly327 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5010010000000001101000010000000010001100000000005000100100000000700001010)

private theorem key806486033_slice1 : cauchyMapAt8 806486033 P5Blocks negD2c2Map = poly327 := (CompiledRows.P5Check 806486033).trans (by decide +kernel)

private theorem key806486033_slice2 : cauchyMapAt8 806486033 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 806486033).trans (by decide +kernel)

private theorem key806486033_slice3 : cauchyMapAt8 806486033 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806486033).trans (by decide +kernel)

private def poly328 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xc020000000000000c010100000000000c01001000000000240100000100000004000110000000000c0001000100000010000010010000001800000011)

private theorem key806486033_sum : mergeRows8 32 [poly326, poly327, poly3, poly3] = poly328 := by decide +kernel

private theorem key806486033_sign : coefficientCheck8 poly328 = true := by decide +kernel

private theorem key806486033 : checkKey 806486033 = true :=
  checkSlices key806486033_slice0 key806486033_slice1 key806486033_slice2 key806486033_slice3 key806486033_sum key806486033_sign

private theorem batch126 : Checked [806486034] := checkedRun (by decide +kernel)

private def poly329 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x21200000000000004110100000000000c11000100000000141100000100000006100101000000000a1001000100000012100001010000000c100000020000000202100000000000060200000100000004011100000000000c0110010000000014011000010000000c010100010000001801000101000000180100000200000006001101000000000a0011000100000012001001010000000c001000020000000c000101010000000c0001000200000012000001020000000600000003)

private theorem key806486272_slice0 : cauchyMapAt8 806486272 c4Blocks d2c3Map = poly329 := (CompiledRows.c4Check 806486272).trans (by decide +kernel)

private def poly330 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x711000001000000031001000100000011100001010000000b100000020000000701100001000000030011000100000011001001010000000b00100002)

private theorem key806486272_slice1 : cauchyMapAt8 806486272 P5Blocks negD2c2Map = poly330 := (CompiledRows.P5Check 806486272).trans (by decide +kernel)

private def poly331 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x71100000100000003100100010000000701100001000000070100000200000003001100010000000300010002)

private theorem key806486272_slice2 : cauchyMapAt8 806486272 l5Blocks negL5Map = poly331 := (CompiledRows.l5Check 806486272).trans (by decide +kernel)

private theorem key806486272_slice3 : cauchyMapAt8 806486272 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806486272).trans (by decide +kernel)

private def poly332 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x21200000000000004110100000000000c110001000000000411000001000000061001010000000002100100010000000202100000000000060200000100000004011100000000000c0110010000000004011000010000000c0101000100000018010001010000001001000002000000060011010000000002001100010000000c00010101000000080001000200000012000001020000000600000003)

private theorem key806486272_sum : mergeRows8 32 [poly329, poly330, poly331, poly3] = poly332 := by decide +kernel

private theorem key806486272_sign : coefficientCheck8 poly332 = true := by decide +kernel

private theorem key806486272 : checkKey 806486272 = true :=
  checkSlices key806486272_slice0 key806486272_slice1 key806486272_slice2 key806486272_slice3 key806486272_sum key806486272_sign

private def poly333 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x14110000000000000a1001000000000012100001000000000c100000100000001810000001000000060200000000000014011000000000000c010100000000001801000100000000100100001000000030010000010000000a0011000000000012001001000000000c0010001000000018001000010000000c0001010000000008000100100000001800010001000000120000011000000024000001010000001e000000110000001200000002)

private theorem key806486273_slice0 : cauchyMapAt8 806486273 c4Blocks d2c3Map = poly333 := (CompiledRows.c4Check 806486273).trans (by decide +kernel)

private def poly334 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x5100001000000000b1000000100000007011000000000000f010000100000000300110000000000110010010000000005001000100000001700100001000000070001001000000011000001100000000b00000011)

private theorem key806486273_slice1 : cauchyMapAt8 806486273 P5Blocks negD2c2Map = poly334 := (CompiledRows.P5Check 806486273).trans (by decide +kernel)

private def poly335 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x71100000000000003100100000000000b1000001000000007011000000000000f0100000100000003001100000000000b0010001000000007000100010000000b00000011)

private theorem key806486273_slice2 : cauchyMapAt8 806486273 l5Blocks negL5Map = poly335 := (CompiledRows.l5Check 806486273).trans (by decide +kernel)

private theorem key806486273_slice3 : cauchyMapAt8 806486273 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806486273).trans (by decide +kernel)

private def poly336 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0xc1100000000000006100100000000000c100001000000000c10000001000000060200000000000004011000000000000c0101000000000018010001000000002001000001000000020011000000000005001000100000000c000101000000001000010001000000240000010100000006000000110000001200000002)

private theorem key806486273_sum : mergeRows8 32 [poly333, poly334, poly335, poly3] = poly336 := by decide +kernel

private theorem key806486273_sign : coefficientCheck8 poly336 = true := by decide +kernel

private theorem key806486273 : checkKey 806486273 = true :=
  checkSlices key806486273_slice0 key806486273_slice1 key806486273_slice2 key806486273_slice3 key806486273_sum key806486273_sign

private theorem batch129 : Checked [806486274, 806486275, 806486288, 806486289, 806486290] := checkedRun (by decide +kernel)

private def poly337 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x4200000000000000411000000000000081010000000000004100100000000000c10000100000000141000000100000004011000000000000601000001000000040020000000000004001100000000000c00100100000000140010000100000006000100010000000c000001010000000c00000002)

private theorem key806486528_slice0 : cauchyMapAt8 806486528 c4Blocks d2c3Map = poly337 := (CompiledRows.c4Check 806486528).trans (by decide +kernel)

private theorem key806486528_slice1 : cauchyMapAt8 806486528 P5Blocks negD2c2Map = poly60 := (CompiledRows.P5Check 806486528).trans (by decide +kernel)

private theorem key806486528_slice2 : cauchyMapAt8 806486528 l5Blocks negL5Map = poly61 := (CompiledRows.l5Check 806486528).trans (by decide +kernel)

private theorem key806486528_slice3 : cauchyMapAt8 806486528 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806486528).trans (by decide +kernel)

private def poly338 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x41100000000000004100100000000000c1000010000000004100000010000000401100000000000060100000100000004001100000000000c00100100000000040010000100000006000100010000000c000001010000000800000002)

private theorem key806486528_sum : mergeRows8 32 [poly337, poly60, poly61, poly3] = poly338 := by decide +kernel

private theorem key806486528_sign : coefficientCheck8 poly338 = true := by decide +kernel

private theorem key806486528 : checkKey 806486528 = true :=
  checkSlices key806486528_slice0 key806486528_slice1 key806486528_slice2 key806486528_slice3 key806486528_sum key806486528_sign

private theorem batch131 : Checked [806486529, 806486530, 806486544, 806486545, 806486784] := checkedRun (by decide +kernel)

private theorem batch132 : Checked [806486785, 806490112] := checkedRun (by decide +kernel)

private def poly339 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x6020000000000000a011000000000000c010001000000000801000010000000180100000100000006001001000000000400100010000000080010000100000006000001100000000c000001010000000a000000110000000600000002)

private theorem key806490113_slice0 : cauchyMapAt8 806490113 c4Blocks d2c3Map = poly339 := (CompiledRows.c4Check 806490113).trans (by decide +kernel)

private def poly340 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x301100000000000070100001000000005001001000000000100100010000000070010000100000005000001100000000300000011)

private theorem key806490113_slice1 : cauchyMapAt8 806490113 P5Blocks negD2c2Map = poly340 := (CompiledRows.P5Check 806490113).trans (by decide +kernel)

private def poly341 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100000000000070100000100000003001000100000000300000011)

private theorem key806490113_slice2 : cauchyMapAt8 806490113 l5Blocks negL5Map = poly341 := (CompiledRows.l5Check 806490113).trans (by decide +kernel)

private theorem key806490113_slice3 : cauchyMapAt8 806490113 P6m6N6Blocks W0Map = poly28 := (CompiledRows.P6m6N6Check 806490113).trans (by decide +kernel)

private def poly342 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xb10001000000000060200000000000002011000000000000c0100010000000010010000010000000c0000010100000002000000110000000600000002)

private theorem key806490113_sum : mergeRows8 32 [poly339, poly340, poly341, poly28] = poly342 := by decide +kernel

private theorem key806490113_sign : coefficientCheck8 poly342 = true := by decide +kernel

private theorem key806490113 : checkKey 806490113 = true :=
  checkSlices key806490113_slice0 key806490113_slice1 key806490113_slice2 key806490113_slice3 key806490113_sum key806490113_sign

private theorem batch134 : Checked [806490114, 806490115, 806490128, 806490129, 806490130] := checkedRun (by decide +kernel)

private def poly343 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x411000000000000041010000000000006100001000000000a1000000100000008011000000000000c0100000100000004002000000000000c0010010000000014001000010000000c000001010000000c00000002)

private theorem key806490368_slice0 : cauchyMapAt8 806490368 c4Blocks d2c3Map = poly343 := (CompiledRows.c4Check 806490368).trans (by decide +kernel)

private def poly344 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3100000010000000700100001)

private theorem key806490368_slice1 : cauchyMapAt8 806490368 P5Blocks negD2c2Map = poly344 := (CompiledRows.P5Check 806490368).trans (by decide +kernel)

private theorem key806490368_slice2 : cauchyMapAt8 806490368 l5Blocks negL5Map = poly313 := (CompiledRows.l5Check 806490368).trans (by decide +kernel)

private theorem key806490368_slice3 : cauchyMapAt8 806490368 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806490368).trans (by decide +kernel)

private def poly345 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x4110000000000000610000100000000021000000100000008011000000000000c010000010000000c0010010000000004001000010000000c000001010000000800000002)

private theorem key806490368_sum : mergeRows8 32 [poly343, poly344, poly313, poly3] = poly345 := by decide +kernel

private theorem key806490368_sign : coefficientCheck8 poly345 = true := by decide +kernel

private theorem key806490368 : checkKey 806490368 = true :=
  checkSlices key806490368_slice0 key806490368_slice1 key806490368_slice2 key806490368_slice3 key806490368_sum key806490368_sign

private def poly346 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xa100000000000000c0100000000000014001000000000000c0000010000000008000000100000001800000001)

private theorem key806490369_slice0 : cauchyMapAt8 806490369 c4Blocks d2c3Map = poly346 := (CompiledRows.c4Check 806490369).trans (by decide +kernel)

private theorem key806490369_slice1 : cauchyMapAt8 806490369 P5Blocks negD2c2Map = poly56 := (CompiledRows.P5Check 806490369).trans (by decide +kernel)

private theorem key806490369_slice2 : cauchyMapAt8 806490369 l5Blocks negL5Map = poly316 := (CompiledRows.l5Check 806490369).trans (by decide +kernel)

private theorem key806490369_slice3 : cauchyMapAt8 806490369 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 806490369).trans (by decide +kernel)

private def poly347 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x6100000000000000c0100000000000004001000000000000c000001000000001000000001)

private theorem key806490369_sum : mergeRows8 32 [poly346, poly56, poly316, poly3] = poly347 := by decide +kernel

private theorem key806490369_sign : coefficientCheck8 poly347 = true := by decide +kernel

private theorem key806490369 : checkKey 806490369 = true :=
  checkSlices key806490369_slice0 key806490369_slice1 key806490369_slice2 key806490369_slice3 key806490369_sum key806490369_sign

private theorem batch137 : Checked [806490370, 806490384, 806490385, 806490624, 806490625] := checkedRun (by decide +kernel)

private theorem batch138 : Checked [806551552, 806551553, 806551554, 806551808, 806551809] := checkedRun (by decide +kernel)

private theorem batch139 : Checked [806551810, 806552064, 806552065, 806555648] := checkedRun (by decide +kernel)

private theorem certified : Checked shard60 :=
  (both
 (both
 (both
 (both
 (both
 (both
 (both
 batch0
 (single key805441536))
 (both
 (single key805441537)
 (single key805441538)))
 (both
 (both
 batch4
 (single key805441552))
 (both
 (single key805441553)
 batch7)))
 (both
 (both
 (both
 (single key805441792)
 (single key805441793))
 (both
 (single key805441794)
 batch11))
 (both
 (both
 (single key805441808)
 batch13)
 (both
 (single key805442048)
 (both
 (single key805442049)
 batch16)))))
 (both
 (both
 (both
 (both
 batch17
 (single key805502977))
 (both
 batch19
 (single key805503232)))
 (both
 (both
 (single key805503233)
 (single key805503234))
 (both
 batch23
 (both
 (single key805503488)
 batch25))))
 (both
 (both
 (both
 batch26
 batch27)
 (both
 batch28
 batch29))
 (both
 (both
 (single key806354945)
 (single key806354946))
 (both
 batch32
 (both
 (single key806354960)
 (single key806354961)))))))
 (both
 (both
 (both
 (both
 (both
 (single key806354962)
 (single key806354963))
 (both
 (single key806354976)
 (single key806354977)))
 (both
 (both
 (single key806354978)
 batch40)
 (both
 (single key806354993)
 batch42)))
 (both
 (both
 (both
 (single key806355200)
 (single key806355201))
 (both
 (single key806355202)
 batch46))
 (both
 (both
 (single key806355216)
 (single key806355217))
 (both
 (single key806355218)
 (both
 batch50
 (single key806355232))))))
 (both
 (both
 (both
 (both
 (single key806355233)
 batch53)
 (both
 (single key806355456)
 (single key806355457)))
 (both
 (both
 (single key806355458)
 batch57)
 (both
 (single key806355472)
 (both
 (single key806355473)
 batch60))))
 (both
 (both
 (both
 (single key806359040)
 (single key806359041))
 (both
 (single key806359042)
 batch64))
 (both
 (both
 (single key806359056)
 (single key806359057))
 (both
 (single key806359058)
 (both
 batch68
 (single key806359072))))))))
 (both
 (both
 (both
 (both
 (both
 (both
 (single key806359073)
 batch71)
 (both
 (single key806359296)
 (single key806359297)))
 (both
 (both
 (single key806359298)
 batch75)
 (both
 (single key806359312)
 (single key806359313))))
 (both
 (both
 (both
 batch78
 (single key806359552))
 (both
 (single key806359553)
 batch81))
 (both
 (both
 (single key806420480)
 (single key806420481))
 (both
 (single key806420482)
 (both
 batch85
 (single key806420496))))))
 (both
 (both
 (both
 (both
 (single key806420497)
 (single key806420498))
 (both
 batch89
 (single key806420513)))
 (both
 (both
 batch91
 (single key806420736))
 (both
 (single key806420737)
 (both
 (single key806420738)
 batch95))))
 (both
 (both
 (both
 (single key806420752)
 (single key806420753))
 (both
 (single key806420754)
 batch99))
 (both
 (both
 (single key806420992)
 (single key806420993))
 (both
 (single key806420994)
 (both
 batch103
 (single key806421008)))))))
 (both
 (both
 (both
 (both
 (both
 batch105
 (single key806424576))
 (both
 (single key806424577)
 (single key806424578)))
 (both
 (both
 batch109
 (single key806424592))
 (both
 (single key806424593)
 (single key806424594))))
 (both
 (both
 (both
 batch113
 (single key806424832))
 (both
 (single key806424833)
 (single key806424834)))
 (both
 (both
 batch117
 (single key806424848))
 (both
 (single key806424849)
 (both
 batch120
 batch121)))))
 (both
 (both
 (both
 (both
 (single key806486017)
 (single key806486018))
 (both
 batch124
 (single key806486033)))
 (both
 (both
 batch126
 (single key806486272))
 (both
 (single key806486273)
 (both
 batch129
 (single key806486528)))))
 (both
 (both
 (both
 batch131
 batch132)
 (both
 (single key806490113)
 batch134))
 (both
 (both
 (single key806490368)
 (single key806490369))
 (both
 batch137
 (both
 batch138
 batch139))))))))

theorem shard60_all : (shard60.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := certified.valid

theorem shard60_coeff : ∀ k ∈ shard60, coefficientCheck8 (cauchySumMapAt8 k bandPairs) = true :=
  List.all_eq_true.mp shard60_all

#print axioms shard60_all

#print axioms shard60_coeff

end Conjectures.EnzymeCRNT.VassenaBandShard60
