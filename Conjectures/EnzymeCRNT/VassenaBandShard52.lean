import Conjectures.EnzymeCRNT.VassenaBandFastData

set_option autoImplicit false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option Elab.async false

namespace Conjectures.EnzymeCRNT.VassenaBandShard52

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

private theorem batch0 : Checked [538055170, 538055184, 538055185, 538055424, 538055425] := checkedRun (by decide +kernel)

private def poly0 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xa0210000000000012020000010000000801200000000000180110010000000034011000010000002401000101000000240100000200000006002001000000000a002000010000001e00100101000000180010000200000012000001020000000600000003)

private theorem key538058752_slice0 : cauchyMapAt8 538058752 c4Blocks d2c3Map = poly0 := (CompiledRows.c4Check 538058752).trans (by decide +kernel)

private def poly1 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf01100001000000030020000100000011001001010000000b00100002)

private theorem key538058752_slice1 : cauchyMapAt8 538058752 P5Blocks negD2c2Map = poly1 := (CompiledRows.P5Check 538058752).trans (by decide +kernel)

private def poly2 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3012000000000000f011000010000000b0100000200000003002000010000000300100002)

private theorem key538058752_slice2 : cauchyMapAt8 538058752 l5Blocks negL5Map = poly2 := (CompiledRows.l5Check 538058752).trans (by decide +kernel)

private def poly3 : Poly8 := wordPoly (nat_lit 0) (nat_lit 0x0)

private theorem key538058752_slice3 : cauchyMapAt8 538058752 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538058752).trans (by decide +kernel)

private def poly4 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xa02100000000000120200000100000004012000000000001801100100000000140110000100000024010001010000001801000002000000060020010000000002002000010000000c00100101000000080010000200000012000001020000000600000003)

private theorem key538058752_sum : mergeRows8 32 [poly0, poly1, poly2, poly3] = poly4 := by decide +kernel

private theorem key538058752_sign : coefficientCheck8 poly4 = true := by decide +kernel

private theorem key538058752 : checkKey 538058752 = true :=
  checkSlices key538058752_slice0 key538058752_slice1 key538058752_slice2 key538058752_slice3 key538058752_sum key538058752_sign

private def poly5 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x120200000000000034011000000000002401000100000000180100001000000048010000010000000a002000000000001e0010010000000014001000100000003000100001000000120000011000000024000001010000001e000000110000001200000002)

private theorem key538058753_slice0 : cauchyMapAt8 538058753 c4Blocks d2c3Map = poly5 := (CompiledRows.c4Check 538058753).trans (by decide +kernel)

private def poly6 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xf011000000000001701000010000000030020000000000011001001000000000d00100010000000170010000100000011000001100000000b00000011)

private theorem key538058753_slice1 : cauchyMapAt8 538058753 P5Blocks negD2c2Map = poly6 := (CompiledRows.P5Check 538058753).trans (by decide +kernel)

private def poly7 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xf01100000000000170100000100000003002000000000000b0010001000000007001000010000000b00000011)

private theorem key538058753_slice2 : cauchyMapAt8 538058753 l5Blocks negL5Map = poly7 := (CompiledRows.l5Check 538058753).trans (by decide +kernel)

private theorem key538058753_slice3 : cauchyMapAt8 538058753 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538058753).trans (by decide +kernel)

private def poly8 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x120200000000000014011000000000002401000100000000300100000100000002002000000000000c0010010000000005001000100000001000100001000000240000010100000006000000110000001200000002)

private theorem key538058753_sum : mergeRows8 32 [poly5, poly6, poly7, poly3] = poly8 := by decide +kernel

private theorem key538058753_sign : coefficientCheck8 poly8 = true := by decide +kernel

private theorem key538058753 : checkKey 538058753 = true :=
  checkSlices key538058753_slice0 key538058753_slice1 key538058753_slice2 key538058753_slice3 key538058753_sum key538058753_sign

private theorem batch3 : Checked [538058754, 538058755, 538058768, 538058769, 538058770] := checkedRun (by decide +kernel)

private def poly9 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc11000000000000121010000000000012100001000000001e100000010000001c01100000000000240100000100000014002000000000002400100100000000480010000100000024000001010000002400000002)

private theorem key538059008_slice0 : cauchyMapAt8 538059008 c4Blocks d2c3Map = poly9 := (CompiledRows.c4Check 538059008).trans (by decide +kernel)

private def poly10 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x3101000000000000b100000010000001700100001)

private theorem key538059008_slice1 : cauchyMapAt8 538059008 P5Blocks negD2c2Map = poly10 := (CompiledRows.P5Check 538059008).trans (by decide +kernel)

private def poly11 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb101000000000000b100000010000000b0020000000000017001000010000000b00000002)

private theorem key538059008_slice2 : cauchyMapAt8 538059008 l5Blocks negL5Map = poly11 := (CompiledRows.l5Check 538059008).trans (by decide +kernel)

private theorem key538059008_slice3 : cauchyMapAt8 538059008 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538059008).trans (by decide +kernel)

private def poly12 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xc110000000000000210100000000000121000010000000006100000010000001c01100000000000240100000100000008002000000000002400100100000000180010000100000024000001010000001800000002)

private theorem key538059008_sum : mergeRows8 32 [poly9, poly10, poly11, poly3] = poly12 := by decide +kernel

private theorem key538059008_sign : coefficientCheck8 poly12 = true := by decide +kernel

private theorem key538059008 : checkKey 538059008 = true :=
  checkSlices key538059008_slice0 key538059008_slice1 key538059008_slice2 key538059008_slice3 key538059008_sum key538059008_sign

private def poly13 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x1e1000000000000024010000000000004800100000000000240000010000000018000000100000004800000001)

private theorem key538059009_slice0 : cauchyMapAt8 538059009 c4Blocks d2c3Map = poly13 := (CompiledRows.c4Check 538059009).trans (by decide +kernel)

private def poly14 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x17001000000000001700000010)

private theorem key538059009_slice1 : cauchyMapAt8 538059009 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 538059009).trans (by decide +kernel)

private def poly15 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0xb1000000000000017001000000000001700000001)

private theorem key538059009_slice2 : cauchyMapAt8 538059009 l5Blocks negL5Map = poly15 := (CompiledRows.l5Check 538059009).trans (by decide +kernel)

private theorem key538059009_slice3 : cauchyMapAt8 538059009 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538059009).trans (by decide +kernel)

private def poly16 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x12100000000000002401000000000000180010000000000024000001000000003000000001)

private theorem key538059009_sum : mergeRows8 32 [poly13, poly14, poly15, poly3] = poly16 := by decide +kernel

private theorem key538059009_sign : coefficientCheck8 poly16 = true := by decide +kernel

private theorem key538059009 : checkKey 538059009 = true :=
  checkSlices key538059009_slice0 key538059009_slice1 key538059009_slice2 key538059009_slice3 key538059009_sum key538059009_sign

private theorem batch6 : Checked [538059010, 538059024, 538059025, 538059264, 538059265] := checkedRun (by decide +kernel)

private theorem batch7 : Checked [538116096] := checkedRun (by decide +kernel)

private def poly17 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x403000000000000140201000000000008020001000000000e0200001000000024020000010000000c0102000000000010010101000000001c010100100000004801010001000000100100011000000020010001010000003001000011000000180100000200000006000200100000000c000200010000000800010110000000100001010100000024000100110000000c0001000200000018000001110000000c00000012)

private theorem key538116097_slice0 : cauchyMapAt8 538116097 c4Blocks d2c3Map = poly17 := (CompiledRows.c4Check 538116097).trans (by decide +kernel)

private def poly18 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xd020000100000001b010100100000000f010001100000000f01000011000000050002001000000007000101100000000700010011)

private theorem key538116097_slice1 : cauchyMapAt8 538116097 P5Blocks negD2c2Map = poly18 := (CompiledRows.P5Check 538116097).trans (by decide +kernel)

private def poly19 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7020000010000000f010100010000000f010000110000000700010011)

private theorem key538116097_slice2 : cauchyMapAt8 538116097 l5Blocks negL5Map = poly19 := (CompiledRows.l5Check 538116097).trans (by decide +kernel)

private theorem key538116097_slice3 : cauchyMapAt8 538116097 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116097).trans (by decide +kernel)

private def poly20 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x403000000000000140201000000000008020001000000001c020000010000000c01020000000000100101010000000038010100010000002001000101000000100100001100000018010000020000000c00020001000000100001010100000014000100110000000c0001000200000018000001110000000c00000012)

private theorem key538116097_sum : mergeRows8 32 [poly17, poly18, poly19, poly3] = poly20 := by decide +kernel

private theorem key538116097_sign : coefficientCheck8 poly20 = true := by decide +kernel

private theorem key538116097 : checkKey 538116097 = true :=
  checkSlices key538116097_slice0 key538116097_slice1 key538116097_slice2 key538116097_slice3 key538116097_sum key538116097_sign

private def poly21 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x120200000000000024010100000000001001000100000000300100001000000018010000010000000600020000000000080001010000000024000100100000000c0001000100000018000001100000000c000000200000001800000011)

private theorem key538116098_slice0 : cauchyMapAt8 538116098 c4Blocks d2c3Map = poly21 := (CompiledRows.c4Check 538116098).trans (by decide +kernel)

private def poly22 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xf010000100000000700010010)

private theorem key538116098_slice1 : cauchyMapAt8 538116098 P5Blocks negD2c2Map = poly22 := (CompiledRows.P5Check 538116098).trans (by decide +kernel)

private def poly23 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x30200000000000007010100000000000f0100001000000007000100100000000b00000020)

private theorem key538116098_slice2 : cauchyMapAt8 538116098 l5Blocks negL5Map = poly23 := (CompiledRows.l5Check 538116098).trans (by decide +kernel)

private theorem key538116098_slice3 : cauchyMapAt8 538116098 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116098).trans (by decide +kernel)

private def poly24 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xe020000000000001c010100000000001001000100000000100100001000000018010000010000000600020000000000080001010000000014000100100000000c0001000100000018000001100000001800000011)

private theorem key538116098_sum : mergeRows8 32 [poly21, poly22, poly23, poly3] = poly24 := by decide +kernel

private theorem key538116098_sign : coefficientCheck8 poly24 = true := by decide +kernel

private theorem key538116098 : checkKey 538116098 = true :=
  checkSlices key538116098_slice0 key538116098_slice1 key538116098_slice2 key538116098_slice3 key538116098_sum key538116098_sign

private theorem batch10 : Checked [538116099, 538116112] := checkedRun (by decide +kernel)

private def poly25 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x80200000000000010010100000000000c010010000000001001000010000000200100000100000006000110000000000800010010000000100001000100000006000010100000000c000010010000001800000011)

private theorem key538116113_slice0 : cauchyMapAt8 538116113 c4Blocks d2c3Map = poly25 := (CompiledRows.c4Check 538116113).trans (by decide +kernel)

private def poly26 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3010010000000000f01000010000000010001100000000007000100100000000500001010)

private theorem key538116113_slice1 : cauchyMapAt8 538116113 P5Blocks negD2c2Map = poly26 := (CompiledRows.P5Check 538116113).trans (by decide +kernel)

private theorem key538116113_slice2 : cauchyMapAt8 538116113 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538116113).trans (by decide +kernel)

private theorem key538116113_slice3 : cauchyMapAt8 538116113 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116113).trans (by decide +kernel)

private def poly27 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x802000000000000100101000000000008010010000000002001000001000000040001100000000010000100010000000c000010010000001800000011)

private theorem key538116113_sum : mergeRows8 32 [poly25, poly26, poly3, poly3] = poly27 := by decide +kernel

private theorem key538116113_sign : coefficientCheck8 poly27 = true := by decide +kernel

private theorem key538116113 : checkKey 538116113 = true :=
  checkSlices key538116113_slice0 key538116113_slice1 key538116113_slice2 key538116113_slice3 key538116113_sum key538116113_sign

private theorem batch12 : Checked [538116114] := checkedRun (by decide +kernel)

private def poly28 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x412000000000000101101000000000008110001000000001e110000010000000610020000000000081001010000000020100100010000001010000101000000121000000200000004021000000000000c020000010000000c011100000000000801100100000000160110000100000028010100010000001001000101000000240100000200000004001200000000000800110100000000160011000100000010001001010000000c001000020000000c000200010000001000010101000000240001000200000010000001020000000800000003)

private theorem key538116352_slice0 : cauchyMapAt8 538116352 c4Blocks d2c3Map = poly28 := (CompiledRows.c4Check 538116352).trans (by decide +kernel)

private def poly29 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0xd1100000100000013100100010000000f100001010000000f100000020000000d011000010000000d001100010000000f001001010000000f00100002)

private theorem key538116352_slice1 : cauchyMapAt8 538116352 P5Blocks negD2c2Map = poly29 := (CompiledRows.P5Check 538116352).trans (by decide +kernel)

private def poly30 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x71100000100000007100100010000000701100001000000070100000200000007001100010000000700010002)

private theorem key538116352_slice2 : cauchyMapAt8 538116352 l5Blocks negL5Map = poly30 := (CompiledRows.l5Check 538116352).trans (by decide +kernel)

private theorem key538116352_slice3 : cauchyMapAt8 538116352 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116352).trans (by decide +kernel)

private def poly31 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x412000000000000101101000000000008110001000000000811000001000000061002000000000008100101000000000410010001000000021000000200000004021000000000000c020000010000000c011100000000000801100100000000280101000100000010010001010000001c010000020000000400120000000000080011010000000003001000020000000c0002000100000010000101010000001c0001000200000010000001020000000800000003)

private theorem key538116352_sum : mergeRows8 32 [poly28, poly29, poly30, poly3] = poly31 := by decide +kernel

private theorem key538116352_sign : coefficientCheck8 poly31 = true := by decide +kernel

private theorem key538116352 : checkKey 538116352 = true :=
  checkSlices key538116352_slice0 key538116352_slice1 key538116352_slice2 key538116352_slice3 key538116352_sum key538116352_sign

private def poly32 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x1a110000000000001e10010000000000101000010000000012100000100000001e100000010000000c020000000000001601100000000000280101000000000010010001000000001c010000100000004801000001000000160011000000000010001001000000000c0010001000000018001000010000000c0002000000000010000101000000001c0001001000000048000100010000001000000110000000200000010100000030000000110000001800000002)

private theorem key538116353_slice0 : cauchyMapAt8 538116353 c4Blocks d2c3Map = poly32 := (CompiledRows.c4Check 538116353).trans (by decide +kernel)

private def poly33 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x3100001000000000f100000010000000d011000000000001b010000100000000d001100000000000f0010010000000003001000100000001f001000010000001b000100100000000f000001100000000f00000011)

private theorem key538116353_slice1 : cauchyMapAt8 538116353 P5Blocks negD2c2Map = poly33 := (CompiledRows.P5Check 538116353).trans (by decide +kernel)

private def poly34 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x71100000000000007100100000000000f1000001000000007011000000000000f0100000100000007001100000000000f001000100000000f000100010000000f00000011)

private theorem key538116353_slice2 : cauchyMapAt8 538116353 l5Blocks negL5Map = poly34 := (CompiledRows.l5Check 538116353).trans (by decide +kernel)

private theorem key538116353_slice3 : cauchyMapAt8 538116353 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116353).trans (by decide +kernel)

private def poly35 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x121100000000000016100100000000000c1000010000000002100000100000000e100000010000000c02000000000000280101000000000010010001000000003801000001000000070010001000000007001000010000000c0002000000000010000101000000003800010001000000200000010100000010000000110000001800000002)

private theorem key538116353_sum : mergeRows8 32 [poly32, poly33, poly34, poly3] = poly35 := by decide +kernel

private theorem key538116353_sign : coefficientCheck8 poly35 = true := by decide +kernel

private theorem key538116353 : checkKey 538116353 = true :=
  checkSlices key538116353_slice0 key538116353_slice1 key538116353_slice2 key538116353_slice3 key538116353_sum key538116353_sign

private def poly36 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xc1000000000000024010000000000000c001000000000002400010000000000100000010000000030000000100000001800000001)

private theorem key538116354_slice0 : cauchyMapAt8 538116354 c4Blocks d2c3Map = poly36 := (CompiledRows.c4Check 538116354).trans (by decide +kernel)

private def poly37 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xf001000000000000f00000010)

private theorem key538116354_slice1 : cauchyMapAt8 538116354 P5Blocks negD2c2Map = poly37 := (CompiledRows.P5Check 538116354).trans (by decide +kernel)

private def poly38 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x70100000000000007000100000000000f00000010)

private theorem key538116354_slice2 : cauchyMapAt8 538116354 l5Blocks negL5Map = poly38 := (CompiledRows.l5Check 538116354).trans (by decide +kernel)

private theorem key538116354_slice3 : cauchyMapAt8 538116354 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116354).trans (by decide +kernel)

private def poly39 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xc100000000000001c0100000000000003001000000000001c00010000000000100000010000000010000000100000001800000001)

private theorem key538116354_sum : mergeRows8 32 [poly36, poly37, poly38, poly3] = poly39 := by decide +kernel

private theorem key538116354_sign : coefficientCheck8 poly39 = true := by decide +kernel

private theorem key538116354 : checkKey 538116354 = true :=
  checkSlices key538116354_slice0 key538116354_slice1 key538116354_slice2 key538116354_slice3 key538116354_sum key538116354_sign

private theorem batch16 : Checked [538116355, 538116368, 538116369, 538116370] := checkedRun (by decide +kernel)

private def poly40 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x62000000000000008110000000000000810100000000000101001000000000008100001000000001e1000000100000008011000000000000c0100000100000002002000000000000c0011000000000008001001000000001600100001000000140001000100000008000001010000001200000002)

private theorem key538116608_slice0 : cauchyMapAt8 538116608 c4Blocks d2c3Map = poly40 := (CompiledRows.c4Check 538116608).trans (by decide +kernel)

private def poly41 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xd100000010000000d00100001)

private theorem key538116608_slice1 : cauchyMapAt8 538116608 P5Blocks negD2c2Map = poly41 := (CompiledRows.P5Check 538116608).trans (by decide +kernel)

private def poly42 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x32000000000000007101000000000000710000001000000030020000000000007001000010000000300000002)

private theorem key538116608_slice2 : cauchyMapAt8 538116608 l5Blocks negL5Map = poly42 := (CompiledRows.l5Check 538116608).trans (by decide +kernel)

private theorem key538116608_slice3 : cauchyMapAt8 538116608 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116608).trans (by decide +kernel)

private def poly43 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x220000000000000081100000000000010100100000000000810000100000000081000000100000008011000000000000c0100000100000001002000000000000c001100000000000800100100000000140001000100000008000001010000000e00000002)

private theorem key538116608_sum : mergeRows8 32 [poly40, poly41, poly42, poly3] = poly43 := by decide +kernel

private theorem key538116608_sign : coefficientCheck8 poly43 = true := by decide +kernel

private theorem key538116608 : checkKey 538116608 = true :=
  checkSlices key538116608_slice0 key538116608_slice1 key538116608_slice2 key538116608_slice3 key538116608_sum key538116608_sign

private def poly44 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1a100000000000000c010000000000001600100000000000140001000000000008000001000000000e000000100000002400000001)

private theorem key538116609_slice0 : cauchyMapAt8 538116609 c4Blocks d2c3Map = poly44 := (CompiledRows.c4Check 538116609).trans (by decide +kernel)

private def poly45 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xd001000000000000d00000010)

private theorem key538116609_slice1 : cauchyMapAt8 538116609 P5Blocks negD2c2Map = poly45 := (CompiledRows.P5Check 538116609).trans (by decide +kernel)

private def poly46 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x71000000000000007001000000000000700000001)

private theorem key538116609_slice2 : cauchyMapAt8 538116609 l5Blocks negL5Map = poly46 := (CompiledRows.l5Check 538116609).trans (by decide +kernel)

private theorem key538116609_slice3 : cauchyMapAt8 538116609 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538116609).trans (by decide +kernel)

private def poly47 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x12100000000000000c01000000000000140001000000000008000001000000001c00000001)

private theorem key538116609_sum : mergeRows8 32 [poly44, poly45, poly46, poly3] = poly47 := by decide +kernel

private theorem key538116609_sign : coefficientCheck8 poly47 = true := by decide +kernel

private theorem key538116609 : checkKey 538116609 = true :=
  checkSlices key538116609_slice0 key538116609_slice1 key538116609_slice2 key538116609_slice3 key538116609_sum key538116609_sign

private theorem batch19 : Checked [538116610, 538116624, 538116625, 538116864, 538116865] := checkedRun (by decide +kernel)

private def poly48 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x8021000000000001402000001000000080111000000000008011001000000001e011000010000001801010001000000100100010100000024010000020000000a0011000100000008001001010000000c001000020000000c0001000200000008000001020000000400000003)

private theorem key538120192_slice0 : cauchyMapAt8 538120192 c4Blocks d2c3Map = poly48 := (CompiledRows.c4Check 538120192).trans (by decide +kernel)

private def poly49 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xd01100001000000050011000100000007001001010000000700100002)

private theorem key538120192_slice1 : cauchyMapAt8 538120192 P5Blocks negD2c2Map = poly49 := (CompiledRows.P5Check 538120192).trans (by decide +kernel)

private def poly50 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7011000010000000701000002)

private theorem key538120192_slice2 : cauchyMapAt8 538120192 l5Blocks negL5Map = poly50 := (CompiledRows.l5Check 538120192).trans (by decide +kernel)

private theorem key538120192_slice3 : cauchyMapAt8 538120192 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538120192).trans (by decide +kernel)

private def poly51 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x8021000000000001402000001000000080111000000000008011001000000000801100001000000180101000100000010010001010000001c01000002000000040011000100000004001000020000000c0001000200000008000001020000000400000003)

private theorem key538120192_sum : mergeRows8 32 [poly48, poly49, poly50, poly3] = poly51 := by decide +kernel

private theorem key538120192_sign : coefficientCheck8 poly51 = true := by decide +kernel

private theorem key538120192 : checkKey 538120192 = true :=
  checkSlices key538120192_slice0 key538120192_slice1 key538120192_slice2 key538120192_slice3 key538120192_sum key538120192_sign

private def poly52 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x14020000000000001e01100000000000180101000000000010010001000000001c0100001000000048010000010000000a0011000000000008001001000000000c0010001000000018001000010000000c0001001000000018000100010000000800000110000000100000010100000024000000110000000c00000002)

private theorem key538120193_slice0 : cauchyMapAt8 538120193 c4Blocks d2c3Map = poly52 := (CompiledRows.c4Check 538120193).trans (by decide +kernel)

private def poly53 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xd011000000000001b010000100000000500110000000000070010010000000007001000100000000f001000010000000b0001001000000007000001100000000700000011)

private theorem key538120193_slice1 : cauchyMapAt8 538120193 P5Blocks negD2c2Map = poly53 := (CompiledRows.P5Check 538120193).trans (by decide +kernel)

private def poly54 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7011000000000000f0100000100000007001000100000000700000011)

private theorem key538120193_slice2 : cauchyMapAt8 538120193 l5Blocks negL5Map = poly54 := (CompiledRows.l5Check 538120193).trans (by decide +kernel)

private theorem key538120193_slice3 : cauchyMapAt8 538120193 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538120193).trans (by decide +kernel)

private def poly55 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x140200000000000008011000000000001801010000000000100100010000000038010000010000000400110000000000030010001000000008001000010000001800010001000000100000010100000014000000110000000c00000002)

private theorem key538120193_sum : mergeRows8 32 [poly52, poly53, poly54, poly3] = poly55 := by decide +kernel

private theorem key538120193_sign : coefficientCheck8 poly55 = true := by decide +kernel

private theorem key538120193 : checkKey 538120193 = true :=
  checkSlices key538120193_slice0 key538120193_slice1 key538120193_slice2 key538120193_slice3 key538120193_sum key538120193_sign

private theorem batch22 : Checked [538120194, 538120195, 538120208, 538120209, 538120210] := checkedRun (by decide +kernel)

private def poly56 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x10110000000000000a101000000000000c10010000000000081000010000000020100000010000001c0110000000000028010000010000000800200000000000100011000000000010001001000000003400100001000000180001000100000010000001010000002400000002)

private theorem key538120448_slice0 : cauchyMapAt8 538120448 c4Blocks d2c3Map = poly56 := (CompiledRows.c4Check 538120448).trans (by decide +kernel)

private def poly57 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x51010000000000013100000010000001b00100001)

private theorem key538120448_slice1 : cauchyMapAt8 538120448 P5Blocks negD2c2Map = poly57 := (CompiledRows.P5Check 538120448).trans (by decide +kernel)

private def poly58 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x710100000000000071000000100000007002000000000000f001000010000000700000002)

private theorem key538120448_slice2 : cauchyMapAt8 538120448 l5Blocks negL5Map = poly58 := (CompiledRows.l5Check 538120448).trans (by decide +kernel)

private theorem key538120448_slice3 : cauchyMapAt8 538120448 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538120448).trans (by decide +kernel)

private def poly59 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x101100000000000003101000000000000c10010000000000081000010000000004100000010000001c011000000000002801000001000000100011000000000010001001000000000800100001000000180001000100000010000001010000001c00000002)

private theorem key538120448_sum : mergeRows8 32 [poly56, poly57, poly58, poly3] = poly59 := by decide +kernel

private theorem key538120448_sign : coefficientCheck8 poly59 = true := by decide +kernel

private theorem key538120448 : checkKey 538120448 = true :=
  checkSlices key538120448_slice0 key538120448_slice1 key538120448_slice2 key538120448_slice3 key538120448_sum key538120448_sign

private def poly60 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1e1000000000000028010000000000003400100000000000180001000000000010000001000000001c000000100000004800000001)

private theorem key538120449_slice0 : cauchyMapAt8 538120449 c4Blocks d2c3Map = poly60 := (CompiledRows.c4Check 538120449).trans (by decide +kernel)

private def poly61 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x1b001000000000001b00000010)

private theorem key538120449_slice1 : cauchyMapAt8 538120449 P5Blocks negD2c2Map = poly61 := (CompiledRows.P5Check 538120449).trans (by decide +kernel)

private def poly62 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x7100000000000000f001000000000000f00000001)

private theorem key538120449_slice2 : cauchyMapAt8 538120449 l5Blocks negL5Map = poly62 := (CompiledRows.l5Check 538120449).trans (by decide +kernel)

private theorem key538120449_slice3 : cauchyMapAt8 538120449 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538120449).trans (by decide +kernel)

private def poly63 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x161000000000000028010000000000000800100000000000180001000000000010000001000000003800000001)

private theorem key538120449_sum : mergeRows8 32 [poly60, poly61, poly62, poly3] = poly63 := by decide +kernel

private theorem key538120449_sign : coefficientCheck8 poly63 = true := by decide +kernel

private theorem key538120449 : checkKey 538120449 = true :=
  checkSlices key538120449_slice0 key538120449_slice1 key538120449_slice2 key538120449_slice3 key538120449_sum key538120449_sign

private theorem batch25 : Checked [538120450, 538120464, 538120465, 538120704, 538120705] := checkedRun (by decide +kernel)

private theorem batch26 : Checked [538124288, 538124289, 538124290, 538124544, 538124545] := checkedRun (by decide +kernel)

private theorem batch27 : Checked [538181632, 538181633, 538181634, 538181888, 538181889] := checkedRun (by decide +kernel)

private theorem batch28 : Checked [538181890, 538182144, 538182145, 538185728, 538185729] := checkedRun (by decide +kernel)

private theorem batch29 : Checked [538185730, 538185984, 538185985, 538968064] := checkedRun (by decide +kernel)

private def poly64 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc020002010000000a0200011100000006020001020000000202000012000000060102020000000006010201100000000c01020101000000060102001100000008010103000000001001010210000000300101020100000028010101110000001801010102000000080101001200000006010003100000000c010003010000001e0100021100000012010002020000001201000112000000020002030000000004000202100000000c000202010000000a000201110000000600020102000000020002001200000006000103100000000c000103010000001e00010211000000120001020200000012000101120000000c000003110000000c00000212) ++ wordPoly (nat_lit 6) (nat_lit 0x60201020000000006020101100000000c02010101000000060201001100000002020003000000000402000210))

private theorem key538968065_slice0 : cauchyMapAt8 538968065 c4Blocks d2c3Map = poly64 := (CompiledRows.c4Check 538968065).trans (by decide +kernel)

private def poly65 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x5020101100000000302000210000000030200011100000005010201100000000f010102100000000f0101011100000005010003100000000b0100021100000005010001120000000300020210000000030002011100000005000103100000000b000102110000000500010112)

private theorem key538968065_slice1 : cauchyMapAt8 538968065 P5Blocks negD2c2Map = poly65 := (CompiledRows.P5Check 538968065).trans (by decide +kernel)

private def poly66 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x30200020100000003020001110000000f010102010000000f010101110000000b01000211000000030002020100000003000201110000000b00010211)

private theorem key538968065_slice2 : cauchyMapAt8 538968065 l5Blocks negL5Map = poly66 := (CompiledRows.l5Check 538968065).trans (by decide +kernel)

private theorem key538968065_slice3 : cauchyMapAt8 538968065 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968065).trans (by decide +kernel)

private def poly67 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x6020102000000000c0201010100000006020100110000000202000300000000080200020100000002020001110000000602000102000000020200001200000006010202000000000c010201010000000601020011000000080101030000000020010102010000000801010111000000180101010200000008010100120000000c01000301000000060100021100000012010002020000000c01000112000000020002030000000008000202010000000200020111000000060002010200000002000200120000000c00010301000000060001021100000012000102020000000c000101120000000c000003110000000c00000212)

private theorem key538968065_sum : mergeRows8 32 [poly64, poly65, poly66, poly3] = poly67 := by decide +kernel

private theorem key538968065_sign : coefficientCheck8 poly67 = true := by decide +kernel

private theorem key538968065 : checkKey 538968065 = true :=
  checkSlices key538968065_slice0 key538968065_slice1 key538968065_slice2 key538968065_slice3 key538968065_sum key538968065_sign

private def poly68 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xa02000110000000060200010100000002020000200000000402000011000000060102010000000006010200100000001801010200000000280101011000000018010101010000000801010020000000100101001100000006010003000000001e0100021000000012010002010000000c010001200000002401000111000000060100002100000006000202000000000a0002011000000006000201010000000200020020000000040002001100000006000103000000001e0001021000000012000102010000000c00010120000000240001011100000006000100210000000c000003100000000c0000022000000018000002110000000c00000121) ++ wordPoly (nat_lit 3) (nat_lit 0x60201010000000006020100100000000602000200))

private theorem key538968066_slice0 : cauchyMapAt8 538968066 c4Blocks d2c3Map = poly68 := (CompiledRows.c4Check 538968066).trans (by decide +kernel)

private def poly69 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3020001100000000f010101100000000b010002100000000b0100011100000003000201100000000b000102100000000b00010111)

private theorem key538968066_slice1 : cauchyMapAt8 538968066 P5Blocks negD2c2Map = poly69 := (CompiledRows.P5Check 538968066).trans (by decide +kernel)

private def poly70 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1020002000000000302000110000000010200002000000007010102000000000f0101011000000007010100200000000b010002100000000b010001200000000100020200000000030002011000000001000200200000000b000102100000000b000101200000000b00000220)

private theorem key538968066_slice2 : cauchyMapAt8 538968066 l5Blocks negL5Map = poly70 := (CompiledRows.l5Check 538968066).trans (by decide +kernel)

private theorem key538968066_slice3 : cauchyMapAt8 538968066 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968066).trans (by decide +kernel)

private def poly71 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x60201010000000006020100100000000402000200000000020200011000000006020001010000000402000011000000060102010000000006010200100000001001010200000000080101011000000018010101010000001001010011000000060100030000000006010002100000001201000201000000180100011100000006010000210000000400020200000000020002011000000006000201010000000400020011000000060001030000000006000102100000001200010201000000180001011100000006000100210000000c0000031000000018000002110000000c00000121)

private theorem key538968066_sum : mergeRows8 32 [poly68, poly69, poly70, poly3] = poly71 := by decide +kernel

private theorem key538968066_sign : coefficientCheck8 poly71 = true := by decide +kernel

private theorem key538968066 : checkKey 538968066 = true :=
  checkSlices key538968066_slice0 key538968066_slice1 key538968066_slice2 key538968066_slice3 key538968066_sum key538968066_sign

private theorem batch32 : Checked [538968067] := checkedRun (by decide +kernel)

private def poly72 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x40200100200000006020002010000000c020001020000000202000003000000060102110000000006010210010000000c01020101000000060102000200000008010112000000002801011101000000100101100200000018010102010000003001010102000000080101000300000012010012010000001e01001102000000060100100300000012010002020000000c0100010300000002000212000000000a00021101000000040002100200000006000202010000000c00020102000000020002000300000012000112010000001e00011102000000060001100300000012000102020000000c000101030000000c000012020000000c00001103) ++ wordPoly (nat_lit 6) (nat_lit 0x60201110000000006020110010000000c02010101000000060201000200000002020012000000000a02001101))

private theorem key538968080_slice0 : cauchyMapAt8 538968080 c4Blocks d2c3Map = poly72 := (CompiledRows.c4Check 538968080).trans (by decide +kernel)

private def poly73 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x5020110010000000302001101000000030200100200000005010210010000000f010111010000000f0101100200000005010012010000000b0100110200000005010010030000000300021101000000030002100200000005000112010000000b000111020000000500011003)

private theorem key538968080_slice1 : cauchyMapAt8 538968080 P5Blocks negD2c2Map = poly73 := (CompiledRows.P5Check 538968080).trans (by decide +kernel)

private def poly74 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x30200110100000003020001020000000f010111010000000f010101020000000b01001102000000030002110100000003000201020000000b00011102)

private theorem key538968080_slice2 : cauchyMapAt8 538968080 l5Blocks negL5Map = poly74 := (CompiledRows.l5Check 538968080).trans (by decide +kernel)

private theorem key538968080_slice3 : cauchyMapAt8 538968080 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968080).trans (by decide +kernel)

private def poly75 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x6020111000000000c0201010100000006020100020000000202001200000000020200110100000006020002010000000802000102000000020200000300000006010211000000000c010201010000000601020002000000080101120000000008010111010000001801010201000000200101010200000008010100030000000c01001201000000060100110200000012010002020000000c01000103000000020002120000000002000211010000000600020201000000080002010200000002000200030000000c00011201000000060001110200000012000102020000000c000101030000000c000012020000000c00001103)

private theorem key538968080_sum : mergeRows8 32 [poly72, poly73, poly74, poly3] = poly75 := by decide +kernel

private theorem key538968080_sign : coefficientCheck8 poly75 = true := by decide +kernel

private theorem key538968080 : checkKey 538968080 = true :=
  checkSlices key538968080_slice0 key538968080_slice1 key538968080_slice2 key538968080_slice3 key538968080_sum key538968080_sign

private def poly76 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x12010010110000001201001002000000120100021000000024010002010000003c01000111000000240100010200000012010000120000000a00021100000000040002101000000008000210010000000600020200000000080002011000000018000201010000000a000200110000000600020002000000120001120000000012000111100000003c0001110100000012000110110000001200011002000000120001021000000024000102010000003c00010111000000240001010200000012000100120000000c000012100000001800001201000000180000111100000024000011020000000c0000101200000024000002110000001800000112) ++ wordPoly (nat_lit 27) (nat_lit 0x6020110000000000c0201010000000006020100100000000c020100010000000a02001100000000040200101000000008020010010000000602000200000000080200011000000018020001010000000a02000011000000060200000200000006010210000000000c0102010000000006010200100000000c0102000100000028010111000000001001011010000000200101100100000018010102000000002001010110000000600101010100000028010100110000001801010002000000120100120000000012010011100000003c01001101))

private theorem key538968081_slice0 : cauchyMapAt8 538968081 c4Blocks d2c3Map = poly76 := (CompiledRows.c4Check 538968081).trans (by decide +kernel)

private def poly77 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x302000011000000050102100000000005010200100000000f0101110000000007010110100000001f010110010000001f010101100000000f0101001100000005010012000000000b0100111000000017010011010000000b0100101100000011010010020000001101000210000000170100011100000005010000120000000300021100000000010002101000000007000210010000000700020110000000030002001100000005000112000000000b0001111000000017000111010000000b0001101100000011000110020000001100010210000000170001011100000005000100120000000b0000121000000017000011110000000b00001012) ++ wordPoly (nat_lit 6) (nat_lit 0x50201100000000005020100100000000302001100000000010200101000000007020010010000000702000110))

private theorem key538968081_slice1 : cauchyMapAt8 538968081 P5Blocks negD2c2Map = poly77 := (CompiledRows.P5Check 538968081).trans (by decide +kernel)

private def poly78 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x3020011000000000302001010000000070200010100000003020000110000000f010111000000000f010110100000001f010101010000000f010100110000000b0100111000000017010011010000000b01001011000000170100011100000003000211000000000300021010000000070002010100000003000200110000000b0001111000000017000111010000000b0001101100000017000101110000001700001111)

private theorem key538968081_slice2 : cauchyMapAt8 538968081 l5Blocks negL5Map = poly78 := (CompiledRows.l5Check 538968081).trans (by decide +kernel)

private theorem key538968081_slice3 : cauchyMapAt8 538968081 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968081).trans (by decide +kernel)

private def poly79 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x70101101000000018010102000000004001010101000000080101001100000018010100020000000c0100120000000005010011100000000c01001101000000050100101100000024010002010000000c0100011100000024010001020000000c010000120000000200021100000000010002101000000006000202000000001000020101000000020002001100000006000200020000000c0001120000000005000111100000000c00011101000000050001101100000024000102010000000c0001011100000024000101020000000c0001001200000018000012010000001700001111000000240000110200000024000002110000001800000112) ++ wordPoly (nat_lit 11) (nat_lit 0xc020101000000000c020100010000000202001100000000010200101000000006020002000000001002000101000000020200001100000006020000020000000c010201000000000c010200010000000801011100))

private theorem key538968081_sum : mergeRows8 32 [poly76, poly77, poly78, poly3] = poly79 := by decide +kernel

private theorem key538968081_sign : coefficientCheck8 poly79 = true := by decide +kernel

private theorem key538968081 : checkKey 538968081 = true :=
  checkSlices key538968081_slice0 key538968081_slice1 key538968081_slice2 key538968081_slice3 key538968081_sum key538968081_sign

private def poly80 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10010110000000003001010100000000280101001000000018010100010000001e010011000000001201001010000000120100100100000012010002000000003c0100011000000024010001010000000c01000020000000240100001100000004000210000000000c000201000000000a0002001000000006000200010000001e000111000000001200011010000000120001100100000012000102000000003c0001011000000024000101010000000c0001002000000024000100110000000c000012000000001800001110000000240000110100000018000010110000002400000210000000180000012000000030000001110000000c00000021) ++ wordPoly (nat_lit 6) (nat_lit 0x60201000000000004020010000000000c020001000000000a0200001000000006020000010000000601020000))

private theorem key538968082_slice0 : cauchyMapAt8 538968082 c4Blocks d2c3Map = poly80 := (CompiledRows.c4Check 538968082).trans (by decide +kernel)

private def poly81 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x30200100000000003020000100000000f010110000000000f010100100000000b010011000000000b01001010000000110100100100000017010001100000000b01000011000000030002100000000003000200100000000b000111000000000b00011010000000110001100100000017000101100000000b0001001100000017000011100000001700001011)

private theorem key538968082_slice1 : cauchyMapAt8 538968082 P5Blocks negD2c2Map = poly81 := (CompiledRows.P5Check 538968082).trans (by decide +kernel)

private def poly82 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x30200010000000003020000100000000f010101000000000f010100100000000b010011000000000b0100101000000017010001100000000b01000020000000030002010000000003000200100000000b000111000000000b0001101000000017000101100000000b0001002000000017000011100000001700000120)

private theorem key538968082_slice2 : cauchyMapAt8 538968082 l5Blocks negL5Map = poly82 := (CompiledRows.l5Check 538968082).trans (by decide +kernel)

private theorem key538968082_slice3 : cauchyMapAt8 538968082 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968082).trans (by decide +kernel)

private def poly83 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x60201000000000008020001000000000202000010000000060200000100000006010200000000002001010100000000080101001000000018010100010000000601001100000000050100101000000012010002000000000c01000110000000240100010100000018010000110000000800020100000000020002001000000006000200010000000600011100000000050001101000000012000102000000000c00010110000000240001010100000018000100110000000c0000120000000017000011100000002400001101000000240000021000000030000001110000000c00000021)

private theorem key538968082_sum : mergeRows8 32 [poly80, poly81, poly82, poly3] = poly83 := by decide +kernel

private theorem key538968082_sign : coefficientCheck8 poly83 = true := by decide +kernel

private theorem key538968082 : checkKey 538968082 = true :=
  checkSlices key538968082_slice0 key538968082_slice1 key538968082_slice2 key538968082_slice3 key538968082_sum key538968082_sign

private def poly84 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x202000000000000080101000000000006010010000000000c010001000000001201000010000000020002000000000006000110000000000c0001010000000012000100100000000c000011000000000c0000101000000018000001100000000c00000020)

private theorem key538968083_slice0 : cauchyMapAt8 538968083 c4Blocks d2c3Map = poly84 := (CompiledRows.c4Check 538968083).trans (by decide +kernel)

private def poly85 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x5010010000000000501000010000000050001100000000005000100100000000b00001010)

private theorem key538968083_slice1 : cauchyMapAt8 538968083 P5Blocks negD2c2Map = poly85 := (CompiledRows.P5Check 538968083).trans (by decide +kernel)

private theorem key538968083_slice2 : cauchyMapAt8 538968083 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538968083).trans (by decide +kernel)

private theorem key538968083_slice3 : cauchyMapAt8 538968083 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968083).trans (by decide +kernel)

private def poly86 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x20200000000000008010100000000000c010001000000000c0100001000000002000200000000000c000101000000000c000100100000000c0000110000000018000001100000000c00000020)

private theorem key538968083_sum : mergeRows8 32 [poly84, poly85, poly3, poly3] = poly86 := by decide +kernel

private theorem key538968083_sign : coefficientCheck8 poly86 = true := by decide +kernel

private theorem key538968083 : checkKey 538968083 = true :=
  checkSlices key538968083_slice0 key538968083_slice1 key538968083_slice2 key538968083_slice3 key538968083_sum key538968083_sign

private def poly87 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4020011000000000a0200100100000006020001010000000602000002000000060102100000000006010200010000000801012000000000100101110000000028010110010000001801010101000000180101000200000006010021000000000c0100200100000024010011010000001e0100100200000012010001020000000601000003000000020002200000000004000211000000000a000210010000000600020101000000060002000200000006000121000000000c0001200100000024000111010000001e00011002000000120001010200000006000100030000000c000021010000000c0000200200000018000011020000000c00001003) ++ wordPoly (nat_lit 3) (nat_lit 0x60201100000000006020100010000000202002000))

private theorem key538968096_slice0 : cauchyMapAt8 538968096 c4Blocks d2c3Map = poly87 := (CompiledRows.c4Check 538968096).trans (by decide +kernel)

private def poly88 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3020010010000000f010110010000000b010011010000000b0100100200000003000210010000000b000111010000000b00011002)

private theorem key538968096_slice1 : cauchyMapAt8 538968096 P5Blocks negD2c2Map = poly88 := (CompiledRows.P5Check 538968096).trans (by decide +kernel)

private def poly89 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1020020000000000302001001000000010200000200000007010120000000000f0101100100000007010100020000000b010020010000000b010010020000000100022000000000030002100100000001000200020000000b000120010000000b000110020000000b00002002)

private theorem key538968096_slice2 : cauchyMapAt8 538968096 l5Blocks negL5Map = poly89 := (CompiledRows.l5Check 538968096).trans (by decide +kernel)

private theorem key538968096_slice3 : cauchyMapAt8 538968096 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968096).trans (by decide +kernel)

private def poly90 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x60201100000000006020100010000000402001100000000020200100100000006020001010000000402000002000000060102100000000006010200010000001001011100000000080101100100000018010101010000001001010002000000060100210000000018010011010000000601001002000000120100010200000006010000030000000400021100000000020002100100000006000201010000000400020002000000060001210000000018000111010000000600011002000000120001010200000006000100030000000c0000210100000018000011020000000c00001003)

private theorem key538968096_sum : mergeRows8 32 [poly87, poly88, poly89, poly3] = poly90 := by decide +kernel

private theorem key538968096_sign : coefficientCheck8 poly90 = true := by decide +kernel

private theorem key538968096 : checkKey 538968096 = true :=
  checkSlices key538968096_slice0 key538968096_slice1 key538968096_slice2 key538968096_slice3 key538968096_sum key538968096_sign

private def poly91 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x28010110000000001801010100000000100101001000000030010100010000000c01002000000000240100110000000012010010100000003c01001001000000120100011000000024010001010000001e0100001100000012010000020000000a00021000000000060002010000000004000200100000000c000200010000000c00012000000000240001110000000012000110100000003c00011001000000120001011000000024000101010000001e0001001100000012000100020000000c000021000000001800002001000000180000111000000030000011010000001800001011000000240000100200000024000001110000000c00000012) ++ wordPoly (nat_lit 6) (nat_lit 0x6020100000000000a02001000000000060200010000000004020000100000000c020000010000000601020000))

private theorem key538968097_slice0 : cauchyMapAt8 538968097 c4Blocks d2c3Map = poly91 := (CompiledRows.c4Check 538968097).trans (by decide +kernel)

private def poly92 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x30200100000000003020000100000000f010110000000000f010100100000000b010011000000000b01001010000000170100100100000011010001100000000b01000011000000030002100000000003000200100000000b000111000000000b00011010000000170001100100000011000101100000000b0001001100000017000011100000001700001011)

private theorem key538968097_slice1 : cauchyMapAt8 538968097 P5Blocks negD2c2Map = poly92 := (CompiledRows.P5Check 538968097).trans (by decide +kernel)

private def poly93 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x30200100000000003020000010000000f010110000000000f010100010000000b010020000000000b0100101000000017010010010000000b01000011000000030002100000000003000200010000000b000120000000000b0001101000000017000110010000000b0001001100000017000020010000001700001011)

private theorem key538968097_slice2 : cauchyMapAt8 538968097 l5Blocks negL5Map = poly93 := (CompiledRows.l5Check 538968097).trans (by decide +kernel)

private theorem key538968097_slice3 : cauchyMapAt8 538968097 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968097).trans (by decide +kernel)

private def poly94 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x6020100000000000202001000000000060200010000000008020000010000000601020000000000080101100000000018010101000000002001010001000000180100110000000005010010100000000c01001001000000240100010100000006010000110000001201000002000000020002100000000006000201000000000800020001000000180001110000000005000110100000000c000110010000002400010101000000060001001100000012000100020000000c0000210000000030000011010000001700001011000000240000100200000024000001110000000c00000012)

private theorem key538968097_sum : mergeRows8 32 [poly91, poly92, poly93, poly3] = poly94 := by decide +kernel

private theorem key538968097_sign : coefficientCheck8 poly94 = true := by decide +kernel

private theorem key538968097 : checkKey 538968097 = true :=
  checkSlices key538968097_slice0 key538968097_slice1 key538968097_slice2 key538968097_slice3 key538968097_sum key538968097_sign

private def poly95 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x60200000000000018010100000000001e0100100000000012010001000000001e01000010000000120100000100000006000200000000001e0001100000000012000101000000001e0001001000000012000100010000000c0000200000000018000011000000001800001010000000240000100100000024000001100000000c000000200000001800000011)

private theorem key538968098_slice0 : cauchyMapAt8 538968098 c4Blocks d2c3Map = poly95 := (CompiledRows.c4Check 538968098).trans (by decide +kernel)

private def poly96 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb010010000000000b010000100000000b000110000000000b000100100000001700001010)

private theorem key538968098_slice1 : cauchyMapAt8 538968098 P5Blocks negD2c2Map = poly96 := (CompiledRows.P5Check 538968098).trans (by decide +kernel)

private def poly97 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x10200000000000007010100000000000b010010000000000b0100001000000001000200000000000b000110000000000b000100100000000b0000200000000017000010100000000b00000020)

private theorem key538968098_slice2 : cauchyMapAt8 538968098 l5Blocks negL5Map = poly97 := (CompiledRows.l5Check 538968098).trans (by decide +kernel)

private theorem key538968098_slice3 : cauchyMapAt8 538968098 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968098).trans (by decide +kernel)

private def poly98 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x402000000000000100101000000000006010010000000001201000100000000060100001000000012010000010000000400020000000000060001100000000012000101000000000600010010000000120001000100000018000011000000001700001010000000240000100100000024000001100000001800000011)

private theorem key538968098_sum : mergeRows8 32 [poly95, poly96, poly97, poly3] = poly98 := by decide +kernel

private theorem key538968098_sign : coefficientCheck8 poly98 = true := by decide +kernel

private theorem key538968098 : checkKey 538968098 = true :=
  checkSlices key538968098_slice0 key538968098_slice1 key538968098_slice2 key538968098_slice3 key538968098_sum key538968098_sign

private theorem batch40 : Checked [538968099, 538968112] := checkedRun (by decide +kernel)

private def poly99 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x2020000000000000801010000000000120100100000000006010000100000000c010000010000000200020000000000120001100000000006000100100000000c000100010000000c000020000000000c0000101000000018000010010000000c00000011)

private theorem key538968113_slice0 : cauchyMapAt8 538968113 c4Blocks d2c3Map = poly99 := (CompiledRows.c4Check 538968113).trans (by decide +kernel)

private theorem key538968113_slice1 : cauchyMapAt8 538968113 P5Blocks negD2c2Map = poly85 := (CompiledRows.P5Check 538968113).trans (by decide +kernel)

private theorem key538968113_slice2 : cauchyMapAt8 538968113 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538968113).trans (by decide +kernel)

private theorem key538968113_slice3 : cauchyMapAt8 538968113 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968113).trans (by decide +kernel)

private def poly100 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x20200000000000008010100000000000c010010000000000c0100000100000002000200000000000c000110000000000c000100010000000c0000200000000018000010010000000c00000011)

private theorem key538968113_sum : mergeRows8 32 [poly99, poly85, poly3, poly3] = poly100 := by decide +kernel

private theorem key538968113_sign : coefficientCheck8 poly100 = true := by decide +kernel

private theorem key538968113 : checkKey 538968113 = true :=
  checkSlices key538968113_slice0 key538968113_slice1 key538968113_slice2 key538968113_slice3 key538968113_sum key538968113_sign

private theorem batch42 : Checked [538968114] := checkedRun (by decide +kernel)

private def poly101 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6100003010000000c10000202000000061000010300000004011102000000000c01110101000000040111000200000002011003000000000a011002010000000a0110010200000002011000030000000c010102010000000c0101010200000004010003010000000c010002020000000401000103000000020012020000000006001201010000000200120002000000040011030000000014001102010000001400110102000000040011000300000006001003010000000c0010020200000006001001030000000600020201000000060002010200000008000103010000001800010202000000080001010300000006000003020000000600000203) ++ wordPoly (nat_lit 14) (nat_lit 0x4110102000000000c11010101000000041101000200000002110003000000000a110002010000000a1100010200000002110000030000000210020200000000061002010100000002100200020000000410010300000000141001020100000014100101020000000410010003))

private theorem key538968320_slice0 : cauchyMapAt8 538968320 c4Blocks d2c3Map = poly101 := (CompiledRows.c4Check 538968320).trans (by decide +kernel)

private def poly102 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x3110101010000000311000201000000031100010200000001100201010000000710010201000000071001010200000005100003010000000b10000202000000051000010300000003011101010000000301100201000000030110010200000001001201010000000700110201000000070011010200000005001003010000000b001002020000000500100103)

private theorem key538968320_slice1 : cauchyMapAt8 538968320 P5Blocks negD2c2Map = poly102 := (CompiledRows.P5Check 538968320).trans (by decide +kernel)

private def poly103 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x311000201000000031100010200000007100102010000000710010102000000030110020100000003011001020000000301000202000000070011020100000007001101020000000700010202)

private theorem key538968320_slice2 : cauchyMapAt8 538968320 l5Blocks negL5Map = poly103 := (CompiledRows.l5Check 538968320).trans (by decide +kernel)

private theorem key538968320_slice3 : cauchyMapAt8 538968320 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968320).trans (by decide +kernel)

private def poly104 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4100201010000000210020002000000041001030000000004100102010000000410010102000000041001000300000004011102000000000801110101000000040111000200000002011003000000000201100201000000020110010200000002011000030000000c010102010000000c0101010200000004010003010000000801000202000000040100010300000002001202000000000400120101000000020012000200000004001103000000000400110201000000040011010200000004001100030000000600020201000000060002010200000008000103010000001000010202000000080001010300000006000003020000000600000203) ++ wordPoly (nat_lit 8) (nat_lit 0x4110102000000000811010101000000041101000200000002110003000000000211000201000000021100010200000002110000030000000210020200))

private theorem key538968320_sum : mergeRows8 32 [poly101, poly102, poly103, poly3] = poly104 := by decide +kernel

private theorem key538968320_sign : coefficientCheck8 poly104 = true := by decide +kernel

private theorem key538968320 : checkKey 538968320 = true :=
  checkSlices key538968320_slice0 key538968320_slice1 key538968320_slice2 key538968320_slice3 key538968320_sum key538968320_sign

private def poly105 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x14010001110000000c01000102000000040100001200000006001201000000000200120010000000040012000100000014001102000000000c00110110000000280011010100000008001100110000000c0011000200000006001003000000000c001002100000001800100201000000120010011100000012001001020000000600100012000000060002020000000006000201100000000c00020101000000060002001100000008000103000000001000010210000000300001020100000028000101110000001800010102000000080001001200000006000003100000000c000003010000001e0000021100000012000002020000001200000112) ++ (wordPoly (nat_lit 32) (nat_lit 0x14110001010000000411000011000000061100000200000006100201000000000210020010000000041002000100000014100102000000000c10010110000000281001010100000008100100110000000c1001000200000006100003000000000c1000021000000018100002010000001210000111000000121000010200000006100000120000000c01110100000000040111001000000008011100010000000a0110020000000006011001100000001401100101000000040110001100000006011000020000000c010102000000000c0101011000000018010101010000000c01010011000000040100030000000008010002100000001801000201) ++ wordPoly (nat_lit 5) (nat_lit 0xc11010100000000041101001000000008110100010000000a110002000000000611000110)))

private theorem key538968321_slice0 : cauchyMapAt8 538968321 c4Blocks d2c3Map = poly105 := (CompiledRows.c4Check 538968321).trans (by decide +kernel)

private def poly106 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x7100102000000000f100101010000000510000300000000171000020100000011100001020000000301110100000000030111001000000003011002000000000301100110000000070110010100000003011000110000000b010101100000000701000210000000070100011100000001001201000000000100120010000000070011020000000007001101100000000f0011010100000007001100110000000500100300000000050010021000000017001002010000000b001001110000001100100102000000050010001200000005000201100000000f000102100000000f0001011100000005000003100000000b000002110000000500000112) ++ wordPoly (nat_lit 4) (nat_lit 0x311010100000000031100020000000007110001010000000110020100))

private theorem key538968321_slice1 : cauchyMapAt8 538968321 P5Blocks negD2c2Map = poly106 := (CompiledRows.P5Check 538968321).trans (by decide +kernel)

private def poly107 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x311000200000000031100011000000007110001010000000311000011000000071001020000000007100101100000000f1001010100000007100100110000000b100002100000000b10000111000000030110020000000003011001100000000701100101000000030110001100000007010002010000000701000111000000070011020000000007001101100000000f0011010100000007001100110000000b001002100000000b001001110000000f000102010000000f000101110000000b00000211)

private theorem key538968321_slice2 : cauchyMapAt8 538968321 l5Blocks negL5Map = poly107 := (CompiledRows.l5Check 538968321).trans (by decide +kernel)

private theorem key538968321_slice3 : cauchyMapAt8 538968321 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968321).trans (by decide +kernel)

private def poly108 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x401100101000000030110001100000006011000020000000c0101020000000018010101010000000c010100110000000401000300000000100100020100000004010001110000000c0100010200000004010000120000000400120100000000040012000100000004001102000000000300110110000000080011010100000007001100110000000c001100020000000500100210000000050010011100000006000202000000000c000201010000000600020011000000080001030000000020000102010000000800010111000000180001010200000008000100120000000c00000301000000060000021100000012000002020000000c00000112) ++ wordPoly (nat_lit 20) (nat_lit 0x8110101000000000411010010000000081101000100000002110002000000000211000110000000041100010100000006110000020000000410020100000000021002001000000004100200010000000410010200000000041001011000000008100101010000000c10010002000000061000011100000006100000120000000801110100000000080111000100000002011002000000000101100110))

private theorem key538968321_sum : mergeRows8 32 [poly105, poly106, poly107, poly3] = poly108 := by decide +kernel

private theorem key538968321_sign : coefficientCheck8 poly108 = true := by decide +kernel

private theorem key538968321 : checkKey 538968321 = true :=
  checkSlices key538968321_slice0 key538968321_slice1 key538968321_slice2 key538968321_slice3 key538968321_sum key538968321_sign

private def poly109 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x4011100000000000a01100100000000040110001000000006011000010000000c010101000000000c010100100000000c0100020000000014010001100000000c01000101000000040100002000000008010000110000000200120000000000140011010000000008001100100000000c001100010000000c00100200000000120010011000000012001001010000000c00100011000000060002010000000006000200100000001800010200000000280001011000000018000101010000000800010020000000100001001100000006000003000000001e0000021000000012000002010000000c0000012000000024000001110000000600000021) ++ wordPoly (nat_lit 12) (nat_lit 0x4110100000000000a11000100000000041100001000000006110000010000000210020000000000141001010000000008100100100000000c100100010000000c10000200000000121000011000000012100001010000000c10000011))

private theorem key538968322_slice0 : cauchyMapAt8 538968322 c4Blocks d2c3Map = poly109 := (CompiledRows.c4Check 538968322).trans (by decide +kernel)

private def poly110 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x31100010000000007100101000000000b100002000000001110000101000000030110010000000003011000100000000701000110000000070011010000000007001100100000000b001002000000000b0010011000000011001001010000000b001000110000000f000101100000000b000002100000000b00000111)

private theorem key538968322_slice1 : cauchyMapAt8 538968322 P5Blocks negD2c2Map = poly110 := (CompiledRows.P5Check 538968322).trans (by decide +kernel)

private def poly111 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x3110001000000000311000010000000071001010000000007100100100000000b1000011000000003011001000000000301100010000000030100020000000007010001100000000301000020000000070011010000000007001100100000000b0010011000000007000102000000000f0001011000000007000100200000000b000002100000000b00000120)

private theorem key538968322_slice2 : cauchyMapAt8 538968322 l5Blocks negL5Map = poly111 := (CompiledRows.l5Check 538968322).trans (by decide +kernel)

private theorem key538968322_slice3 : cauchyMapAt8 538968322 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968322).trans (by decide +kernel)

private def poly112 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x611000001000000021002000000000004100101000000000c1001000100000006100001100000000c1000001100000004011100000000000201100100000000030110001000000006011000010000000c010101000000000c01010010000000080100020000000004010001100000000c0100010100000008010000110000000200120000000000040011010000000007001100100000000c00110001000000050010011000000006000201000000000600020010000000100001020000000008000101100000001800010101000000100001001100000006000003000000000600000210000000120000020100000018000001110000000600000021) ++ wordPoly (nat_lit 2) (nat_lit 0x4110100000000000211000100))

private theorem key538968322_sum : mergeRows8 32 [poly109, poly110, poly111, poly3] = poly112 := by decide +kernel

private theorem key538968322_sign : coefficientCheck8 poly112 = true := by decide +kernel

private theorem key538968322 : checkKey 538968322 = true :=
  checkSlices key538968322_slice0 key538968322_slice1 key538968322_slice2 key538968322_slice3 key538968322_sum key538968322_sign

private theorem batch46 : Checked [538968323] := checkedRun (by decide +kernel)

private def poly113 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8010002010000001001000102000000020100000300000002001210000000000200120100000000040012000100000008001111000000000c0011100100000008001102000000001c001101010000001000110002000000060010120000000012001011010000000c001010020000000c0010020100000012001001020000000600100003000000040002110000000004000210010000000800020101000000040002000200000004000112000000001c000111010000000c000110020000001000010201000000200001010200000004000100030000000c00001201000000180000110200000006000010030000000c000002020000000600000103) ++ (wordPoly (nat_lit 32) (nat_lit 0x4110002000000000e11000101000000081100000200000002100210000000000210020100000000041002000100000008100111000000000c1001100100000008100102000000001c100101010000001010010002000000061000120000000012100011010000000c100010020000000c10000201000000121000010200000006100000030000000401111000000000040111010000000008011100010000000401101100000000060110100100000004011002000000000e011001010000000801100002000000080101110000000008010110010000001001010101000000080101000200000002010012000000000e010011010000000601001002) ++ wordPoly (nat_lit 5) (nat_lit 0x4110110000000000411010100000000081101000100000004110011000000000611001001)))

private theorem key538968336_slice0 : cauchyMapAt8 538968336 c4Blocks d2c3Map = poly113 := (CompiledRows.c4Check 538968336).trans (by decide +kernel)

private def poly114 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x31100010100000007100101010000000b100002010000000b10000102000000030110010100000007010110010000000301001101000000030100100200000007001101010000000b001002010000000b00100102000000030002100100000007000111010000000700011002)

private theorem key538968336_slice1 : cauchyMapAt8 538968336 P5Blocks negD2c2Map = poly114 := (CompiledRows.P5Check 538968336).trans (by decide +kernel)

private def poly115 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x31100110000000003110010010000000311000101000000031100000200000007100111000000000710011001000000071001010100000007100100020000000b100011010000000b1000100200000003011011000000000301101001000000030110010100000003011000020000000301001101000000030100010200000007001111000000000700111001000000070011010100000007001100020000000b001011010000000b00101002000000070001110100000007000101020000000b00001102)

private theorem key538968336_slice2 : cauchyMapAt8 538968336 l5Blocks negL5Map = poly115 := (CompiledRows.l5Check 538968336).trans (by decide +kernel)

private theorem key538968336_slice3 : cauchyMapAt8 538968336 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968336).trans (by decide +kernel)

private def poly116 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x80101000200000002010012000000000601001101000000020100100200000008010002010000000c010001020000000201000003000000020012100000000002001201000000000400120001000000040011100100000008001102000000000c001101010000000800110002000000060010120000000006001011010000000600100102000000060010000300000004000211000000000800020101000000040002000200000004000112000000000c0001110100000004000110020000001000010201000000180001010200000004000100030000000c000012010000000c0000110200000006000010030000000c000002020000000600000103) ++ wordPoly (nat_lit 27) (nat_lit 0x411011000000000041101010000000008110100010000000211001001000000041100020000000006110001010000000411000002000000021002100000000002100201000000000410020001000000041001100100000008100102000000000c1001010100000008100100020000000610001200000000061000110100000006100001020000000610000003000000040111100000000004011101000000000801110001000000020110100100000004011002000000000601100101000000040110000200000008010111000000001001010101))

private theorem key538968336_sum : mergeRows8 32 [poly113, poly114, poly115, poly3] = poly116 := by decide +kernel

private theorem key538968336_sign : coefficientCheck8 poly116 = true := by decide +kernel

private theorem key538968336 : checkKey 538968336 = true :=
  checkSlices key538968336_slice0 key538968336_slice1 key538968336_slice2 key538968336_slice3 key538968336_sum key538968336_sign

private def poly117 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x1c0011010000000008001100100000002000110001000000120010110000000018001010010000000c00100200000000120010011000000024001001010000000c00100011000000120010000200000004000210000000000800020100000000040002001000000008000200010000001c000111000000000c00011010000000180001100100000010000102000000001800010110000000400001010100000020000100110000000c000100020000000c000012000000000c0000111000000030000011010000000c0000101100000012000010020000000c000002100000001800000201000000300000011100000012000001020000000c00000012) ++ (wordPoly (nat_lit 32) (nat_lit 0x101100000100000004100200000000000c100110000000001c1001010000000008100100100000002010010001000000121000110000000018100010010000000c10000200000000121000011000000024100001010000000c100000110000001210000002000000080111000000000006011010000000000e011001000000000401100010000000100110000100000008010110000000001001010100000000080101001000000010010100010000000e0100110000000006010010100000000c0100100100000008010002000000000c0100011000000020010001010000001001000011000000060100000200000004001200000000000c00111000) ++ wordPoly (nat_lit 4) (nat_lit 0x81101000000000006110010000000000e110001000000000411000010)))

private theorem key538968337_slice0 : cauchyMapAt8 538968337 c4Blocks d2c3Map = poly117 := (CompiledRows.c4Check 538968337).trans (by decide +kernel)

private def poly118 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x31100010000000007100101000000000b10000200000000171000010100000003011001000000000301100010000000070101100000000007010100100000000301001100000000030100101000000007010010010000000b010001100000000301000011000000070011010000000007001100100000000b001002000000000b0010011000000017001001010000000b0010001100000003000210000000000300020010000000070001110000000007000110100000000f00011001000000170001011000000007000100110000000b000011100000000b000010110000000b000002100000000b00000111)

private theorem key538968337_slice1 : cauchyMapAt8 538968337 P5Blocks negD2c2Map = poly118 := (CompiledRows.P5Check 538968337).trans (by decide +kernel)

private def poly119 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x31100100000000003110001000000000711000001000000071001100000000007100101000000000f100100010000000b1000110000000017100010010000000b100001100000000b100000110000000301101000000000030110010000000007011000010000000301001100000000030100101000000007010001010000000301000011000000070011100000000007001101000000000f001100010000000b0010110000000017001010010000000b001001100000000b00100011000000070001110000000007000110100000000f00010101000000070001001100000017000011010000000b000010110000000b00000111)

private theorem key538968337_slice2 : cauchyMapAt8 538968337 l5Blocks negL5Map = poly119 := (CompiledRows.l5Check 538968337).trans (by decide +kernel)

private theorem key538968337_slice3 : cauchyMapAt8 538968337 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968337).trans (by decide +kernel)

private def poly120 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x10100101000000004010010010000000801000200000000180100010100000008010000110000000601000002000000040012000000000004001110000000000c001101000000001000110001000000060010110000000005001001100000000c001001010000000b001000110000001200100002000000080002010000000008000200010000000c00011100000000030001101000000008000110010000001000010200000000300001010100000010000100110000000c000100020000000c0000120000000018000011010000000b0000101100000012000010020000001800000201000000180000011100000012000001020000000c00000012) ++ wordPoly (nat_lit 21) (nat_lit 0x8110100000000000211001000000000061100010000000004110000100000000811000001000000041002000000000004100110000000000c1001010000000008100100100000001010010001000000061000110000000006100001100000000c1000010100000012100000020000000801110000000000020110100000000006011001000000000801100001000000100101010000000010010100010000000601001100))

private theorem key538968337_sum : mergeRows8 32 [poly117, poly118, poly119, poly3] = poly120 := by decide +kernel

private theorem key538968337_sign : coefficientCheck8 poly120 = true := by decide +kernel

private theorem key538968337 : checkKey 538968337 = true :=
  checkSlices key538968337_slice0 key538968337_slice1 key538968337_slice2 key538968337_slice3 key538968337_sum key538968337_sign

private def poly121 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x81100000000000010100100000000000c1000100000000012100001000000000c10000010000000121000000100000008011000000000000801010000000000060100100000000010010001000000001001000010000000060100000100000010001100000000000c0010100000000012001001000000000c00100010000000120010000100000004000200000000000c00011000000000200001010000000020000100100000000c0001000100000018000011000000000c0000101000000012000010010000000c00000200000000300000011000000012000001010000000c000000200000001800000011)

private theorem key538968338_slice0 : cauchyMapAt8 538968338 c4Blocks d2c3Map = poly121 := (CompiledRows.c4Check 538968338).trans (by decide +kernel)

private def poly122 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xb10000100000000030100100000000003010000100000000b001001000000000b00100010000000070001100000000007000100100000000b000010100000000b00000110)

private theorem key538968338_slice1 : cauchyMapAt8 538968338 P5Blocks negD2c2Map = poly122 := (CompiledRows.P5Check 538968338).trans (by decide +kernel)

private def poly123 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x31100000000000007100100000000000b100010000000000b1000001000000003011000000000000301000100000000030100001000000007001100000000000b001010000000000b00100010000000070001010000000007000100100000000b000011000000000b000010100000000b000001100000000b00000020)

private theorem key538968338_slice2 : cauchyMapAt8 538968338 l5Blocks negL5Map = poly123 := (CompiledRows.l5Check 538968338).trans (by decide +kernel)

private theorem key538968338_slice3 : cauchyMapAt8 538968338 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968338).trans (by decide +kernel)

private def poly124 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x4110000000000000810010000000000061000010000000012100000010000000401100000000000080101000000000002010010000000000c0100010000000008010000100000000601000001000000080011000000000006001001000000000b00100010000000120010000100000004000200000000000400011000000000180001010000000010000100100000000c000100010000000c000011000000000b0000101000000012000010010000000c00000200000000180000011000000012000001010000001800000011)

private theorem key538968338_sum : mergeRows8 32 [poly121, poly122, poly123, poly3] = poly124 := by decide +kernel

private theorem key538968338_sign : coefficientCheck8 poly124 = true := by decide +kernel

private theorem key538968338 : checkKey 538968338 = true :=
  checkSlices key538968338_slice0 key538968338_slice1 key538968338_slice2 key538968338_slice3 key538968338_sum key538968338_sign

private theorem batch50 : Checked [538968339] := checkedRun (by decide +kernel)

private def poly125 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6100011000000000c1000100100000006100001010000000610000002000000020110100000000002011001000000000401100001000000040101100000000004010100010000000201002000000000020100110000000008010010010000000401000101000000040100000200000004001110000000000400110100000000080011000100000006001011000000000c0010100100000006001001010000000600100002000000020002100000000002000200010000000400012000000000040001110000000010000110010000000800010101000000080001000200000006000020010000000c000011010000000c000010020000000600000102) ++ wordPoly (nat_lit 6) (nat_lit 0x21100100000000002110001000000000411000001000000041001100000000004100101000000000810010001))

private theorem key538968352_slice0 : cauchyMapAt8 538968352 c4Blocks d2c3Map = poly125 := (CompiledRows.c4Check 538968352).trans (by decide +kernel)

private def poly126 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x510000101000000030100100100000005001001010000000700011001)

private theorem key538968352_slice1 : cauchyMapAt8 538968352 P5Blocks negD2c2Map = poly126 := (CompiledRows.P5Check 538968352).trans (by decide +kernel)

private theorem key538968352_slice2 : cauchyMapAt8 538968352 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538968352).trans (by decide +kernel)

private theorem key538968352_slice3 : cauchyMapAt8 538968352 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968352).trans (by decide +kernel)

private def poly127 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x410010100000000081001000100000006100011000000000c100010010000000610000002000000020110100000000002011001000000000401100001000000040101100000000004010100010000000201002000000000020100110000000004010010010000000401000101000000040100000200000004001110000000000400110100000000080011000100000006001011000000000c001010010000000600100002000000020002100000000002000200010000000400012000000000040001110000000008000110010000000800010101000000080001000200000006000020010000000c000011010000000c000010020000000600000102) ++ wordPoly (nat_lit 4) (nat_lit 0x211001000000000021100010000000004110000010000000410011000))

private theorem key538968352_sum : mergeRows8 32 [poly125, poly126, poly3, poly3] = poly127 := by decide +kernel

private theorem key538968352_sign : coefficientCheck8 poly127 = true := by decide +kernel

private theorem key538968352 : checkKey 538968352 = true :=
  checkSlices key538968352_slice0 key538968352_slice1 key538968352_slice2 key538968352_slice3 key538968352_sum key538968352_sign

private def poly128 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x41100000000000008100100000000000c10001000000000061000010000000006100000100000000c1000000100000004011000000000000401010000000000080100100000000004010001000000000401000010000000080100000100000008001100000000000c00101000000000060010010000000006001000100000000c001000010000000200020000000000100001100000000008000101000000000800010010000000100001000100000006000020000000000c000011000000000c00001010000000180000100100000006000001100000000c000001010000001200000011)

private theorem key538968353_slice0 : cauchyMapAt8 538968353 c4Blocks d2c3Map = poly128 := (CompiledRows.c4Check 538968353).trans (by decide +kernel)

private def poly129 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x5100001000000000301001000000000030100001000000005001001000000000500100010000000070001100000000007000100100000000b000010100000000500000110)

private theorem key538968353_slice1 : cauchyMapAt8 538968353 P5Blocks negD2c2Map = poly129 := (CompiledRows.P5Check 538968353).trans (by decide +kernel)

private theorem key538968353_slice2 : cauchyMapAt8 538968353 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538968353).trans (by decide +kernel)

private theorem key538968353_slice3 : cauchyMapAt8 538968353 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968353).trans (by decide +kernel)

private def poly130 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x41100000000000008100100000000000c1000100000000006100000100000000c100000010000000401100000000000040101000000000004010010000000000401000100000000080100000100000008001100000000000c001010000000000c00100001000000020002000000000008000110000000000800010100000000100001000100000006000020000000000c0000110000000018000010010000000c000001010000001200000011)

private theorem key538968353_sum : mergeRows8 32 [poly128, poly129, poly3, poly3] = poly130 := by decide +kernel

private theorem key538968353_sign : coefficientCheck8 poly130 = true := by decide +kernel

private theorem key538968353 : checkKey 538968353 = true :=
  checkSlices key538968353_slice0 key538968353_slice1 key538968353_slice2 key538968353_slice3 key538968353_sum key538968353_sign

private theorem batch53 : Checked [538968354] := checkedRun (by decide +kernel)

private def poly131 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x220000200000000042000010100000002200000020000000410110100000000041011000100000004101002000000000810100101000000041010000200000004100102000000000c10010101000000041001000200000002100003000000000a100002010000000a1000010200000002100000030000000200210100000000020021000100000002002002000000000400200101000000020020000200000004001102000000000c00110101000000040011000200000002001003000000000a001002010000000a00100102000000020010000300000006000102010000000600010102000000020000030100000006000002020000000200000103) ++ wordPoly (nat_lit 2) (nat_lit 0x2200101000000000220010001))

private theorem key538968576_slice0 : cauchyMapAt8 538968576 c4Blocks d2c3Map = poly131 := (CompiledRows.c4Check 538968576).trans (by decide +kernel)

private def poly132 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31001010100000003100002010000000310000102000000030011010100000003001002010000000300100102)

private theorem key538968576_slice1 : cauchyMapAt8 538968576 P5Blocks negD2c2Map = poly132 := (CompiledRows.P5Check 538968576).trans (by decide +kernel)

private def poly133 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x1200002000000000320000101000000012000000200000003101002000000000710100101000000031010000200000003100002010000000310000102000000010020020000000003002001010000000100200002000000030010020100000003001001020000000100000202)

private theorem key538968576_slice2 : cauchyMapAt8 538968576 l5Blocks negL5Map = poly133 := (CompiledRows.l5Check 538968576).trans (by decide +kernel)

private theorem key538968576_slice3 : cauchyMapAt8 538968576 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968576).trans (by decide +kernel)

private def poly134 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x220010100000000022001000100000004101101000000000410110001000000041001020000000008100101010000000410010002000000021000030000000002100002010000000210000102000000021000000300000002002101000000000200210001000000040011020000000008001101010000000400110002000000020010030000000002001002010000000200100102000000020010000300000006000102010000000600010102000000020000030100000004000002020000000200000103)

private theorem key538968576_sum : mergeRows8 32 [poly131, poly132, poly133, poly3] = poly134 := by decide +kernel

private theorem key538968576_sign : coefficientCheck8 poly134 = true := by decide +kernel

private theorem key538968576 : checkKey 538968576 = true :=
  checkSlices key538968576_slice0 key538968576_slice1 key538968576_slice2 key538968576_slice3 key538968576_sum key538968576_sign

private def poly135 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x410110000000000081010010000000008101000010000000c10010100000000041001001000000008100100010000000a1000020000000006100001100000001410000101000000041000001100000006100000020000000200210000000000040020010000000004002000010000000c00110100000000040011001000000008001100010000000a001002000000000600100110000000140010010100000004001000110000000600100002000000060001020000000006000101100000000c000101010000000600010011000000020000030000000004000002100000000c000002010000000a0000011100000006000001020000000200000012) ++ wordPoly (nat_lit 3) (nat_lit 0x22001000000000004200001000000000420000001))

private theorem key538968577_slice0 : cauchyMapAt8 538968577 c4Blocks d2c3Map = poly135 := (CompiledRows.c4Check 538968577).trans (by decide +kernel)

private def poly136 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x31001010000000003100002000000000710000101000000030011010000000003001100100000000300100200000000030010011000000007001001010000000300100011000000050001011000000003000002100000000300000111)

private theorem key538968577_slice1 : cauchyMapAt8 538968577 P5Blocks negD2c2Map = poly136 := (CompiledRows.P5Check 538968577).trans (by decide +kernel)

private def poly137 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x320000100000000032000000100000007101001000000000710100001000000031000020000000003100001100000000710000101000000031000001100000003002001000000000300200001000000030010020000000003001001100000000700100101000000030010001100000003000002010000000300000111)

private theorem key538968577_slice2 : cauchyMapAt8 538968577 l5Blocks negL5Map = poly137 := (CompiledRows.l5Check 538968577).trans (by decide +kernel)

private theorem key538968577_slice3 : cauchyMapAt8 538968577 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968577).trans (by decide +kernel)

private def poly138 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x220010000000000041011000000000008100101000000000410010010000000081001000100000002100002000000000210000110000000041000010100000006100000020000000200210000000000080011010000000008001100010000000200100200000000010010011000000004001001010000000300100011000000060010000200000006000102000000000c00010101000000060001001100000002000003000000000800000201000000020000011100000006000001020000000200000012)

private theorem key538968577_sum : mergeRows8 32 [poly135, poly136, poly137, poly3] = poly138 := by decide +kernel

private theorem key538968577_sign : coefficientCheck8 poly138 = true := by decide +kernel

private theorem key538968577 : checkKey 538968577 = true :=
  checkSlices key538968577_slice0 key538968577_slice1 key538968577_slice2 key538968577_slice3 key538968577_sum key538968577_sign

private def poly139 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x220000000000000041010000000000004100100000000000a1000010000000004100000100000000610000001000000020020000000000004001100000000000a00100100000000040010001000000006001000010000000600010100000000060001001000000006000002000000000a00000110000000060000010100000002000000200000000400000011)

private theorem key538968578_slice0 : cauchyMapAt8 538968578 c4Blocks d2c3Map = poly139 := (CompiledRows.c4Check 538968578).trans (by decide +kernel)

private def poly140 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000030010010000000003001000100000000300000110)

private theorem key538968578_slice1 : cauchyMapAt8 538968578 P5Blocks negD2c2Map = poly140 := (CompiledRows.P5Check 538968578).trans (by decide +kernel)

private def poly141 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x120000000000000031010000000000003100001000000000310000010000000010020000000000003001001000000000300100010000000010000020000000003000001100000000100000020)

private theorem key538968578_slice2 : cauchyMapAt8 538968578 l5Blocks negL5Map = poly141 := (CompiledRows.l5Check 538968578).trans (by decide +kernel)

private theorem key538968578_slice3 : cauchyMapAt8 538968578 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968578).trans (by decide +kernel)

private def poly142 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x410010000000000021000010000000006100000010000000400110000000000020010010000000003001000100000000600100001000000060001010000000006000100100000000400000200000000020000011000000006000001010000000400000011)

private theorem key538968578_sum : mergeRows8 32 [poly139, poly140, poly141, poly3] = poly142 := by decide +kernel

private theorem key538968578_sign : coefficientCheck8 poly142 = true := by decide +kernel

private theorem key538968578 : checkKey 538968578 = true :=
  checkSlices key538968578_slice0 key538968578_slice1 key538968578_slice2 key538968578_slice3 key538968578_sum key538968578_sign

private theorem batch57 : Checked [538968579] := checkedRun (by decide +kernel)

private def poly143 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x22000010000000002200000010000000410100100000000041010000100000002100110000000000210010100000000041001000100000002100011000000000410001001000000021000020000000008100001010000000410000002000000020020010000000002002000010000000200111000000000020011010000000004001100010000000200101100000000040010100100000002001002000000000800100101000000040010000200000002000111000000000200011001000000040001010100000002000100020000000400001101000000020000100200000002000002010000000400000102)

private theorem key538968592_slice0 : cauchyMapAt8 538968592 c4Blocks d2c3Map = poly143 := (CompiledRows.c4Check 538968592).trans (by decide +kernel)

private def poly144 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x31000010100000003001001010000000100011001)

private theorem key538968592_slice1 : cauchyMapAt8 538968592 P5Blocks negD2c2Map = poly144 := (CompiledRows.P5Check 538968592).trans (by decide +kernel)

private theorem key538968592_slice2 : cauchyMapAt8 538968592 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538968592).trans (by decide +kernel)

private theorem key538968592_slice3 : cauchyMapAt8 538968592 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968592).trans (by decide +kernel)

private def poly145 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x2200001000000000220000001000000041010010000000004101000010000000210011000000000021001010000000004100100010000000210001100000000041000100100000002100002000000000410000101000000041000000200000002002001000000000200200001000000020011100000000002001101000000000400110001000000020010110000000004001010010000000200100200000000040010010100000004001000020000000200011100000000040001010100000002000100020000000400001101000000020000100200000002000002010000000400000102)

private theorem key538968592_sum : mergeRows8 32 [poly143, poly144, poly3, poly3] = poly145 := by decide +kernel

private theorem key538968592_sign : coefficientCheck8 poly145 = true := by decide +kernel

private theorem key538968592 : checkKey 538968592 = true :=
  checkSlices key538968592_slice0 key538968592_slice1 key538968592_slice2 key538968592_slice3 key538968592_sum key538968592_sign

private def poly146 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x22000000000000004101000000000000410010000000000041000100000000008100001000000000410000010000000081000000100000002002000000000000400110000000000040010100000000008001001000000000400100010000000080010000100000002000110000000000400010100000000020001001000000004000100010000000400001100000000020000101000000004000010010000000200000200000000040000011000000008000001010000000600000011)

private theorem key538968593_slice0 : cauchyMapAt8 538968593 c4Blocks d2c3Map = poly146 := (CompiledRows.c4Check 538968593).trans (by decide +kernel)

private def poly147 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x310000100000000030010010000000003001000100000000100011000000000010001001000000001000010100000000300000110)

private theorem key538968593_slice1 : cauchyMapAt8 538968593 P5Blocks negD2c2Map = poly147 := (CompiledRows.P5Check 538968593).trans (by decide +kernel)

private theorem key538968593_slice2 : cauchyMapAt8 538968593 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538968593).trans (by decide +kernel)

private theorem key538968593_slice3 : cauchyMapAt8 538968593 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538968593).trans (by decide +kernel)

private def poly148 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x220000000000000041010000000000004100100000000000410001000000000041000010000000004100000100000000810000001000000020020000000000004001100000000000400101000000000040010010000000008001000010000000400010100000000040001000100000004000011000000000400001001000000020000020000000008000001010000000600000011)

private theorem key538968593_sum : mergeRows8 32 [poly146, poly147, poly3, poly3] = poly148 := by decide +kernel

private theorem key538968593_sign : coefficientCheck8 poly148 = true := by decide +kernel

private theorem key538968593 : checkKey 538968593 = true :=
  checkSlices key538968593_slice0 key538968593_slice1 key538968593_slice2 key538968593_slice3 key538968593_sum key538968593_sign

private theorem batch60 : Checked [538968594] := checkedRun (by decide +kernel)

private def poly149 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x202100200000000060210010100000002021000020000000602000201000000060200010200000004011102000000000c01110101000000040111000200000004011003000000001401100201000000140110010200000004011000030000000c010102010000000c0101010200000008010003010000001801000202000000080100010300000002001103000000000a001102010000000a00110102000000020011000300000006001003010000000c00100202000000060010010300000004000103010000000c00010202000000040001010300000006000003020000000600000203)

private theorem key538972160_slice0 : cauchyMapAt8 538972160 c4Blocks d2c3Map = poly149 := (CompiledRows.c4Check 538972160).trans (by decide +kernel)

private def poly150 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x1021001010000000301110101000000070110020100000007011001020000000300110201000000030011010200000005001003010000000b001002020000000500100103)

private theorem key538972160_slice1 : cauchyMapAt8 538972160 P5Blocks negD2c2Map = poly150 := (CompiledRows.P5Check 538972160).trans (by decide +kernel)

private def poly151 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x70110020100000007011001020000000701000202000000030011020100000003001101020000000300010202)

private theorem key538972160_slice2 : cauchyMapAt8 538972160 l5Blocks negL5Map = poly151 := (CompiledRows.l5Check 538972160).trans (by decide +kernel)

private theorem key538972160_slice3 : cauchyMapAt8 538972160 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972160).trans (by decide +kernel)

private def poly152 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x202100200000000040210010100000002021000020000000602000201000000060200010200000004011102000000000801110101000000040111000200000004011003000000000401100201000000040110010200000004011000030000000c010102010000000c01010102000000080100030100000010010002020000000801000103000000020011030000000002001102010000000200110102000000020011000300000004000103010000000800010202000000040001010300000006000003020000000600000203)

private theorem key538972160_sum : mergeRows8 32 [poly149, poly150, poly151, poly3] = poly152 := by decide +kernel

private theorem key538972160_sign : coefficientCheck8 poly152 = true := by decide +kernel

private theorem key538972160 : checkKey 538972160 = true :=
  checkSlices key538972160_slice0 key538972160_slice1 key538972160_slice2 key538972160_slice3 key538972160_sum key538972160_sign

private def poly153 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc010102000000000c0101011000000018010101010000000c010100110000000801000300000000100100021000000030010002010000002801000111000000180100010200000008010000120000000a00110200000000060011011000000014001101010000000400110011000000060011000200000006001003000000000c00100210000000180010020100000012001001110000001200100102000000060010001200000004000103000000000800010210000000180001020100000014000101110000000c00010102000000040001001200000006000003100000000c000003010000001e0000021100000012000002020000001200000112) ++ wordPoly (nat_lit 15) (nat_lit 0x60210010000000002021000100000000402100001000000060200020000000006020001100000000c0200010100000006020000110000000c011101000000000401110010000000080111000100000014011002000000000c01100110000000280110010100000008011000110000000c01100002))

private theorem key538972161_slice0 : cauchyMapAt8 538972161 c4Blocks d2c3Map = poly153 := (CompiledRows.c4Check 538972161).trans (by decide +kernel)

private def poly154 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x1021001000000000102100010000000050200011000000003011101000000000301110010000000070110020000000007011001100000000f0110010100000007011000110000000b010101100000000f010002100000000f0100011100000003001102000000000300110110000000070011010100000003001100110000000500100300000000050010021000000017001002010000000b00100111000000110010010200000005001000120000000700010210000000070001011100000005000003100000000b000002110000000500000112)

private theorem key538972161_slice1 : cauchyMapAt8 538972161 P5Blocks negD2c2Map = poly154 := (CompiledRows.P5Check 538972161).trans (by decide +kernel)

private def poly155 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x70110020000000007011001100000000f0110010100000007011000110000000f010002010000000f0100011100000003001102000000000300110110000000070011010100000003001100110000000b001002100000000b00100111000000070001020100000007000101110000000b00000211)

private theorem key538972161_slice2 : cauchyMapAt8 538972161 l5Blocks negL5Map = poly155 := (CompiledRows.l5Check 538972161).trans (by decide +kernel)

private theorem key538972161_slice3 : cauchyMapAt8 538972161 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972161).trans (by decide +kernel)

private def poly156 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6020000110000000801110100000000080111000100000004011002000000000301100110000000080110010100000007011000110000000c011000020000000c0101020000000018010101010000000c010100110000000801000300000000200100020100000008010001110000001801000102000000080100001200000002001102000000000100110110000000040011010100000003001100110000000600110002000000050010021000000005001001110000000400010300000000100001020100000004000101110000000c0001010200000004000100120000000c00000301000000060000021100000012000002020000000c00000112) ++ wordPoly (nat_lit 4) (nat_lit 0x402100100000000040210000100000006020002000000000c02000101))

private theorem key538972161_sum : mergeRows8 32 [poly153, poly154, poly155, poly3] = poly156 := by decide +kernel

private theorem key538972161_sign : coefficientCheck8 poly156 = true := by decide +kernel

private theorem key538972161 : checkKey 538972161 = true :=
  checkSlices key538972161_slice0 key538972161_slice1 key538972161_slice2 key538972161_slice3 key538972161_sum key538972161_sign

private def poly157 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x202100000000000060200010000000006020000100000000401110000000000140110010000000008011000100000000c011000010000000c010101000000000c01010010000000180100020000000028010001100000001801000101000000080100002000000010010000110000000a00110100000000040011001000000006001100010000000c00100200000000120010011000000012001001010000000c001000110000000c0001020000000014000101100000000c000101010000000400010020000000080001001100000006000003000000001e0000021000000012000002010000000c0000012000000024000001110000000600000021)

private theorem key538972162_slice0 : cauchyMapAt8 538972162 c4Blocks d2c3Map = poly157 := (CompiledRows.c4Check 538972162).trans (by decide +kernel)

private def poly158 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x70110010000000007011000100000000f01000110000000030011010000000003001100100000000b001002000000000b0010011000000011001001010000000b0010001100000007000101100000000b000002100000000b00000111)

private theorem key538972162_slice1 : cauchyMapAt8 538972162 P5Blocks negD2c2Map = poly158 := (CompiledRows.P5Check 538972162).trans (by decide +kernel)

private def poly159 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x701100100000000070110001000000007010002000000000f010001100000000701000020000000030011010000000003001100100000000b001001100000000300010200000000070001011000000003000100200000000b000002100000000b00000120)

private theorem key538972162_slice2 : cauchyMapAt8 538972162 l5Blocks negL5Map = poly159 := (CompiledRows.l5Check 538972162).trans (by decide +kernel)

private theorem key538972162_slice3 : cauchyMapAt8 538972162 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972162).trans (by decide +kernel)

private def poly160 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x202100000000000060200010000000006020000100000000401110000000000040110010000000007011000100000000c011000010000000c010101000000000c0101001000000010010002000000000801000110000000180100010100000010010000110000000200110100000000030011001000000006001100010000000500100110000000080001020000000004000101100000000c00010101000000080001001100000006000003000000000600000210000000120000020100000018000001110000000600000021)

private theorem key538972162_sum : mergeRows8 32 [poly157, poly158, poly159, poly3] = poly160 := by decide +kernel

private theorem key538972162_sign : coefficientCheck8 poly160 = true := by decide +kernel

private theorem key538972162 : checkKey 538972162 = true :=
  checkSlices key538972162_slice0 key538972162_slice1 key538972162_slice2 key538972162_slice3 key538972162_sum key538972162_sign

private theorem batch64 : Checked [538972163] := checkedRun (by decide +kernel)

private def poly161 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x801011100000000080101100100000018010101010000000c0101000200000004010012000000001c010011010000000c0100100200000018010002010000003001000102000000080100000300000004001111000000000600111001000000060011020000000014001101010000000a00110002000000060010120000000012001011010000000c0010100200000012001002010000001800100102000000060010000300000002000112000000000e0001110100000006000110020000000c00010201000000180001010200000004000100030000000c000012010000001800001102000000060000100300000012000002020000000c00000103) ++ wordPoly (nat_lit 15) (nat_lit 0x20210100000000004021001000000000602100001000000040200110000000004020010010000000c020001010000000602000002000000040111100000000008011101000000000c0111000100000008011011000000000c011010010000000c0110020000000028011001010000001401100002))

private theorem key538972176_slice0 : cauchyMapAt8 538972176 c4Blocks d2c3Map = poly161 := (CompiledRows.c4Check 538972176).trans (by decide +kernel)

private def poly162 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x102100001000000030200100100000003011100010000000f0110010100000007011000020000000701011001000000070100110100000007010010020000000700110101000000030011000200000011001002010000001700100102000000050010000300000003000111010000000300011002)

private theorem key538972176_slice1 : cauchyMapAt8 538972176 P5Blocks negD2c2Map = poly162 := (CompiledRows.P5Check 538972176).trans (by decide +kernel)

private def poly163 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x70110110000000007011010010000000f01100101000000070110000200000007010011010000000f0100010200000003001111000000000300111001000000070011010100000003001100020000000b001011010000000b00101002000000030001110100000007000101020000000b00001102)

private theorem key538972176_slice2 : cauchyMapAt8 538972176 l5Blocks negL5Map = poly163 := (CompiledRows.l5Check 538972176).trans (by decide +kernel)

private theorem key538972176_slice3 : cauchyMapAt8 538972176 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972176).trans (by decide +kernel)

private def poly164 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x801110100000000080111000100000004011010010000000c0110020000000008011001010000000401100002000000080101110000000018010101010000000c0101000200000004010012000000000c0100110100000004010010020000001801000201000000200100010200000008010000030000000200111001000000060011020000000004001101010000000200110002000000060010120000000006001011010000000200011200000000060001110100000002000110020000000c00010201000000100001010200000004000100030000000c000012010000000c00001102000000060000100300000012000002020000000c00000103) ++ wordPoly (nat_lit 7) (nat_lit 0x2021010000000000402100100000000040210000100000004020011000000000c0200010100000006020000020000000401111000))

private theorem key538972176_sum : mergeRows8 32 [poly161, poly162, poly163, poly3] = poly164 := by decide +kernel

private theorem key538972176_sign : coefficientCheck8 poly164 = true := by decide +kernel

private theorem key538972176 : checkKey 538972176 = true :=
  checkSlices key538972176_slice0 key538972176_slice1 key538972176_slice2 key538972176_slice3 key538972176_sum key538972176_sign

private def poly165 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x600100010100000028010000110000001801000002000000060011100000000014001101000000000600110010000000140011000100000012001011000000001800101001000000120010020000000018001001100000003000100101000000120010001100000012001000020000000e0001110000000006000110100000000c000110010000000c000102000000001000010110000000300001010100000014000100110000000c000100020000000c000012000000000c0000111000000030000011010000000c000010110000001200001002000000120000021000000024000002010000003c0000011100000024000001020000001200000012) ++ wordPoly (nat_lit 19) (nat_lit 0x60210000000000004020010000000000c0200010000000006020000100000000c020000010000000c011100000000000c0110100000000028011001000000000c011000100000002801100001000000080101100000000018010101000000000c0101001000000018010100010000001c010011000000000c01001010000000180100100100000018010002000000002001000110))

private theorem key538972177_slice0 : cauchyMapAt8 538972177 c4Blocks d2c3Map = poly165 := (CompiledRows.c4Check 538972177).trans (by decide +kernel)

private def poly166 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x1021000000000000302001000000000050200001000000003011100000000000f0110010000000007011000100000000f0110000100000007010110000000000b01010010000000070100110000000007010010100000000f010010010000001f010001100000000f0100001100000007001101000000000300110010000000070011000100000011001002000000000b001001100000002f001001010000000b0010001100000011001000020000000300011100000000030001101000000007000110010000000f0001011000000007000100110000000b000011100000000b00001011000000110000021000000017000001110000000500000012)

private theorem key538972177_slice1 : cauchyMapAt8 538972177 P5Blocks negD2c2Map = poly166 := (CompiledRows.P5Check 538972177).trans (by decide +kernel)

private def poly167 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0x7011010000000000f0110010000000007011000100000000f01100001000000070100110000000007010010100000001f010001010000000f0100001100000003001110000000000700110100000000030011001000000007001100010000000b00101100000000170010100100000017001001100000000b00100011000000030001110000000003000110100000000f00010101000000070001001100000017000011010000000b000010110000001700000111)

private theorem key538972177_slice2 : cauchyMapAt8 538972177 l5Blocks negL5Map = poly167 := (CompiledRows.l5Check 538972177).trans (by decide +kernel)

private theorem key538972177_slice3 : cauchyMapAt8 538972177 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972177).trans (by decide +kernel)

private def poly168 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x801100001000000180101010000000018010100010000000c01001100000000030100101000000008010010010000001801000200000000400100010100000008010000110000001801000002000000020011100000000004001101000000000100110010000000040011000100000006001011000000000b0010011000000005001000110000000600011100000000010001101000000004000110010000000c00010200000000200001010100000004000100110000000c000100020000000c0000120000000018000011010000000b00001011000000120000100200000024000002010000000c0000011100000024000001020000000c00000012) ++ wordPoly (nat_lit 7) (nat_lit 0x4021000000000000c020001000000000c020000010000000801110000000000040110100000000008011001000000000301100010))

private theorem key538972177_sum : mergeRows8 32 [poly165, poly166, poly167, poly3] = poly168 := by decide +kernel

private theorem key538972177_sign : coefficientCheck8 poly168 = true := by decide +kernel

private theorem key538972177 : checkKey 538972177 = true :=
  checkSlices key538972177_slice0 key538972177_slice1 key538972177_slice2 key538972177_slice3 key538972177_sum key538972177_sign

private def poly169 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x60200000000000014011000000000000c010100000000000c010010000000003001000100000000280100001000000018010000010000000a001100000000000c001010000000001800100100000000120010001000000012001000010000000600011000000000180001010000000014000100100000000c0001000100000018000011000000000c00001010000000120000100100000012000002000000003c0000011000000024000001010000000c000000200000002400000011)

private theorem key538972178_slice0 : cauchyMapAt8 538972178 c4Blocks d2c3Map = poly169 := (CompiledRows.c4Check 538972178).trans (by decide +kernel)

private def poly170 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x70110000000000007010010000000000f01000010000000030011000000000017001001000000000b001000100000001100100001000000030001100000000007000100100000000b0000101000000017000001100000000b00000011)

private theorem key538972178_slice1 : cauchyMapAt8 538972178 P5Blocks negD2c2Map = poly170 := (CompiledRows.P5Check 538972178).trans (by decide +kernel)

private def poly171 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x7011000000000000f010001000000000f0100001000000003001100000000000b001010000000000b00100010000000070001010000000007000100100000000b000011000000000b0000101000000017000001100000000b00000020)

private theorem key538972178_slice2 : cauchyMapAt8 538972178 l5Blocks negL5Map = poly171 := (CompiledRows.l5Check 538972178).trans (by decide +kernel)

private theorem key538972178_slice3 : cauchyMapAt8 538972178 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972178).trans (by decide +kernel)

private def poly172 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x60200000000000004011000000000000c010100000000000401001000000000200100010000000008010000100000001801000001000000020011000000000005001000100000000200011000000000100001010000000004000100100000000c000100010000000c000011000000000b00001010000000120000100100000012000002000000000c0000011000000024000001010000001800000011)

private theorem key538972178_sum : mergeRows8 32 [poly169, poly170, poly171, poly3] = poly172 := by decide +kernel

private theorem key538972178_sign : coefficientCheck8 poly172 = true := by decide +kernel

private theorem key538972178 : checkKey 538972178 = true :=
  checkSlices key538972178_slice0 key538972178_slice1 key538972178_slice2 key538972178_slice3 key538972178_sum key538972178_sign

private theorem batch68 : Checked [538972179] := checkedRun (by decide +kernel)

private def poly173 : Poly8 := wordPoly (nat_lit 31) (nat_lit 0x20210000000000004020010000000000602000001000000040111000000000008011010000000000c01100100000000140110000100000008010110000000000c01010001000000040100200000000008010011000000001c0100100100000018010001010000001801000002000000040011100000000006001101000000000a001100010000000c00101100000000120010100100000012001001010000000c00100002000000020001200000000004000111000000000e000110010000000c000101010000000c0001000200000006000020010000001800001101000000180000100200000012000001020000000600000003)

private theorem key538972192_slice0 : cauchyMapAt8 538972192 c4Blocks d2c3Map = poly173 := (CompiledRows.c4Check 538972192).trans (by decide +kernel)

private def poly174 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x7011000010000000701001001000000030011000100000011001001010000000b001000020000000300011001)

private theorem key538972192_slice1 : cauchyMapAt8 538972192 P5Blocks negD2c2Map = poly174 := (CompiledRows.P5Check 538972192).trans (by decide +kernel)

private def poly175 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x701101000000000070110000100000007010010010000000701000002000000030011100000000003001100010000000b00101001000000030001100100000003000100020000000b00001002)

private theorem key538972192_slice2 : cauchyMapAt8 538972192 l5Blocks negL5Map = poly175 := (CompiledRows.l5Check 538972192).trans (by decide +kernel)

private theorem key538972192_slice3 : cauchyMapAt8 538972192 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972192).trans (by decide +kernel)

private def poly176 : Poly8 := wordPoly (nat_lit 27) (nat_lit 0x2021000000000000402001000000000060200000100000004011100000000000c01100100000000040110000100000008010110000000000c01010001000000040100200000000008010011000000000c0100100100000018010001010000001001000002000000060011010000000002001100010000000c0010110000000006001010010000000200012000000000040001110000000006000110010000000c000101010000000800010002000000060000200100000018000011010000000c0000100200000012000001020000000600000003)

private theorem key538972192_sum : mergeRows8 32 [poly173, poly174, poly175, poly3] = poly176 := by decide +kernel

private theorem key538972192_sign : coefficientCheck8 poly176 = true := by decide +kernel

private theorem key538972192 : checkKey 538972192 = true :=
  checkSlices key538972192_slice0 key538972192_slice1 key538972192_slice2 key538972192_slice3 key538972192_sum key538972192_sign

private def poly177 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x60200000000000014011000000000000c010100000000001c010010000000001801000100000000100100001000000030010000010000000a00110000000000120010100000000012001001000000000c0010001000000018001000010000000e000110000000000c0001010000000008000100100000001800010001000000060000200000000018000011000000000c000010100000003000001001000000120000011000000024000001010000001e000000110000001200000002)

private theorem key538972193_slice0 : cauchyMapAt8 538972193 c4Blocks d2c3Map = poly177 := (CompiledRows.c4Check 538972193).trans (by decide +kernel)

private def poly178 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x70110000000000007010010000000000f010000100000000300110000000000110010010000000005001000100000001700100001000000030001100000000007000100100000000b0000101000000011000001100000000b00000011)

private theorem key538972193_slice1 : cauchyMapAt8 538972193 P5Blocks negD2c2Map = poly178 := (CompiledRows.P5Check 538972193).trans (by decide +kernel)

private def poly179 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x70110000000000007010010000000000f0100000100000003001100000000000b001010000000000b001000100000000300011000000000070001000100000017000010010000000b00000011)

private theorem key538972193_slice2 : cauchyMapAt8 538972193 l5Blocks negL5Map = poly179 := (CompiledRows.l5Check 538972193).trans (by decide +kernel)

private theorem key538972193_slice3 : cauchyMapAt8 538972193 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972193).trans (by decide +kernel)

private def poly180 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x60200000000000004011000000000000c010100000000000c010010000000001801000100000000200100000100000002001100000000000600101000000000050010001000000006000110000000000c000101000000001000010001000000060000200000000018000011000000001800001001000000240000010100000006000000110000001200000002)

private theorem key538972193_sum : mergeRows8 32 [poly177, poly178, poly179, poly3] = poly180 := by decide +kernel

private theorem key538972193_sign : coefficientCheck8 poly180 = true := by decide +kernel

private theorem key538972193 : checkKey 538972193 = true :=
  checkSlices key538972193_slice0 key538972193_slice1 key538972193_slice2 key538972193_slice3 key538972193_sum key538972193_sign

private def poly181 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x18010000000000000c001000000000000c00010000000000180000100000000012000001000000001e000000100000001200000001)

private theorem key538972194_slice0 : cauchyMapAt8 538972194 c4Blocks d2c3Map = poly181 := (CompiledRows.c4Check 538972194).trans (by decide +kernel)

private def poly182 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb001000000000000b00000010)

private theorem key538972194_slice1 : cauchyMapAt8 538972194 P5Blocks negD2c2Map = poly182 := (CompiledRows.P5Check 538972194).trans (by decide +kernel)

private def poly183 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x70100000000000003000100000000000b000010000000000b00000010)

private theorem key538972194_slice2 : cauchyMapAt8 538972194 l5Blocks negL5Map = poly183 := (CompiledRows.l5Check 538972194).trans (by decide +kernel)

private theorem key538972194_slice3 : cauchyMapAt8 538972194 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972194).trans (by decide +kernel)

private def poly184 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x100100000000000008000100000000000c00001000000000120000010000000006000000100000001200000001)

private theorem key538972194_sum : mergeRows8 32 [poly181, poly182, poly183, poly3] = poly184 := by decide +kernel

private theorem key538972194_sign : coefficientCheck8 poly184 = true := by decide +kernel

private theorem key538972194 : checkKey 538972194 = true :=
  checkSlices key538972194_slice0 key538972194_slice1 key538972194_slice2 key538972194_slice3 key538972194_sum key538972194_sign

private theorem batch72 : Checked [538972195, 538972208, 538972209, 538972210] := checkedRun (by decide +kernel)

private def poly185 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x81010000200000004100102000000000c1001010100000004100100020000000410000300000000141000020100000014100001020000000410000003000000040120010000000004012000010000000801100200000000180110010100000008011000020000000c010002010000000c010001020000000400210100000000040021000100000008002002000000001000200101000000080020000200000008001102000000001800110101000000080011000200000008001003000000002800100201000000280010010200000008001000030000000c000102010000000c00010102000000080000030100000018000002020000000800000103) ++ wordPoly (nat_lit 9) (nat_lit 0x411100100000000041110000100000004110002000000000c1100010100000004110000020000000410110100000000041011000100000008101002000000001010100101))

private theorem key538972416_slice0 : cauchyMapAt8 538972416 c4Blocks d2c3Map = poly185 := (CompiledRows.c4Check 538972416).trans (by decide +kernel)

private def poly186 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x311000101000000031001010100000007100002010000000710000102000000070110010100000007001101010000000f001002010000000f00100102)

private theorem key538972416_slice1 : cauchyMapAt8 538972416 P5Blocks negD2c2Map = poly186 := (CompiledRows.P5Check 538972416).trans (by decide +kernel)

private def poly187 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x7101002000000000f1010010100000007101000020000000710000201000000071000010200000007002002000000000f0020010100000007002000020000000f001002010000000f001001020000000700000202)

private theorem key538972416_slice2 : cauchyMapAt8 538972416 l5Blocks negL5Map = poly187 := (CompiledRows.l5Check 538972416).trans (by decide +kernel)

private theorem key538972416_slice3 : cauchyMapAt8 538972416 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972416).trans (by decide +kernel)

private def poly188 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8110001010000000411000002000000041011010000000004101100010000000410010200000000081001010100000004100100020000000410000300000000041000020100000004100001020000000410000003000000040120010000000004012000010000000801100200000000100110010100000008011000020000000c010002010000000c010001020000000400210100000000040021000100000008001102000000001000110101000000080011000200000008001003000000000800100201000000080010010200000008001000030000000c000102010000000c00010102000000080000030100000010000002020000000800000103) ++ wordPoly (nat_lit 3) (nat_lit 0x41110010000000004111000010000000411000200))

private theorem key538972416_sum : mergeRows8 32 [poly185, poly186, poly187, poly3] = poly188 := by decide +kernel

private theorem key538972416_sign : coefficientCheck8 poly188 = true := by decide +kernel

private theorem key538972416 : checkKey 538972416 = true :=
  checkSlices key538972416_slice0 key538972416_slice1 key538972416_slice2 key538972416_slice3 key538972416_sum key538972416_sign

private def poly189 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x281000010100000008100000110000000c1000000200000004012000000000001801100100000000080110001000000010011000010000000c010002000000000c0100011000000018010001010000000c01000011000000040021000000000010002001000000001000200001000000180011010000000008001100100000001000110001000000280010020000000018001001100000005000100101000000100010001100000018001000020000000c000102000000000c0001011000000018000101010000000c00010011000000080000030000000010000002100000003000000201000000280000011100000018000001020000000800000012) ++ wordPoly (nat_lit 12) (nat_lit 0x4111000000000000c11000100000000041100001000000008110000010000000410110000000000101010010000000010101000010000000c100101000000000410010010000000081001000100000014100002000000000c10000110))

private theorem key538972417_slice0 : cauchyMapAt8 538972417 c4Blocks d2c3Map = poly189 := (CompiledRows.c4Check 538972417).trans (by decide +kernel)

private def poly190 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x311000100000000031001010000000007100002000000000f10000101000000070110010000000007011000100000000b01000110000000070011010000000007001100100000000f001002000000000f001001100000001f001001010000000f001000110000000b000101100000000f000002100000000f00000111)

private theorem key538972417_slice1 : cauchyMapAt8 538972417 P5Blocks negD2c2Map = poly190 := (CompiledRows.P5Check 538972417).trans (by decide +kernel)

private def poly191 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xf101001000000000f10100001000000071000020000000007100001100000000f1000010100000007100000110000000f002001000000000f002000010000000f001002000000000f001001100000001f001001010000000f001000110000000f000002010000000f00000111)

private theorem key538972417_slice2 : cauchyMapAt8 538972417 l5Blocks negL5Map = poly191 := (CompiledRows.l5Check 538972417).trans (by decide +kernel)

private theorem key538972417_slice3 : cauchyMapAt8 538972417 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972417).trans (by decide +kernel)

private def poly192 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x411000010000000081100000100000004101100000000000810010100000000041001001000000008100100010000000410000200000000041000011000000008100001010000000c100000020000000401200000000000100110010000000010011000010000000c0100020000000018010001010000000c010000110000000400210000000000100011010000000010001100010000000800100200000000070010011000000010001001010000000f0010001100000018001000020000000c0001020000000018000101010000000c0001001100000008000003000000002000000201000000080000011100000018000001020000000800000012) ++ wordPoly (nat_lit 2) (nat_lit 0x4111000000000000811000100))

private theorem key538972417_sum : mergeRows8 32 [poly189, poly190, poly191, poly3] = poly192 := by decide +kernel

private theorem key538972417_sign : coefficientCheck8 poly192 = true := by decide +kernel

private theorem key538972417 : checkKey 538972417 = true :=
  checkSlices key538972417_slice0 key538972417_slice1 key538972417_slice2 key538972417_slice3 key538972417_sum key538972417_sign

private def poly193 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x41100000000000008101000000000000410010000000000141000010000000008100000100000000c1000000100000008011000000000000c010001000000000c01000010000000080020000000000008001100000000002800100100000000100010001000000018001000010000000c000101000000000c0001001000000018000002000000002800000110000000180000010100000008000000200000001000000011)

private theorem key538972418_slice0 : cauchyMapAt8 538972418 c4Blocks d2c3Map = poly193 := (CompiledRows.c4Check 538972418).trans (by decide +kernel)

private def poly194 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7100001000000000f001001000000000f001000100000000f00000110)

private theorem key538972418_slice1 : cauchyMapAt8 538972418 P5Blocks negD2c2Map = poly194 := (CompiledRows.P5Check 538972418).trans (by decide +kernel)

private def poly195 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7101000000000000710000100000000071000001000000007002000000000000f001001000000000f0010001000000007000002000000000f000001100000000700000020)

private theorem key538972418_slice2 : cauchyMapAt8 538972418 l5Blocks negL5Map = poly195 := (CompiledRows.l5Check 538972418).trans (by decide +kernel)

private theorem key538972418_slice3 : cauchyMapAt8 538972418 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972418).trans (by decide +kernel)

private def poly196 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x411000000000000041001000000000004100001000000000c1000000100000008011000000000000c010001000000000c01000010000000080011000000000008001001000000000f0010001000000018001000010000000c000101000000000c000100100000001000000200000000080000011000000018000001010000001000000011)

private theorem key538972418_sum : mergeRows8 32 [poly193, poly194, poly195, poly3] = poly196 := by decide +kernel

private theorem key538972418_sign : coefficientCheck8 poly196 = true := by decide +kernel

private theorem key538972418 : checkKey 538972418 = true :=
  checkSlices key538972418_slice0 key538972418_slice1 key538972418_slice2 key538972418_slice3 key538972418_sum key538972418_sign

private theorem batch76 : Checked [538972419] := checkedRun (by decide +kernel)

private def poly197 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x81000100100000008100002000000001c100001010000001010000002000000020120000000000004011010000000000a011001000000001001100001000000040100110000000004010010010000001001000101000000080100000200000002002100000000000c002001000000000c0020000100000004001110000000000a00110100000000100011000100000008001011000000001000101001000000100010020000000038001001010000001c00100002000000040001110000000004000110010000001000010101000000080001000200000010000011010000000800001002000000100000020100000020000001020000000400000003) ++ wordPoly (nat_lit 11) (nat_lit 0x21110000000000002110010000000000411000100000000081100000100000002101100000000000c101001000000000c101000010000000210011000000000041001010000000008100100010000000410001100))

private theorem key538972432_slice0 : cauchyMapAt8 538972432 c4Blocks d2c3Map = poly197 := (CompiledRows.c4Check 538972432).trans (by decide +kernel)

private def poly198 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x710000101000000030110000100000003010010010000000300110001000000170010010100000007001000020000000300011001)

private theorem key538972432_slice1 : cauchyMapAt8 538972432 P5Blocks negD2c2Map = poly198 := (CompiledRows.P5Check 538972432).trans (by decide +kernel)

private def poly199 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x710100100000000071010000100000007100001010000000710000002000000070020010000000007002000010000000f0010010100000007001000020000000700000102)

private theorem key538972432_slice2 : cauchyMapAt8 538972432 l5Blocks negL5Map = poly199 := (CompiledRows.l5Check 538972432).trans (by decide +kernel)

private theorem key538972432_slice3 : cauchyMapAt8 538972432 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972432).trans (by decide +kernel)

private def poly200 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x8100100010000000410001100000000081000100100000008100002000000000c100001010000000810000002000000020120000000000004011010000000000a011001000000000c0110000100000004010011000000001001000101000000080100000200000002002100000000000400200100000000040020000100000004001110000000000a001101000000000c0011000100000008001011000000001000101001000000100010020000000010001001010000000c0010000200000004000111000000001000010101000000080001000200000010000011010000000800001002000000100000020100000018000001020000000400000003) ++ wordPoly (nat_lit 9) (nat_lit 0x21110000000000002110010000000000411000100000000081100000100000002101100000000000410100100000000041010000100000002100110000000000410010100))

private theorem key538972432_sum : mergeRows8 32 [poly197, poly198, poly199, poly3] = poly200 := by decide +kernel

private theorem key538972432_sign : coefficientCheck8 poly200 = true := by decide +kernel

private theorem key538972432 : checkKey 538972432 = true :=
  checkSlices key538972432_slice0 key538972432_slice1 key538972432_slice2 key538972432_slice3 key538972432_sum key538972432_sign

private def poly201 : Poly8 := wordPoly (nat_lit 30) (nat_lit 0x8110000000000000c10100000000000081001000000000008100010000000001c1000010000000008100000100000002010000001000000100110000000000004010010000000001001000100000000080100001000000010010000010000000c0020000000000010001100000000001000101000000000380010010000000014001000100000003800100001000000040001100000000010000101000000000800010010000000100001000100000010000011000000000800001010000000100000100100000010000002000000001800000110000000400000010100000020000000110000000c00000002)

private theorem key538972433_slice0 : cauchyMapAt8 538972433 c4Blocks d2c3Map = poly201 := (CompiledRows.c4Check 538972433).trans (by decide +kernel)

private def poly202 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x710000100000000030110000000000003010010000000000701000010000000030011000000000017001001000000000f001000100000000f0010000100000003000110000000000700010010000000070000101000000017000001100000000700000011)

private theorem key538972433_slice1 : cauchyMapAt8 538972433 P5Blocks negD2c2Map = poly202 := (CompiledRows.P5Check 538972433).trans (by decide +kernel)

private def poly203 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x71010000000000007100001000000000f1000000100000007002000000000000f0010010000000007001000100000000f001000010000000f000001010000000700000011)

private theorem key538972433_slice2 : cauchyMapAt8 538972433 l5Blocks negL5Map = poly203 := (CompiledRows.l5Check 538972433).trans (by decide +kernel)

private theorem key538972433_slice3 : cauchyMapAt8 538972433 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972433).trans (by decide +kernel)

private def poly204 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x8110000000000000410100000000000081001000000000008100010000000000c10000100000000081000001000000010100000010000000c011000000000001001000100000000100100000100000004002000000000000c00110000000000100010100000000010001001000000000300100010000000180010000100000010000101000000001000010001000000100000110000000010000010010000001000000200000000300000010100000010000000110000000c00000002)

private theorem key538972433_sum : mergeRows8 32 [poly201, poly202, poly203, poly3] = poly204 := by decide +kernel

private theorem key538972433_sign : coefficientCheck8 poly204 = true := by decide +kernel

private theorem key538972433 : checkKey 538972433 = true :=
  checkSlices key538972433_slice0 key538972433_slice1 key538972433_slice2 key538972433_slice3 key538972433_sum key538972433_sign

private def poly205 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x101000000000000008010000000000001c0010000000000008000100000000000800001000000000200000010000000020000000100000000c00000001)

private theorem key538972434_slice0 : cauchyMapAt8 538972434 c4Blocks d2c3Map = poly205 := (CompiledRows.c4Check 538972434).trans (by decide +kernel)

private def poly206 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000010)

private theorem key538972434_slice1 : cauchyMapAt8 538972434 P5Blocks negD2c2Map = poly206 := (CompiledRows.P5Check 538972434).trans (by decide +kernel)

private def poly207 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x710000000000000070010000000000007000001000000000700000010)

private theorem key538972434_slice2 : cauchyMapAt8 538972434 l5Blocks negL5Map = poly207 := (CompiledRows.l5Check 538972434).trans (by decide +kernel)

private theorem key538972434_slice3 : cauchyMapAt8 538972434 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972434).trans (by decide +kernel)

private def poly208 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x81000000000000008010000000000000c0010000000000008000100000000000800001000000000180000010000000010000000100000000c00000001)

private theorem key538972434_sum : mergeRows8 32 [poly205, poly206, poly207, poly3] = poly208 := by decide +kernel

private theorem key538972434_sign : coefficientCheck8 poly208 = true := by decide +kernel

private theorem key538972434 : checkKey 538972434 = true :=
  checkSlices key538972434_slice0 key538972434_slice1 key538972434_slice2 key538972434_slice3 key538972434_sum key538972434_sign

private theorem batch80 : Checked [538972435, 538972448, 538972449, 538972450] := checkedRun (by decide +kernel)

private def poly209 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x22000010000000002200000010000000810100100000000081010000100000004100002000000000c1000010100000004100000020000000600200100000000060020000100000006001002000000001200100101000000060010000200000006000002010000000600000102)

private theorem key538972672_slice0 : cauchyMapAt8 538972672 c4Blocks d2c3Map = poly209 := (CompiledRows.c4Check 538972672).trans (by decide +kernel)

private def poly210 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x3100001010000000500100101)

private theorem key538972672_slice1 : cauchyMapAt8 538972672 P5Blocks negD2c2Map = poly210 := (CompiledRows.P5Check 538972672).trans (by decide +kernel)

private theorem key538972672_slice2 : cauchyMapAt8 538972672 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538972672).trans (by decide +kernel)

private theorem key538972672_slice3 : cauchyMapAt8 538972672 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972672).trans (by decide +kernel)

private def poly211 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2200001000000000220000001000000081010010000000008101000010000000410000200000000081000010100000004100000020000000600200100000000060020000100000006001002000000000c00100101000000060010000200000006000002010000000600000102)

private theorem key538972672_sum : mergeRows8 32 [poly209, poly210, poly3, poly3] = poly211 := by decide +kernel

private theorem key538972672_sign : coefficientCheck8 poly211 = true := by decide +kernel

private theorem key538972672 : checkKey 538972672 = true :=
  checkSlices key538972672_slice0 key538972672_slice1 key538972672_slice2 key538972672_slice3 key538972672_sum key538972672_sign

private def poly212 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x22000000000000008101000000000000c10000100000000041000001000000008100000010000000600200000000000120010010000000006001000100000000c00100001000000060000020000000006000001100000000c000001010000000600000011)

private theorem key538972673_slice0 : cauchyMapAt8 538972673 c4Blocks d2c3Map = poly212 := (CompiledRows.c4Check 538972673).trans (by decide +kernel)

private def poly213 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x310000100000000050010010000000005001000100000000500000110)

private theorem key538972673_slice1 : cauchyMapAt8 538972673 P5Blocks negD2c2Map = poly213 := (CompiledRows.P5Check 538972673).trans (by decide +kernel)

private theorem key538972673_slice2 : cauchyMapAt8 538972673 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538972673).trans (by decide +kernel)

private theorem key538972673_slice3 : cauchyMapAt8 538972673 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538972673).trans (by decide +kernel)

private def poly214 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x220000000000000081010000000000008100001000000000410000010000000081000000100000006002000000000000c001001000000000c0010000100000006000002000000000c000001010000000600000011)

private theorem key538972673_sum : mergeRows8 32 [poly212, poly213, poly3, poly3] = poly214 := by decide +kernel

private theorem key538972673_sign : coefficientCheck8 poly214 = true := by decide +kernel

private theorem key538972673 : checkKey 538972673 = true :=
  checkSlices key538972673_slice0 key538972673_slice1 key538972673_slice2 key538972673_slice3 key538972673_sum key538972673_sign

private theorem batch83 : Checked [538972674, 538972688, 538972689, 538972690] := checkedRun (by decide +kernel)

private def poly215 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x201200100000000020120000100000004011002000000000c0110010100000004011000020000000601000201000000060100010200000002002002000000000400200101000000020020000200000002001003000000000a001002010000000a001001020000000200100003000000020000030100000006000002020000000200000103)

private theorem key538976256_slice0 : cauchyMapAt8 538976256 c4Blocks d2c3Map = poly215 := (CompiledRows.c4Check 538976256).trans (by decide +kernel)

private def poly216 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30110010100000003001002010000000300100102)

private theorem key538976256_slice1 : cauchyMapAt8 538976256 P5Blocks negD2c2Map = poly216 := (CompiledRows.P5Check 538976256).trans (by decide +kernel)

private def poly217 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10020020000000003002001010000000100200002000000030010020100000003001001020000000100000202)

private theorem key538976256_slice2 : cauchyMapAt8 538976256 l5Blocks negL5Map = poly217 := (CompiledRows.l5Check 538976256).trans (by decide +kernel)

private theorem key538976256_slice3 : cauchyMapAt8 538976256 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538976256).trans (by decide +kernel)

private def poly218 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x2012001000000000201200001000000040110020000000008011001010000000401100002000000060100020100000006010001020000000200100300000000020010020100000002001001020000000200100003000000020000030100000004000002020000000200000103)

private theorem key538976256_sum : mergeRows8 32 [poly215, poly216, poly217, poly3] = poly218 := by decide +kernel

private theorem key538976256_sign : coefficientCheck8 poly218 = true := by decide +kernel

private theorem key538976256 : checkKey 538976256 = true :=
  checkSlices key538976256_slice0 key538976256_slice1 key538976256_slice2 key538976256_slice3 key538976256_sum key538976256_sign

private def poly219 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x2012000000000000c0110010000000004011000100000000801100001000000060100020000000006010001100000000c010001010000000601000011000000040020010000000004002000010000000a001002000000000600100110000000140010010100000004001000110000000600100002000000020000030000000004000002100000000c000002010000000a0000011100000006000001020000000200000012)

private theorem key538976257_slice0 : cauchyMapAt8 538976257 c4Blocks d2c3Map = poly219 := (CompiledRows.c4Check 538976257).trans (by decide +kernel)

private def poly220 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110010000000003011000100000000501000110000000030010020000000003001001100000000700100101000000030010001100000003000002100000000300000111)

private theorem key538976257_slice1 : cauchyMapAt8 538976257 P5Blocks negD2c2Map = poly220 := (CompiledRows.P5Check 538976257).trans (by decide +kernel)

private def poly221 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x3002001000000000300200001000000030010020000000003001001100000000700100101000000030010001100000003000002010000000300000111)

private theorem key538976257_slice2 : cauchyMapAt8 538976257 l5Blocks negL5Map = poly221 := (CompiledRows.l5Check 538976257).trans (by decide +kernel)

private theorem key538976257_slice3 : cauchyMapAt8 538976257 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538976257).trans (by decide +kernel)

private def poly222 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x2012000000000000801100100000000080110000100000006010002000000000c0100010100000006010000110000000200100200000000010010011000000004001001010000000300100011000000060010000200000002000003000000000800000201000000020000011100000006000001020000000200000012)

private theorem key538976257_sum : mergeRows8 32 [poly219, poly220, poly221, poly3] = poly222 := by decide +kernel

private theorem key538976257_sign : coefficientCheck8 poly222 = true := by decide +kernel

private theorem key538976257 : checkKey 538976257 = true :=
  checkSlices key538976257_slice0 key538976257_slice1 key538976257_slice2 key538976257_slice3 key538976257_sum key538976257_sign

private def poly223 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x4011000000000000601000100000000060100001000000002002000000000000a001001000000000400100010000000060010000100000006000002000000000a00000110000000060000010100000002000000200000000400000011)

private theorem key538976258_slice0 : cauchyMapAt8 538976258 c4Blocks d2c3Map = poly223 := (CompiledRows.c4Check 538976258).trans (by decide +kernel)

private def poly224 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30010010000000003001000100000000300000110)

private theorem key538976258_slice1 : cauchyMapAt8 538976258 P5Blocks negD2c2Map = poly224 := (CompiledRows.P5Check 538976258).trans (by decide +kernel)

private def poly225 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x10020000000000003001001000000000300100010000000010000020000000003000001100000000100000020)

private theorem key538976258_slice2 : cauchyMapAt8 538976258 l5Blocks negL5Map = poly225 := (CompiledRows.l5Check 538976258).trans (by decide +kernel)

private theorem key538976258_slice3 : cauchyMapAt8 538976258 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538976258).trans (by decide +kernel)

private def poly226 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x401100000000000060100010000000006010000100000000200100100000000030010001000000006001000010000000400000200000000020000011000000006000001010000000400000011)

private theorem key538976258_sum : mergeRows8 32 [poly223, poly224, poly225, poly3] = poly226 := by decide +kernel

private theorem key538976258_sign : coefficientCheck8 poly226 = true := by decide +kernel

private theorem key538976258 : checkKey 538976258 = true :=
  checkSlices key538976258_slice0 key538976258_slice1 key538976258_slice2 key538976258_slice3 key538976258_sum key538976258_sign

private theorem batch87 : Checked [538976259] := checkedRun (by decide +kernel)

private def poly227 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x201200000000000020110100000000008011001000000000c01100001000000020100110000000002010010010000000c0100010100000006010000020000000400200100000000040020000100000002001011000000000400101001000000060010020000000014001001010000000a001000020000000400001101000000020000100200000006000002010000000c000001020000000200000003)

private theorem key538976272_slice0 : cauchyMapAt8 538976272 c4Blocks d2c3Map = poly227 := (CompiledRows.c4Check 538976272).trans (by decide +kernel)

private def poly228 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x301100001000000010100100100000007001001010000000300100002)

private theorem key538976272_slice1 : cauchyMapAt8 538976272 P5Blocks negD2c2Map = poly228 := (CompiledRows.P5Check 538976272).trans (by decide +kernel)

private def poly229 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3002001000000000300200001000000070010010100000003001000020000000300000102)

private theorem key538976272_slice2 : cauchyMapAt8 538976272 l5Blocks negL5Map = poly229 := (CompiledRows.l5Check 538976272).trans (by decide +kernel)

private theorem key538976272_slice3 : cauchyMapAt8 538976272 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538976272).trans (by decide +kernel)

private def poly230 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0x20120000000000002011010000000000801100100000000080110000100000002010011000000000c0100010100000006010000020000000200101100000000040010100100000006001002000000000400100101000000020010000200000004000011010000000200001002000000060000020100000008000001020000000200000003)

private theorem key538976272_sum : mergeRows8 32 [poly227, poly228, poly229, poly3] = poly230 := by decide +kernel

private theorem key538976272_sign : coefficientCheck8 poly230 = true := by decide +kernel

private theorem key538976272 : checkKey 538976272 = true :=
  checkSlices key538976272_slice0 key538976272_slice1 key538976272_slice2 key538976272_slice3 key538976272_sum key538976272_sign

private def poly231 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc0110000000000002010010000000000c0100010000000006010000100000000c01000001000000040020000000000004001010000000001400100100000000060010001000000014001000010000000400001100000000020000101000000004000010010000000600000200000000080000011000000018000001010000000a000000110000000600000002)

private theorem key538976273_slice0 : cauchyMapAt8 538976273 c4Blocks d2c3Map = poly231 := (CompiledRows.c4Check 538976273).trans (by decide +kernel)

private def poly232 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x30110000000000001010010000000000501000010000000070010010000000003001000100000000700100001000000010000101000000007000001100000000300000011)

private theorem key538976273_slice1 : cauchyMapAt8 538976273 P5Blocks negD2c2Map = poly232 := (CompiledRows.P5Check 538976273).trans (by decide +kernel)

private def poly233 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x30020000000000007001001000000000300100010000000070010000100000007000001010000000300000011)

private theorem key538976273_slice2 : cauchyMapAt8 538976273 l5Blocks negL5Map = poly233 := (CompiledRows.l5Check 538976273).trans (by decide +kernel)

private theorem key538976273_slice3 : cauchyMapAt8 538976273 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538976273).trans (by decide +kernel)

private def poly234 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x8011000000000000c010001000000000c010000010000000400101000000000040010010000000001001000100000000400100001000000040000110000000004000010010000000600000200000000100000010100000002000000110000000600000002)

private theorem key538976273_sum : mergeRows8 32 [poly231, poly232, poly233, poly3] = poly234 := by decide +kernel

private theorem key538976273_sign : coefficientCheck8 poly234 = true := by decide +kernel

private theorem key538976273 : checkKey 538976273 = true :=
  checkSlices key538976273_slice0 key538976273_slice1 key538976273_slice2 key538976273_slice3 key538976273_sum key538976273_sign

private theorem batch90 : Checked [538976274, 538976275, 538976288, 538976289, 538976290] := checkedRun (by decide +kernel)

private theorem batch91 : Checked [538976304, 538976305, 538976512] := checkedRun (by decide +kernel)

private def poly235 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x4101000000000000610000100000000021000001000000004100000010000000600200000000000120010010000000006001000100000000c00100001000000060000020000000006000001100000000c000001010000000600000011)

private theorem key538976513_slice0 : cauchyMapAt8 538976513 c4Blocks d2c3Map = poly235 := (CompiledRows.c4Check 538976513).trans (by decide +kernel)

private def poly236 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x110000100000000050010010000000005001000100000000500000110)

private theorem key538976513_slice1 : cauchyMapAt8 538976513 P5Blocks negD2c2Map = poly236 := (CompiledRows.P5Check 538976513).trans (by decide +kernel)

private theorem key538976513_slice2 : cauchyMapAt8 538976513 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 538976513).trans (by decide +kernel)

private theorem key538976513_slice3 : cauchyMapAt8 538976513 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 538976513).trans (by decide +kernel)

private def poly237 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x41010000000000004100001000000000210000010000000041000000100000006002000000000000c001001000000000c0010000100000006000002000000000c000001010000000600000011)

private theorem key538976513_sum : mergeRows8 32 [poly235, poly236, poly3, poly3] = poly237 := by decide +kernel

private theorem key538976513_sign : coefficientCheck8 poly237 = true := by decide +kernel

private theorem key538976513 : checkKey 538976513 = true :=
  checkSlices key538976513_slice0 key538976513_slice1 key538976513_slice2 key538976513_slice3 key538976513_sum key538976513_sign

private theorem batch93 : Checked [538976514, 538976528, 538976529, 538976530, 538976544] := checkedRun (by decide +kernel)

private theorem batch94 : Checked [538976545] := checkedRun (by decide +kernel)

private def poly238 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc02010101000000060201000200000006020002010000000c0200010200000002020000030000000c01020101000000060102000200000018010102010000003001010102000000080101000300000012010002020000000c0100010300000006000202010000000c00020102000000020002000300000012000102020000000c00010103)

private theorem key539033600_slice0 : cauchyMapAt8 539033600 c4Blocks d2c3Map = poly238 := (CompiledRows.c4Check 539033600).trans (by decide +kernel)

private theorem key539033600_slice1 : cauchyMapAt8 539033600 P5Blocks negD2c2Map = poly3 := (CompiledRows.P5Check 539033600).trans (by decide +kernel)

private def poly239 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x3020001020000000f010101020000000300020102)

private theorem key539033600_slice2 : cauchyMapAt8 539033600 l5Blocks negL5Map = poly239 := (CompiledRows.l5Check 539033600).trans (by decide +kernel)

private theorem key539033600_slice3 : cauchyMapAt8 539033600 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033600).trans (by decide +kernel)

private def poly240 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc0201010100000006020100020000000602000201000000080200010200000002020000030000000c01020101000000060102000200000018010102010000002001010102000000080101000300000012010002020000000c0100010300000006000202010000000800020102000000020002000300000012000102020000000c00010103)

private theorem key539033600_sum : mergeRows8 32 [poly238, poly3, poly239, poly3] = poly240 := by decide +kernel

private theorem key539033600_sign : coefficientCheck8 poly240 = true := by decide +kernel

private theorem key539033600 : checkKey 539033600 = true :=
  checkSlices key539033600_slice0 key539033600_slice1 key539033600_slice2 key539033600_slice3 key539033600_sum key539033600_sign

private def poly241 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6020100100000000c020100010000000602000200000000080200011000000018020001010000000a0200001100000006020000020000000c0102010000000006010200100000000c0102000100000018010102000000002001010110000000600101010100000028010100110000001801010002000000120100021000000024010002010000003c01000111000000240100010200000012010000120000000600020200000000080002011000000018000201010000000a000200110000000600020002000000120001021000000024000102010000003c000101110000002400010102000000120001001200000024000002110000001800000112) ++ wordPoly (nat_lit 1) (nat_lit 0xc02010100))

private theorem key539033601_slice0 : cauchyMapAt8 539033601 c4Blocks d2c3Map = poly241 := (CompiledRows.c4Check 539033601).trans (by decide +kernel)

private def poly242 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x5020100100000000702000110000000030200001100000005010200100000001f010101100000000f0101001100000011010002100000001701000111000000050100001200000007000201100000000300020011000000110001021000000017000101110000000500010012)

private theorem key539033601_slice1 : cauchyMapAt8 539033601 P5Blocks negD2c2Map = poly242 := (CompiledRows.P5Check 539033601).trans (by decide +kernel)

private def poly243 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x70200010100000003020000110000001f010101010000000f010100110000001701000111000000070002010100000003000200110000001700010111)

private theorem key539033601_slice2 : cauchyMapAt8 539033601 l5Blocks negL5Map = poly243 := (CompiledRows.l5Check 539033601).trans (by decide +kernel)

private theorem key539033601_slice3 : cauchyMapAt8 539033601 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033601).trans (by decide +kernel)

private def poly244 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0xc020101000000000c0201000100000006020002000000001002000101000000020200001100000006020000020000000c010201000000000c01020001000000180101020000000040010101010000000801010011000000180101000200000024010002010000000c0100011100000024010001020000000c01000012000000060002020000000010000201010000000200020011000000060002000200000024000102010000000c0001011100000024000101020000000c0001001200000024000002110000001800000112)

private theorem key539033601_sum : mergeRows8 32 [poly241, poly242, poly243, poly3] = poly244 := by decide +kernel

private theorem key539033601_sign : coefficientCheck8 poly244 = true := by decide +kernel

private theorem key539033601 : checkKey 539033601 = true :=
  checkSlices key539033601_slice0 key539033601_slice1 key539033601_slice2 key539033601_slice3 key539033601_sum key539033601_sign

private def poly245 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x6020100000000000c020001000000000a020000100000000602000001000000060102000000000030010101000000002801010010000000180101000100000012010002000000003c0100011000000024010001010000000c0100002000000024010000110000000c000201000000000a00020010000000060002000100000012000102000000003c0001011000000024000101010000000c0001002000000024000100110000002400000210000000180000012000000030000001110000000c00000021)

private theorem key539033602_slice0 : cauchyMapAt8 539033602 c4Blocks d2c3Map = poly245 := (CompiledRows.c4Check 539033602).trans (by decide +kernel)

private def poly246 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3020000100000000f0101001000000017010001100000000b01000011000000030002001000000017000101100000000b00010011)

private theorem key539033602_slice1 : cauchyMapAt8 539033602 P5Blocks negD2c2Map = poly246 := (CompiledRows.P5Check 539033602).trans (by decide +kernel)

private def poly247 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x30200010000000003020000100000000f010101000000000f0101001000000017010001100000000b010000200000000300020100000000030002001000000017000101100000000b000100200000001700000120)

private theorem key539033602_slice2 : cauchyMapAt8 539033602 l5Blocks negL5Map = poly247 := (CompiledRows.l5Check 539033602).trans (by decide +kernel)

private theorem key539033602_slice3 : cauchyMapAt8 539033602 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033602).trans (by decide +kernel)

private def poly248 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x602010000000000080200010000000002020000100000000602000001000000060102000000000020010101000000000801010010000000180101000100000012010002000000000c010001100000002401000101000000180100001100000008000201000000000200020010000000060002000100000012000102000000000c0001011000000024000101010000001800010011000000240000021000000030000001110000000c00000021)

private theorem key539033602_sum : mergeRows8 32 [poly245, poly246, poly247, poly3] = poly248 := by decide +kernel

private theorem key539033602_sign : coefficientCheck8 poly248 = true := by decide +kernel

private theorem key539033602 : checkKey 539033602 = true :=
  checkSlices key539033602_slice0 key539033602_slice1 key539033602_slice2 key539033602_slice3 key539033602_sum key539033602_sign

private theorem batch98 : Checked [539033603] := checkedRun (by decide +kernel)

private def poly249 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x6020110000000000c0201000100000004020011000000000a020010010000000c020001010000000c0200000200000006010210000000000c01020001000000100101110000000028010110010000003001010101000000300101000200000024010011010000001e0100100200000024010001020000000c0100000300000004000211000000000a000210010000000c000201010000000c0002000200000024000111010000001e0001100200000024000101020000000c0001000300000018000011020000000c00001003)

private theorem key539033616_slice0 : cauchyMapAt8 539033616 c4Blocks d2c3Map = poly249 := (CompiledRows.c4Check 539033616).trans (by decide +kernel)

private theorem key539033616_slice1 : cauchyMapAt8 539033616 P5Blocks negD2c2Map = poly88 := (CompiledRows.P5Check 539033616).trans (by decide +kernel)

private def poly250 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x30200100100000003020000020000000f010110010000000f010100020000000b01001002000000030002100100000003000200020000000b00011002)

private theorem key539033616_slice2 : cauchyMapAt8 539033616 l5Blocks negL5Map = poly250 := (CompiledRows.l5Check 539033616).trans (by decide +kernel)

private theorem key539033616_slice3 : cauchyMapAt8 539033616 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033616).trans (by decide +kernel)

private def poly251 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x6020110000000000c02010001000000040200110000000002020010010000000c02000101000000080200000200000006010210000000000c0102000100000010010111000000000801011001000000300101010100000020010100020000001801001101000000060100100200000024010001020000000c01000003000000040002110000000002000210010000000c0002010100000008000200020000001800011101000000060001100200000024000101020000000c0001000300000018000011020000000c00001003)

private theorem key539033616_sum : mergeRows8 32 [poly249, poly88, poly250, poly3] = poly251 := by decide +kernel

private theorem key539033616_sign : coefficientCheck8 poly251 = true := by decide +kernel

private theorem key539033616 : checkKey 539033616 = true :=
  checkSlices key539033616_slice0 key539033616_slice1 key539033616_slice2 key539033616_slice3 key539033616_sum key539033616_sign

private def poly252 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc02000100000000080200001000000018020000010000000c010200000000002801011000000000300101010000000020010100100000006001010001000000240100110000000012010010100000003c01001001000000240100011000000048010001010000003c0100001100000024010000020000000a000210000000000c0002010000000008000200100000001800020001000000240001110000000012000110100000003c00011001000000240001011000000048000101010000003c000100110000002400010002000000180000111000000030000011010000001800001011000000240000100200000048000001110000001800000012) ++ wordPoly (nat_lit 2) (nat_lit 0xc020100000000000a02001000))

private theorem key539033617_slice0 : cauchyMapAt8 539033617 c4Blocks d2c3Map = poly252 := (CompiledRows.c4Check 539033617).trans (by decide +kernel)

private def poly253 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x30200100000000007020000100000000f010110000000001f010100100000000b010011000000000b01001010000000170100100100000023010001100000001701000011000000030002100000000007000200100000000b000111000000000b0001101000000017000110010000002300010110000000170001001100000017000011100000001700001011)

private theorem key539033617_slice1 : cauchyMapAt8 539033617 P5Blocks negD2c2Map = poly253 := (CompiledRows.P5Check 539033617).trans (by decide +kernel)

private def poly254 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x30200100000000007020000010000000f010110000000001f010100010000000b0100101000000017010010010000001701000011000000030002100000000007000200010000000b00011010000000170001100100000017000100110000001700001011)

private theorem key539033617_slice2 : cauchyMapAt8 539033617 l5Blocks negL5Map = poly254 := (CompiledRows.l5Check 539033617).trans (by decide +kernel)

private theorem key539033617_slice3 : cauchyMapAt8 539033617 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033617).trans (by decide +kernel)

private def poly255 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0xc0201000000000002020010000000000c0200010000000010020000010000000c01020000000000080101100000000030010101000000004001010001000000180100110000000005010010100000000c0100100100000048010001010000000c01000011000000240100000200000002000210000000000c000201000000001000020001000000180001110000000005000110100000000c0001100100000048000101010000000c00010011000000240001000200000030000011010000001700001011000000240000100200000048000001110000001800000012)

private theorem key539033617_sum : mergeRows8 32 [poly252, poly253, poly254, poly3] = poly255 := by decide +kernel

private theorem key539033617_sign : coefficientCheck8 poly255 = true := by decide +kernel

private theorem key539033617 : checkKey 539033617 = true :=
  checkSlices key539033617_slice0 key539033617_slice1 key539033617_slice2 key539033617_slice3 key539033617_sum key539033617_sign

private def poly256 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc0200000000000030010100000000001e0100100000000024010001000000003c0100001000000024010000010000000c000200000000001e0001100000000024000101000000003c000100100000002400010001000000180000110000000018000010100000002400001001000000480000011000000018000000200000003000000011)

private theorem key539033618_slice0 : cauchyMapAt8 539033618 c4Blocks d2c3Map = poly256 := (CompiledRows.c4Check 539033618).trans (by decide +kernel)

private def poly257 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb0100100000000017010000100000000b0001100000000017000100100000001700001010)

private theorem key539033618_slice1 : cauchyMapAt8 539033618 P5Blocks negD2c2Map = poly257 := (CompiledRows.P5Check 539033618).trans (by decide +kernel)

private def poly258 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x3020000000000000f010100000000000b01001000000000170100001000000003000200000000000b00011000000000170001001000000017000010100000001700000020)

private theorem key539033618_slice2 : cauchyMapAt8 539033618 l5Blocks negL5Map = poly258 := (CompiledRows.l5Check 539033618).trans (by decide +kernel)

private theorem key539033618_slice3 : cauchyMapAt8 539033618 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033618).trans (by decide +kernel)

private def poly259 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x8020000000000002001010000000000060100100000000024010001000000000c0100001000000024010000010000000800020000000000060001100000000024000101000000000c00010010000000240001000100000018000011000000001700001010000000240000100100000048000001100000003000000011)

private theorem key539033618_sum : mergeRows8 32 [poly256, poly257, poly258, poly3] = poly259 := by decide +kernel

private theorem key539033618_sign : coefficientCheck8 poly259 = true := by decide +kernel

private theorem key539033618 : checkKey 539033618 = true :=
  checkSlices key539033618_slice0 key539033618_slice1 key539033618_slice2 key539033618_slice3 key539033618_sum key539033618_sign

private theorem batch102 : Checked [539033619] := checkedRun (by decide +kernel)

private def poly260 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x402001000000000060200000100000010010110000000001801010001000000060100200000000024010010010000001201000002000000040002100000000006000200010000000600012000000000240001100100000012000100020000000c000020010000001800001002)

private theorem key539033632_slice0 : cauchyMapAt8 539033632 c4Blocks d2c3Map = poly260 := (CompiledRows.c4Check 539033632).trans (by decide +kernel)

private def poly261 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0xb010010010000000b00011001)

private theorem key539033632_slice1 : cauchyMapAt8 539033632 P5Blocks negD2c2Map = poly261 := (CompiledRows.P5Check 539033632).trans (by decide +kernel)

private theorem key539033632_slice2 : cauchyMapAt8 539033632 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 539033632).trans (by decide +kernel)

private theorem key539033632_slice3 : cauchyMapAt8 539033632 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033632).trans (by decide +kernel)

private def poly262 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x402001000000000060200000100000010010110000000001801010001000000060100200000000018010010010000001201000002000000040002100000000006000200010000000600012000000000180001100100000012000100020000000c000020010000001800001002)

private theorem key539033632_sum : mergeRows8 32 [poly260, poly261, poly3, poly3] = poly262 := by decide +kernel

private theorem key539033632_sign : coefficientCheck8 poly262 = true := by decide +kernel

private theorem key539033632 : checkKey 539033632 = true :=
  checkSlices key539033632_slice0 key539033632_slice1 key539033632_slice2 key539033632_slice3 key539033632_sum key539033632_sign

private def poly263 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x602000000000000180101000000000024010010000000001201000010000000240100000100000006000200000000002400011000000000120001001000000024000100010000000c00002000000000180000101000000030000010010000002400000011)

private theorem key539033633_slice0 : cauchyMapAt8 539033633 c4Blocks d2c3Map = poly263 := (CompiledRows.c4Check 539033633).trans (by decide +kernel)

private def poly264 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xb0100100000000011010000100000000b0001100000000011000100100000001700001010)

private theorem key539033633_slice1 : cauchyMapAt8 539033633 P5Blocks negD2c2Map = poly264 := (CompiledRows.P5Check 539033633).trans (by decide +kernel)

private theorem key539033633_slice2 : cauchyMapAt8 539033633 l5Blocks negL5Map = poly3 := (CompiledRows.l5Check 539033633).trans (by decide +kernel)

private theorem key539033633_slice3 : cauchyMapAt8 539033633 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033633).trans (by decide +kernel)

private def poly265 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x6020000000000001801010000000000180100100000000024010000010000000600020000000000180001100000000024000100010000000c0000200000000030000010010000002400000011)

private theorem key539033633_sum : mergeRows8 32 [poly263, poly264, poly3, poly3] = poly265 := by decide +kernel

private theorem key539033633_sign : coefficientCheck8 poly265 = true := by decide +kernel

private theorem key539033633 : checkKey 539033633 = true :=
  checkSlices key539033633_slice0 key539033633_slice1 key539033633_slice2 key539033633_slice3 key539033633_sum key539033633_sign

private theorem batch105 : Checked [539033634] := checkedRun (by decide +kernel)

private def poly266 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6100200010000000c100102000000002810010101000000141001000200000012100002010000001810000102000000061000000300000008011101000000000c01110001000000060110020000000014011001010000000a0110000200000018010101010000000c010100020000000c0100020100000018010001020000000401000003000000040012010000000006001200010000000c00110200000000280011010100000014001100020000001200100201000000180010010200000006001000030000000c00020101000000060002000200000018000102010000003000010102000000080001000300000012000002020000000c00000103) ++ wordPoly (nat_lit 6) (nat_lit 0x8110101000000000c11010001000000061100020000000014110001010000000a110000020000000410020100))

private theorem key539033856_slice0 : cauchyMapAt8 539033856 c4Blocks d2c3Map = poly266 := (CompiledRows.c4Check 539033856).trans (by decide +kernel)

private def poly267 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x3110100010000000711000101000000031100000200000001100200010000000f10010101000000071001000200000011100002010000001710000102000000051000000300000003011100010000000701100101000000030110000200000001001200010000000f001101010000000700110002000000110010020100000017001001020000000500100003)

private theorem key539033856_slice1 : cauchyMapAt8 539033856 P5Blocks negD2c2Map = poly267 := (CompiledRows.P5Check 539033856).trans (by decide +kernel)

private def poly268 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x71100010100000003110000020000000f1001010100000007100100020000000701100101000000030110000200000007010001020000000f0011010100000007001100020000000f00010102)

private theorem key539033856_slice2 : cauchyMapAt8 539033856 l5Blocks negL5Map = poly268 := (CompiledRows.l5Check 539033856).trans (by decide +kernel)

private theorem key539033856_slice3 : cauchyMapAt8 539033856 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033856).trans (by decide +kernel)

private def poly269 : Poly8 := wordPoly (nat_lit 32) (nat_lit 0x8110101000000000811010001000000061100020000000004110001010000000211000002000000041002010000000004100200010000000c10010200000000081001010100000004100100020000000801110100000000080111000100000006011002000000000401100101000000020110000200000018010101010000000c010100020000000c0100020100000010010001020000000401000003000000040012010000000004001200010000000c00110200000000080011010100000004001100020000000c00020101000000060002000200000018000102010000002000010102000000080001000300000012000002020000000c00000103)

private theorem key539033856_sum : mergeRows8 32 [poly266, poly267, poly268, poly3] = poly269 := by decide +kernel

private theorem key539033856_sign : coefficientCheck8 poly269 = true := by decide +kernel

private theorem key539033856 : checkKey 539033856 = true :=
  checkSlices key539033856_slice0 key539033856_slice1 key539033856_slice2 key539033856_slice3 key539033856_sum key539033856_sign

private def poly270 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x601100010000000140110000100000018010101000000000c0101001000000018010100010000000c010002000000001001000110000000300100010100000014010000110000000c01000002000000060012000000000028001101000000000c001100100000002800110001000000120010020000000018001001100000003000100101000000120010001100000012001000020000000c0002010000000006000200100000000c0002000100000018000102000000002000010110000000600001010100000028000100110000001800010002000000120000021000000024000002010000003c0000011100000024000001020000001200000012) ++ wordPoly (nat_lit 15) (nat_lit 0xc11010000000000141100010000000006110000100000001411000001000000061002000000000028100101000000000c100100100000002810010001000000121000020000000018100001100000003010000101000000121000001100000012100000020000000c011100000000001401100100))

private theorem key539033857_slice0 : cauchyMapAt8 539033857 c4Blocks d2c3Map = poly270 := (CompiledRows.c4Check 539033857).trans (by decide +kernel)

private def poly271 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x3110001000000000311000001000000071001010000000007100100010000000b1000020000000023100001010000000b1000000200000003011100000000000701100100000000030110001000000007011000010000000b010100100000000f01000110000000070100001100000001001200000000000f0011010000000007001100100000000f0011000100000011001002000000000b001001100000002f001001010000000b00100011000000110010000200000005000200100000001f000101100000000f00010011000000110000021000000017000001110000000500000012)

private theorem key539033857_slice1 : cauchyMapAt8 539033857 P5Blocks negD2c2Map = poly271 := (CompiledRows.P5Check 539033857).trans (by decide +kernel)

private def poly272 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x711000100000000031100001000000007110000010000000f1001010000000007100100100000000f1001000100000017100001100000000b100000110000000701100100000000030110001000000007011000010000000f0100010100000007010000110000000f0011010000000007001100100000000f0011000100000017001001100000000b001000110000001f000101010000000f000100110000001700000111)

private theorem key539033857_slice2 : cauchyMapAt8 539033857 l5Blocks negL5Map = poly272 := (CompiledRows.l5Check 539033857).trans (by decide +kernel)

private theorem key539033857_slice3 : cauchyMapAt8 539033857 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033857).trans (by decide +kernel)

private def poly273 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x410010010000000101001000100000006100002000000000c10000101000000061000001100000006100000020000000801110000000000040110010000000001011000100000000401100001000000180101010000000018010100010000000c01000200000000200100010100000004010000110000000c0100000200000004001200000000000800110100000000030011001000000008001100010000000b0010011000000005001000110000000c000201000000000c00020001000000180001020000000040000101010000000800010011000000180001000200000024000002010000000c0000011100000024000001020000000c00000012) ++ wordPoly (nat_lit 6) (nat_lit 0xc1101000000000008110001000000000211000010000000081100000100000006100200000000001010010100))

private theorem key539033857_sum : mergeRows8 32 [poly270, poly271, poly272, poly3] = poly273 := by decide +kernel

private theorem key539033857_sign : coefficientCheck8 poly273 = true := by decide +kernel

private theorem key539033857 : checkKey 539033857 = true :=
  checkSlices key539033857_slice0 key539033857_slice1 key539033857_slice2 key539033857_slice3 key539033857_sum key539033857_sign

private def poly274 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0xa1100000000000014100100000000001810000100000000121000001000000012100000010000000a011000000000000c01010000000000180100010000000014010000100000000c010000010000001400110000000000180010010000000012001000100000001200100001000000060002000000000030000101000000002800010010000000180001000100000012000002000000003c0000011000000024000001010000000c000000200000002400000011)

private theorem key539033858_slice0 : cauchyMapAt8 539033858 c4Blocks d2c3Map = poly274 := (CompiledRows.c4Check 539033858).trans (by decide +kernel)

private def poly275 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0xb10000100000000051000000100000003011000000000000701000010000000070011000000000017001001000000000b0010001000000011001000010000000f0001001000000017000001100000000b00000011)

private theorem key539033858_slice1 : cauchyMapAt8 539033858 P5Blocks negD2c2Map = poly275 := (CompiledRows.P5Check 539033858).trans (by decide +kernel)

private def poly276 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0x31100000000000007100100000000000b1000001000000003011000000000000701000100000000070100001000000007001100000000000b001000100000000f000101000000000f0001001000000017000001100000000b00000020)

private theorem key539033858_slice2 : cauchyMapAt8 539033858 l5Blocks negL5Map = poly276 := (CompiledRows.l5Check 539033858).trans (by decide +kernel)

private theorem key539033858_slice3 : cauchyMapAt8 539033858 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033858).trans (by decide +kernel)

private def poly277 : Poly8 := wordPoly (nat_lit 20) (nat_lit 0x6110000000000000c100100000000000c1000010000000006100000100000000c1000000100000002011000000000000c01010000000000100100010000000004010000100000000c0100000100000004001100000000000500100010000000060002000000000020000101000000000800010010000000180001000100000012000002000000000c0000011000000024000001010000001800000011)

private theorem key539033858_sum : mergeRows8 32 [poly274, poly275, poly276, poly3] = poly277 := by decide +kernel

private theorem key539033858_sign : coefficientCheck8 poly277 = true := by decide +kernel

private theorem key539033858 : checkKey 539033858 = true :=
  checkSlices key539033858_slice0 key539033858_slice1 key539033858_slice2 key539033858_slice3 key539033858_sum key539033858_sign

private theorem batch109 : Checked [539033859] := checkedRun (by decide +kernel)

private def poly278 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0xc100011000000001210001001000000181000010100000012100000020000000401110000000000040110100000000008011001000000000e011000010000000801011000000000100101000100000004010011000000000e01001001000000100100010100000010010000020000000200120000000000080011100000000010001101000000001c001100010000000c001011000000001200101001000000180010010100000012001000020000000400021000000000080002000100000008000111000000001c00011001000000200001010100000020000100020000001800001101000000180000100200000018000001020000000600000003) ++ wordPoly (nat_lit 8) (nat_lit 0x411010000000000041100100000000008110001000000000e110000010000000210020000000000081001100000000010100101000000001c10010001))

private theorem key539033872_slice0 : cauchyMapAt8 539033872 c4Blocks d2c3Map = poly278 := (CompiledRows.c4Check 539033872).trans (by decide +kernel)

private def poly279 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x311000001000000071001000100000017100001010000000b1000000200000003011000010000000301001001000000070011000100000017001001010000000b001000020000000700011001)

private theorem key539033872_slice1 : cauchyMapAt8 539033872 P5Blocks negD2c2Map = poly279 := (CompiledRows.P5Check 539033872).trans (by decide +kernel)

private def poly280 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x3110010000000000311000001000000071001100000000007100100010000000b100010010000000301101000000000030110000100000003010010010000000301000002000000070011100000000007001100010000000b00101001000000070001100100000007000100020000000b00001002)

private theorem key539033872_slice2 : cauchyMapAt8 539033872 l5Blocks negL5Map = poly280 := (CompiledRows.l5Check 539033872).trans (by decide +kernel)

private theorem key539033872_slice3 : cauchyMapAt8 539033872 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033872).trans (by decide +kernel)

private def poly281 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x611000001000000021002000000000010100101000000000c100100010000000c1000110000000006100010010000000610000002000000040111000000000008011001000000000601100001000000080101100000000010010100010000000401001100000000060100100100000010010001010000000c01000002000000020012000000000010001101000000000c001100010000000c00101100000000060010100100000006001000020000000400021000000000080002000100000008000111000000000c000110010000002000010101000000180001000200000018000011010000000c0000100200000018000001020000000600000003) ++ wordPoly (nat_lit 2) (nat_lit 0x4110100000000000811000100))

private theorem key539033872_sum : mergeRows8 32 [poly278, poly279, poly280, poly3] = poly281 := by decide +kernel

private theorem key539033872_sign : coefficientCheck8 poly281 = true := by decide +kernel

private theorem key539033872 : checkKey 539033872 = true :=
  checkSlices key539033872_slice0 key539033872_slice1 key539033872_slice2 key539033872_slice3 key539033872_sum key539033872_sign

private def poly282 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0xe110000000000001c1001000000000012100010000000001810000100000000121000001000000024100000010000000e0110000000000010010100000000000e0100100000000010010001000000000c0100001000000020010000010000001c00110000000000120010100000000018001001000000001200100010000000240010000100000008000200000000001c0001100000000020000101000000001800010010000000400001000100000018000011000000000c0000101000000030000010010000001800000110000000300000010100000030000000110000001200000002)

private theorem key539033873_slice0 : cauchyMapAt8 539033873 c4Blocks d2c3Map = poly282 := (CompiledRows.c4Check 539033873).trans (by decide +kernel)

private def poly283 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xb100001000000000b10000001000000030110000000000003010010000000000b01000010000000070011000000000017001001000000000b001000100000001700100001000000070001100000000017000100100000000b0000101000000017000001100000000b00000011)

private theorem key539033873_slice1 : cauchyMapAt8 539033873 P5Blocks negD2c2Map = poly283 := (CompiledRows.P5Check 539033873).trans (by decide +kernel)

private def poly284 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0x31100000000000007100100000000000b100010000000000b1000001000000003011000000000000301001000000000070100000100000007001100000000000b001010000000000b0010001000000007000110000000000f0001000100000017000010010000000b00000011)

private theorem key539033873_slice2 : cauchyMapAt8 539033873 l5Blocks negL5Map = poly284 := (CompiledRows.l5Check 539033873).trans (by decide +kernel)

private theorem key539033873_slice3 : cauchyMapAt8 539033873 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033873).trans (by decide +kernel)

private def poly285 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0xa11000000000000141001000000000006100010000000000c1000010000000006100000100000001810000001000000060110000000000010010100000000000601001000000000100100010000000018010000010000000c00110000000000060010100000000005001000100000000c0010000100000008000200000000000c000110000000002000010100000000300001000100000018000011000000001800001001000000300000010100000018000000110000001200000002)

private theorem key539033873_sum : mergeRows8 32 [poly282, poly283, poly284, poly3] = poly285 := by decide +kernel

private theorem key539033873_sign : coefficientCheck8 poly285 = true := by decide +kernel

private theorem key539033873 : checkKey 539033873 = true :=
  checkSlices key539033873_slice0 key539033873_slice1 key539033873_slice2 key539033873_slice3 key539033873_sum key539033873_sign

private def poly286 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x12100000000000001001000000000000120010000000000020000100000000001800001000000000180000010000000030000000100000001200000001)

private theorem key539033874_slice0 : cauchyMapAt8 539033874 c4Blocks d2c3Map = poly286 := (CompiledRows.c4Check 539033874).trans (by decide +kernel)

private theorem key539033874_slice1 : cauchyMapAt8 539033874 P5Blocks negD2c2Map = poly182 := (CompiledRows.P5Check 539033874).trans (by decide +kernel)

private def poly287 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x30100000000000007000100000000000b000010000000000b00000010)

private theorem key539033874_slice2 : cauchyMapAt8 539033874 l5Blocks negL5Map = poly287 := (CompiledRows.l5Check 539033874).trans (by decide +kernel)

private theorem key539033874_slice3 : cauchyMapAt8 539033874 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539033874).trans (by decide +kernel)

private def poly288 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x12100000000000000c01000000000000060010000000000018000100000000000c00001000000000180000010000000018000000100000001200000001)

private theorem key539033874_sum : mergeRows8 32 [poly286, poly182, poly287, poly3] = poly288 := by decide +kernel

private theorem key539033874_sign : coefficientCheck8 poly288 = true := by decide +kernel

private theorem key539033874 : checkKey 539033874 = true :=
  checkSlices key539033874_slice0 key539033874_slice1 key539033874_slice2 key539033874_slice3 key539033874_sum key539033874_sign

private theorem batch113 : Checked [539033875, 539033888, 539033889, 539033890] := checkedRun (by decide +kernel)

private def poly289 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x2200100000000000420000100000000042000000100000004101100000000000810100100000000081010000100000008100101000000000c10010001000000061000020000000014100001010000000a1000000200000002002100000000000400200100000000040020000100000008001101000000000c00110001000000060010020000000014001001010000000a001000020000000c00010101000000060001000200000006000002010000000c000001020000000200000003)

private theorem key539034112_slice0 : cauchyMapAt8 539034112 c4Blocks d2c3Map = poly289 := (CompiledRows.c4Check 539034112).trans (by decide +kernel)

private def poly290 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x31001000100000007100001010000000310000002000000030011000100000007001001010000000300100002)

private theorem key539034112_slice1 : cauchyMapAt8 539034112 P5Blocks negD2c2Map = poly290 := (CompiledRows.P5Check 539034112).trans (by decide +kernel)

private def poly291 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x3200001000000000320000001000000071010010000000007101000010000000710000101000000031000000200000003002001000000000300200001000000070010010100000003001000020000000300000102)

private theorem key539034112_slice2 : cauchyMapAt8 539034112 l5Blocks negL5Map = poly291 := (CompiledRows.l5Check 539034112).trans (by decide +kernel)

private theorem key539034112_slice3 : cauchyMapAt8 539034112 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539034112).trans (by decide +kernel)

private def poly292 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x2200100000000000410110000000000081001010000000008100100010000000610000200000000041000010100000002100000020000000200210000000000080011010000000008001100010000000600100200000000040010010100000002001000020000000c000101010000000600010002000000060000020100000008000001020000000200000003)

private theorem key539034112_sum : mergeRows8 32 [poly289, poly290, poly291, poly3] = poly292 := by decide +kernel

private theorem key539034112_sign : coefficientCheck8 poly292 = true := by decide +kernel

private theorem key539034112 : checkKey 539034112 = true :=
  checkSlices key539034112_slice0 key539034112_slice1 key539034112_slice2 key539034112_slice3 key539034112_sum key539034112_sign

private def poly293 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x42000000000000008101000000000000c1001000000000014100001000000000610000010000000141000000100000004002000000000000c001100000000001400100100000000060010001000000014001000010000000c0001010000000006000100100000000c000100010000000600000200000000080000011000000018000001010000000a000000110000000600000002)

private theorem key539034113_slice0 : cauchyMapAt8 539034113 c4Blocks d2c3Map = poly293 := (CompiledRows.c4Check 539034113).trans (by decide +kernel)

private def poly294 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x31000010000000003100000010000000300110000000000070010010000000003001000100000000700100001000000050001001000000007000001100000000300000011)

private theorem key539034113_slice1 : cauchyMapAt8 539034113 P5Blocks negD2c2Map = poly294 := (CompiledRows.P5Check 539034113).trans (by decide +kernel)

private def poly295 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x3200000000000000710100000000000071000010000000003100000100000000710000001000000030020000000000007001001000000000300100010000000070010000100000007000001010000000300000011)

private theorem key539034113_slice2 : cauchyMapAt8 539034113 l5Blocks negL5Map = poly295 := (CompiledRows.l5Check 539034113).trans (by decide +kernel)

private theorem key539034113_slice3 : cauchyMapAt8 539034113 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539034113).trans (by decide +kernel)

private def poly296 : Poly8 := wordPoly (nat_lit 14) (nat_lit 0xc1001000000000008100001000000000210000010000000081000000100000008001100000000000400100100000000010010001000000004001000010000000c000101000000000c000100010000000600000200000000100000010100000002000000110000000600000002)

private theorem key539034113_sum : mergeRows8 32 [poly293, poly294, poly295, poly3] = poly296 := by decide +kernel

private theorem key539034113_sign : coefficientCheck8 poly296 = true := by decide +kernel

private theorem key539034113 : checkKey 539034113 = true :=
  checkSlices key539034113_slice0 key539034113_slice1 key539034113_slice2 key539034113_slice3 key539034113_sum key539034113_sign

private theorem batch116 : Checked [539034114, 539034115, 539034128, 539034129, 539034130] := checkedRun (by decide +kernel)

private def poly297 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x40210010000000006021000010000000c02000101000000060200000200000008011101000000000c011100010000000c011002000000002801100101000000140110000200000018010101010000000c01010002000000180100020100000030010001020000000801000003000000060011020000000014001101010000000a001100020000001200100201000000180010010200000006001000030000000c000102010000001800010102000000040001000300000012000002020000000c00000103)

private theorem key539037696_slice0 : cauchyMapAt8 539037696 c4Blocks d2c3Map = poly297 := (CompiledRows.c4Check 539037696).trans (by decide +kernel)

private def poly298 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x10210000100000003011100010000000f01100101000000070110000200000007001101010000000300110002000000110010020100000017001001020000000500100003)

private theorem key539037696_slice1 : cauchyMapAt8 539037696 P5Blocks negD2c2Map = poly298 := (CompiledRows.P5Check 539037696).trans (by decide +kernel)

private def poly299 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xf0110010100000007011000020000000f01000102000000070011010100000003001100020000000700010102)

private theorem key539037696_slice2 : cauchyMapAt8 539037696 l5Blocks negL5Map = poly299 := (CompiledRows.l5Check 539037696).trans (by decide +kernel)

private theorem key539037696_slice3 : cauchyMapAt8 539037696 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037696).trans (by decide +kernel)

private def poly300 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x40210010000000004021000010000000c020001010000000602000002000000080111010000000008011100010000000c011002000000000801100101000000040110000200000018010101010000000c010100020000001801000201000000200100010200000008010000030000000600110200000000040011010100000002001100020000000c000102010000001000010102000000040001000300000012000002020000000c00000103)

private theorem key539037696_sum : mergeRows8 32 [poly297, poly298, poly299, poly3] = poly300 := by decide +kernel

private theorem key539037696_sign : coefficientCheck8 poly300 = true := by decide +kernel

private theorem key539037696 : checkKey 539037696 = true :=
  checkSlices key539037696_slice0 key539037696_slice1 key539037696_slice2 key539037696_slice3 key539037696_sum key539037696_sign

private def poly301 : Poly8 := (wordPoly (nat_lit 32) (nat_lit 0x6020000100000000c020000010000000c0111000000000028011001000000000c01100010000000280110000100000018010101000000000c01010010000000180101000100000018010002000000002001000110000000600100010100000028010000110000001801000002000000140011010000000006001100100000001400110001000000120010020000000018001001100000003000100101000000120010001100000012001000020000000c000102000000001000010110000000300001010100000014000100110000000c00010002000000120000021000000024000002010000003c0000011100000024000001020000001200000012) ++ wordPoly (nat_lit 2) (nat_lit 0x6021000000000000c02000100))

private theorem key539037697_slice0 : cauchyMapAt8 539037697 c4Blocks d2c3Map = poly301 := (CompiledRows.c4Check 539037697).trans (by decide +kernel)

private def poly302 : Poly8 := wordPoly (nat_lit 22) (nat_lit 0x102100000000000050200001000000003011100000000000f0110010000000007011000100000000f011000010000000b010100100000001f010001100000000f0100001100000007001101000000000300110010000000070011000100000011001002000000000b001001100000002f001001010000000b0010001100000011001000020000000f000101100000000700010011000000110000021000000017000001110000000500000012)

private theorem key539037697_slice1 : cauchyMapAt8 539037697 P5Blocks negD2c2Map = poly302 := (CompiledRows.P5Check 539037697).trans (by decide +kernel)

private def poly303 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xf0110010000000007011000100000000f011000010000001f010001010000000f0100001100000007001101000000000300110010000000070011000100000017001001100000000b001000110000000f0001010100000007000100110000001700000111)

private theorem key539037697_slice2 : cauchyMapAt8 539037697 l5Blocks negL5Map = poly303 := (CompiledRows.l5Check 539037697).trans (by decide +kernel)

private theorem key539037697_slice3 : cauchyMapAt8 539037697 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037697).trans (by decide +kernel)

private def poly304 : Poly8 := wordPoly (nat_lit 26) (nat_lit 0x4021000000000000c020001000000000c0200000100000008011100000000000801100100000000030110001000000008011000010000001801010100000000180101000100000018010002000000004001000101000000080100001100000018010000020000000400110100000000010011001000000004001100010000000b0010011000000005001000110000000c00010200000000200001010100000004000100110000000c0001000200000024000002010000000c0000011100000024000001020000000c00000012)

private theorem key539037697_sum : mergeRows8 32 [poly301, poly302, poly303, poly3] = poly304 := by decide +kernel

private theorem key539037697_sign : coefficientCheck8 poly304 = true := by decide +kernel

private theorem key539037697 : checkKey 539037697 = true :=
  checkSlices key539037697_slice0 key539037697_slice1 key539037697_slice2 key539037697_slice3 key539037697_sum key539037697_sign

private def poly305 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0x60200000000000014011000000000000c010100000000003001000100000000280100001000000018010000010000000a00110000000000180010010000000012001000100000001200100001000000180001010000000014000100100000000c0001000100000012000002000000003c0000011000000024000001010000000c000000200000002400000011)

private theorem key539037698_slice0 : cauchyMapAt8 539037698 c4Blocks d2c3Map = poly305 := (CompiledRows.c4Check 539037698).trans (by decide +kernel)

private def poly306 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7011000000000000f01000010000000030011000000000017001001000000000b001000100000001100100001000000070001001000000017000001100000000b00000011)

private theorem key539037698_slice1 : cauchyMapAt8 539037698 P5Blocks negD2c2Map = poly306 := (CompiledRows.P5Check 539037698).trans (by decide +kernel)

private def poly307 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x7011000000000000f010001000000000f0100001000000003001100000000000b001000100000000700010100000000070001001000000017000001100000000b00000020)

private theorem key539037698_slice2 : cauchyMapAt8 539037698 l5Blocks negL5Map = poly307 := (CompiledRows.l5Check 539037698).trans (by decide +kernel)

private theorem key539037698_slice3 : cauchyMapAt8 539037698 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037698).trans (by decide +kernel)

private def poly308 : Poly8 := wordPoly (nat_lit 15) (nat_lit 0x60200000000000004011000000000000c0101000000000020010001000000000801000010000000180100000100000002001100000000000500100010000000100001010000000004000100100000000c0001000100000012000002000000000c0000011000000024000001010000001800000011)

private theorem key539037698_sum : mergeRows8 32 [poly305, poly306, poly307, poly3] = poly308 := by decide +kernel

private theorem key539037698_sign : coefficientCheck8 poly308 = true := by decide +kernel

private theorem key539037698 : checkKey 539037698 = true :=
  checkSlices key539037698_slice0 key539037698_slice1 key539037698_slice2 key539037698_slice3 key539037698_sum key539037698_sign

private theorem batch120 : Checked [539037699] := checkedRun (by decide +kernel)

private def poly309 : Poly8 := wordPoly (nat_lit 28) (nat_lit 0x40210000000000004020010000000000c0200000100000008011100000000000801101000000000180110010000000028011000010000000801011000000000180101000100000008010011000000001c010010010000003001000101000000300100000200000004001110000000000c0011010000000014001100010000000c0010110000000012001010010000002400100101000000180010000200000004000111000000000e00011001000000180001010100000018000100020000001800001101000000180000100200000024000001020000000c00000003)

private theorem key539037712_slice0 : cauchyMapAt8 539037712 c4Blocks d2c3Map = poly309 := (CompiledRows.c4Check 539037712).trans (by decide +kernel)

private def poly310 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xf0110000100000007010010010000000700110001000000230010010100000017001000020000000300011001)

private theorem key539037712_slice1 : cauchyMapAt8 539037712 P5Blocks negD2c2Map = poly310 := (CompiledRows.P5Check 539037712).trans (by decide +kernel)

private def poly311 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x7011010000000000f0110000100000007010010010000000f01000002000000030011100000000007001100010000000b00101001000000030001100100000007000100020000000b00001002)

private theorem key539037712_slice2 : cauchyMapAt8 539037712 l5Blocks negL5Map = poly311 := (CompiledRows.l5Check 539037712).trans (by decide +kernel)

private theorem key539037712_slice3 : cauchyMapAt8 539037712 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037712).trans (by decide +kernel)

private def poly312 : Poly8 := wordPoly (nat_lit 24) (nat_lit 0x40210000000000004020010000000000c020000010000000801110000000000180110010000000008011000010000000801011000000000180101000100000008010011000000000c01001001000000300100010100000020010000020000000c0011010000000004001100010000000c001011000000000600101001000000040001110000000006000110010000001800010101000000100001000200000018000011010000000c0000100200000024000001020000000c00000003)

private theorem key539037712_sum : mergeRows8 32 [poly309, poly310, poly311, poly3] = poly312 := by decide +kernel

private theorem key539037712_sign : coefficientCheck8 poly312 = true := by decide +kernel

private theorem key539037712 : checkKey 539037712 = true :=
  checkSlices key539037712_slice0 key539037712_slice1 key539037712_slice2 key539037712_slice3 key539037712_sum key539037712_sign

private def poly313 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0xc02000000000000280110000000000018010100000000001c01001000000000300100010000000020010000100000006001000001000000140011000000000012001010000000002400100100000000180010001000000030001000010000000e0001100000000018000101000000001000010010000000300001000100000018000011000000000c000010100000003000001001000000240000011000000048000001010000003c000000110000002400000002)

private theorem key539037713_slice0 : cauchyMapAt8 539037713 c4Blocks d2c3Map = poly313 := (CompiledRows.c4Check 539037713).trans (by decide +kernel)

private def poly314 : Poly8 := wordPoly (nat_lit 12) (nat_lit 0xf0110000000000007010010000000001f01000010000000070011000000000023001001000000000b001000100000002f0010000100000003000110000000000f000100100000000b0000101000000023000001100000001700000011)

private theorem key539037713_slice1 : cauchyMapAt8 539037713 P5Blocks negD2c2Map = poly314 := (CompiledRows.P5Check 539037713).trans (by decide +kernel)

private def poly315 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xf0110000000000007010010000000001f0100000100000007001100000000000b00101000000000170010001000000003000110000000000f0001000100000017000010010000001700000011)

private theorem key539037713_slice2 : cauchyMapAt8 539037713 l5Blocks negL5Map = poly315 := (CompiledRows.l5Check 539037713).trans (by decide +kernel)

private theorem key539037713_slice3 : cauchyMapAt8 539037713 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037713).trans (by decide +kernel)

private def poly316 : Poly8 := wordPoly (nat_lit 17) (nat_lit 0xc02000000000000080110000000000018010100000000000c0100100000000030010001000000004001000001000000040011000000000006001010000000000b001000100000000600011000000000180001010000000020000100010000001800001100000000180000100100000048000001010000000c000000110000002400000002)

private theorem key539037713_sum : mergeRows8 32 [poly313, poly314, poly315, poly3] = poly316 := by decide +kernel

private theorem key539037713_sign : coefficientCheck8 poly316 = true := by decide +kernel

private theorem key539037713 : checkKey 539037713 = true :=
  checkSlices key539037713_slice0 key539037713_slice1 key539037713_slice2 key539037713_slice3 key539037713_sum key539037713_sign

private def poly317 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x300100000000000018001000000000001800010000000000180000100000000024000001000000003c000000100000002400000001)

private theorem key539037714_slice0 : cauchyMapAt8 539037714 c4Blocks d2c3Map = poly317 := (CompiledRows.c4Check 539037714).trans (by decide +kernel)

private theorem key539037714_slice1 : cauchyMapAt8 539037714 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 539037714).trans (by decide +kernel)

private def poly318 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0xf0100000000000007000100000000000b000010000000001700000010)

private theorem key539037714_slice2 : cauchyMapAt8 539037714 l5Blocks negL5Map = poly318 := (CompiledRows.l5Check 539037714).trans (by decide +kernel)

private theorem key539037714_slice3 : cauchyMapAt8 539037714 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037714).trans (by decide +kernel)

private def poly319 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0x200100000000000010000100000000000c0000100000000024000001000000000c000000100000002400000001)

private theorem key539037714_sum : mergeRows8 32 [poly317, poly14, poly318, poly3] = poly319 := by decide +kernel

private theorem key539037714_sign : coefficientCheck8 poly319 = true := by decide +kernel

private theorem key539037714 : checkKey 539037714 = true :=
  checkSlices key539037714_slice0 key539037714_slice1 key539037714_slice2 key539037714_slice3 key539037714_sum key539037714_sign

private theorem batch124 : Checked [539037715, 539037728, 539037729, 539037730] := checkedRun (by decide +kernel)

private def poly320 : Poly8 := wordPoly (nat_lit 29) (nat_lit 0x41110000000000008110001000000000c1100000100000004101100000000001010100100000000101010000100000008100101000000000c100100010000000c100002000000002810000101000000141000000200000004012000000000001001100100000000180110000100000018010001010000000c010000020000000400210000000000100020010000000010002000010000001000110100000000180011000100000018001002000000005000100101000000280010000200000018000101010000000c00010002000000180000020100000030000001020000000800000003)

private theorem key539037952_slice0 : cauchyMapAt8 539037952 c4Blocks d2c3Map = poly320 := (CompiledRows.c4Check 539037952).trans (by decide +kernel)

private def poly321 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x31100000100000003100100010000000f100001010000000710000002000000070110000100000007001100010000001f001001010000000f00100002)

private theorem key539037952_slice1 : cauchyMapAt8 539037952 P5Blocks negD2c2Map = poly321 := (CompiledRows.P5Check 539037952).trans (by decide +kernel)

private def poly322 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0xf101001000000000f101000010000000f1000010100000007100000020000000f002001000000000f002000010000001f001001010000000f001000020000000f00000102)

private theorem key539037952_slice2 : cauchyMapAt8 539037952 l5Blocks negL5Map = poly322 := (CompiledRows.l5Check 539037952).trans (by decide +kernel)

private theorem key539037952_slice3 : cauchyMapAt8 539037952 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037952).trans (by decide +kernel)

private def poly323 : Poly8 := wordPoly (nat_lit 25) (nat_lit 0x411100000000000081100010000000008110000010000000410110000000000081001010000000008100100010000000c100002000000000810000101000000041000000200000004012000000000001001100100000000100110000100000018010001010000000c0100000200000004002100000000001000110100000000100011000100000018001002000000001000100101000000080010000200000018000101010000000c00010002000000180000020100000020000001020000000800000003)

private theorem key539037952_sum : mergeRows8 32 [poly320, poly321, poly322, poly3] = poly323 := by decide +kernel

private theorem key539037952_sign : coefficientCheck8 poly323 = true := by decide +kernel

private theorem key539037952 : checkKey 539037952 = true :=
  checkSlices key539037952_slice0 key539037952_slice1 key539037952_slice2 key539037952_slice3 key539037952_sum key539037952_sign

private def poly324 : Poly8 := wordPoly (nat_lit 23) (nat_lit 0xc1100000000000010101000000000000c1001000000000028100001000000000c100000100000002810000001000000180110000000000018010001000000000c0100001000000018010000010000001000200000000000180011000000000050001001000000001800100010000000500010000100000018000101000000000c00010010000000180001000100000018000002000000002000000110000000600000010100000028000000110000001800000002)

private theorem key539037953_slice0 : cauchyMapAt8 539037953 c4Blocks d2c3Map = poly324 := (CompiledRows.c4Check 539037953).trans (by decide +kernel)

private def poly325 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x710000100000000071000000100000007011000000000000b0100001000000007001100000000001f001001000000000f001000100000001f001000010000000b000100100000001f000001100000000f00000011)

private theorem key539037953_slice1 : cauchyMapAt8 539037953 P5Blocks negD2c2Map = poly325 := (CompiledRows.P5Check 539037953).trans (by decide +kernel)

private def poly326 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0xf101000000000000f1000010000000007100000100000000f100000010000000f002000000000001f001001000000000f001000100000001f001000010000001f000001010000000f00000011)

private theorem key539037953_slice2 : cauchyMapAt8 539037953 l5Blocks negL5Map = poly326 := (CompiledRows.l5Check 539037953).trans (by decide +kernel)

private theorem key539037953_slice3 : cauchyMapAt8 539037953 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037953).trans (by decide +kernel)

private def poly327 : Poly8 := wordPoly (nat_lit 18) (nat_lit 0xc110000000000000c100100000000001010000100000000041000001000000010100000010000001001100000000000180100010000000018010000010000001000110000000000100010010000000007001000100000001000100001000000180001010000000018000100010000001800000200000000400000010100000008000000110000001800000002)

private theorem key539037953_sum : mergeRows8 32 [poly324, poly325, poly326, poly3] = poly327 := by decide +kernel

private theorem key539037953_sign : coefficientCheck8 poly327 = true := by decide +kernel

private theorem key539037953 : checkKey 539037953 = true :=
  checkSlices key539037953_slice0 key539037953_slice1 key539037953_slice2 key539037953_slice3 key539037953_sum key539037953_sign

private def poly328 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x14100000000000000c0100000000000028001000000000000c00010000000000300000010000000028000000100000001800000001)

private theorem key539037954_slice0 : cauchyMapAt8 539037954 c4Blocks d2c3Map = poly328 := (CompiledRows.c4Check 539037954).trans (by decide +kernel)

private theorem key539037954_slice1 : cauchyMapAt8 539037954 P5Blocks negD2c2Map = poly37 := (CompiledRows.P5Check 539037954).trans (by decide +kernel)

private def poly329 : Poly8 := wordPoly (nat_lit 4) (nat_lit 0x7100000000000000f001000000000000f000001000000000f00000010)

private theorem key539037954_slice2 : cauchyMapAt8 539037954 l5Blocks negL5Map = poly329 := (CompiledRows.l5Check 539037954).trans (by decide +kernel)

private theorem key539037954_slice3 : cauchyMapAt8 539037954 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037954).trans (by decide +kernel)

private def poly330 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0xc100000000000000c0100000000000008001000000000000c00010000000000200000010000000008000000100000001800000001)

private theorem key539037954_sum : mergeRows8 32 [poly328, poly37, poly329, poly3] = poly330 := by decide +kernel

private theorem key539037954_sign : coefficientCheck8 poly330 = true := by decide +kernel

private theorem key539037954 : checkKey 539037954 = true :=
  checkSlices key539037954_slice0 key539037954_slice1 key539037954_slice2 key539037954_slice3 key539037954_sum key539037954_sign

private theorem batch128 : Checked [539037955] := checkedRun (by decide +kernel)

private def poly331 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x4110000000000000c101000000000000410010000000000041000100000000010100001000000001c100000010000000a01100000000000040100100000000010010000010000000c002000000000000a0011000000000008001010000000002000100100000000380010000100000004000110000000001000010001000000100000100100000020000001010000002000000002)

private theorem key539037968_slice0 : cauchyMapAt8 539037968 c4Blocks d2c3Map = poly331 := (CompiledRows.c4Check 539037968).trans (by decide +kernel)

private def poly332 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7100000010000001700100001)

private theorem key539037968_slice1 : cauchyMapAt8 539037968 P5Blocks negD2c2Map = poly332 := (CompiledRows.P5Check 539037968).trans (by decide +kernel)

private theorem key539037968_slice2 : cauchyMapAt8 539037968 l5Blocks negL5Map = poly58 := (CompiledRows.l5Check 539037968).trans (by decide +kernel)

private theorem key539037968_slice3 : cauchyMapAt8 539037968 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037968).trans (by decide +kernel)

private def poly333 : Poly8 := wordPoly (nat_lit 19) (nat_lit 0x41100000000000004101000000000000410010000000000041000100000000010100001000000000c100000010000000a011000000000000401001000000000100100000100000004002000000000000a0011000000000008001010000000002000100100000000100010000100000004000110000000001000010001000000100000100100000020000001010000001800000002)

private theorem key539037968_sum : mergeRows8 32 [poly331, poly332, poly58, poly3] = poly333 := by decide +kernel

private theorem key539037968_sign : coefficientCheck8 poly333 = true := by decide +kernel

private theorem key539037968 : checkKey 539037968 = true :=
  checkSlices key539037968_slice0 key539037968_slice1 key539037968_slice2 key539037968_slice3 key539037968_sum key539037968_sign

private def poly334 : Poly8 := wordPoly (nat_lit 8) (nat_lit 0x1c100000000000001001000000000000380010000000000010000100000000001000001000000000200000010000000018000000100000004000000001)

private theorem key539037969_slice0 : cauchyMapAt8 539037969 c4Blocks d2c3Map = poly334 := (CompiledRows.c4Check 539037969).trans (by decide +kernel)

private theorem key539037969_slice1 : cauchyMapAt8 539037969 P5Blocks negD2c2Map = poly14 := (CompiledRows.P5Check 539037969).trans (by decide +kernel)

private theorem key539037969_slice2 : cauchyMapAt8 539037969 l5Blocks negL5Map = poly62 := (CompiledRows.l5Check 539037969).trans (by decide +kernel)

private theorem key539037969_slice3 : cauchyMapAt8 539037969 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539037969).trans (by decide +kernel)

private def poly335 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x1410000000000000100100000000000010001000000000001000010000000000100000100000000020000001000000003000000001)

private theorem key539037969_sum : mergeRows8 32 [poly334, poly14, poly62, poly3] = poly335 := by decide +kernel

private theorem key539037969_sign : coefficientCheck8 poly335 = true := by decide +kernel

private theorem key539037969 : checkKey 539037969 = true :=
  checkSlices key539037969_slice0 key539037969_slice1 key539037969_slice2 key539037969_slice3 key539037969_sum key539037969_sign

private theorem batch131 : Checked [539037970, 539037984, 539037985, 539038208, 539038209] := checkedRun (by decide +kernel)

private theorem batch132 : Checked [539038210, 539038224, 539038225] := checkedRun (by decide +kernel)

private def poly336 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0x20120000000000008011001000000000c011000010000000c01000101000000060100000200000004002001000000000400200001000000060010020000000014001001010000000a0010000200000006000002010000000c000001020000000200000003)

private theorem key539041792_slice0 : cauchyMapAt8 539041792 c4Blocks d2c3Map = poly336 := (CompiledRows.c4Check 539041792).trans (by decide +kernel)

private def poly337 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30110000100000007001001010000000300100002)

private theorem key539041792_slice1 : cauchyMapAt8 539041792 P5Blocks negD2c2Map = poly337 := (CompiledRows.P5Check 539041792).trans (by decide +kernel)

private theorem key539041792_slice2 : cauchyMapAt8 539041792 l5Blocks negL5Map = poly229 := (CompiledRows.l5Check 539041792).trans (by decide +kernel)

private theorem key539041792_slice3 : cauchyMapAt8 539041792 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539041792).trans (by decide +kernel)

private def poly338 : Poly8 := wordPoly (nat_lit 11) (nat_lit 0x201200000000000080110010000000008011000010000000c010001010000000601000002000000060010020000000004001001010000000200100002000000060000020100000008000001020000000200000003)

private theorem key539041792_sum : mergeRows8 32 [poly336, poly337, poly229, poly3] = poly338 := by decide +kernel

private theorem key539041792_sign : coefficientCheck8 poly338 = true := by decide +kernel

private theorem key539041792 : checkKey 539041792 = true :=
  checkSlices key539041792_slice0 key539041792_slice1 key539041792_slice2 key539041792_slice3 key539041792_sum key539041792_sign

private def poly339 : Poly8 := wordPoly (nat_lit 13) (nat_lit 0xc011000000000000c0100010000000006010000100000000c0100000100000004002000000000001400100100000000060010001000000014001000010000000600000200000000080000011000000018000001010000000a000000110000000600000002)

private theorem key539041793_slice0 : cauchyMapAt8 539041793 c4Blocks d2c3Map = poly339 := (CompiledRows.c4Check 539041793).trans (by decide +kernel)

private def poly340 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x301100000000000050100001000000007001001000000000300100010000000070010000100000007000001100000000300000011)

private theorem key539041793_slice1 : cauchyMapAt8 539041793 P5Blocks negD2c2Map = poly340 := (CompiledRows.P5Check 539041793).trans (by decide +kernel)

private theorem key539041793_slice2 : cauchyMapAt8 539041793 l5Blocks negL5Map = poly233 := (CompiledRows.l5Check 539041793).trans (by decide +kernel)

private theorem key539041793_slice3 : cauchyMapAt8 539041793 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539041793).trans (by decide +kernel)

private def poly341 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x8011000000000000c010001000000000c010000010000000400100100000000010010001000000004001000010000000600000200000000100000010100000002000000110000000600000002)

private theorem key539041793_sum : mergeRows8 32 [poly339, poly340, poly233, poly3] = poly341 := by decide +kernel

private theorem key539041793_sign : coefficientCheck8 poly341 = true := by decide +kernel

private theorem key539041793 : checkKey 539041793 = true :=
  checkSlices key539041793_slice0 key539041793_slice1 key539041793_slice2 key539041793_slice3 key539041793_sum key539041793_sign

private theorem batch135 : Checked [539041794, 539041795] := checkedRun (by decide +kernel)

private def poly342 : Poly8 := wordPoly (nat_lit 10) (nat_lit 0x80110000000000002010010000000000c01000001000000040020000000000002001010000000000c00100100000000140010000100000004000010010000000c000001010000000c00000002)

private theorem key539041808_slice0 : cauchyMapAt8 539041808 c4Blocks d2c3Map = poly342 := (CompiledRows.c4Check 539041808).trans (by decide +kernel)

private def poly343 : Poly8 := wordPoly (nat_lit 1) (nat_lit 0x700100001)

private theorem key539041808_slice1 : cauchyMapAt8 539041808 P5Blocks negD2c2Map = poly343 := (CompiledRows.P5Check 539041808).trans (by decide +kernel)

private def poly344 : Poly8 := wordPoly (nat_lit 3) (nat_lit 0x30020000000000007001000010000000300000002)

private theorem key539041808_slice2 : cauchyMapAt8 539041808 l5Blocks negL5Map = poly344 := (CompiledRows.l5Check 539041808).trans (by decide +kernel)

private theorem key539041808_slice3 : cauchyMapAt8 539041808 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539041808).trans (by decide +kernel)

private def poly345 : Poly8 := wordPoly (nat_lit 9) (nat_lit 0x80110000000000002010010000000000c0100000100000002001010000000000c00100100000000040010000100000004000010010000000c000001010000000800000002)

private theorem key539041808_sum : mergeRows8 32 [poly342, poly343, poly344, poly3] = poly345 := by decide +kernel

private theorem key539041808_sign : coefficientCheck8 poly345 = true := by decide +kernel

private theorem key539041808 : checkKey 539041808 = true :=
  checkSlices key539041808_slice0 key539041808_slice1 key539041808_slice2 key539041808_slice3 key539041808_sum key539041808_sign

private def poly346 : Poly8 := wordPoly (nat_lit 6) (nat_lit 0xc01000000000000140010000000000004000010000000000c0000010000000008000000100000001800000001)

private theorem key539041809_slice0 : cauchyMapAt8 539041809 c4Blocks d2c3Map = poly346 := (CompiledRows.c4Check 539041809).trans (by decide +kernel)

private theorem key539041809_slice1 : cauchyMapAt8 539041809 P5Blocks negD2c2Map = poly206 := (CompiledRows.P5Check 539041809).trans (by decide +kernel)

private def poly347 : Poly8 := wordPoly (nat_lit 2) (nat_lit 0x7001000000000000700000001)

private theorem key539041809_slice2 : cauchyMapAt8 539041809 l5Blocks negL5Map = poly347 := (CompiledRows.l5Check 539041809).trans (by decide +kernel)

private theorem key539041809_slice3 : cauchyMapAt8 539041809 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539041809).trans (by decide +kernel)

private def poly348 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0xc01000000000000040010000000000004000010000000000c000001000000001000000001)

private theorem key539041809_sum : mergeRows8 32 [poly346, poly206, poly347, poly3] = poly348 := by decide +kernel

private theorem key539041809_sign : coefficientCheck8 poly348 = true := by decide +kernel

private theorem key539041809 : checkKey 539041809 = true :=
  checkSlices key539041809_slice0 key539041809_slice1 key539041809_slice2 key539041809_slice3 key539041809_sum key539041809_sign

private theorem batch138 : Checked [539041810, 539041824, 539041825, 539042048, 539042049] := checkedRun (by decide +kernel)

private theorem batch139 : Checked [539042050, 539042064, 539042065, 539099136] := checkedRun (by decide +kernel)

private def poly349 : Poly8 := wordPoly (nat_lit 21) (nat_lit 0x602010000000000060200010000000004020000100000000c020000010000000601020000000000180101010000000010010100100000003001010001000000120100011000000024010001010000001e010000110000001201000002000000060002010000000004000200100000000c00020001000000120001011000000024000101010000001e00010011000000120001000200000024000001110000000c00000012)

private theorem key539099137_slice0 : cauchyMapAt8 539099137 c4Blocks d2c3Map = poly349 := (CompiledRows.c4Check 539099137).trans (by decide +kernel)

private def poly350 : Poly8 := wordPoly (nat_lit 7) (nat_lit 0x3020000100000000f0101001000000011010001100000000b01000011000000030002001000000011000101100000000b00010011)

private theorem key539099137_slice1 : cauchyMapAt8 539099137 P5Blocks negD2c2Map = poly350 := (CompiledRows.P5Check 539099137).trans (by decide +kernel)

private def poly351 : Poly8 := wordPoly (nat_lit 5) (nat_lit 0x3020000010000000f010100010000000b0100001100000003000200010000000b00010011)

private theorem key539099137_slice2 : cauchyMapAt8 539099137 l5Blocks negL5Map = poly351 := (CompiledRows.l5Check 539099137).trans (by decide +kernel)

private theorem key539099137_slice3 : cauchyMapAt8 539099137 P6m6N6Blocks W0Map = poly3 := (CompiledRows.P6m6N6Check 539099137).trans (by decide +kernel)

private def poly352 : Poly8 := wordPoly (nat_lit 16) (nat_lit 0x602010000000000060200010000000008020000010000000601020000000000180101010000000020010100010000002401000101000000060100001100000012010000020000000600020100000000080002000100000024000101010000000600010011000000120001000200000024000001110000000c00000012)

private theorem key539099137_sum : mergeRows8 32 [poly349, poly350, poly351, poly3] = poly352 := by decide +kernel

private theorem key539099137_sign : coefficientCheck8 poly352 = true := by decide +kernel

private theorem key539099137 : checkKey 539099137 = true :=
  checkSlices key539099137_slice0 key539099137_slice1 key539099137_slice2 key539099137_slice3 key539099137_sum key539099137_sign

private theorem certified : Checked shard52 :=
  (both
 (both
 (both
 (both
 (both
 (both
 (both
 batch0
 (single key538058752))
 (both
 (single key538058753)
 batch3))
 (both
 (both
 (single key538059008)
 (single key538059009))
 (both
 batch6
 batch7)))
 (both
 (both
 (both
 (single key538116097)
 (single key538116098))
 (both
 batch10
 (single key538116113)))
 (both
 (both
 batch12
 (single key538116352))
 (both
 (single key538116353)
 (both
 (single key538116354)
 batch16)))))
 (both
 (both
 (both
 (both
 (single key538116608)
 (single key538116609))
 (both
 batch19
 (single key538120192)))
 (both
 (both
 (single key538120193)
 batch22)
 (both
 (single key538120448)
 (both
 (single key538120449)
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
 (single key538968065)
 (single key538968066))
 (both
 batch32
 (both
 (single key538968080)
 (single key538968081)))))))
 (both
 (both
 (both
 (both
 (both
 (single key538968082)
 (single key538968083))
 (both
 (single key538968096)
 (single key538968097)))
 (both
 (both
 (single key538968098)
 batch40)
 (both
 (single key538968113)
 batch42)))
 (both
 (both
 (both
 (single key538968320)
 (single key538968321))
 (both
 (single key538968322)
 batch46))
 (both
 (both
 (single key538968336)
 (single key538968337))
 (both
 (single key538968338)
 (both
 batch50
 (single key538968352))))))
 (both
 (both
 (both
 (both
 (single key538968353)
 batch53)
 (both
 (single key538968576)
 (single key538968577)))
 (both
 (both
 (single key538968578)
 batch57)
 (both
 (single key538968592)
 (both
 (single key538968593)
 batch60))))
 (both
 (both
 (both
 (single key538972160)
 (single key538972161))
 (both
 (single key538972162)
 batch64))
 (both
 (both
 (single key538972176)
 (single key538972177))
 (both
 (single key538972178)
 (both
 batch68
 (single key538972192))))))))
 (both
 (both
 (both
 (both
 (both
 (both
 (single key538972193)
 (single key538972194))
 (both
 batch72
 (single key538972416)))
 (both
 (both
 (single key538972417)
 (single key538972418))
 (both
 batch76
 (single key538972432))))
 (both
 (both
 (both
 (single key538972433)
 (single key538972434))
 (both
 batch80
 (single key538972672)))
 (both
 (both
 (single key538972673)
 batch83)
 (both
 (single key538976256)
 (both
 (single key538976257)
 (single key538976258))))))
 (both
 (both
 (both
 (both
 batch87
 (single key538976272))
 (both
 (single key538976273)
 batch90))
 (both
 (both
 batch91
 (single key538976513))
 (both
 batch93
 (both
 batch94
 (single key539033600)))))
 (both
 (both
 (both
 (single key539033601)
 (single key539033602))
 (both
 batch98
 (single key539033616)))
 (both
 (both
 (single key539033617)
 (single key539033618))
 (both
 batch102
 (both
 (single key539033632)
 (single key539033633)))))))
 (both
 (both
 (both
 (both
 (both
 batch105
 (single key539033856))
 (both
 (single key539033857)
 (single key539033858)))
 (both
 (both
 batch109
 (single key539033872))
 (both
 (single key539033873)
 (both
 (single key539033874)
 batch113))))
 (both
 (both
 (both
 (single key539034112)
 (single key539034113))
 (both
 batch116
 (single key539037696)))
 (both
 (both
 (single key539037697)
 (single key539037698))
 (both
 batch120
 (both
 (single key539037712)
 (single key539037713))))))
 (both
 (both
 (both
 (both
 (single key539037714)
 batch124)
 (both
 (single key539037952)
 (single key539037953)))
 (both
 (both
 (single key539037954)
 batch128)
 (both
 (single key539037968)
 (both
 (single key539037969)
 batch131))))
 (both
 (both
 (both
 batch132
 (single key539041792))
 (both
 (single key539041793)
 batch135))
 (both
 (both
 (single key539041808)
 (single key539041809))
 (both
 batch138
 (both
 batch139
 (single key539099137)))))))))

theorem shard52_all : (shard52.all fun k => coefficientCheck8 (cauchySumMapAt8 k bandPairs)) = true := certified.valid

theorem shard52_coeff : ∀ k ∈ shard52, coefficientCheck8 (cauchySumMapAt8 k bandPairs) = true :=
  List.all_eq_true.mp shard52_all

#print axioms shard52_all

#print axioms shard52_coeff

end Conjectures.EnzymeCRNT.VassenaBandShard52
