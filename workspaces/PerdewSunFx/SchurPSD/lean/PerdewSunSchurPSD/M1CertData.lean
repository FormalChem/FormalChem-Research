set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

namespace PerdewSunSchurPSD.M1Interval

/-- Fixed-point scale 2^40 = 1099511627776 (pure Nat for GMP kernel speed). -/
def unit : Nat := 1099511627776
def unitM1 : Nat := 1099511627775
def u2 : Nat := 1208925819614629174706176
def u3 : Nat := 1329227995784915872903807060280344576
def u4 : Nat := 1461501637330902918203684832716283019655932542976
def u5 : Nat := 1606938044258990275541962092341162602522202993782792835301376
def u7 : Nat := 1942668892225729070919461906823518906642406839052139521251812409738904285205208498176
def u15 : Nat := 4149515568880992958512407863691161151012446232242436899995657329690652811412908146399707048947103794288197886611300789182395151075411775307886874834113963687061181803401509523685376

/-- Nonnegative interval `[lo / unit, hi / unit]`. -/
structure NBox where
  lo : Nat
  hi : Nat
deriving Repr, DecidableEq

/-- Signed interval `[(loP - loN) / unit, (hiP - hiN) / unit]`. -/
structure SBox where
  loP : Nat
  loN : Nat
  hiP : Nat
  hiN : Nat
deriving Repr, DecidableEq

def NBox.add (a b : NBox) : NBox := ⟨a.lo + b.lo, a.hi + b.hi⟩
def NBox.mul (a b : NBox) : NBox := ⟨(a.lo * b.lo) / unit, (a.hi * b.hi + unitM1) / unit⟩
def NBox.scale (k : Nat) (a : NBox) : NBox := ⟨k * a.lo, k * a.hi⟩
def NBox.divNat (a : NBox) (k : Nat) : NBox := ⟨a.lo / k, (a.hi + k - 1) / k⟩
def NBox.recipGe1 (a : NBox) : NBox :=
  let loD := if Nat.ble unit a.lo then a.lo else unit
  let hiD := if Nat.ble unit a.hi then a.hi else unit
  ⟨u2 / hiD, (u2 + loD - 1) / loD⟩

def SBox.norm (s : SBox) : SBox :=
  ⟨s.loP - s.loN, s.loN - s.loP, s.hiP - s.hiN, s.hiN - s.hiP⟩
def SBox.subNBox (p n : NBox) : SBox := SBox.norm ⟨p.lo, n.hi, p.hi, n.lo⟩
def SBox.add (a b : SBox) : SBox := ⟨a.loP + b.loP, a.loN + b.loN, a.hiP + b.hiP, a.hiN + b.hiN⟩
def SBox.sub (a b : SBox) : SBox := ⟨a.loP + b.hiN, a.loN + b.hiP, a.hiP + b.loN, a.hiN + b.loP⟩
def SBox.mulNBoxRaw (a : NBox) (s : SBox) : SBox :=
  ⟨(a.lo * s.loP) / unit, (a.hi * s.loN + unitM1) / unit,
   (a.hi * s.hiP + unitM1) / unit, (a.lo * s.hiN) / unit⟩

/-- Untrusted 3-step Newton hint for sqrt(r * unit), strictly positive. -/
def sqrtHint (r : Nat) : Nat :=
  let ru := r * unit
  let s0 := if Nat.ble 5497558138880 r then 2800000000000
    else if Nat.ble 2199023255552 r then 1800000000000
    else if Nat.ble unit r then 1250000000000
    else 800000000000
  let s1 := (s0 + ru / s0) / 2 + 1
  let s2 := (s1 + ru / s1) / 2 + 1
  (s2 + ru / s2) / 2 + 1

/-- Sound AM-GM square-root bounds for `r : Nat` in `unit` scale. -/
def sqrtNatLo (r : Nat) : Nat :=
  if Nat.beq r 0 then 0 else
    let s := sqrtHint r
    let q := (r * unit) / s
    if Nat.ble s q then s else q

def sqrtNatHi (r : Nat) : Nat :=
  if Nat.beq r 0 then 0 else
    let s := sqrtHint r
    let q := (r * unit + s - 1) / s
    if Nat.ble s q then q else s

def NBox.root (a : NBox) : NBox := ⟨sqrtNatLo a.lo, sqrtNatHi a.hi⟩

/-- Sound point bounds of `exp(-m / unit)` via range reduction by 128 and degree-5/6 Taylor. -/
def expNegNatLo (m : Nat) : Nat :=
  if Nat.beq m 0 then unit
  else if Nat.ble 21990232555520 m then 0
  else
    let yh := (m + 127) / 128
    let posLo := unit + (Nat.pow yh 2) / (2 * unit) + (Nat.pow yh 4) / (24 * u3)
    let negHi := yh + (Nat.pow yh 3 + 6 * u2 - 1) / (6 * u2) + (Nat.pow yh 5 + 120 * u4 - 1) / (120 * u4)
    let a := (Nat.pow (posLo - negHi) 16) / u15
    (Nat.pow a 8) / u7

def expNegNatHi (m : Nat) : Nat :=
  if Nat.beq m 0 then unit
  else if Nat.ble 21990232555520 m then 4096
  else
    let yl := m / 128
    let posHi := unit + (Nat.pow yl 2 + 2 * unit - 1) / (2 * unit)
      + (Nat.pow yl 4 + 24 * u3 - 1) / (24 * u3)
      + (Nat.pow yl 6 + 720 * u5 - 1) / (720 * u5)
    let negLo := yl + (Nat.pow yl 3) / (6 * u2) + (Nat.pow yl 5) / (120 * u4)
    let hi0 := if Nat.ble unit (posHi - negLo) then unit else posHi - negLo
    let a := (Nat.pow hi0 16 + u15 - 1) / u15
    let res := (Nat.pow a 8 + u7 - 1) / u7
    if Nat.ble unit res then unit else res

def NBox.expNeg (b : NBox) : NBox := ⟨expNegNatLo b.hi, expNegNatHi b.lo⟩

-- Certificate parameters (exact dyadic rationals in unit = 2^40 scale)
def certAlphaNum : Nat := 3242
def certAlpha : Nat := 870267748352
def certWidths : List Nat := [3, 7, 13]
structure Term where
  p : Nat
  q : Nat
  gAbs : Nat
  gPos : Bool
deriving Repr, DecidableEq

def certTerms : List Term := [
  ⟨3, 3, 265818210304, true⟩,
  ⟨3, 7, 815775350784, false⟩,
  ⟨3, 13, 1160647802880, false⟩,
  ⟨7, 3, 815775350784, false⟩,
  ⟨7, 7, 2845415833600, true⟩,
  ⟨7, 13, 1934882766848, true⟩,
  ⟨13, 3, 1160647802880, false⟩,
  ⟨13, 7, 1934882766848, true⟩,
  ⟨13, 13, 12811484790784, true⟩
]

def certKnots : List Nat := [0, 17179869184, 34359738368, 68719476736, 103079215104, 171798691840, 240518168576, 343597383680, 481036337152, 618475290624, 824633720832, 1099511627776, 1374389534720, 1649267441664]
def certHeights : List Nat := [561030103040, 807453851648, 1089579515904, 1370363002880, 1547261968384, 988110913536, 417148698624, 89389006848, 15032385536, 11542724608, 5905580032, 268435456, 268435456, 0]
def certSegments : List (Nat × Nat × Nat × Nat) := [
  (0, 17179869184, 561030103040, 807453851648),
  (17179869184, 34359738368, 807453851648, 1089579515904),
  (34359738368, 68719476736, 1089579515904, 1370363002880),
  (68719476736, 103079215104, 1370363002880, 1547261968384),
  (103079215104, 171798691840, 1547261968384, 988110913536),
  (171798691840, 240518168576, 988110913536, 417148698624),
  (240518168576, 343597383680, 417148698624, 89389006848),
  (343597383680, 481036337152, 89389006848, 15032385536),
  (481036337152, 618475290624, 15032385536, 11542724608),
  (618475290624, 824633720832, 11542724608, 5905580032),
  (824633720832, 1099511627776, 5905580032, 268435456),
  (1099511627776, 1374389534720, 268435456, 268435456),
  (1374389534720, 1649267441664, 268435456, 0)
]

def hLoAtSegs : List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (x0, x1, y0, y1) :: rest, x =>
    if Nat.ble x0 x && Nat.ble x x1 then (y0 * (x1 - x) + y1 * (x - x0)) / (x1 - x0)
    else hLoAtSegs rest x

def hLoAt (x : Nat) : Nat := hLoAtSegs certSegments x

def slopeAtSegs : List (Nat × Nat × Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | (x0, x1, y0, y1) :: rest, x =>
    if Nat.ble x0 x && Nat.ble x x1 then
      if Nat.ble y0 y1 then (((y1 - y0) * unit) / (x1 - x0), 0)
      else (0, ((y0 - y1) * unit) / (x1 - x0))
    else slopeAtSegs rest x

def interceptAt (mP mN x : Nat) : Nat × Nat :=
  let rp := hLoAt x + (mN * x) / unit
  let rn := (mP * x + unitM1) / unit
  (rp - rn, rn - rp)

def minPair (a b : Nat × Nat) : Nat × Nat :=
  if Nat.ble (a.1 + b.2) (b.1 + a.2) then a else b

def minIntercept (mP mN : Nat) (l : List Nat) (acc : Nat × Nat) : Nat × Nat :=
  l.foldl (fun a x => minPair a (interceptAt mP mN x)) acc

def lowerLine (lo hi : Nat) : Nat × Nat × Nat × Nat :=
  let mid := (lo + hi) / 2
  let mp := slopeAtSegs certSegments mid
  let a0 := minPair (interceptAt mp.1 mp.2 lo) (interceptAt mp.1 mp.2 hi)
  let inner := certKnots.filter (fun xk => Nat.ble (lo + 1) xk && Nat.ble (xk + 1) hi)
  let res := minIntercept mp.1 mp.2 inner a0
  (res.1, res.2, mp.1, mp.2)

def basePtHi (aP aN mP mN cP cN kP kN t_i : Nat) (t3 t6 : NBox) (u_i : Nat) : Nat × Nat :=
  let au1t := NBox.mul ⟨certAlpha, certAlpha⟩ (NBox.mul ⟨u_i, u_i⟩ ⟨unit + t_i, unit + t_i⟩)
  let p1 := SBox.mulNBoxRaw t3 (SBox.subNBox ⟨unit, unit⟩ au1t)
  let muS := SBox.subNBox (NBox.mul ⟨mP, mP⟩ ⟨u_i, u_i⟩) (NBox.mul ⟨mN, mN⟩ ⟨u_i, u_i⟩)
  let p2 := SBox.add ⟨aP, aN, aP, aN⟩ muS
  let tuPt := NBox.mul ⟨t_i, t_i⟩ ⟨u_i, u_i⟩
  let ktuS := SBox.subNBox (NBox.mul ⟨kP, kP⟩ tuPt) (NBox.mul ⟨kN, kN⟩ tuPt)
  let p3 := SBox.mulNBoxRaw t6 (SBox.add ⟨cP, cN, cP, cN⟩ ktuS)
  let res := SBox.sub (SBox.sub p1 p2) p3
  (res.hiP, res.hiN)

def cornerContrib (gAbs : Nat) (gPos : Bool) (r52 e x : NBox) : Nat × Nat :=
  let sc := NBox.mul ⟨gAbs, gAbs⟩ (r52.mul e)
  let d := SBox.subNBox ⟨unit, unit⟩ (x.divNat 3)
  if gPos then ((sc.hi * d.hiP + unitM1) / unit, (sc.lo * d.hiN) / unit)
  else ((sc.hi * d.loN + unitM1) / unit, (sc.lo * d.loP) / unit)

def loContrib (gAbs : Nat) (gPos : Bool) (pref : NBox) (d : SBox) : Nat × Nat :=
  let sc := NBox.mul ⟨gAbs, gAbs⟩ pref
  if gPos then ((sc.lo * d.loP) / unit, (sc.hi * d.loN + unitM1) / unit)
  else ((sc.lo * d.hiN) / unit, (sc.hi * d.hiP + unitM1) / unit)

structure Acc where
  g00P : Nat
  g00N : Nat
  g01P : Nat
  g01N : Nat
  g10P : Nat
  g10N : Nat
  g11P : Nat
  g11N : Nat
  guuP : Nat
  guuN : Nat
  gttP : Nat
  gttN : Nat

def zeroAcc : Acc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def accumTerm (tl2 th2 ul2 uh2 : NBox) (acc : Acc) (tm : Term) : Acc :=
  let p := tm.p; let q := tm.q
  let p2 := p * p; let q2 := q * q
  let dl : NBox := ⟨p2 * unit + q2 * tl2.lo, p2 * unit + q2 * tl2.hi⟩
  let dh : NBox := ⟨p2 * unit + q2 * th2.lo, p2 * unit + q2 * th2.hi⟩
  let inv_dl := dl.recipGe1
  let inv_dh := dh.recipGe1
  let rl := inv_dl.scale (2 * p * q)
  let rh := inv_dh.scale (2 * p * q)
  let r52_l := (rl.mul rl).mul rl.root
  let r52_h := (rh.mul rh).mul rh.root
  let r52_box : NBox := ⟨r52_h.lo, r52_l.hi⟩
  let vl := (tl2.scale (p2 * q2)).mul inv_dl
  let vh := (th2.scale (p2 * q2)).mul inv_dh
  let v_box : NBox := ⟨vl.lo, vh.hi⟩
  let x00 := vl.mul ul2
  let x01 := vl.mul uh2
  let x10 := vh.mul ul2
  let x11 := vh.mul uh2
  let e00 := (x00.divNat 2).expNeg
  let e01 := (x01.divNat 2).expNeg
  let e10 := (x10.divNat 2).expNeg
  let e11 := (x11.divNat 2).expNeg
  let k00 := cornerContrib tm.gAbs tm.gPos r52_l e00 x00
  let k01 := cornerContrib tm.gAbs tm.gPos r52_l e01 x01
  let k10 := cornerContrib tm.gAbs tm.gPos r52_h e10 x10
  let k11 := cornerContrib tm.gAbs tm.gPos r52_h e11 x11
  let x_box : NBox := ⟨x00.lo, x11.hi⟩
  let ex : NBox := ⟨e11.lo, e00.hi⟩
  let x2 := x_box.mul x_box
  let x3 := x2.mul x_box
  let pu2_s := SBox.subNBox ((x_box.scale 10).divNat 3) (NBox.add ⟨5 * unit, 5 * unit⟩ (x2.divNat 3))
  let pref_u := (r52_box.mul v_box).mul ex
  let ku := loContrib tm.gAbs tm.gPos pref_u pu2_s
  let c : NBox := ⟨p2 * inv_dh.lo, p2 * inv_dl.hi⟩
  let cx := c.mul x_box
  let cx2 := c.mul x2
  let cx3 := c.mul x3
  let h2_pos := ((c.scale 105).add (x_box.scale 10)).add (cx2.scale 21)
  let h2_neg := ((NBox.mk (15 * unit) (15 * unit)).add (cx.scale 105)).add (x2.add cx3)
  let h2_s := SBox.subNBox h2_pos h2_neg
  let pref_t := (r52_box.mul (c.divNat 3)).mul ex
  let kt := loContrib tm.gAbs tm.gPos pref_t h2_s
  ⟨acc.g00P + k00.1, acc.g00N + k00.2,
   acc.g01P + k01.1, acc.g01N + k01.2,
   acc.g10P + k10.1, acc.g10N + k10.2,
   acc.g11P + k11.1, acc.g11N + k11.2,
   acc.guuP + ku.1, acc.guuN + ku.2,
   acc.gttP + kt.1, acc.gttN + kt.2⟩

def checkCorner (b : Nat × Nat) (t6 : NBox) (u_i gP gN errHint : Nat) : Bool :=
  let sc := (t6.mul ⟨u_i, u_i⟩).scale 2
  Nat.ble (b.1 + (sc.hi * gP + unitM1) / unit + errHint) (b.2 + (sc.lo * gN) / unit)

def checkBox (tl th ul uh errHint : Nat) : Bool :=
  if !(Nat.ble 1 tl && Nat.ble tl th && Nat.ble ul uh) then false else
  let llU := lowerLine ul uh
  let aP := llU.1; let aN := llU.2.1; let mP := llU.2.2.1; let mN := llU.2.2.2
  let tu := NBox.mul ⟨tl, th⟩ ⟨ul, uh⟩
  let llTU := lowerLine tu.lo tu.hi
  let cP := llTU.1; let cN := llTU.2.1; let kP := llTU.2.2.1; let kN := llTU.2.2.2
  let tl2 : NBox := ⟨(tl * tl) / unit, (tl * tl + unitM1) / unit⟩
  let th2 : NBox := ⟨(th * th) / unit, (th * th + unitM1) / unit⟩
  let t2 : NBox := ⟨tl2.lo, th2.hi⟩
  let tl3 := tl2.mul ⟨tl, tl⟩
  let th3 := th2.mul ⟨th, th⟩
  let t4 : NBox := ⟨(tl2.mul tl2).lo, (th2.mul th2).hi⟩
  let t5 : NBox := ⟨(NBox.mul ⟨t4.lo, t4.lo⟩ ⟨tl, tl⟩).lo, (NBox.mul ⟨t4.hi, t4.hi⟩ ⟨th, th⟩).hi⟩
  let tl6 := tl3.mul tl3
  let th6 := th3.mul th3
  let t6 : NBox := ⟨tl6.lo, th6.hi⟩
  let ul2 : NBox := ⟨(ul * ul) / unit, (ul * ul + unitM1) / unit⟩
  let uh2 : NBox := ⟨(uh * uh) / unit, (uh * uh + unitM1) / unit⟩
  let acc := certTerms.foldl (accumTerm tl2 th2 ul2 uh2) zeroAcc
  let t : NBox := ⟨tl, th⟩
  let u : NBox := ⟨ul, uh⟩
  let d2tPos := (t.scale 6).add (((t4.scale 30).mul ⟨cN, cN⟩).add ((t5.scale 42).mul (NBox.mul ⟨kN, kN⟩ u)))
  let d2tNeg := (NBox.mul ⟨certAlpha, certAlpha⟩ (u.mul ((t.scale 6).add (t2.scale 12)))).add
    (((t4.scale 30).mul ⟨cP, cP⟩).add ((t5.scale 42).mul (NBox.mul ⟨kP, kP⟩ u)))
  let scDu2Hi := ((t6.mul u).scale 2).hi
  let Muu := (scDu2Hi * (acc.guuN - acc.guuP) + unitM1) / unit
  let scDt2Hi := ((t4.mul u).scale 2).hi
  let Mtt := (d2tNeg.hi + (scDt2Hi * (acc.gttN - acc.gttP) + unitM1) / unit) - d2tPos.lo
  let du := uh - ul
  let dt := th - tl
  let du2 := (du * du + unitM1) / unit
  let dt2 := (dt * dt + unitM1) / unit
  let err := (Muu * du2 + 8 * unit - 1) / (8 * unit) + (Mtt * dt2 + 8 * unit - 1) / (8 * unit)
  Nat.ble err errHint &&
  checkCorner (basePtHi aP aN mP mN cP cN kP kN tl tl3 tl6 ul) tl6 ul acc.g00P acc.g00N errHint &&
  checkCorner (basePtHi aP aN mP mN cP cN kP kN tl tl3 tl6 uh) tl6 uh acc.g01P acc.g01N errHint &&
  checkCorner (basePtHi aP aN mP mN cP cN kP kN th th3 th6 ul) th6 ul acc.g10P acc.g10N errHint &&
  checkCorner (basePtHi aP aN mP mN cP cN kP kN th th3 th6 uh) th6 uh acc.g11P acc.g11N errHint

/-- Analytic small-theta tail check on (0, 1/32]. -/
def smallThetaK0Hi : Nat :=
  let t0_3 : Nat := unit / 32768
  let raw := certTerms.foldl (fun acc tm =>
    let r0_hi := (2 * tm.q * unit + tm.p - 1) / tm.p
    let r0 : NBox := ⟨0, r0_hi⟩
    let r52_hi := ((r0.mul r0).mul r0.root).hi
    let contrib := if tm.gPos then (tm.gAbs * r52_hi + unitM1) / unit
      else (tm.gAbs * r52_hi + 18 * unit - 1) / (18 * unit)
    acc + contrib) 0
  (2 * t0_3 * raw + unitM1) / unit

def smallThetaTailOK : Bool :=
  let t0_3 : Nat := unit / 32768
  let bLo := certAlpha - smallThetaK0Hi
  let okB := Nat.ble (smallThetaK0Hi + 1) certAlpha && Nat.ble unit ((bLo * 1649267441664) / unit)
  let okKnots := (certKnots.zip certHeights).all fun (xk, hk) =>
    let rhs := (t0_3 * (unit - (bLo * xk) / unit) + unitM1) / unit
    Nat.ble rhs hk
  okB && okKnots

/-- Analytic large-u tail check for u >= 2 on a theta slab [tl, th]. -/
def largeUTailSlabOK (tl th : Nat) : Bool :=
  if !(Nat.ble 1 tl && Nat.ble tl th) then false else
  let tl2 : NBox := ⟨(tl * tl) / unit, (tl * tl + unitM1) / unit⟩
  let th3_hi := (((th * th + unitM1) / unit) * th + unitM1) / unit
  let raw := certTerms.foldl (fun acc tm =>
    let p2 := tm.p * tm.p; let q2 := tm.q * tm.q
    let dl : NBox := ⟨p2 * unit + q2 * tl2.lo, p2 * unit + q2 * tl2.hi⟩
    let inv_dl := dl.recipGe1
    let rl := inv_dl.scale (2 * tm.p * tm.q)
    let r52_hi := ((rl.mul rl).mul rl.root).hi
    let v_lo := ((tl2.scale (p2 * q2)).mul inv_dl).lo
    let x0_lo := 4 * v_lo
    let contrib := if tm.gPos then
      if Nat.ble (3 * unit) x0_lo then 0 else
        let e_hi := expNegNatHi (x0_lo / 2)
        let f_hi := unit - x0_lo / 3
        let ph_ub := (f_hi * e_hi + unitM1) / unit
        (tm.gAbs * ((r52_hi * ph_ub + unitM1) / unit) + unitM1) / unit
    else
      let x1 := if Nat.ble (5 * unit) x0_lo then x0_lo else 5 * unit
      let e_hi := expNegNatHi (x1 / 2)
      let f_hi := (x1 + 2) / 3 - unit
      let ph_neg := (f_hi * e_hi + unitM1) / unit
      (tm.gAbs * ((r52_hi * ph_neg + unitM1) / unit) + unitM1) / unit
    acc + contrib) 0
  let kSlab := (2 * th3_hi * raw + unitM1) / unit
  let lhsPen := (certAlpha * (unit + tl)) / unit
  Nat.ble (kSlab + 1) lhsPen && Nat.ble unit (2 * (lhsPen - kSlab))

/-- Inductive dyadic subdivision tree with untrusted leaf error hint. -/
inductive Tree where
  | leaf (errHint : Nat)
  | splitT (l r : Tree)
  | splitU (l r : Tree)
deriving Repr, DecidableEq

def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .splitT l r => l.leaves + r.leaves
  | .splitU l r => l.leaves + r.leaves

def checkTree (tl th ul uh : Nat) : Tree → Bool
  | .leaf errHint => checkBox tl th ul uh errHint
  | .splitT l r =>
    let mid := (tl + th) / 2
    Nat.beq (tl + th) (2 * mid) && checkTree tl mid ul uh l && checkTree mid th ul uh r
  | .splitU l r =>
    let mid := (ul + uh) / 2
    Nat.beq (ul + uh) (2 * mid) && checkTree tl th ul mid l && checkTree tl th mid uh r

def checkSegTrees (tl th : Nat) : List (Nat × Nat × Tree) → Bool
  | [] => true
  | (ul, uh, tr) :: rest => checkTree tl th ul uh tr && checkSegTrees tl th rest

def uCoverEnd : Nat := 2 * unit
def uSegmentsOK (lo : Nat) : List (Nat × Nat × Tree) → Bool
  | [] => Nat.beq lo uCoverEnd
  | (ul, uh, _) :: rest => Nat.beq lo ul && Nat.ble ul uh && uSegmentsOK uh rest

theorem small_theta_tail_ok : smallThetaTailOK = true := by decide +kernel

def slab0Tl : Nat := 34359738368
def slab0Th : Nat := 68719476736
def slab0Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 14)),
  (17179869184, 34359738368, (.leaf 28)),
  (34359738368, 68719476736, (.leaf 218)),
  (68719476736, 103079215104, (.leaf 327)),
  (103079215104, 171798691840, (.leaf 2193)),
  (171798691840, 240518168576, (.leaf 3092)),
  (240518168576, 343597383680, (.leaf 10117)),
  (343597383680, 481036337152, (.leaf 2228346)),
  (481036337152, 618475290624, (.leaf 10814577)),
  (618475290624, 824633720832, (.leaf 25113480)),
  (824633720832, 1099511627776, (.leaf 46986219)),
  (1099511627776, 1374389534720, (.leaf 72852882)),
  (1374389534720, 1649267441664, (.splitT (.splitT (.leaf 1205192) (.leaf 1632063)) (.leaf 17591792))),
  (1649267441664, 2199023255552, (.splitT (.splitT (.leaf 2280763) (.leaf 3374777)) (.splitT (.leaf 5577310) (.leaf 10243806))))
]
theorem slab0_tail_ok : largeUTailSlabOK slab0Tl slab0Th = true := by decide +kernel
theorem slab0_cover_ok : uSegmentsOK 0 slab0Trees = true := by decide +kernel
theorem slab0_boxes_ok : checkSegTrees slab0Tl slab0Th slab0Trees = true := by decide +kernel

def slab1Tl : Nat := 68719476736
def slab1Th : Nat := 137438953472
def slab1Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 4301)),
  (17179869184, 34359738368, (.leaf 8606)),
  (34359738368, 68719476736, (.leaf 68963)),
  (68719476736, 103079215104, (.leaf 103567)),
  (103079215104, 171798691840, (.leaf 696202)),
  (171798691840, 240518168576, (.leaf 69658705)),
  (240518168576, 343597383680, (.leaf 232130173)),
  (343597383680, 481036337152, (.leaf 514065599)),
  (481036337152, 618475290624, (.leaf 862465533)),
  (618475290624, 824633720832, (.leaf 1835582200)),
  (824633720832, 1099511627776, (.splitT (.leaf 182632232) (.splitT (.leaf 72113188) (.leaf 152737507)))),
  (1099511627776, 1374389534720, (.splitT (.splitT (.leaf 25341676) (.leaf 55742818)) (.splitT (.leaf 117354719) (.splitT (.leaf 58520661) (.leaf 88292481))))),
  (1374389534720, 1649267441664, (.splitT (.splitT (.leaf 38338997) (.leaf 81926268)) (.splitT (.leaf 160524072) (.leaf 284871621)))),
  (1649267441664, 2199023255552, (.splitT (.splitT (.splitT (.leaf 19700728) (.leaf 37579401)) (.splitT (.leaf 68856528) (.leaf 119816975))) (.splitT (.splitU (.leaf 192173213) (.leaf 205875986)) (.splitU (.leaf 303654679) (.leaf 283549889)))))
]
theorem slab1_tail_ok : largeUTailSlabOK slab1Tl slab1Th = true := by decide +kernel
theorem slab1_cover_ok : uSegmentsOK 0 slab1Trees = true := by decide +kernel
theorem slab1_boxes_ok : checkSegTrees slab1Tl slab1Th slab1Trees = true := by decide +kernel

def slab2Tl : Nat := 137438953472
def slab2Th : Nat := 274877906944
def slab2Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 1221451)),
  (17179869184, 34359738368, (.leaf 2441827)),
  (34359738368, 68719476736, (.leaf 19516426)),
  (68719476736, 103079215104, (.leaf 59887961)),
  (103079215104, 171798691840, (.leaf 2567963757)),
  (171798691840, 240518168576, (.leaf 6327183521)),
  (240518168576, 343597383680, (.leaf 16907347878)),
  (343597383680, 481036337152, (.splitT (.leaf 1885583566) (.splitT (.leaf 855086091) (.leaf 1907184170)))),
  (481036337152, 618475290624, (.splitT (.leaf 3882660306) (.splitT (.leaf 1407683704) (.leaf 2676958077)))),
  (618475290624, 824633720832, (.splitT (.splitT (.leaf 754482009) (.leaf 1843613253)) (.splitT (.leaf 3983165322) (.splitU (.leaf 2259175189) (.leaf 2539687113))))),
  (824633720832, 1099511627776, (.splitT (.splitT (.splitT (.splitT (.leaf 97008515) (.leaf 145616452)) (.splitU (.leaf 148034725) (.leaf 179506366))) (.splitT (.splitU (.leaf 224073547) (.splitT (.leaf 66968482) (.leaf 85599355))) (.splitU (.leaf 325864031) (.splitT (.leaf 108689903) (.leaf 137167028))))) (.splitT (.splitU (.splitT (.leaf 461592268) (.leaf 643420642)) (.splitT (.splitT (.leaf 172007667) (.leaf 214223001)) (.splitU (.leaf 220454544) (.leaf 219864254)))) (.splitU (.splitT (.leaf 886054657) (.leaf 1206529816)) (.splitT (.splitU (.leaf 259487817) (.leaf 254627823)) (.splitU (.leaf 303552320) (.leaf 292066225))))))),
  (1099511627776, 1374389534720, (.splitT (.splitT (.splitT (.splitT (.leaf 129814652) (.splitU (.leaf 35302702) (.leaf 38848466))) (.splitU (.splitT (.leaf 45656000) (.leaf 58428955)) (.leaf 217907932))) (.splitT (.splitU (.splitT (.leaf 74119419) (.leaf 93265365)) (.leaf 287890680)) (.splitU (.splitT (.leaf 116519123) (.leaf 144464883)) (.leaf 367453639)))) (.splitT (.splitU (.splitT (.splitT (.leaf 177332443) (.leaf 215244957)) (.splitU (.leaf 216150495) (.leaf 209573648))) (.splitT (.leaf 454065801) (.leaf 542303704))) (.splitU (.splitT (.splitU (.leaf 245483707) (.leaf 232595832)) (.splitU (.leaf 274643862) (.leaf 253470261))) (.splitT (.leaf 624677393) (.leaf 695467639)))))),
  (1374389534720, 1649267441664, (.splitT (.splitT (.splitT (.leaf 465411521) (.leaf 707846758)) (.splitT (.splitU (.leaf 278578262) (.leaf 256686565)) (.splitU (.leaf 334489919) (.leaf 289106480)))) (.splitT (.splitT (.splitU (.leaf 386464793) (.leaf 313013050)) (.splitU (.leaf 429974014) (.leaf 328727384))) (.splitU (.leaf 2241331997) (.leaf 1775635171))))),
  (1649267441664, 2199023255552, (.splitT (.splitT (.splitT (.splitU (.leaf 433843371) (.leaf 348282379)) (.splitU (.leaf 567915507) (.leaf 390656048))) (.splitU (.splitT (.leaf 687036805) (.leaf 776922828)) (.splitT (.leaf 412019748) (.leaf 424875462)))) (.splitT (.splitU (.splitT (.leaf 838315615) (.leaf 887977814)) (.leaf 2232225473)) (.splitU (.leaf 3515227548) (.leaf 2283445456)))))
]
theorem slab2_tail_ok : largeUTailSlabOK slab2Tl slab2Th = true := by decide +kernel
theorem slab2_cover_ok : uSegmentsOK 0 slab2Trees = true := by decide +kernel
theorem slab2_boxes_ok : checkSegTrees slab2Tl slab2Th slab2Trees = true := by decide +kernel

def slab3Tl : Nat := 274877906944
def slab3Th : Nat := 412316860416
def slab3Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 24293429)),
  (17179869184, 34359738368, (.leaf 48464451)),
  (34359738368, 68719476736, (.leaf 384973938)),
  (68719476736, 103079215104, (.leaf 560294318)),
  (103079215104, 171798691840, (.leaf 3595993489)),
  (171798691840, 240518168576, (.leaf 16451703255)),
  (240518168576, 343597383680, (.splitT (.leaf 6879142570) (.leaf 19450798922))),
  (343597383680, 481036337152, (.splitU (.splitT (.leaf 8067213332) (.leaf 17075259035)) (.splitT (.splitT (.leaf 1376780118) (.splitT (.leaf 472359242) (.leaf 582513068))) (.splitT (.splitT (.leaf 705998910) (.splitT (.leaf 344980262) (.leaf 379261893))) (.splitT (.splitU (.leaf 297588671) (.leaf 300098520)) (.splitU (.leaf 325073688) (.leaf 328880521))))))),
  (481036337152, 618475290624, (.splitT (.splitT (.splitT (.leaf 1351068357) (.leaf 1887781282)) (.splitT (.leaf 2614345322) (.splitU (.leaf 539958913) (.leaf 545040805)))) (.splitT (.splitU (.splitT (.leaf 647029065) (.splitT (.leaf 243004680) (.leaf 277652827))) (.leaf 3424743461)) (.splitU (.splitT (.splitT (.leaf 319776438) (.leaf 370757352)) (.splitT (.splitU (.leaf 60638155) (.leaf 57461486)) (.splitU (.leaf 62696865) (.leaf 58930319)))) (.leaf 4376674969))))),
  (618475290624, 824633720832, (.splitT (.splitT (.splitU (.leaf 3397817533) (.leaf 3601318915)) (.splitU (.leaf 4899209937) (.splitT (.leaf 1288762747) (.leaf 1651508461)))) (.splitU (.splitT (.splitT (.leaf 2071952581) (.leaf 2678916965)) (.splitU (.leaf 2915101916) (.leaf 2789732334))) (.splitT (.splitT (.leaf 2081030917) (.leaf 2568719147)) (.splitU (.leaf 2624326338) (.splitT (.leaf 558203881) (.leaf 621031834))))))),
  (824633720832, 1099511627776, (.splitT (.splitU (.splitT (.splitT (.leaf 1614154700) (.splitU (.leaf 438283646) (.leaf 428324496))) (.splitU (.splitT (.leaf 521985948) (.leaf 614522912)) (.splitT (.leaf 496710950) (.leaf 566305383)))) (.splitT (.splitT (.splitU (.leaf 352152862) (.leaf 330108204)) (.splitU (.leaf 402840480) (.leaf 366664917))) (.splitU (.splitT (.leaf 452986941) (.leaf 499504914)) (.splitT (.leaf 399134165) (.leaf 425986869))))) (.splitU (.splitT (.splitU (.splitT (.leaf 712128944) (.leaf 810458218)) (.splitT (.leaf 634015421) (.leaf 695775892))) (.splitU (.splitT (.leaf 905595872) (.leaf 992734708)) (.splitT (.leaf 749401166) (.leaf 794510892)))) (.splitT (.splitU (.splitT (.leaf 539913793) (.leaf 573269842)) (.splitT (.leaf 447094049) (.leaf 465340714))) (.splitU (.splitT (.leaf 602141570) (.leaf 626771131)) (.splitT (.leaf 482480651) (.leaf 501414633))))))),
  (1099511627776, 1374389534720, (.splitT (.splitT (.splitU (.splitT (.splitU (.leaf 301857053) (.leaf 270667546)) (.splitU (.leaf 325086399) (.leaf 283484001))) (.splitT (.leaf 753219461) (.leaf 801822927))) (.splitU (.splitT (.splitU (.leaf 343340732) (.leaf 292919015)) (.splitU (.leaf 357585044) (.leaf 300628170))) (.leaf 2848290245))) (.splitU (.splitT (.splitU (.splitT (.leaf 369088672) (.leaf 381058356)) (.leaf 1418259894)) (.splitU (.leaf 1570293636) (.leaf 1399498853))) (.splitT (.leaf 2917285783) (.leaf 3124406274))))),
  (1374389534720, 1649267441664, (.splitT (.splitT (.splitU (.leaf 2147695752) (.leaf 1712230538)) (.splitU (.leaf 2142236680) (.leaf 1744584429))) (.splitT (.leaf 8725547133) (.leaf 10017273121)))),
  (1649267441664, 2199023255552, (.splitT (.splitU (.splitT (.leaf 3732773841) (.leaf 4088841194)) (.splitT (.leaf 2371342363) (.leaf 2300697073))) (.splitU (.splitT (.leaf 4301130810) (.leaf 4273900687)) (.leaf 11808118522))))
]
theorem slab3_tail_ok : largeUTailSlabOK slab3Tl slab3Th = true := by decide +kernel
theorem slab3_cover_ok : uSegmentsOK 0 slab3Trees = true := by decide +kernel
theorem slab3_boxes_ok : checkSegTrees slab3Tl slab3Th slab3Trees = true := by decide +kernel

def slab4Tl : Nat := 412316860416
def slab4Th : Nat := 549755813888
def slab4Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 171133472)),
  (17179869184, 34359738368, (.leaf 340432628)),
  (34359738368, 68719476736, (.leaf 3304346352)),
  (68719476736, 103079215104, (.leaf 4765469591)),
  (103079215104, 171798691840, (.leaf 27878034054)),
  (171798691840, 240518168576, (.leaf 84671713830)),
  (240518168576, 343597383680, (.splitT (.splitU (.leaf 12434164747) (.leaf 17157382599)) (.splitU (.leaf 22031573368) (.splitT (.leaf 5399813589) (.leaf 6739090425))))),
  (343597383680, 481036337152, (.splitT (.splitU (.splitT (.leaf 5334366623) (.leaf 7115414922)) (.splitT (.splitT (.splitU (.leaf 351053897) (.splitT (.leaf 67277472) (.leaf 69766178))) (.splitU (.leaf 380874802) (.leaf 378628596))) (.splitT (.splitU (.leaf 408761635) (.leaf 399373483)) (.splitU (.leaf 434013418) (.leaf 418733068))))) (.splitU (.splitT (.leaf 9342768750) (.leaf 12195977420)) (.splitT (.splitT (.splitU (.leaf 457015558) (.leaf 460664887)) (.splitU (.leaf 489086872) (.leaf 517462157))) (.splitU (.leaf 3329330050) (.splitT (.leaf 589119119) (.leaf 677459245))))))),
  (481036337152, 618475290624, (.splitU (.splitT (.splitT (.splitT (.splitU (.leaf 346868378) (.leaf 339196453)) (.splitU (.leaf 364057276) (.leaf 374241500))) (.splitT (.splitU (.leaf 396017417) (.leaf 417919679)) (.splitU (.leaf 441284603) (.leaf 471624335)))) (.splitT (.splitU (.splitT (.leaf 498041422) (.leaf 567738378)) (.leaf 2845438444)) (.splitU (.splitT (.leaf 651173617) (.leaf 762150748)) (.leaf 3137236403)))) (.splitT (.splitT (.leaf 5543066830) (.splitT (.leaf 2334939785) (.leaf 2822518348))) (.splitT (.splitU (.leaf 2756741551) (.leaf 2630891681)) (.splitU (.leaf 2995924545) (.leaf 2805937352)))))),
  (618475290624, 824633720832, (.splitU (.splitT (.splitT (.splitU (.leaf 3356112015) (.leaf 3137943446)) (.splitU (.leaf 3821782997) (.splitT (.leaf 1020847585) (.leaf 1135554228)))) (.splitT (.splitU (.splitT (.leaf 1400674141) (.leaf 1566619650)) (.splitT (.leaf 1244495503) (.splitU (.leaf 355499718) (.leaf 332599275)))) (.splitU (.splitT (.leaf 1727736423) (.leaf 1879990417)) (.splitT (.splitU (.leaf 367877430) (.leaf 339254754)) (.splitU (.leaf 376490511) (.leaf 353250260)))))) (.splitU (.splitU (.splitT (.splitT (.leaf 1532596768) (.leaf 1532949050)) (.splitT (.splitT (.leaf 302173398) (.leaf 307516259)) (.splitT (.leaf 319153035) (.leaf 321942065)))) (.splitT (.splitT (.leaf 1467744709) (.splitT (.leaf 268296080) (.leaf 275878106))) (.splitT (.splitT (.leaf 280378039) (.leaf 290081175)) (.splitT (.leaf 292180478) (.leaf 292742901))))) (.splitT (.splitT (.splitT (.leaf 680000498) (.leaf 732920473)) (.splitT (.splitU (.leaf 253075677) (.leaf 236974906)) (.splitU (.leaf 257077168) (.leaf 243779386)))) (.splitT (.splitT (.splitU (.leaf 265186996) (.leaf 245161315)) (.splitU (.leaf 266841255) (.leaf 245268150))) (.splitT (.splitU (.leaf 267121113) (.leaf 244723020)) (.splitU (.leaf 266657969) (.leaf 244152323)))))))),
  (824633720832, 1099511627776, (.splitU (.splitT (.splitT (.splitU (.splitT (.splitU (.leaf 305813988) (.leaf 280676537)) (.splitU (.leaf 315289230) (.leaf 289303283))) (.splitT (.leaf 835197223) (.leaf 871359670))) (.splitU (.splitT (.splitU (.leaf 325974538) (.leaf 293613095)) (.splitU (.leaf 331506692) (.leaf 296618592))) (.splitT (.leaf 908860585) (.leaf 950548768)))) (.splitU (.splitT (.splitT (.splitU (.leaf 335438692) (.leaf 299218493)) (.splitU (.leaf 338680252) (.leaf 302747892))) (.splitU (.splitT (.leaf 342637894) (.leaf 348044664)) (.splitT (.leaf 307791308) (.leaf 314860397)))) (.splitT (.splitT (.leaf 999683905) (.leaf 1059003533)) (.splitT (.leaf 1130399052) (.leaf 1214870299))))) (.splitT (.splitT (.splitU (.splitT (.leaf 652381337) (.leaf 681208033)) (.leaf 1800662532)) (.splitU (.splitT (.leaf 715965786) (.leaf 758836433)) (.leaf 1840423520))) (.splitT (.splitU (.leaf 2214451598) (.leaf 1932597279)) (.splitU (.leaf 2353031429) (.leaf 2065206524)))))),
  (1099511627776, 1374389534720, (.splitT (.splitU (.splitT (.splitU (.leaf 1579190503) (.leaf 1424146210)) (.leaf 5296320409)) (.splitT (.leaf 3417734812) (.leaf 3720854611))) (.splitU (.splitT (.leaf 5950074376) (.leaf 6610614499)) (.leaf 15869285395)))),
  (1374389534720, 1649267441664, (.splitT (.splitU (.leaf 13216976811) (.leaf 10182577519)) (.splitU (.leaf 11340223500) (.leaf 8551774613)))),
  (1649267441664, 2199023255552, (.splitT (.splitU (.leaf 16812348488) (.leaf 9309303335)) (.leaf 60366172965)))
]
theorem slab4_tail_ok : largeUTailSlabOK slab4Tl slab4Th = true := by decide +kernel
theorem slab4_cover_ok : uSegmentsOK 0 slab4Trees = true := by decide +kernel
theorem slab4_boxes_ok : checkSegTrees slab4Tl slab4Th slab4Trees = true := by decide +kernel

def slab5Tl : Nat := 549755813888
def slab5Th : Nat := 687194767360
def slab5Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 1411945567)),
  (17179869184, 34359738368, (.leaf 4238446796)),
  (34359738368, 68719476736, (.leaf 17969422256)),
  (68719476736, 103079215104, (.leaf 23141091569)),
  (103079215104, 171798691840, (.leaf 126376754859)),
  (171798691840, 240518168576, (.splitT (.leaf 50327196787) (.leaf 82592997496))),
  (240518168576, 343597383680, (.splitT (.splitU (.leaf 33460032165) (.splitT (.leaf 8261967615) (.leaf 10027483938))) (.splitU (.leaf 46552313704) (.splitT (.splitU (.leaf 3387077225) (.leaf 3273479509)) (.splitU (.leaf 3628910045) (.leaf 3448755062)))))),
  (343597383680, 481036337152, (.splitU (.splitT (.splitT (.splitU (.leaf 3777908862) (.leaf 3728713534)) (.splitU (.leaf 4204873487) (.leaf 4171420025))) (.splitT (.splitU (.leaf 4687685698) (.leaf 4694783971)) (.splitU (.leaf 5269492475) (.leaf 5361464639)))) (.splitT (.splitU (.splitT (.leaf 3715477306) (.leaf 4162685273)) (.splitT (.splitT (.leaf 783672039) (.leaf 925303497)) (.splitT (.leaf 1074127605) (.leaf 1241222018)))) (.splitT (.splitU (.leaf 4729728143) (.splitT (.leaf 1425930939) (.leaf 1626008897))) (.splitU (.leaf 5375095150) (.splitT (.leaf 1838600594) (.leaf 2060868337))))))),
  (481036337152, 618475290624, (.splitU (.splitT (.splitT (.splitU (.splitT (.leaf 877808994) (.leaf 1006780411)) (.leaf 3441016725)) (.splitU (.splitT (.leaf 1147295056) (.leaf 1296754165)) (.leaf 3737614351))) (.splitT (.splitU (.splitT (.leaf 1455666868) (.leaf 1620040254)) (.leaf 4012198373)) (.splitU (.splitT (.leaf 1787151316) (.leaf 1957487664)) (.splitT (.leaf 1629632949) (.leaf 1735720447))))) (.splitU (.splitT (.splitT (.leaf 3221026257) (.leaf 3413508439)) (.splitT (.splitT (.leaf 1258872554) (.leaf 1330072229)) (.splitT (.leaf 1392513517) (.leaf 1475267895)))) (.splitU (.splitT (.splitT (.leaf 1570440604) (.leaf 1538686084)) (.splitT (.leaf 1474278354) (.leaf 1452318733))) (.splitT (.splitT (.leaf 1505953455) (.leaf 1457868606)) (.splitT (.leaf 1422431206) (.leaf 1357262860))))))),
  (618475290624, 824633720832, (.splitU (.splitT (.splitU (.splitU (.splitT (.leaf 1935808988) (.leaf 1914325786)) (.splitT (.splitT (.leaf 420242327) (.leaf 440822024)) (.splitT (.leaf 448643455) (.leaf 453490830)))) (.splitT (.splitT (.splitU (.leaf 393401637) (.leaf 357089595)) (.splitU (.leaf 398830333) (.leaf 358840316))) (.splitU (.splitT (.leaf 401768222) (.leaf 402806880)) (.splitT (.leaf 359124644) (.leaf 358621149))))) (.splitU (.splitT (.splitU (.leaf 1866881927) (.leaf 1675924005)) (.splitU (.leaf 1799182149) (.leaf 1602268003))) (.splitT (.splitU (.leaf 1507194034) (.leaf 1362116395)) (.splitU (.leaf 1435689535) (.leaf 1300510982))))) (.splitT (.splitT (.splitU (.splitT (.splitU (.leaf 322958961) (.leaf 292404735)) (.splitU (.leaf 322838572) (.leaf 291822267))) (.splitT (.splitU (.leaf 266092419) (.leaf 244397935)) (.splitU (.leaf 266266679) (.leaf 246033603)))) (.splitU (.splitT (.splitU (.leaf 322251402) (.leaf 291779378)) (.splitU (.leaf 321848162) (.leaf 293220602))) (.splitT (.splitU (.leaf 267867015) (.leaf 249275150)) (.splitU (.leaf 271147601) (.leaf 254319595))))) (.splitU (.splitT (.splitU (.leaf 1242179183) (.leaf 1146768123)) (.splitU (.leaf 1194992210) (.leaf 1118849095))) (.splitT (.splitU (.leaf 1075396718) (.leaf 1020230379)) (.splitU (.leaf 1061219821) (.leaf 1034950161))))))),
  (824633720832, 1099511627776, (.splitU (.splitT (.splitU (.splitT (.splitU (.splitT (.leaf 355498398) (.leaf 366703868)) (.leaf 1210947836)) (.splitU (.leaf 1296820436) (.leaf 1219328054))) (.splitT (.splitU (.leaf 1140922288) (.leaf 1091837834)) (.leaf 3204529624))) (.splitU (.splitT (.splitU (.leaf 1326962129) (.leaf 1265662578)) (.splitU (.leaf 1383038252) (.leaf 1327794011))) (.splitT (.leaf 3517253572) (.leaf 3856780120)))) (.splitT (.splitU (.splitT (.leaf 2544313051) (.leaf 2764476365)) (.leaf 10351076662)) (.splitU (.leaf 11426298629) (.leaf 9926475946))))),
  (1099511627776, 1374389534720, (.splitU (.splitT (.splitT (.leaf 7202716631) (.leaf 7686995937)) (.leaf 21520688859)) (.splitT (.leaf 14506046690) (.leaf 13626241739)))),
  (1374389534720, 1649267441664, (.splitT (.leaf 30530208247) (.leaf 29265601602))),
  (1649267441664, 2199023255552, (.splitT (.leaf 62567952545) (.leaf 76441669059)))
]
theorem slab5_tail_ok : largeUTailSlabOK slab5Tl slab5Th = true := by decide +kernel
theorem slab5_cover_ok : uSegmentsOK 0 slab5Trees = true := by decide +kernel
theorem slab5_boxes_ok : checkSegTrees slab5Tl slab5Th slab5Trees = true := by decide +kernel

def slab6Tl : Nat := 687194767360
def slab6Th : Nat := 824633720832
def slab6Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 9383883709)),
  (17179869184, 34359738368, (.leaf 17100593215)),
  (34359738368, 68719476736, (.leaf 46726107190)),
  (68719476736, 103079215104, (.leaf 63300175699)),
  (103079215104, 171798691840, (.splitU (.leaf 76547876383) (.leaf 112944660817))),
  (171798691840, 240518168576, (.splitT (.splitU (.leaf 30065580747) (.leaf 31174198006)) (.splitU (.leaf 40153164747) (.leaf 38466505197)))),
  (240518168576, 343597383680, (.splitU (.splitT (.leaf 61342095498) (.splitU (.leaf 26533446114) (.leaf 26350212351))) (.splitU (.splitT (.leaf 24380971809) (.leaf 25971684660)) (.splitT (.splitT (.leaf 3606250874) (.leaf 3819251360)) (.splitU (.leaf 16624707693) (.splitT (.leaf 2059155508) (.leaf 2172893258))))))),
  (343597383680, 481036337152, (.splitU (.splitT (.splitU (.splitT (.leaf 5976805345) (.splitT (.leaf 2253928857) (.leaf 2666015231))) (.splitT (.leaf 6154690973) (.leaf 7069234512))) (.splitU (.splitT (.splitU (.leaf 2490157002) (.leaf 2501367712)) (.leaf 9259056225)) (.splitT (.leaf 8090132086) (.leaf 9193782813)))) (.splitU (.splitT (.splitT (.leaf 6091335338) (.leaf 6855734576)) (.splitT (.leaf 7643065483) (.leaf 8418135805))) (.splitU (.splitT (.splitT (.leaf 2175458038) (.leaf 2207596397)) (.splitT (.leaf 2212908809) (.leaf 2182863542))) (.splitT (.splitT (.leaf 2096326449) (.leaf 2099289767)) (.splitU (.splitT (.leaf 1239487443) (.leaf 1281936114)) (.splitT (.leaf 1192457586) (.leaf 1246231050)))))))),
  (481036337152, 618475290624, (.splitU (.splitU (.splitU (.splitT (.splitT (.leaf 1999303814) (.leaf 1970637421)) (.splitU (.splitT (.splitT (.leaf 169775829) (.leaf 216363242)) (.leaf 1208323601)) (.splitT (.leaf 1222967319) (.leaf 1168586110)))) (.splitT (.splitT (.leaf 1886828575) (.splitT (.leaf 440168587) (.leaf 487467119))) (.splitT (.leaf 1874534062) (.leaf 1824739371)))) (.splitT (.splitT (.splitT (.leaf 1832806079) (.leaf 1953968382)) (.splitU (.leaf 1783754734) (.leaf 1659107016))) (.splitT (.leaf 4637739529) (.leaf 4671060119)))) (.splitT (.splitU (.splitT (.splitT (.leaf 1527625013) (.leaf 1572054345)) (.leaf 3715179118)) (.splitT (.leaf 3061882128) (.leaf 3014358597))) (.splitU (.splitT (.leaf 3692692470) (.leaf 3656325064)) (.splitT (.leaf 2964353831) (.leaf 2927297505)))))),
  (618475290624, 824633720832, (.splitU (.splitU (.splitT (.splitT (.splitU (.leaf 1724431858) (.leaf 1530205718)) (.splitU (.leaf 1651332566) (.leaf 1469447179))) (.splitT (.splitU (.leaf 1589077615) (.leaf 1424289319)) (.splitU (.leaf 1542570369) (.leaf 1443636453)))) (.splitU (.splitT (.splitT (.leaf 1375083670) (.leaf 1329712943)) (.splitT (.leaf 1313936516) (.leaf 1374193051))) (.splitT (.splitT (.leaf 1255207058) (.leaf 1237332646)) (.splitT (.leaf 1281401484) (.leaf 1330076579))))) (.splitT (.splitU (.splitT (.splitU (.leaf 1172648407) (.leaf 1131525085)) (.splitU (.leaf 1200719450) (.leaf 1160686378))) (.splitT (.splitU (.leaf 1092495372) (.leaf 1064048780)) (.splitU (.leaf 1131994914) (.leaf 1110218173)))) (.splitU (.splitT (.splitU (.leaf 1239785888) (.leaf 1210739498)) (.splitU (.leaf 1300618591) (.leaf 1278573803))) (.splitT (.splitU (.leaf 1188709013) (.leaf 1170129219)) (.leaf 4047069200)))))),
  (824633720832, 1099511627776, (.splitU (.splitT (.splitU (.splitT (.splitU (.leaf 1461126173) (.leaf 1405387130)) (.splitU (.leaf 1555856238) (.leaf 1493742510))) (.splitT (.leaf 4204506468) (.leaf 4547476900))) (.splitU (.splitT (.leaf 6076265171) (.leaf 6611384778)) (.leaf 13633455121))) (.splitT (.splitU (.leaf 11333801513) (.leaf 9728747903)) (.leaf 37860993198)))),
  (1099511627776, 1374389534720, (.splitU (.splitT (.leaf 21132614193) (.leaf 21353618272)) (.leaf 79391175680))),
  (1374389534720, 1649267441664, (.leaf 144140599787)),
  (1649267441664, 2199023255552, (.splitU (.leaf 98658891639) (.leaf 72785855249)))
]
theorem slab6_tail_ok : largeUTailSlabOK slab6Tl slab6Th = true := by decide +kernel
theorem slab6_cover_ok : uSegmentsOK 0 slab6Trees = true := by decide +kernel
theorem slab6_boxes_ok : checkSegTrees slab6Tl slab6Th slab6Trees = true := by decide +kernel

def slab7Tl : Nat := 824633720832
def slab7Th : Nat := 962072674304
def slab7Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.leaf 24675087100)),
  (17179869184, 34359738368, (.leaf 41388101268)),
  (34359738368, 68719476736, (.leaf 105948283959)),
  (68719476736, 103079215104, (.leaf 129819156585)),
  (103079215104, 171798691840, (.splitU (.splitU (.leaf 71796670248) (.splitT (.leaf 18754661128) (.leaf 24693877903))) (.splitT (.leaf 56009326160) (.leaf 72750470947)))),
  (171798691840, 240518168576, (.splitU (.splitT (.leaf 50697446032) (.leaf 61519915468)) (.splitT (.splitT (.leaf 16009999919) (.leaf 17637468599)) (.splitT (.leaf 19341846777) (.leaf 21137333139))))),
  (240518168576, 343597383680, (.splitU (.splitT (.splitU (.leaf 28863882551) (.leaf 27902228157)) (.splitU (.splitT (.leaf 6294481727) (.leaf 6500614129)) (.leaf 28931728737))) (.splitT (.splitU (.leaf 27015426166) (.splitT (.leaf 5007980496) (.leaf 5559608451))) (.splitU (.leaf 27910600189) (.splitT (.leaf 6189567428) (.leaf 6895115657)))))),
  (343597383680, 481036337152, (.splitU (.splitT (.splitU (.splitT (.leaf 10677568948) (.leaf 12237575181)) (.splitT (.leaf 10357729310) (.leaf 11547427286))) (.splitU (.splitT (.leaf 13914154613) (.leaf 15683371780)) (.splitT (.leaf 12729789078) (.splitU (.leaf 2837463555) (.leaf 2950223036))))) (.splitT (.splitU (.splitT (.leaf 9181459781) (.splitU (.leaf 2473765152) (.leaf 2493850369))) (.splitT (.splitU (.leaf 2307454441) (.leaf 2130211669)) (.leaf 8103795288))) (.splitU (.splitT (.leaf 10803246547) (.leaf 11488647493)) (.splitT (.leaf 8422946098) (.leaf 8689402364)))))),
  (481036337152, 618475290624, (.splitU (.splitT (.splitU (.splitT (.splitU (.leaf 1940525630) (.leaf 1756718718)) (.leaf 6200219115)) (.splitT (.leaf 4675285801) (.leaf 4667115541))) (.splitU (.splitT (.leaf 6273036900) (.leaf 6326761051)) (.leaf 15709449856))) (.splitU (.splitT (.splitT (.leaf 3621827230) (.leaf 3603555564)) (.splitT (.leaf 3611666849) (.leaf 3743552672))) (.splitT (.splitT (.leaf 2913590403) (.leaf 2954825397)) (.splitT (.leaf 3140033214) (.leaf 3328421744)))))),
  (618475290624, 824633720832, (.splitU (.splitU (.splitT (.splitT (.splitU (.leaf 1564047484) (.leaf 1480240303)) (.splitU (.leaf 1601907087) (.leaf 1545805549))) (.splitU (.splitT (.leaf 1673323353) (.leaf 1774461746)) (.splitT (.leaf 1638492886) (.leaf 1755982368)))) (.splitT (.splitT (.splitU (.leaf 1431886732) (.leaf 1401845757)) (.splitU (.leaf 1514467006) (.leaf 1493913467))) (.splitU (.splitT (.leaf 1619345962) (.leaf 1743924773)) (.splitT (.leaf 1603549789) (.leaf 1728330698))))) (.splitT (.splitU (.splitT (.splitU (.leaf 1380251179) (.leaf 1361193688)) (.splitU (.leaf 1475826995) (.leaf 1456057928))) (.splitT (.leaf 4416140001) (.leaf 4796498402))) (.splitU (.splitT (.splitU (.leaf 1584876368) (.leaf 1560909063)) (.leaf 6509744383)) (.splitT (.leaf 5184452725) (.leaf 5577661732)))))),
  (824633720832, 1099511627776, (.splitU (.splitU (.splitT (.splitU (.leaf 7336510814) (.leaf 7081920618)) (.leaf 18244821266)) (.splitT (.leaf 14136010353) (.leaf 14874672666))) (.splitT (.leaf 39157789096) (.leaf 40926297956)))),
  (1099511627776, 1374389534720, (.splitU (.leaf 99152646492) (.leaf 80379537587))),
  (1374389534720, 1649267441664, (.leaf 148876004420)),
  (1649267441664, 2199023255552, (.leaf 354248666045))
]
theorem slab7_tail_ok : largeUTailSlabOK slab7Tl slab7Th = true := by decide +kernel
theorem slab7_cover_ok : uSegmentsOK 0 slab7Trees = true := by decide +kernel
theorem slab7_boxes_ok : checkSegTrees slab7Tl slab7Th slab7Trees = true := by decide +kernel

def slab8Tl : Nat := 962072674304
def slab8Th : Nat := 1099511627776
def slab8Trees : List (Nat × Nat × Tree) := [
  (0, 17179869184, (.splitT (.leaf 12440161230) (.splitT (.leaf 7695213738) (.splitU (.leaf 2720202727) (.leaf 4157463646))))),
  (17179869184, 34359738368, (.splitT (.leaf 21813989869) (.splitT (.splitU (.leaf 4865889004) (.leaf 6105261472)) (.splitU (.leaf 5704762425) (.leaf 7142172210))))),
  (34359738368, 68719476736, (.splitU (.splitT (.leaf 26810326320) (.splitU (.leaf 20044179018) (.splitT (.leaf 7424422278) (.leaf 8620280392)))) (.splitT (.leaf 32431378944) (.splitU (.splitT (.leaf 8112728742) (.splitT (.leaf 5226950740) (.leaf 5606976926))) (.splitT (.leaf 8699412194) (.splitT (.leaf 5574789581) (.leaf 5974302483))))))),
  (68719476736, 103079215104, (.splitU (.splitT (.leaf 34411825493) (.splitU (.splitT (.leaf 8785984434) (.leaf 10155777876)) (.leaf 27158504478))) (.splitT (.leaf 36221918810) (.leaf 48065091358)))),
  (103079215104, 171798691840, (.splitU (.splitU (.splitT (.leaf 34939755471) (.splitU (.leaf 24105384369) (.leaf 24090753781))) (.splitT (.leaf 32980787852) (.splitT (.leaf 19183943598) (.splitU (.leaf 7759839604) (.leaf 7238984493))))) (.splitT (.splitU (.splitT (.leaf 13002109215) (.leaf 14442151275)) (.leaf 29963816311)) (.splitU (.splitT (.splitU (.leaf 6098912566) (.leaf 5649464658)) (.splitU (.splitT (.leaf 3255020659) (.leaf 3392502234)) (.splitT (.leaf 2770096961) (.leaf 2866392395)))) (.splitT (.leaf 12449393324) (.splitU (.leaf 5539138549) (.leaf 4962170341))))))),
  (171798691840, 240518168576, (.splitU (.splitT (.splitU (.leaf 28060643461) (.leaf 26140323298)) (.splitU (.leaf 30980417602) (.leaf 27642245853))) (.splitT (.splitT (.leaf 23043016306) (.splitU (.leaf 4878834148) (.leaf 3778607396))) (.splitU (.leaf 25086679540) (.splitT (.leaf 3593558016) (.leaf 3341534955)))))),
  (240518168576, 343597383680, (.splitU (.splitU (.splitT (.splitT (.leaf 6684896062) (.leaf 6869088078)) (.splitU (.splitT (.leaf 2309946951) (.splitU (.leaf 1418280568) (.leaf 2202866961))) (.leaf 17116747728))) (.splitT (.leaf 29890464947) (.leaf 31657923463))) (.splitT (.splitU (.leaf 29515301416) (.leaf 28690167700)) (.splitU (.leaf 31184362019) (.splitT (.leaf 9356240882) (.splitU (.leaf 1844265611) (.leaf 1800928249))))))),
  (343597383680, 481036337152, (.splitU (.splitU (.splitU (.splitT (.leaf 16694067226) (.splitU (.splitT (.leaf 1061106390) (.splitU (.leaf 437478446) (.leaf 1062526842))) (.splitT (.leaf 968076880) (.leaf 1479107679)))) (.splitT (.splitT (.leaf 3022399560) (.leaf 3039869762)) (.splitT (.leaf 3622684514) (.leaf 3775369242)))) (.splitT (.splitU (.leaf 14600673583) (.leaf 13670537640)) (.splitU (.leaf 14024516107) (.leaf 12880213390)))) (.splitU (.splitT (.splitT (.leaf 12130469870) (.leaf 12718181566)) (.leaf 30886523130)) (.splitT (.splitT (.leaf 8914260441) (.leaf 9110533408)) (.leaf 23139470267))))),
  (481036337152, 618475290624, (.splitU (.splitT (.splitU (.leaf 18479840514) (.leaf 14705760950)) (.splitU (.splitT (.leaf 6514492727) (.leaf 6802492974)) (.leaf 14411764960))) (.splitT (.splitU (.leaf 12554361595) (.splitT (.leaf 3572648513) (.leaf 3870664834))) (.splitU (.leaf 12671498709) (.splitT (.leaf 4219464361) (.leaf 4615669810)))))),
  (618475290624, 824633720832, (.splitU (.splitU (.splitT (.splitU (.splitT (.leaf 1903366656) (.leaf 2057829917)) (.splitT (.leaf 1895836459) (.leaf 2055731924))) (.splitU (.splitT (.leaf 2235647070) (.leaf 2433963247)) (.splitT (.leaf 2232999856) (.leaf 2427375567)))) (.splitT (.splitU (.splitT (.leaf 1885818905) (.leaf 2042525498)) (.splitT (.leaf 1865882554) (.leaf 2015659050))) (.splitU (.splitT (.leaf 2213608077) (.leaf 2397248212)) (.leaf 7286527417)))) (.splitU (.splitT (.splitU (.leaf 6790559428) (.leaf 6718646355)) (.leaf 17452986469)) (.splitT (.leaf 14172371716) (.leaf 15292343841))))),
  (824633720832, 1099511627776, (.splitU (.splitU (.splitT (.leaf 19486796327) (.leaf 20910244003)) (.leaf 72952732080)) (.leaf 142328152280))),
  (1099511627776, 1374389534720, (.splitU (.leaf 101704285079) (.leaf 78305797014))),
  (1374389534720, 1649267441664, (.leaf 142047861129)),
  (1649267441664, 2199023255552, (.leaf 353383201764))
]
theorem slab8_tail_ok : largeUTailSlabOK slab8Tl slab8Th = true := by decide +kernel
theorem slab8_cover_ok : uSegmentsOK 0 slab8Trees = true := by decide +kernel
theorem slab8_boxes_ok : checkSegTrees slab8Tl slab8Th slab8Trees = true := by decide +kernel

theorem total_leaves_eq : (slab0Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab1Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab2Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab3Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab4Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab5Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab6Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab7Trees.foldl (fun n p => n + p.2.2.leaves) 0) + (slab8Trees.foldl (fun n p => n + p.2.2.leaves) 0) = 877 := by decide +kernel
-- Total certified leaves: 877, certified C <= 1.18784682
end PerdewSunSchurPSD.M1Interval
