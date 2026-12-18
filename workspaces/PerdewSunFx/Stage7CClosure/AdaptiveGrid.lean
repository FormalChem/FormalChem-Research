import Stage7CClosure.AdaptiveSecant
import Stage7CClosure.AdaptiveYData
import Stage7CClosure.AdaptiveCaps

namespace Stage7C.Adaptive
open Factored Signed

def checkWave (w : Table) (a b word : Nat) :=
  safe w a b && each (fun i =>
    let y := General.amp word i
    decide ((General.waveY w a b i).hi*10^12 ≤
      y * (if y < 0 then 12566370614360 else 12566370614359))) 15

structure Window (w : Table) where
  a : Nat
  b : Nat
  word : Nat
  checked : checkWave w a b word = true

def endEdge (U : Jet) : Nat → Jet
  | 0 => constJ (point 0)
  | i+1 => if i < 14 then (constJ one).add (((U.times (yVal i)).decay).times (point (-(unit:Int))))
    else constJ one

def upperY (c d word : Nat) :=
  if d ≤ 1024 then
    let U := argU c d true
    let J := sumJ (fun i => ((endEdge U (i+1)).add
      ((endEdge U i).times (point (-(unit:Int))))).times (point (General.amp word i))) 15
    J.base.add ((U.full.sub U.base).mul J.slope)
  else General.yPrice c d word

def fee (a b c d h word g : Nat) : Int :=
  let T : Range := ⟨a,b⟩
  let tt := T.mul T
  let z := (upperY c d word).add ((T.mul (point (↑(d*2^111:Nat) : Int))).scale g)
  (tt.mul (z.sub (tt.mul (point (↑(h*2^31:Nat) : Int))))).hi

def residualE (b m : Nat) :=
  let s := (point b).mul (point b)
  (s.scale m).add ((s.mul s).scale 180000000000000000)

def small := (5*unit+999)/1000
def large := 460000*unit/100000
def nearLo := 38*unit/1000
def nearHi := (42*unit+999)/1000
def farLo := 40*unit/1000
def farHi := (44*unit+999)/1000

def border := 170000*unit/1000000
def localBound := unit/1000

def lower (a c : Nat) := ((point a).mul (point (↑(c*2^111:Nat):Int))).lo
def upper (b d : Nat) := ((point b).mul (point (↑(d*2^111:Nat):Int))).hi

def slopeCost (b d : Nat) :=
  if upper b d ≤ (↑localBound:Int) then 5000000000 else 47000000000

def leadCost (a b c d : Nat) :=
  if upper b d ≤ (↑localBound:Int) then 132 else
  if upper b d ≤ (↑small:Int) then 230 else
  if (↑border:Int) ≤ lower a c then 145 else 760

def fine (a b c d g : Nat) :=
  phaseOK (center a b) a b && decide (upper b d ≤ (↑large:Int)) &&
  decide ((residualE b (slopeCost b d)).hi + (↑(leadCost a b c d * unit:Nat):Int) +
    preciseY a b c d ≤ (↑(g*unit:Nat):Int))

structure Certificate (a b g : Nat) where
  c : Nat
  d : Nat
  ok : fine a b c d g = true

structure Slice (w : Table) where
  win : Window w
  x : Nat
  y : Nat
  g : Nat
  paid : x == 0 || controlY screening win.a win.b x y

  precise : Option (Certificate win.a win.b g)

def same {w : Table} (s : Slice w) (c d : Nat) :=
  match s.precise with
  | none => false
  | some p => c == p.c && d == p.d

def extraOK (b k g : Nat) :=
  decide ((residualE b 47000000000).hi + (↑(k*unit:Nat):Int) ≤ (↑(g*unit:Nat):Int))

def offsetOK (b k g : Nat) :=
  decide ((residualE b 47000000000).hi + (↑((k+160)*unit:Nat):Int) +
    (↑b:Int)*541000000 ≤ (↑(g*unit:Nat):Int))

def coarse {w : Table} (s : Slice w) (c d : Nat) :=
  let a := s.win.a
  let b := s.win.b
  let L := lower a c
  let H := upper b d
  (decide ((↑nearLo:Int) ≤ L) && decide (H ≤ (↑nearHi:Int)) && offsetOK b 710 s.g) ||
  (decide ((↑farLo:Int) ≤ L) && decide (H ≤ (↑farHi:Int)) && offsetOK b 400 s.g) ||
  (decide (0 < s.x) && decide (H ≤ (↑s.x:Int)) &&
    ((decide (H ≤ (↑small:Int)) && extraOK b (230+s.y) s.g) ||
     (decide (H ≤ (↑large:Int)) && extraOK b (760+s.y) s.g)))

/-- Rate-sensitive variation of the Gaussian pairs up to t = 1/900. -/
def higherCost (b : Nat) :=
  let x := (point b).mul (point b)
  (x.scale 47000000000).add ((x.mul x).scale 68000000000000000)

def higher {w : Table} (s : Slice w) (d : Nat) :=
  let b := s.win.b
  let u := upper b d
  let k := if u ≤ (↑large:Int) then 760 else 53900
  let y := if 0 < s.x && u ≤ (↑s.x:Int) then (s.y*unit:Int)
    else (25700*unit:Int) + (↑b:Int)*541000000
  decide (b*900 ≤ unit) && decide ((higherCost b).hi + k*(unit:Int) + y ≤ (↑(s.g*unit:Nat):Int))

def admissible {w : Table} (s : Slice w) (c d : Nat) :=
  decide ((General.liftE s.win.b).hi ≤ (↑(s.g*unit:Nat):Int)) ||
    (decide (s.win.b*5000 ≤ unit) && (coarse s c d || same s c d)) || higher s d

abbrev Slices (w : Table) := List (Slice w × Bool)

def sweep (w : Table) (p : Cache) (U : Jet) (a b c d h q z : Nat) : Slices w → List Bool
  | [] => [a == b]
  | (v,right)::xs =>
    let s := v.win
    (a == s.a && admissible v c d &&
      decide ((timeBound w p U (fee s.a s.b c d h s.word v.g) s.a s.b right).hi +
        (↑q:Int)*2^28 ≤ (↑z:Int)*2^8)) :: sweep w p U s.b b c d h q z xs

def remote (w : Table) (a b c d h q : Nat) : Slices w → List Bool
  | [] => [a == b]
  | (v,_)::xs =>
    let s := v.win
    (a == s.a && admissible v c d &&
      decide ((General.far s.a s.b c (fee s.a s.b c d h s.word v.g)).hi + (↑q:Int)*2^28 ≤ 0))
      :: remote w s.b b c d h q xs

abbrev Local (w : Table) := Nat × Nat × Nat × Bool × Cache × Slices w
/-- An affine minorant on the scaled interval. Its intercept is chosen at
the lower of the two controls. Every crossed knot is checked in line. -/
abbrev ScaledLine := Nat × Int × Nat

def scaledPrice (a b c d h : Nat) (w : ScaledLine) :=
  let x := (a:Rat)*c/2^145
  let y := (b:Rat)*d/2^145
  let m := (w.2.1:Rat)/w.2.2
  let z := (h:Rat)/2^96 - m * (if m < 0 then y else x)
  h == 0 || line x y m z (segments.drop w.1)

abbrev Part (w : Table) := Nat × Nat × ScaledLine × (Local w ⊕ Slices w)

def checkLocal (w : Table) (a b c d h q : Nat) (l : Local w) :=
  let (code,z,idx,right,p,ts) := l
  let U := argU c d right
  General.validAt code p U && General.productsAt code p 0 w.rows p.values &&
    priced c d z idx right (slopeBound w p a b) &&
    (sweep w p U a b c d h q z ts).all id

def checkFar (w : Table) (a b c d h q : Nat) (ts : Slices w) :=
  decide (768*2^17 ≤ c) && (remote w a b c d h q ts).all id

def check (w : Table) (a b c q : Nat) (p : Part w) :=
  let (d,h,idx,r) := p
  scaledPrice a b c d h idx &&
    Sum.elim (checkLocal w a b c d h q) (checkFar w a b c d h q) r

end Stage7C.Adaptive
