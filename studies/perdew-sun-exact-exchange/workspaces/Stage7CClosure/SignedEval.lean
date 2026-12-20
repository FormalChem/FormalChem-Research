import Stage7CClosure.SignedRadial
import Stage7CClosure.SignedData
import Stage7CClosure.LagMajorantData
import PerdewSunSchurPSD.M1MellinCertDataTrig

namespace Stage7C.Signed
open PerdewSunSchurPSD.MellinInterval

def phasePi : NBox := ⟨Dyad.piLo / 2^192,4591442807048218921384805199743311128454155024428⟩

def fromS (w : SBox) : Range :=
  Range.down ⟨(w.p.lo:Int)-w.n.hi, (w.p.hi:Int)-w.n.lo⟩ (2^32)

def fromN (w : NBox) : Range := fromS w.signed

def arg (m k : Nat) := PerdewSunSchurPSD.MellinInterval.point (m*k*2^32)
def cosine (m k : Nat) := fromS (arg m k).cos
def sine (m k : Nat) := (fromS ((arg m k).add (phasePi.divNat 2)).cos).neg

def weighted (x : Range) (c : Int) : Range :=
  if c < 0 then ⟨x.hi*c,x.lo*c⟩ else ⟨x.lo*c,x.hi*c⟩

structure Family where
  blocks : List Block
  table : Nat → Nat

def gaussian : Family := ⟨blocksE,tableE⟩
def yukawa : Family := ⟨blocksY,tableY⟩

def Family.freq (f : Family) (b : Nat) := (block f.blocks b).freq

def rotate (f : Family) (m i b : Nat) (s : Bool) : Range :=
  let x := unpack (f.table b) false i
  let y := unpack (f.table b) true i
  let c := cosine m (f.freq b)
  let v := sine m (f.freq b)
  if s then (weighted c y).sub (weighted v x)
  else (weighted c x).add (weighted v y)

/-- Taylor coefficients are summed across frequencies before introducing
the log interval. The remainder uses |re|+|im| only at order four. -/
def moment (f : Family) (m i j : Nat) :=
  (sum (fun b => (rotate f m i b (j%2 == 1)).scale (f.freq b ^ j))
    f.blocks.length).down (2^116 * Dyad.factorialN j)

def errorWeight (f : Family) (i : Nat) :=
  total (fun b => ((unpack (f.table b) false i).natAbs +
    (unpack (f.table b) true i).natAbs) * f.freq b ^ 4) f.blocks.length

def logPos (a : Nat) := fromN ((negLogPoint (a*2^32)).divNat 8)
def delta (m a b : Nat) : Range :=
  (Range.mk (logPos b).lo (logPos a).hi).sub (Stage7C.Signed.point m)

def coefficient (f : Family) (m i : Nat) (d : Range) : Range :=
  let h := horner d (fun j => if j < 2 then moment f m i j else (moment f m i j).neg) 0 4
  h.inflate (errorWeight f i * d.radius ^ 4 / (12 * 2^116 * unit^3) + 1)

def phaseOK (m a b : Nat) :=
  decide (0 < a) && decide (a ≤ b) && decide (b ≤ unit) && decide (m ≤ 3*unit) &&
    decide ((delta m a b).radius * 89 ≤ unit)

def pVal (i : Nat) := Stage7C.Signed.point (↑(pN i * 2^93 : Nat) : Int)
def yVal (i : Nat) := Stage7C.Signed.point (↑(yN i * 2^93 : Nat) : Int)
def pPref (i : Nat) :=
  let r := (rat (pN i) (2^35)).div phasePi
  fromN (r.mul r.sqrt)
def yPref (i : Nat) :=
  fromN (((rat (yN i) (2^35)).pow 2).div (phasePi.scale 4))

def center (a b : Nat) := ((logPos a).hi + (logPos b).lo).toNat / 2

def Span.check (s : Span) :=
  let m := center s.a s.b
  let d := delta m s.a s.b
  phaseOK m s.a s.b &&
    each (fun i => decide ((coefficient gaussian m i d).hi ≤ s.top i)) 56 &&
    each (fun i => decide ((coefficient yukawa m i d).hi ≤ s.top (56+i))) 14

def herm (s : Span) (u : Range) (i : Nat) :=
  let x := (pVal i).mul (u.mul u)
  let v := horner x (fun j => Stage7C.Signed.point (s.top (7*i+j))) 0 7
  let r := decay (x.down 4)
  ((((v.mul (pPref i)).mul r).mul r).mul r).mul r

def yuk (s : Span) (u : Range) (i : Nat) :=
  let x := (yVal i).mul u
  ((Stage7C.Signed.point (s.top (56+i))).mul (yPref i)).mul (decay x)

def direct (s : Span) (u : Range) :=
  (u.mul (Stage7C.Signed.point (sum (herm s u) 8).hi)).add (Stage7C.Signed.point (sum (yuk s u) 14).hi)

end Stage7C.Signed
