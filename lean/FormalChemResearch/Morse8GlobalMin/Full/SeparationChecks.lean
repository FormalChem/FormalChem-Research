module

public import FormalChemResearch.Morse8GlobalMin.Full.Cover
public import FormalChemResearch.Morse8GlobalMin.Full.FixedExp

@[expose] public section


namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 2500000

noncomputable def forceAt (r : ℝ) := morseU 3 r * (morseU 3 r-1)
noncomputable def virialAt (r : ℝ) := morsePair 3 r + 3/10*r*forceAt r
noncomputable def bond (r : ℝ) := virialAt r + 2*forceAt r
noncomputable def background : ℝ := 51/50*(-4388240251/250000000)-15/500
noncomputable def modelSide (r x t θ : ℝ) :=
  23/24*r*Real.sqrt (x*x - 21/100 + θ*(t*(2*x+t)))
noncomputable def triangleAt (r x t : ℝ) :=
  let h := (1-t*(2*x+t))/2
  let z := x+t
  let va := morsePair 3 (modelSide r x t (3/10))
  let vb := morsePair 3 (modelSide r x t (7/10))
  virialAt (r*x) + virialAt (r*z) + h/x*forceAt (r*x) +
    (1-h)/z*forceAt (r*z) - 51/100*(va+vb)

def oneZ := fixed unitZ
def twoZ := fixed (2*unitZ)
def sigmaZ := fixed 300000000000
def kappaZ : Fixed := ⟨958333333333,958333333334⟩
def Fixed.square (s : Fixed) : Fixed := ⟨max 0 (s*s).lo,(s*s).hi⟩
def Fixed.v (s : Fixed) := (s.u-oneZ).square-oneZ
def Fixed.f (s : Fixed) := s.u*(s.u-oneZ)
def Fixed.w (s : Fixed) := s.v + sigmaZ*s*s.f
def radialCheck (b : Region) : Bool :=
  let s := b.r
  let k := kappaZ*s
  s.good && k.good && decide (0 ≤ (s.w-fixed 1020000000000*k.v+fixed 2000000000).lo)

def sqSide (b : Region) (θ : Fixed) :=
  b.x*b.x - fixed 210000000000 + θ*(b.t*(twoZ*b.x+b.t))

def triCheck (b : Region) : Bool :=
  let r := b.r
  let x := b.x
  let t := b.t
  let z := x+t
  let h := (oneZ-t*(twoZ*x+t))*fixed 500000000000
  let a := r*x
  let d := r*z
  let u := sqSide b sigmaZ
  let v := sqSide b (fixed 700000000000)
  let l := kappaZ*r*u.root
  let m := kappaZ*r*v.root
  let g := a.w + d.w + h*x⁻¹*a.f + (oneZ-h)*z⁻¹*d.f - fixed 510000000000*(l.v+m.v)
  r.good && a.good && d.good && l.good && m.good &&
    decide (0 < x.lo ∧ 0 < z.lo ∧ 0 ≤ u.lo ∧ 0 ≤ v.lo ∧
      -22042900790000 < (fixed (-17934020224080) + (r.w + twoZ*r.f) +
        fixed 6000000000000*g).lo)

def radialBox : Region := ⟨⟨683500000000,5000000000000⟩,⟨0,0⟩,⟨0,0⟩⟩
def triBox : Region := ⟨⟨683500000000,797400000000⟩,
  ⟨1000000000000,3614781455743⟩,⟨0,1000000000000⟩⟩

end Morse8
