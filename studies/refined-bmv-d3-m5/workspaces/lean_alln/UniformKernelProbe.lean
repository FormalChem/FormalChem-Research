import Std

namespace RefinedBMV.AllNCubic.UniformProbe

structure Axis where
  rate : Int
  step : Nat
  degree : Nat

def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (n-j)*falling n j

def roundedAxis (k shift : Nat) (a b : Axis) : Option Int := do
  let hi : Rat := (shift:Rat)+(a.rate:Rat)/3
  let lo := hi-((a.step+a.degree:Nat):Rat)/36
  if lo ≤ 0 || k < max a.degree b.degree ||
      (shift:Rat)+(b.rate:Rat)/3-((b.step+b.degree:Nat):Rat)/36 ≤ 0 then return ← none
  let delta := ((a.rate-b.rate:Int):Rat)/3
  let steps := (b.step:Rat)-(a.step:Rat)
  let degreeGap := delta+(min 0 steps)/36
  let raised := if b.degree ≤ a.degree && 0 ≤ degreeGap then
    some (((1/36:Rat)+hi/((k-a.degree+1:Nat):Rat))^(a.degree-b.degree) *
      (1-degreeGap/hi)^(k-b.degree)) else none
  let gap := delta+(min 0 (steps-((a.degree-b.degree:Nat):Rat)))/36
  let round (x : Rat) := (2^96*x).ceil
  if gap < 0 then return round (← raised)
  let r := 1-gap/hi
  if a.degree < b.degree && r*((k-a.degree+1:Nat):Rat) > ((k-b.degree+1:Nat):Rat) then return ← none
  let fac := if b.degree ≤ a.degree then
      hi^(a.degree-b.degree)/((falling (k-b.degree) (a.degree-b.degree):Nat):Rat)
    else ((falling (k-a.degree) (b.degree-a.degree):Nat):Rat)/lo^(b.degree-a.degree)
  let coupled := fac*r^(k-max a.degree b.degree)
  return round (match raised with | some y => min coupled y | none => coupled)

structure Witness where
  order : Nat
  shift : Nat
  leader : Axis
  term : Axis
  ceil96 : Int

def check (w : Witness) := roundedAxis w.order w.shift w.leader w.term == some w.ceil96

/-- Even identical axes must obey the positivity and order preconditions. -/
theorem identical_axis : roundedAxis 480 21 ⟨-2,0,8⟩ ⟨-2,0,8⟩ = some (2^96) := by decide +kernel

end RefinedBMV.AllNCubic.UniformProbe
