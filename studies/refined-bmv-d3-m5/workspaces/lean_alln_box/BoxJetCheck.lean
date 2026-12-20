import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RefinedBMV.AllNCubic.Interior
open Finset

structure BoxIntegerJet where
  coeffs : Array Int
  err : Int
  deriving Inhabited

def BoxIntegerJet.atDegree (p : BoxIntegerJet) (j : Nat) : Int :=
  p.coeffs[j]?.getD 0

def BoxIntegerJet.control (p : BoxIntegerJet) (d i : Nat) : Int :=
  ∑ j ∈ range (d+1), p.atDegree j *
    (if j ≤ i then (Nat.fast_choose (d-j) (i-j) : Int) else 0)

def BoxIntegerJet.check (p : BoxIntegerJet) (d : Nat) : Bool :=
  (List.range (d+1)).all fun i =>
    decide ((p.err+1)*(Nat.fast_choose d i : Int) ≤ p.control d i)

def BoxIntegerJet.lowerPower (p : BoxIntegerJet) (d : Nat) : Int :=
  ∑ j ∈ range (d+1), if j=0 then p.atDegree j else min 0 (p.atDegree j)

def BoxIntegerJet.signCheck (p : BoxIntegerJet) (d : Nat) : Bool :=
  decide (p.err < p.lowerPower d) || p.check d

end RefinedBMV.AllNCubic.Interior
