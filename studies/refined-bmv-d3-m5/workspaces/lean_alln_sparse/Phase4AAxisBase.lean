import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs

namespace RefinedBMV.AllNCubic.Interior.Phase4ARatio

structure NumericAxis where
  rate : Int
  step : Nat
  degree : Nat
  deriving Inhabited

def base (a : NumericAxis) (s : Nat) : ℚ := s + (a.rate:ℚ)/3

def lo (a : NumericAxis) (s : Nat) : ℚ := base a s - (1/22:ℚ)*(a.step+a.degree)

def gap (p a : NumericAxis) (s extra : Nat) : ℚ :=
  base p s - base a s + (1/22:ℚ)*min 0 ((a.step:ℚ)-p.step-extra)

def rho (p a : NumericAxis) (s extra : Nat) : ℚ := 1-gap p a s extra / base p s

def coupled (K : Nat) (p a : NumericAxis) (s : Nat) : ℚ :=
  let t := a.degree
  let d := p.degree
  rho p a s (d-t) ^ (K-max t d) * (base p s ^ (d-t) / lo p s ^ (t-d)) *
    (if t ≤ d then (((K-t).descFactorial (d-t):ℚ))⁻¹ else ((K-d).descFactorial (t-d):ℚ))

def raised (K : Nat) (p a : NumericAxis) (s : Nat) : ℚ :=
  ((1/22:ℚ) + base p s / ((K-p.degree+1 : Nat):ℚ))^(p.degree-a.degree) *
    rho p a s 0 ^ (K-a.degree)

def check (useRaised : Bool) (K s : Nat) (a p : NumericAxis) (r : ℚ) : Bool :=
  if useRaised then decide (
    p.degree ≤ K ∧ a.degree ≤ p.degree ∧ 0 < lo p s ∧ 0 ≤ lo a s ∧
    0 ≤ gap p a s 0 ∧ 0 ≤ rho p a s 0 ∧ raised K p a s ≤ r)
  else decide (
    max a.degree p.degree ≤ K ∧ 0 < lo p s ∧ 0 ≤ lo a s ∧
    0 ≤ gap p a s (p.degree-a.degree) ∧ 0 ≤ rho p a s (p.degree-a.degree) ∧
    (p.degree < a.degree → rho p a s (p.degree-a.degree)*((K:ℚ)-p.degree+1) ≤ (K:ℚ)-a.degree+1) ∧
    coupled K p a s ≤ r)

structure Witness where
  k : Nat
  s : Nat
  a : NumericAxis
  p : NumericAxis
  useRaised : Bool
  numerator : Nat
  deriving Inhabited

def Witness.valid (w : Witness) := check w.useRaised w.k w.s w.a w.p ((w.numerator:ℚ)/2^96)

end RefinedBMV.AllNCubic.Interior.Phase4ARatio
