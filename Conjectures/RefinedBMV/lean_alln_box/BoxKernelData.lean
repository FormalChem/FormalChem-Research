import BoxNormalize
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RefinedBMV.AllNCubic.Interior
open Finset

/-- Forward differences at integral steps, evaluated exactly on a power. -/
def boxStepPower (n : ℕ) : ℕ → ℕ → ℤ
  | 0, u => (u:ℤ)^n
  | d+1, u => boxStepPower n d (u+1) - boxStepPower n d u

/-- Integer axis entries prior to dyadic scaling. The beta and q generators
use a common cap! denominator and variables scaled by 3. -/
def boxAxisInt (rate : ℤ) (cap k d u j : ℕ) : ℤ :=
  if j+d ≤ k then
    ((cap.factorial/k.factorial:ℕ):ℤ) * (Nat.fast_choose k (j+d):ℤ) *
      rate^(k-d-j) * boxStepPower (j+d) d u * (-1)^j * 3^(j+d)
  else 0

def BoxAtom.raw (a : BoxAtom) (kb lb k l j : ℕ) : ℤ :=
  if a.epsDegree ≤ j then
    a.weight * ∑ i ∈ range (j-a.epsDegree+1),
      boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep i *
      boxAxisInt a.qThirds lb l a.qDegree a.qStep (j-a.epsDegree-i)
  else 0

def boxRaw (s : List BoxAtom) (kb lb k l j : ℕ) : ℤ :=
  (s.map (fun a => a.raw kb lb k l j)).sum

def boxSeedDen (kb lb k l j : ℕ) :=
  kb.factorial * lb.factorial * 63^k * 12^l * 22^j

def boxSeed (s : List BoxAtom) (kb lb prec k l j : ℕ) : ℤ :=
  boxRaw s kb lb k l j * (2^prec * kb^k * lb^l : ℕ) / (boxSeedDen kb lb k l j:ℕ)

def boxAxisPack (b : ℤ) (d : ℕ) (z : ℕ → ℤ) :=
  ∑ j ∈ range (d+1), z j*b^j

def boxAxisMass (d : ℕ) (z : ℕ → ℤ) := ∑ j ∈ range (d+1), |z j|

def BoxAtom.rawMass (a : BoxAtom) (kb lb k d : ℕ) :=
  |a.weight| * boxAxisMass d (boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep) *
    ∑ l ∈ range (lb+1), boxAxisMass d (boxAxisInt a.qThirds lb l a.qDegree a.qStep)

def BoxAtom.rawPacked (a : BoxAtom) (b : ℤ) (stride kb lb k d : ℕ) :=
  a.weight*b^a.epsDegree*boxAxisPack b d (boxAxisInt a.betaThirds kb k a.betaDegree a.betaStep) *
  ∑ l ∈ range (lb+1), boxAxisPack b d (boxAxisInt a.qThirds lb l a.qDegree a.qStep) * b^(stride*l)

def boxEvalRaw (s : List BoxAtom) (b : ℤ) (stride kb lb k d : ℕ) : ℤ :=
  (s.map (fun a => a.rawPacked b stride kb lb k d)).sum

def boxBoundRaw (s : List BoxAtom) (kb lb k d : ℕ) : ℤ :=
  (s.map (fun a => a.rawMass kb lb k d)).sum

def boxLaneBias (w slots : ℕ) : ℤ :=
  let b : ℤ := (1 <<< w : ℕ)
  ((b/2)*(((1 <<< (w*slots) : ℕ):ℤ)-1))/(b-1)

def boxLane (w slots j : ℕ) (x : ℤ) : ℤ :=
  let b : ℤ := (1 <<< w : ℕ)
  ((x+boxLaneBias w slots) / (((1 <<< (w*j) : ℕ):ℤ))) % b - b/2

/-- Integer forward differences used to evaluate the entire axis majorant at x=1. -/
def boxMassDiff (thirds : ℤ) (k : ℕ) : ℕ → ℕ → ℤ
  | 0, u => (22*thirds+3*(u:ℤ))^k
  | d+1, u => boxMassDiff thirds k d (u+1)-boxMassDiff thirds k d u

def boxCeilDiv (n d : ℤ) := -((-n)/d)

/-- Upper dyadic bounds for complete factor-axis masses. The denominator
parameter is 63 on the beta axis and 12 on the q axis. -/
def boxAxisMassUpper (r : ℤ) (cap den prec k d u : ℕ) : ℤ :=
  boxCeilDiv (((2^prec*22^d*cap^k:ℕ):ℤ)*boxMassDiff r k d u)
    ((den^k*k.factorial*22^k:ℕ):ℤ)

def boxWeightUpper (a : BoxAtom) (prec : ℕ) : ℤ :=
  boxCeilDiv (((2^prec:ℕ):ℤ)*|a.weight|) ((22^a.epsDegree:ℕ):ℤ)

def boxMassUpper (s : List BoxAtom) (kb lb prec k l : ℕ) : ℤ :=
  boxCeilDiv ((s.map (fun a =>
    boxAxisMassUpper a.betaThirds kb 63 prec k a.betaDegree a.betaStep *
    boxWeightUpper a prec * boxAxisMassUpper a.qThirds lb 12 prec l a.qDegree a.qStep)).sum)
    (((2^prec:ℕ):ℤ)^2)

def BoxAtom.majorSigned (a : BoxAtom) : BoxAtom :=
  {a with weight := |a.weight| * (-1)^a.epsDegree}

def boxMajorSeed (s : List BoxAtom) (kb lb prec k l j : ℕ) : ℤ :=
  (-1)^j * (boxRaw (s.map BoxAtom.majorSigned) kb lb k l j * (2^prec*kb^k*lb^l:ℕ)) /
    (boxSeedDen kb lb k l j:ℕ)

end RefinedBMV.AllNCubic.Interior
