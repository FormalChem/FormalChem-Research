import Mathlib.Data.Nat.Choose.Basic
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets

def difference (d u : Nat) (f : Nat → Int) : Int :=
  ((List.range (d+1)).map fun i => (-1:Int)^(d-i)*(Nat.fast_choose d i:Int)*f (u+i)).sum

structure Basis where
  rate : Nat
  step : Nat
  degree : Nat
  moments : Array Nat

def Basis.valid (b : Basis) :=
  (List.range 33).all fun j => decide (((b.moments[j]?.getD 0 : Nat):ℤ) = (3:ℤ)^(j+b.degree) *
    difference b.degree b.step (fun u => (u:Int)^(j+b.degree)))

structure Jet where
  /-- Unsigned coefficient floors. The signs alternate in the Taylor polynomial. -/
  get : Nat → Nat
  mass : Nat
  error : Nat
  homogeneous : Int

def homBase : Int := 2^512
def hWeight (d i : Nat) : Int := homBase^i*(1+homBase)^(d-i)

def Basis.floor (b : Basis) (k peak i : Nat) : Nat :=
  if b.degree+i>k then 0 else
    (2^192*Nat.fast_choose k (b.degree+i)*b.rate^(k-(b.degree+i))*(b.moments[i]?.getD 0)) /
      (peak^k*22^i)

def cachedJet (b : Basis) (k peak mass error : Nat) (homogeneous : Int) : Jet :=
  ⟨b.floor k peak,mass,error,homogeneous⟩

def Jet.signed (j : Jet) (i : Nat) : Int := (-1:Int)^i*(j.get i:Int)
def Jet.lowOK (b : Basis) (j : Jet) (k peak i : Nat) : Bool :=
  let q := j.get i
  if b.degree+i>k then q==0 else
    decide (q*peak^k*22^i ≤ 2^192*Nat.fast_choose k (b.degree+i)*b.rate^(k-(b.degree+i))*
      (b.moments[i]?.getD 0))
def Jet.check (b : Basis) (j : Jet) (k peak : Nat) : Bool :=
  let absTop := (2:Int)^192*22^b.degree*difference b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k)
  decide (0<peak ∧ absTop ≤ (j.mass:Int)*(22*(peak:Int))^k) &&
    (List.range 33).all (fun i => Jet.lowOK b j k peak i) &&
    decide (j.mass = j.error + ((List.range 33).map j.get).sum ∧
      j.homogeneous = ((List.range 33).map (fun i => j.signed i*hWeight 32 i)).sum)

structure Snapshot where
  mass : Nat
  error : Nat
  homogeneous : Int

def Snapshot.jet (v : Snapshot) (b : Basis) (k peak : Nat) := cachedJet b k peak v.mass v.error v.homogeneous

def Snapshot.check (v : Snapshot) (b : Basis) (k peak : Nat) : Bool :=
  let j := v.jet b k peak
  let absTop := (2:Int)^192*22^b.degree*difference b.degree b.step (fun u => (22*(b.rate:Int)+3*u)^k)
  decide (0<peak ∧ absTop ≤ (j.mass:Int)*(22*(peak:Int))^k) &&
    decide (j.mass = j.error + ((List.range 33).map j.get).sum ∧
      j.homogeneous = ((List.range 33).map (fun i => j.signed i*hWeight 32 i)).sum)

end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
