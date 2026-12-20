namespace RefinedBMV.AllNCubic.Interior

/-- In a sector with fixed beta axis and fixed epsilon-minus-gap degree,
an atom denotes c t^v (1-t)^h, with t = exp(-e*q). -/
structure Phase4AAtom where
  v : Nat
  h : Nat
  c : Int

structure Phase4AGroup where
  m : Nat
  u : Nat
  y : Nat
  eps : Nat
  z : Nat
  raw : List Phase4AAtom
  chart : List Phase4AAtom

namespace Phase4AAtom

def addCoeffs : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a+b) :: addCoeffs as bs

def oneSubPow (c : Int) : Nat → List Int
  | 0 => [c]
  | h+1 =>
    let p := oneSubPow c h
    addCoeffs p (0 :: p.map (-·))

def poly (a : Phase4AAtom) := List.replicate a.v (0 : Int) ++ oneSubPow a.c a.h

def polys : List Phase4AAtom → List Int
  | [] => List.replicate 7 0
  | a :: as => addCoeffs a.poly (polys as)

end Phase4AAtom

def Phase4AGroup.check (g : Phase4AGroup) : Bool :=
  Phase4AAtom.polys g.raw == Phase4AAtom.polys g.chart

end RefinedBMV.AllNCubic.Interior
