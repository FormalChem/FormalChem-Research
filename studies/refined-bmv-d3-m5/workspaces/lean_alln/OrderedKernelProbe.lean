import Std

namespace RefinedBMV.AllNCubic.Probe

/-- Packed values of Z, the two diagonal factors, and their Euler derivatives. -/
private structure Parts where
  z : Int := 0
  a : Int := 0
  at' : Int := 0
  b : Int := 0
  bs : Int := 0
  bt : Int := 0
  bst : Int := 0

private def insertTerm (p : Parts) (m j k : Nat) (weight s t : Int) : Parts :=
  let a := weight * t^k
  let b := a * s^(m-k)
  let x : Int := m-k
  { z := p.z - (2*(j:Int)-m)*(2*(k:Int)-m)*a*s^j
    a := p.a+a, at' := p.at'+k*a, b := p.b+b, bs := p.bs+x*b,
    bt := p.bt+k*b, bst := p.bst+x*k*b }

private def nonnegativeDigits (bits radix degree : Nat) (packed : Int) : Bool :=
  let slots := degree*radix+1
  let mask := (((1 <<< (bits*slots) : Nat)-1)/((1 <<< bits : Nat)-1)) * (1 <<< (bits-1) : Nat)
  packed ≥ 0 && packed.toNat &&& mask == 0

/-- Use one signed digit per coefficient after the homogeneous center is set to one.
The guard bit separates positive digits from borrowed digits. -/
def orderedCheck (n : Nat) : Bool := Id.run do
  let r := if n % 3 == 0 then 1 else 3
  let m := n*r
  let radix := 8*m+1
  let bits := 16*m+160
  let u : Int := (1 <<< bits : Nat)
  let v : Int := (1 <<< (bits*radix) : Nat)
  let s := 1+u
  let t := s+v
  let mut a : Parts := {}
  for j in List.range (n+1) do
    for k in List.range (n+1-j) do
      a := insertTerm a m (r*j) (r*k) 1 s t
  a := insertTerm a m (m/3) (m/3) (-(((n+1)*(n+2)/2 : Nat) : Int)) s t
  let q := a.a*a.b
  let qs := a.a*a.bs
  let qt := a.a*a.bt+a.at'*a.b
  let qst := a.a*a.bst+a.at'*a.bs
  let p := qs*qt-2*q*qst+(m:Int)*q*(qs+qt)-(m:Int)^2*q^2
  let gap := v*(u+v)
  let q0 := q/gap^2
  let p0 := p/gap^3
  let square := a.z^2*q0^3-p0^2
  -- L1 bounds before encoding. Each division by u+v costs at most
  -- one factor deg+1 by monic division in v. Division by v is a shift.
  let w := (n+1)*(n+2)*3^m
  let boundZ := m^2*w
  let boundQ := (2*m+1)^2*w^2
  let boundP := (4*m+1)^3*10*m^2*w^4
  let bound := boundZ^2*boundQ^3+boundP^2
  let top := q0.toNat >>> (bits*((2*m-4)*radix))
  return bound < (1 <<< (bits-1) : Nat) &&
    q == q0*gap^2 && p == p0*gap^3 && top > 0 &&
    nonnegativeDigits bits radix m a.z &&
    nonnegativeDigits bits radix (2*m-4) q0 &&
    nonnegativeDigits bits radix (4*m-6) p0 &&
    nonnegativeDigits bits radix (8*m-12) square

theorem ordered_one : orderedCheck 1 = true := by decide +kernel

end RefinedBMV.AllNCubic.Probe
