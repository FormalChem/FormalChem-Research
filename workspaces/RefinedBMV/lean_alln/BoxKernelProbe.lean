import UniformKernelProbe

namespace RefinedBMV.AllNCubic.UniformProbe

structure PackedJet where
  packed : Int
  mass : Int
  error : Int
  deriving DecidableEq

def pack (radix : Nat) (xs : List Int) : Int :=
  xs.foldr (fun x tail => x+(radix:Int)*tail) 0

private def binom (n k : Nat) : Nat :=
  (List.range k).foldl (fun a i => a*(n-i)/(i+1)) 1

private def difference (d : Nat) (f : Nat → Nat) : Int :=
  (List.range (d+1)).foldl (fun s i =>
    let term : Int := (binom d i * f i : Nat)
    s + if (d-i)%2 == 0 then term else -term) 0

/-- Reconstruct every integer jet entry at the fixed precision 2^192 in x=36ε. -/
def axisJet (order shift maxRate radix : Nat) (basis : Axis) : PackedJet := Id.run do
  let d := basis.degree
  if order < d then return ⟨0,0,0⟩
  let precision := (2:Nat)^192
  let rate := (3*(shift:Int)+basis.rate).toNat
  let denominator := maxRate^order
  let coeff (j : Nat) : Int :=
    let moment := difference d fun i => (basis.step+i)^(j+d)
    let scale := precision * binom order (d+j) * rate^(order-(d+j)) * 3^(j+d)
    ((scale:Int)*moment)/((denominator*36^j:Nat):Int)
  let js := List.range (min (order-d) 32 + 1)
  let massNumerator := (precision*36^d:Int) * difference d
    (fun i => (36*rate+3*(basis.step+i))^order)
  let mass := -((-massNumerator)/((denominator*36^order:Nat):Int))
  let absPart := (js.map coeff).sum
  let signed := js.map (fun j => if j%2 == 0 then coeff j else -(coeff j))
  return ⟨pack radix signed,mass,mass-absPart⟩

def contract (radix : Nat) (b q : PackedJet) (coeffs : List Int) : Int × Int :=
  let norm := (coeffs.map Int.natAbs).sum
  (b.packed*pack radix coeffs*q.packed, (b.error*q.mass+b.mass*q.error)*(norm:Nat))

def totalPairs (terms : List (Int × Int)) : Int × Int :=
  terms.foldl (fun a b => (a.1+b.1,a.2+b.2)) (0,0)

theorem zero_below_degree (order shift maxRate radix : Nat) (a : Axis) (h : order < a.degree) :
    axisJet order shift maxRate radix a = ⟨0,0,0⟩ := by simp [axisJet,h]

end RefinedBMV.AllNCubic.UniformProbe
