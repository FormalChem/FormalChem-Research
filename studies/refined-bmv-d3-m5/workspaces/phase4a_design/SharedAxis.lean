import FactoredSeries

namespace Phase4A

def binomialSmall (n k : Nat) : Nat :=
  if k > n then 0 else (List.range k).foldl (fun v i => v*(n-i)/(i+1)) 1

def finiteMoment (step degree order : Nat) : Int :=
  (List.range (degree+1)).foldl (fun value i =>
    let v := (binomialSmall degree i * (step+i)^order : Nat)
    value + if (degree-i)%2 == 0 then (v : Int) else -(v : Int)) 0

def betaJetPacked (bits d k denominator : Nat) (betaRate : Int) (step degree : Nat) : Int :=
  if degree > k then 0 else
  (List.range (min d (k-degree)+1)).foldl (fun value j =>
    let ij := degree+j
    let c := denominator * binomialSmall k ij * 3^ij
    let a := (c : Int) * betaRate^(k-ij) * finiteMoment step degree ij
    value + shift (if j%2 == 0 then a else -a) (bits*j)) 0

structure BetaEntry where
  rate : Int
  step : Nat
  degree : Nat
  weights : Int

def sharedBetaContract (bits d k denominator : Nat) (table : List BetaEntry) : Int :=
  table.foldl (fun value e =>
    value + betaJetPacked bits d k denominator e.rate e.step e.degree * e.weights) 0

def selectedLowJets (x : Int) (bits stride degree columns : Nat) : Int :=
  let mask := ((1 <<< (bits*(degree+1)))-1) * onesPow2 (bits*stride) columns
  let bias := (1 <<< (bits-1)) * onesPow2 bits (stride*columns)
  (signedMask (x + (bias : Int)) mask : Int) - ((bias &&& mask) : Int)

end Phase4A
