import Stage7CClosure.AdaptiveEval

namespace Stage7C.Adaptive
open Signed Factored

/-- Row zero holds the signed column sum. Other rows are the pair entries. -/
def gramY (s : Bool) (B : Block) (i j : Nat) :=
  if i == 0 then bandY.sumY' s B j else Full.gram s B i (j+1)

def matchY (code b : Nat) :=
  each (fun i => each (fun j =>
    let eq := fun s => unpack code s (14*i+j) == gramY s (block blocksY b) i j
    eq false && eq true) 14) 15

def rotated (code : Nat) (m r b i j : Nat) :=
  let k := (block blocksY b).freq
  let z := fun s => unpack code s (14*i+j)
  let a := weighted ((cosine m k).inflate (r*k)) (z false)
  let c := weighted ((sine m k).inflate (r*k)) (z true)
  a.add c

def entryY (data : Nat → Nat) (a b i j : Nat) :=
  let m := center a b
  let r := (delta m a b).radius
  (sum (fun k => rotated (data k) m r k i j) blocksY.length).down (2^104)

def ratio (b i j : Nat) : Range :=
  ⟨0,↑(yN j*b*unit/(yN i*unit+yN j*b)+1:Nat)⟩

def cubeY (j : Nat) := (yVal j).mul (yPref j)

def modelY (data : Nat → Nat) (a b x j : Nat) :=
  let z := ((yVal j).mul (point x)).hi
  let f : Range := ⟨max 0 ((unit:Int)-z),unit⟩
  let c := ((entryY data a b 0 j).neg).mul f
  let e := sum (fun i => (entryY data a b (i+1) j).mul (ratio b i j)) 14
  (c.add e).mul (cubeY j)

def controlY (data : Nat → Nat) (a b x k : Nat) :=
  phaseOK (center a b) a b &&
    decide ((sum (modelY data a b x) 14).hi ≤ (↑(k*unit:Nat):Int))

end Stage7C.Adaptive
