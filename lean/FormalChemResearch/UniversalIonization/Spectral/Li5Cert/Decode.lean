module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureCore

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Li5Cert.Decode

def raw (n : Int) (d : Nat) : Q := ⟨n,d+1,Nat.zero_lt_succ _⟩
def unpackWord (w z i : Nat) := (z >>> (i*w)) &&& ((1 <<< w)-1)
def unpackWords (w z : Nat) := (List.range 8).map (unpackWord w z)
def unpackPoly (w z : Nat) : List Int :=
  let c := fun i => let x := unpackWord w z i
                    if x%2=0 then Int.ofNat (x/2) else Int.negSucc (x/2)
  [c 0,0,c 1,c 2,0,c 3,0,c 4]


end AtomicIonization.Unconditional.Li5Cert.Decode
