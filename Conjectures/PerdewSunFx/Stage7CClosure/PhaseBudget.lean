import Stage7CClosure.PhaseMassTable
import Stage7CClosure.TailEval

namespace Stage7C.Phase.Mass
open Dyad

def height (b : Nat) := 3*b*2^320
def singleE (h : Nat) := total (fun i =>
  Dyad.mul (Dyad.mul (ec i) (prefactor i)) (D + cube h)) 8
def pairedE (h : Nat) := total (fun i => total (fun j =>
  Dyad.mul (ep i j) (min (prefactor i) (Dyad.mul (prefactor j) (cube h)))) 8) 8
def singleY (h : Nat) := total (fun i =>
  Dyad.div (Dyad.mul (Dyad.mul (gy (i+1) 0) (sq (y i))) (D + sq h)) (4*piLo)) 14
def pairedY (h : Nat) := total (fun i => total (fun j =>
  Dyad.div (Dyad.mul (Dyad.mul (gy (i+1) (j+1)) (y i)) (sq (Dyad.mul (y j) h))) (4*piLo)) 14) 14

def budget (b : Nat) :=
  let h := height b
  let v := Dyad.mul (6*D) (sq h)
  let base := cube h + Dyad.mul v (singleY h)
  let slope := Dyad.mul (Dyad.mul (cube h) (51222766366769*2^306)) (D+h) +
    Dyad.mul v (singleE h + pairedE h + pairedY h)
  (base,slope)

def upper (p : Nat × Nat) (c d : Nat) :=
  let u := (c:Rat)/2^17
  let r := max (7/4000:Rat) (u/2)
  (p.1 + (p.2:Rat) * ((d:Rat)/2^17 + r)) / D

def charge (p : Nat × Nat) (a b c d rem : Nat) :=
  let r := max (7/4000:Rat) ((c:Rat)/2^17/2)
  let t := ((b:Rat)/2^31 - (a:Rat)/2^31)/(4*((a:Rat)/2^31/2))
  let u := ((d:Rat)/2^17 - (c:Rat)/2^17)/(4*r)
  let m := upper p c d
  decide (4*m*t^17 + 24*m*u^17 + 34*(1/2^96) ≤ (rem:Rat)/2^100)

end Stage7C.Phase.Mass
