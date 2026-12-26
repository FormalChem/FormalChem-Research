module

public import FormalChemResearch.PerdewSunFx.CoarseSound


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def unitScale : ℕ := 3*61*61*62*2^120
@[expose] def read64 (w k : ℕ) := Nat.land (Nat.shiftRight w (64*k)) (2^64-1)
@[expose] def at64 (w i j : ℕ) : ℤ := (read64 w (62*i+j):ℤ)-2^62

@[expose] def negPart (a b c x y z j : ℕ) :=
  a*get82 x j + b*get82 y j + c*get82 z j

@[expose] def amounts (q : Edge) (v : Bool) (a b c x y z j : ℕ) :=
  let l := (61-j)*(if v then q.1 else 2^40)
  let r := j*(if v then q.2 else 2^40)
  let u := if v then 61*2^40 else (61-j)*q.1+j*q.2
  (2^62*unitScale + 2*2^44*61*62*2^80*u + 3*(l+r)*(a+b+c)*(2^81-2^44-220),
   3*(l*negPart a b c x y z j + r*negPart a b c x y z (j-1)))

@[expose] def parts (p q : Edge) (v : Bool) (ws : List ℕ) (i : ℕ) :=
  amounts q v (Coarse.left p i) (Coarse.mid p i) (Coarse.right p i)
    (ws[i]?.getD 0) (ws[i-1]?.getD 0) (ws[i-2]?.getD 0)

@[expose] def approve (p q : Edge) (v : Bool) (ws : List ℕ) (w : ℕ) :=
  (List.range 63).all fun i =>
    (List.range 62).all fun j =>
      let ab := parts p q v ws i j
      let h := read64 w (62*i+j)
      Nat.ble h (2^63-1) && Nat.ble (h*unitScale+ab.2) ab.1

@[expose] def propose (p q : Edge) (v : Bool) (ws : List ℕ) :=
  (List.range 63).foldr (fun i acc => (List.range 62).foldr (fun j z =>
    let ab := parts p q v ws i j
    (ab.1-ab.2)/unitScale + (z <<< 64)) acc) 0

end Replay

end FormalChemResearch.PerdewSunFx.D128
