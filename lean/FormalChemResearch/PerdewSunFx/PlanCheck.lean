module

public import FormalChemResearch.PerdewSunFx.PackedScore


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

set_option maxRecDepth 65536
set_option maxHeartbeats 0

@[expose] def locatedAt (b : Cell) (v : Bool) (a : ℕ) :=
  match atProfile a with
  | none => false
  | some c => (v == inverse a) && b.r == c.r && b.t == c.t && b.u == c.u && b.v == c.v

@[expose] def profilePass (b : Cell) (v : Bool) (w i : ℕ) :=
  match addresses[i]? with
  | none => false
  | some a =>
    match candidates[first a]?, candidates[second a]? with
    | some p,some q => locatedAt b v a &&
      decide (b.r ≤ b.t ∧ b.t ≤ 2^40 ∧ b.u ≤ b.v ∧ b.v ≤ 2^40) &&
      clearSign (score b v w p q)
    | _,_ => false

@[expose] def above (w k : ℕ) :=
  (List.range 3906).all fun i => Nat.ble (2^62) (read64 w i+k)

inductive Plan where
  | tail
  | plain
  | pay (k : ℕ)
  | curve (i : ℕ)
  | branch (axis : Bool) (lo hi : Plan)

@[expose] def shape : Plan → Tree
  | .tail => .terminal 1
  | .pay _ => .terminal 2
  | .curve _ => .terminal 3
  | .plain => .terminal 4
  | .branch a l h => .split a (shape l) (shape h)

@[expose] def check (v : Bool) : Plan → Cell → ℕ → Bool
  | .tail,_,_ => true
  | .plain,_,w => above w 0
  | .pay k,c,w => (!v) && Coarse.valid (c.r,c.t) (c.u,c.v) (unitScale*k) && above w k
  | .curve i,c,w => profilePass c v w i
  | .branch a l h,c,w => bisectible c a &&
    check v l (c.child a false) (splitWord a false w) &&
    check v h (c.child a true) (splitWord a true w)

end Replay

end FormalChemResearch.PerdewSunFx.D128
