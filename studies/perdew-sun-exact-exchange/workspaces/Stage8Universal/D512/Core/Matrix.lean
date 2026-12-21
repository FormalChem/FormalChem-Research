import Stage8Universal.D512.Core.Witness

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000

def packedC : List Row := givenMatrix

def precontract (a : List Row) : List Row :=
  a.mapIdx fun j v => preRow j v packedC

def agrees (i : Nat) := packedC[i]? == some (source i)

theorem row_count : packedC.length = 514 := by decide +kernel

end Stage8Universal.D512.Basis
