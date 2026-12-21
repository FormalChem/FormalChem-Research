import Stage8Universal.D512.Core.AxisCheck
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def rowL1 (r : Row) : Nat :=
  (List.range 514).foldl (fun acc k => acc + (rowVal r k).natAbs) 0
end Stage8Universal.D512.Basis.AxisCheck
