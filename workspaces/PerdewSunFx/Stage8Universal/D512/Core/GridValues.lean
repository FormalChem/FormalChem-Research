import Stage8Universal.D512.Core.RootsD512_0
import Stage8Universal.D512.Core.RootsD512_1
import Stage8Universal.D512.Core.RootsD512_2
import Stage8Universal.D512.Core.RootsD512_3
import Stage8Universal.D512.Core.RootsD512_4
import Stage8Universal.D512.Core.RootsD512_5
import Stage8Universal.D512.Core.RootsD512_6
import Stage8Universal.D512.Core.RootsD512_7
import Stage8Universal.D512.Core.RootsD512_8
import Stage8Universal.D512.Core.RootsD512_9
import Stage8Universal.D512.Core.RootsD512_10
import Stage8Universal.D512.Core.RootsD512_11
import Stage8Universal.D512.Core.RootsD512_12
import Stage8Universal.D512.Core.RootsD512_13
import Stage8Universal.D512.Core.RootsD512_14
import Stage8Universal.D512.Core.RootsD512_15
import Stage8Universal.D512.Core.RootsD512_16
import Stage8Universal.D512.Core.RootsD512_17
import Stage8Universal.D512.Core.RootsD512_18
import Stage8Universal.D512.Core.RootsD512_19
import Stage8Universal.D512.Core.RootsD512_20
import Stage8Universal.D512.Core.RootsD512_21
import Stage8Universal.D512.Core.RootsD512_22
import Stage8Universal.D512.Core.RootsD512_23
import Stage8Universal.D512.Core.RootsD512_24
import Stage8Universal.D512.Core.RootsD512_25
import Stage8Universal.D512.Core.RootsD512_26
import Stage8Universal.D512.Core.RootsD512_27
import Stage8Universal.D512.Core.RootsD512_28
import Stage8Universal.D512.Core.RootsD512_29
import Stage8Universal.D512.Core.RootsD512_30
import Stage8Universal.D512.Core.RootsD512_31
import Stage8Universal.D512.Core.Simple
import Stage8Universal.D512.Core.BoxIndex

namespace Stage8Universal.D512
open Core Lean
namespace Basis

def gridValues := [
  g0, g1, g2, g3, g4, g5,
  g6, g7, g8, g9, g10, g11,
  g12, g13, g14, g15, g16, g17,
  g18, g19, g20, g21, g22, g23,
  g24, g25, g26, g27, g28, g29,
  g30, g31, g32, g33, g34, g35,
  g36, g37, g38, g39, g40, g41,
  g42, g43, g44, g45, g46, g47,
  g48, g49, g50, g51, g52, g53,
  g54, g55, g56, g57, g58, g59,
  g60, g61, g62, g63, g64, g65,
  g66, g67, g68, g69, g70, g71,
  g72, g73, g74, g75, g76, g77,
  g78, g79, g80, g81, g82, g83,
  g84, g85, g86, g87, g88, g89,
  g90, g91, g92, g93, g94, g95
]

end Basis

def cachedGrid (i j : Nat) := ((Basis.gridValues[i]?.getD [])[j]?).getD []

def isSimple : Tree → Bool
  | .leaf .simple => true
  | _ => false

def simpleCheck (i j : Nat) : Bool :=
  isSimple (treeAt i j) && Simple.test (boxAt i j) (cachedGrid i j)

macro "simpleIndices " i:num : term => do
  let indices := (List.range 194).filter (simpleCheck i.getNat)
  let vals : Array (TSyntax `term) := indices.toArray.map fun j => quote j
  `([$vals,*])

end Stage8Universal.D512
