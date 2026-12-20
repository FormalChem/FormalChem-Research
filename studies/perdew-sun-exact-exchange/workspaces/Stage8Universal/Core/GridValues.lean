import Stage8Universal.Core.RootsD128_0
import Stage8Universal.Core.RootsD128_1
import Stage8Universal.Core.RootsD128_2
import Stage8Universal.Core.RootsD128_3
import Stage8Universal.Core.RootsD128_4
import Stage8Universal.Core.RootsD128_5
import Stage8Universal.Core.RootsD128_6
import Stage8Universal.Core.RootsD128_7
import Stage8Universal.Core.Simple

namespace Stage8Universal.D128
open Core Lean
namespace Basis

def gridValues := [
  g0, g1, g2, g3, g4, g5,
  g6, g7, g8, g9, g10, g11,
  g12, g13, g14, g15, g16, g17,
  g18, g19, g20, g21, g22, g23]

end Basis

def cachedGrid (i j : Nat) := ((Basis.gridValues[i]?.getD [])[j]?).getD []


def isSimple : Tree → Bool
  | .leaf .simple => true
  | _ => false

def simpleCheck (i j : Nat) : Bool :=
  isSimple (treeAt i j) && Simple.test (boxAt i j) (cachedGrid i j)

macro "simpleIndices " i:num : term => do
  let indices := (List.range 50).filter (simpleCheck i.getNat)
  let vals : Array (TSyntax `term) := indices.toArray.map fun j => quote j
  `([$vals,*])

end Stage8Universal.D128
