module

public import FormalChemResearch.FancherHorowitz.Certificates.SI1

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.H58

def graph : Network := [[1, 2], [2, 4], [3], [0, 4], [0]]

def normals : List Nat :=
  [0x333333333333,
   0x245135242244,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x212222444445,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x222444224654,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333]

set_option maxHeartbeats 8000000 in
theorem per_root : check graph [4, 2, 6, 3, 5] 12 normals = true := by
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates.H58
