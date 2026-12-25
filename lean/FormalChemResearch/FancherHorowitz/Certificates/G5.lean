module

public import FormalChemResearch.FancherHorowitz.Certificates.SI1

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.G5

def graph : Network := [[1, 2], [2, 3], [4], [0, 4], [1]]

def normals : List Nat :=
  [0x333333333333,
   0x222224444564,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x124240241013,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x333333333333,
   0x212442225444,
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
theorem per_root : check graph [1, 4, 5, 2, 7] 12 normals = true := by
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates.G5
