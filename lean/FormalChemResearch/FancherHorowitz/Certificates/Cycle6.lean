module

public import FormalChemResearch.FancherHorowitz.Certificates.SI1

@[expose] public section
namespace FormalChemResearch.FancherHorowitz.Certificates.Cycle6

def graph : Network := [[1, 2], [2], [3, 4], [4], [0, 5], [0]]

def normals : List Nat :=
  [0x33333333,
   0x24242424,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x22224444,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x22442244,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333,
   0x33333333]

set_option maxHeartbeats 8000000 in
theorem per_root : check graph [4, 4, 4, 4, 4, 4] 8 normals = true := by
  decide +kernel

end FormalChemResearch.FancherHorowitz.Certificates.Cycle6
