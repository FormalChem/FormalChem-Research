import Conjectures.CoupledCluster.CCN2ERIData

set_option Elab.async false
set_option maxHeartbeats 30000000

namespace W4_CoupledCluster.CCN2ERI2

open CCN2Integrals (SubInt)
open CCN2ERIData.FastERI (aoEriCheck checkBoth checkBoth_sound)

-- Generated from radial groups by stage9_n2_first_principles.py.
def b1 : List (Fin 199) := [198]
def b2 : List (Fin 199) := [119, 120, 121, 122]
def b3 : List (Fin 199) := [23, 54, 24, 25, 43, 55, 56]
def b4 : List (Fin 199) := [147, 172, 174]
def b5 : List (Fin 199) := [131, 132, 133, 134, 140, 141]
def b6 : List (Fin 199) := [75, 76, 78, 80]

def idxs : List (Fin 199) := b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

private theorem b1_ok : checkBoth b1 = true := by decide +kernel
private theorem b2_ok : checkBoth b2 = true := by decide +kernel
private theorem b3_ok : checkBoth b3 = true := by decide +kernel
private theorem b4_ok : checkBoth b4 = true := by decide +kernel
private theorem b5_ok : checkBoth b5 = true := by decide +kernel
private theorem b6_ok : checkBoth b6 = true := by decide +kernel

theorem shard_ok (s : SubInt) {idx : Fin 199} (hmem : idx ∈ idxs) :
    aoEriCheck s idx = true := by
  refine checkBoth_sound ?_ s hmem
  simp only [idxs, checkBoth, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨⟨⟨⟨b1_ok, b2_ok⟩, b3_ok⟩, b4_ok⟩, b5_ok⟩, b6_ok⟩

end W4_CoupledCluster.CCN2ERI2
