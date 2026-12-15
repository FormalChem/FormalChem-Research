import Conjectures.CoupledCluster.CCN2ERIData

set_option Elab.async false
set_option maxHeartbeats 30000000

namespace W4_CoupledCluster.CCN2ERI1

open CCN2Integrals (SubInt)
open CCN2ERIData.FastERI (aoEriCheck checkBoth checkBoth_sound)

-- Generated from radial groups by stage9_n2_first_principles.py.
def b1 : List (Fin 199) := [66, 67, 68, 69]
def b2 : List (Fin 199) := [109, 110, 113, 115]
def b3 : List (Fin 199) := [190, 193, 194]
def b4 : List (Fin 199) := [28, 29, 31, 34, 35, 45, 47]
def b5 : List (Fin 199) := [151, 152, 154, 156, 157, 159]
def b6 : List (Fin 199) := [7, 8, 10, 13, 14]
def b7 : List (Fin 199) := [64]

def idxs : List (Fin 199) := b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

private theorem b1_ok : checkBoth b1 = true := by decide +kernel
private theorem b2_ok : checkBoth b2 = true := by decide +kernel
private theorem b3_ok : checkBoth b3 = true := by decide +kernel
private theorem b4_ok : checkBoth b4 = true := by decide +kernel
private theorem b5_ok : checkBoth b5 = true := by decide +kernel
private theorem b6_ok : checkBoth b6 = true := by decide +kernel
private theorem b7_ok : checkBoth b7 = true := by decide +kernel

theorem shard_ok (s : SubInt) {idx : Fin 199} (hmem : idx ∈ idxs) :
    aoEriCheck s idx = true := by
  refine checkBoth_sound ?_ s hmem
  simp only [idxs, checkBoth, List.all_append, Bool.and_eq_true_iff]
  exact ⟨⟨⟨⟨⟨⟨b1_ok, b2_ok⟩, b3_ok⟩, b4_ok⟩, b5_ok⟩, b6_ok⟩, b7_ok⟩

end W4_CoupledCluster.CCN2ERI1
