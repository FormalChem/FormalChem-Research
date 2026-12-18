import Conjectures.CoupledCluster.CCN2ERIData

set_option Elab.async false
set_option maxHeartbeats 30000000

namespace W4_CoupledCluster.CCN2ERI3

open CCN2Integrals (SubInt)
open CCN2ERIData.FastERI (aoEriCheck checkBoth checkBoth_sound)

-- Generated from radial groups by stage9_n2_first_principles.py.
def b1 : List (Fin 199) := [189, 162, 169, 170]
def b2 : List (Fin 199) := [153, 155, 158, 164, 166]
def b3 : List (Fin 199) := [38, 39, 40, 41, 51, 52]
def b4 : List (Fin 199) := [94, 95, 96, 97, 106, 107]
def b5 : List (Fin 199) := [179, 182, 186]
def b6 : List (Fin 199) := [85, 91, 102, 116]
def b7 : List (Fin 199) := [118]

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

end W4_CoupledCluster.CCN2ERI3
