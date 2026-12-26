module

public import FormalChemResearch.RefinedBMV.Certificates.Orders

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open Clearing

def batch (n : ℕ) :=
  direct n unit5Row1 &&
  direct n unit5Row2 &&
  direct n unit5Row3 &&
  direct n unit5Row4 &&
  direct n unit5Row5 &&
  direct n unit5Row6 &&
  direct n unit6Row1 &&
  direct n unit6Row2 &&
  direct n unit6Row3 &&
  direct n unit6Row4 &&
  direct n unit6Row5 &&
  direct n unit6Row6 &&
  direct n unit7Row1 &&
  direct n unit7Row2 &&
  direct n unit7Row3 &&
  direct n unit7Row4 &&
  direct n unit7Row5 &&
  direct n unit7Row6

theorem batch_sound {n : ℕ} (h : batch n = true) {q : Fin 7} (hq : 4 ≤ q) (i : Fin 6) :
    ClearedBound n q i := by
  simp only [batch,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩ := h
  fin_cases q <;> norm_num at hq
  · fin_cases i
    · exact direct_sound unit5Row1_identity h0
    · exact direct_sound unit5Row2_identity h1
    · exact direct_sound unit5Row3_identity h2
    · exact direct_sound unit5Row4_identity h3
    · exact direct_sound unit5Row5_identity h4
    · exact direct_sound unit5Row6_identity h5
  · fin_cases i
    · exact direct_sound unit6Row1_identity h6
    · exact direct_sound unit6Row2_identity h7
    · exact direct_sound unit6Row3_identity h8
    · exact direct_sound unit6Row4_identity h9
    · exact direct_sound unit6Row5_identity h10
    · exact direct_sound unit6Row6_identity h11
  · fin_cases i
    · exact direct_sound unit7Row1_identity h12
    · exact direct_sound unit7Row2_identity h13
    · exact direct_sound unit7Row3_identity h14
    · exact direct_sound unit7Row4_identity h15
    · exact direct_sound unit7Row5_identity h16
    · exact direct_sound unit7Row6_identity h17

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem batch2 : batch 2 = true := by decide +kernel
theorem batch3 : batch 3 = true := by decide +kernel
theorem batch4 : batch 4 = true := by decide +kernel
theorem batch5 : batch 5 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
