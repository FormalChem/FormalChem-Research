module

public import FormalChemResearch.RefinedBMV.Certificates.IntervalCode

@[expose] public section
namespace FormalChemResearch.RefinedBMV.Radix
open Clearing

def intervalBatch (n : ℕ) :=
  narrow n unit5Row1 &&
  narrow n unit5Row2 &&
  narrow n unit5Row3 &&
  narrow n unit5Row4 &&
  narrow n unit5Row5 &&
  narrow n unit5Row6 &&
  narrow n unit6Row1 &&
  narrow n unit6Row2 &&
  narrow n unit6Row3 &&
  narrow n unit6Row4 &&
  narrow n unit6Row5 &&
  narrow n unit6Row6 &&
  narrow n unit7Row1 &&
  narrow n unit7Row2 &&
  narrow n unit7Row3 &&
  narrow n unit7Row4 &&
  narrow n unit7Row5 &&
  narrow n unit7Row6

theorem intervalBatch_sound {n : ℕ} (hn : 25 ≤ n) (h : intervalBatch n = true) {q : Fin 7} (hq : 4 ≤ q) (i : Fin 6) :
    ClearedBound n q i := by
  simp only [intervalBatch,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩ := h
  fin_cases q <;> norm_num at hq
  · fin_cases i
    · exact narrow_sound hn unit5Row1_identity h0
    · exact narrow_sound hn unit5Row2_identity h1
    · exact narrow_sound hn unit5Row3_identity h2
    · exact narrow_sound hn unit5Row4_identity h3
    · exact narrow_sound hn unit5Row5_identity h4
    · exact narrow_sound hn unit5Row6_identity h5
  · fin_cases i
    · exact narrow_sound hn unit6Row1_identity h6
    · exact narrow_sound hn unit6Row2_identity h7
    · exact narrow_sound hn unit6Row3_identity h8
    · exact narrow_sound hn unit6Row4_identity h9
    · exact narrow_sound hn unit6Row5_identity h10
    · exact narrow_sound hn unit6Row6_identity h11
  · fin_cases i
    · exact narrow_sound hn unit7Row1_identity h12
    · exact narrow_sound hn unit7Row2_identity h13
    · exact narrow_sound hn unit7Row3_identity h14
    · exact narrow_sound hn unit7Row4_identity h15
    · exact narrow_sound hn unit7Row5_identity h16
    · exact narrow_sound hn unit7Row6_identity h17

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

theorem intervalBatch25 : intervalBatch 25 = true := by decide +kernel
theorem intervalBatch50 : intervalBatch 50 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
