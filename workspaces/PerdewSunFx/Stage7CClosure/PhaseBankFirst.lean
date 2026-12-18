import Stage7CClosure.PhaseWordsE

namespace Stage7C.Phase.Vector
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

private theorem blockE00 : validBlock 57 blocksE storeE 0 = true := by decide +kernel
private theorem blockE01 : validBlock 57 blocksE storeE 1 = true := by decide +kernel
private theorem blockE02 : validBlock 57 blocksE storeE 2 = true := by decide +kernel
private theorem blockE03 : validBlock 57 blocksE storeE 3 = true := by decide +kernel
private theorem blockE04 : validBlock 57 blocksE storeE 4 = true := by decide +kernel
private theorem blockE05 : validBlock 57 blocksE storeE 5 = true := by decide +kernel
private theorem blockE06 : validBlock 57 blocksE storeE 6 = true := by decide +kernel
private theorem blockE07 : validBlock 57 blocksE storeE 7 = true := by decide +kernel
private theorem blockE08 : validBlock 57 blocksE storeE 8 = true := by decide +kernel
private theorem blockE09 : validBlock 57 blocksE storeE 9 = true := by decide +kernel

theorem validFirst :
    each (validBlock 57 blocksE storeE) 10 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,blockE00⟩,blockE01⟩,blockE02⟩,blockE03⟩,blockE04⟩,blockE05⟩,blockE06⟩,blockE07⟩,blockE08⟩,blockE09⟩

end Stage7C.Phase.Vector
