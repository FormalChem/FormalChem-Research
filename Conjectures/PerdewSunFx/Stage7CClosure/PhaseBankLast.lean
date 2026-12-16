import Stage7CClosure.PhaseWordsE

namespace Stage7C.Phase.Vector
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

private theorem blockE20 : validBlock 57 blocksE storeE 20 = true := by decide +kernel
private theorem blockE21 : validBlock 57 blocksE storeE 21 = true := by decide +kernel
private theorem blockE22 : validBlock 57 blocksE storeE 22 = true := by decide +kernel
private theorem blockE23 : validBlock 57 blocksE storeE 23 = true := by decide +kernel
private theorem blockE24 : validBlock 57 blocksE storeE 24 = true := by decide +kernel
private theorem blockE25 : validBlock 57 blocksE storeE 25 = true := by decide +kernel
private theorem blockE26 : validBlock 57 blocksE storeE 26 = true := by decide +kernel
private theorem blockE27 : validBlock 57 blocksE storeE 27 = true := by decide +kernel
private theorem blockE28 : validBlock 57 blocksE storeE 28 = true := by decide +kernel
private theorem blockE29 : validBlock 57 blocksE storeE 29 = true := by decide +kernel

theorem validLast (h : each (validBlock 57 blocksE storeE) 20 = true) :
    each (validBlock 57 blocksE storeE) 30 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,blockE20⟩,blockE21⟩,blockE22⟩,blockE23⟩,blockE24⟩,blockE25⟩,blockE26⟩,blockE27⟩,blockE28⟩,blockE29⟩

end Stage7C.Phase.Vector
