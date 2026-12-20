import Stage7CClosure.PhaseWordsE

namespace Stage7C.Phase.Vector
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

private theorem blockE10 : validBlock 57 blocksE storeE 10 = true := by decide +kernel
private theorem blockE11 : validBlock 57 blocksE storeE 11 = true := by decide +kernel
private theorem blockE12 : validBlock 57 blocksE storeE 12 = true := by decide +kernel
private theorem blockE13 : validBlock 57 blocksE storeE 13 = true := by decide +kernel
private theorem blockE14 : validBlock 57 blocksE storeE 14 = true := by decide +kernel
private theorem blockE15 : validBlock 57 blocksE storeE 15 = true := by decide +kernel
private theorem blockE16 : validBlock 57 blocksE storeE 16 = true := by decide +kernel
private theorem blockE17 : validBlock 57 blocksE storeE 17 = true := by decide +kernel
private theorem blockE18 : validBlock 57 blocksE storeE 18 = true := by decide +kernel
private theorem blockE19 : validBlock 57 blocksE storeE 19 = true := by decide +kernel

theorem validMiddle (h : each (validBlock 57 blocksE storeE) 10 = true) :
    each (validBlock 57 blocksE storeE) 20 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,blockE10⟩,blockE11⟩,blockE12⟩,blockE13⟩,blockE14⟩,blockE15⟩,blockE16⟩,blockE17⟩,blockE18⟩,blockE19⟩

end Stage7C.Phase.Vector
