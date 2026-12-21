import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

def base45_192 : Nat := baseWord 45 192
theorem init45_192 : initialOK (boxAt 45 192) (cachedGrid 45 192) base45_192 = true ∧
    basicTree 45 192 base45_192 = true := by
  have h : (initialOK (boxAt 45 192) (cachedGrid 45 192) base45_192 &&
      basicTree 45 192 base45_192) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 192 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_192 : Prepared 45 192 := Or.inr ⟨base45_192,init45_192⟩
def base45_193 : Nat := baseWord 45 193
theorem init45_193 : initialOK (boxAt 45 193) (cachedGrid 45 193) base45_193 = true ∧
    basicTree 45 193 base45_193 = true := by
  have h : (initialOK (boxAt 45 193) (cachedGrid 45 193) base45_193 &&
      basicTree 45 193 base45_193) = true := by
    rw [basicTree, treeAt_row 45 (by decide) 193 (by decide)]
    decide +kernel
  exact Bool.and_eq_true_iff.mp h
theorem prep45_193 : Prepared 45 193 := Or.inr ⟨base45_193,init45_193⟩

end Stage8Universal.D512
